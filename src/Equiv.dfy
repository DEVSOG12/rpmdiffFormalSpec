/**
 * Equiv.dfy 
 * Formal Equivalence Specification for RPM Packages
 * 
 * This module defines what it means for two packages to be equivalent
 * from the perspective of reproducible builds. This is the specification
 * against which we prove Compare correct.
 * 
 * Idea from rpmdiff.py:
 *   Two packages are equivalent iff:
 *   1. All compared tags match
 *   2. Their PRCO sets are equal (modulo self-provides)
 *   3. Their file maps, after exclusions and ignoring certain attrs, are equal
 */
module Equiv {
  import opened Pkg
  import opened Config

  /// TAG EQUIVALENCE

  /**
   * Two optional strings are equivalent.
   */
  predicate OptionEq<T(==)>(o1: Option<T>, o2: Option<T>)
  {
    match (o1, o2)
      case (None, None) => true
      case (Some(v1), Some(v2)) => v1 == v2
      case _ => false
  }

  /**
   * Header tags are equivalent when all compared fields match.
   * Note: 'name' must always match (same package identity)
   */
  predicate TagsEquiv(t1: HeaderTags, t2: HeaderTags)
  {
    t1.name == t2.name &&
    OptionEq(t1.summary, t2.summary) &&
    OptionEq(t1.description, t2.description) &&
    OptionEq(t1.group, t2.group) &&
    OptionEq(t1.license, t2.license) &&
    OptionEq(t1.url, t2.url) &&
    OptionEq(t1.prein, t2.prein) &&
    OptionEq(t1.postin, t2.postin) &&
    OptionEq(t1.preun, t2.preun) &&
    OptionEq(t1.postun, t2.postun) &&
    OptionEq(t1.pretrans, t2.pretrans) &&
    OptionEq(t1.posttrans, t2.posttrans)
  }

  /// PRCO EQUIVALENCE

  /**
   * PRCO sets are equivalent when all dependency sets match.
   * IMPORTANT: For PROVIDES, we filter out self-provides first!
   * 
   * From rpmdiff.py __comparePRCOs:
   *   o = [entry for entry in o if entry != oldNV]
   *   n = [entry for entry in n if entry != newNV]
   */
  predicate PRCOEquiv(p1: Pkg, p2: Pkg)
  {
    // Provides compared after filtering self-provides
    EffectiveProvides(p1) == EffectiveProvides(p2) &&
    // All other PRCO sets compared directly
    p1.prco.reqs_ == p2.prco.reqs_ &&
    p1.prco.confs_ == p2.prco.confs_ &&
    p1.prco.obsols_ == p2.prco.obsols_ &&
    p1.prco.recoms_ == p2.prco.recoms_ &&
    p1.prco.suggs_ == p2.prco.suggs_ &&
    p1.prco.enhs_ == p2.prco.enhs_ &&
    p1.prco.supps_ == p2.prco.supps_
  }

  /// FILE EQUIVALENCE

  /**
   * Two files at the same path are equivalent given ignored attributes.
   */
  predicate FileEquiv(f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
  {
    FileInfoEqualWithIgnores(f1, f2, ignore)
  }

  /**
   * File maps are equivalent when:
   * 1. They have the same set of (non-excluded) paths
   * 2. For each path, the file metadata matches (respecting ignores)
   */
  predicate FilesEquiv(files1: FileMap, files2: FileMap, config: DiffConfig)
  {
    var included1 := IncludedPaths(files1, config);
    var included2 := IncludedPaths(files2, config);
    // Same set of paths
    included1 == included2 &&
    // Each path has equivalent file info
    forall p :: p in included1 ==> 
      FileEquiv(files1[p], files2[p], config.ignoreAttrs)
  }

  /// PACKAGE EQUIVALENCE

  /**
   * Two packages are EQUIVALENT (for rpmdiff purposes) when:
   * 1. Their tags match
   * 2. Their PRCO sets match (with self-provide filtering)
   * 3. Their files match (with exclusions and attribute ignores)
   * 
   * This is the SPECIFICATION that Compare must satisfy.
   */
  predicate PkgEquiv(p1: Pkg, p2: Pkg, config: DiffConfig)
  {
    TagsEquiv(p1.tags, p2.tags) &&
    PRCOEquiv(p1, p2) &&
    FilesEquiv(p1.files, p2.files, config)
  }

  /** Equivalence with default config (compare everything) */
  predicate PkgEquivDefault(p1: Pkg, p2: Pkg)
  {
    PkgEquiv(p1, p2, DefaultConfig)
  }

  /// EQUIVALENCE RELATION PROPERTIES

  /**
   * PkgEquiv is reflexive: every package is equivalent to itself.
   */
  lemma EquivReflexive(p: Pkg, config: DiffConfig)
    ensures PkgEquiv(p, p, config)
  {
    // Tags reflexivity
    assert TagsEquiv(p.tags, p.tags);
    
    // PRCO reflexivity
    assert EffectiveProvides(p) == EffectiveProvides(p);
    assert PRCOEquiv(p, p);
    
    // Files reflexivity
    var included := IncludedPaths(p.files, config);
    assert forall path :: path in included ==> 
      FileEquiv(p.files[path], p.files[path], config.ignoreAttrs);
    assert FilesEquiv(p.files, p.files, config);
  }

  /**
   * PkgEquiv is symmetric: if p1 <===> p2 then p2 <===> p1.
   */
  lemma EquivSymmetric(p1: Pkg, p2: Pkg, config: DiffConfig)
    requires PkgEquiv(p1, p2, config)
    ensures PkgEquiv(p2, p1, config)
  {
    // Symmetry follows from == on all components
  }

  /**
   * PkgEquiv is transitive: if p1 <===> p2 and p2 <===> p3 then p1 <===> p3.
   */
  lemma EquivTransitive(p1: Pkg, p2: Pkg, p3: Pkg, config: DiffConfig)
    requires PkgEquiv(p1, p2, config)
    requires PkgEquiv(p2, p3, config)
    ensures PkgEquiv(p1, p3, config)
  {
    // Transitivity follows from == on all components
  }

  /// MONOTONICITY PROPERTIES

  /**
   * Adding ignores only makes more packages equivalent.
   * If p1 <===> p2 with config, then p1 <===> p2 with more ignores.
   */
  lemma IgnoresMonotonic(p1: Pkg, p2: Pkg, config1: DiffConfig, config2: DiffConfig)
    requires config1.ignoreAttrs <= config2.ignoreAttrs
    requires config1.excludePaths == config2.excludePaths
    requires PkgEquiv(p1, p2, config1)
    ensures PkgEquiv(p1, p2, config2)
  {
    // More ignores = more attributes treated as equal
    forall path | path in IncludedPaths(p1.files, config1)
      ensures FileEquiv(p1.files[path], p2.files[path], config2.ignoreAttrs)
    {
      var f1 := p1.files[path];
      var f2 := p2.files[path];
      forall attr | attr in AllAttrs
        ensures AttrEqual(attr, f1, f2, config2.ignoreAttrs)
      {
        if attr in config2.ignoreAttrs {
          // Ignored in new config
        } else {
          // Not ignored in new config, but wasn't ignored before either
          assert attr !in config1.ignoreAttrs;
          assert AttrEqual(attr, f1, f2, config1.ignoreAttrs);
        }
      }
    }
  }

  /**
   * Adding exclusions only makes more packages equivalent.
   */
  lemma ExclusionsMonotonic(p1: Pkg, p2: Pkg, config1: DiffConfig, config2: DiffConfig)
    requires config1.ignoreAttrs == config2.ignoreAttrs
    requires forall pat :: pat in config1.excludePaths ==> pat in config2.excludePaths
    requires PkgEquiv(p1, p2, config1)
    ensures PkgEquiv(p1, p2, config2)
  {
    // More exclusions = fewer paths to compare = easier to be equivalent
    var included1_c1 := IncludedPaths(p1.files, config1);
    var included1_c2 := IncludedPaths(p1.files, config2);
    var included2_c1 := IncludedPaths(p2.files, config1);
    var included2_c2 := IncludedPaths(p2.files, config2);
    
    // More exclusions means fewer included paths
    assert included1_c2 <= included1_c1;
    assert included2_c2 <= included2_c1;
  }

  /// NEGATIVE EQUIVALENCE LEMMAS
  // These help prove when packages are NOT equivalent

  /**
   * If file attribute differs and is not ignored, FileEquiv is false.
   */
  lemma FileAttrDiffImpliesNotEquiv(f1: FileInfo, f2: FileInfo, attr: FileAttr, ignore: IgnoreSet)
    requires attr in AllAttrs
    requires attr !in ignore
    requires match attr
      case AttrSize => f1.size != f2.size
      case AttrMode => f1.mode != f2.mode
      case AttrDigest => f1.digest != f2.digest
      case AttrRdev => f1.rdev != f2.rdev
      case AttrNlink => f1.nlink != f2.nlink
      case AttrState => f1.state != f2.state
      case AttrVflags => f1.vflags != f2.vflags
      case AttrUser => f1.user != f2.user
      case AttrGroup => f1.group != f2.group
      case AttrFflags => f1.fflags != f2.fflags
      case AttrMtime => f1.mtime != f2.mtime
    ensures !FileEquiv(f1, f2, ignore)
  {
    assert !AttrEqual(attr, f1, f2, ignore);
    AttrDiffersImpliesNotEqual(attr, f1, f2, ignore);
  }

  /**
   * If file keys differ (with empty exclusions), FilesEquiv is false.
   */
  lemma DifferentKeysImpliesNotFilesEquiv(files1: FileMap, files2: FileMap, config: DiffConfig)
    requires config.excludePaths == []
    requires files1.Keys != files2.Keys
    ensures !FilesEquiv(files1, files2, config)
  {
    EmptyExcludePathsMeansAllIncluded(files1, config);
    EmptyExcludePathsMeansAllIncluded(files2, config);
    assert IncludedPaths(files1, config) == files1.Keys;
    assert IncludedPaths(files2, config) == files2.Keys;
    // FilesEquiv requires IncludedPaths to be equal, but they're not
  }

  /**
   * If a shared file differs (with empty exclusions), FilesEquiv is false.
   */
  lemma FileContentDiffersImpliesNotFilesEquiv(
    files1: FileMap, files2: FileMap, config: DiffConfig, path: FilePath
  )
    requires config.excludePaths == []
    requires path in files1.Keys && path in files2.Keys
    requires !FileEquiv(files1[path], files2[path], config.ignoreAttrs)
    ensures !FilesEquiv(files1, files2, config)
  {
    EmptyExcludePathsMeansAllIncluded(files1, config);
    assert path in IncludedPaths(files1, config);
    // FilesEquiv requires FileEquiv for all included paths
    // But path is included and its FileEquiv is false
  }

  /**
   * If files are not equivalent, packages are not equivalent.
   */
  lemma NotFilesEquivImpliesNotPkgEquiv(p1: Pkg, p2: Pkg, config: DiffConfig)
    requires !FilesEquiv(p1.files, p2.files, config)
    ensures !PkgEquiv(p1, p2, config)
  {
    // PkgEquiv requires FilesEquiv, which is false
  }

  /**
   * If PRCO differs, packages are not equivalent.
   */
  lemma NotPRCOEquivImpliesNotPkgEquiv(p1: Pkg, p2: Pkg, config: DiffConfig)
    requires !PRCOEquiv(p1, p2)
    ensures !PkgEquiv(p1, p2, config)
  {
    // PkgEquiv requires PRCOEquiv, which is false
  }

  /**
   * If requires sets differ, PRCOEquiv is false.
   */
  lemma DifferentRequiresImpliesNotPRCOEquiv(p1: Pkg, p2: Pkg)
    requires p1.prco.reqs_ != p2.prco.reqs_
    ensures !PRCOEquiv(p1, p2)
  {
    // PRCOEquiv requires reqs_ to be equal
  }
}
