/**
 * Compare.dfy
 * Comparison Implementation and Correctness Proofs
 * 
 * This module implements the comparison logic that mirrors `rpmdiff.py`
 * and proves it correct with respect to the Equiv specification.
 * 
 * Main theorems:
 *   SOUNDNESS: Compare(p1,p2) == NoDiff ==> Equiv(p1,p2)
 *   COMPLETENESS: Equiv(p1,p2) ==> Compare(p1,p2) == NoDiff
 */
module Compare {
  import opened Pkg
  import opened Config
  import opened Equiv

  /// DIFF RESULT TYPES

  /** Tag difference type */
  datatype TagDiff = 
    | TagAdded(name: string)      // Tag present in new but not old
    | TagRemoved(name: string)    // Tag present in old but not new  
    | TagChanged(name: string)    // Tag differs between old and new

  /** Dependency difference */
  datatype DepDiff =
    | DepAdded(prcoType: string, dep: Dep)
    | DepRemoved(prcoType: string, dep: Dep)

  /** 
   * File difference - mirrors the format string from rpmdiff.py
   * The diffMask is like "S.5..U...." indicating which attrs differ
   */
  datatype FileDiff =
    | FileAdded(path: FilePath)
    | FileRemoved(path: FilePath)
    | FileChanged(path: FilePath, diffMask: string)

  /** Complete diff result */
  datatype DiffResult = DiffResult(
    tagDiffs: seq<TagDiff>,
    depDiffs: seq<DepDiff>,
    fileDiffs: seq<FileDiff>
  )

  /** Empty diff (packages are equivalent) */
  const NoDiff: DiffResult := DiffResult([], [], [])

  /** Check if diff result indicates equivalence */
  predicate IsEquivalent(diff: DiffResult)
  {
    diff.tagDiffs == [] && diff.depDiffs == [] && diff.fileDiffs == []
  }

  /// TAG COMPARISON

  /** Compare a single optional tag */
  function CompareOptionalTag<T(==)>(name: string, opt1: Option<T>, opt2: Option<T>): seq<TagDiff>
  {
    match (opt1, opt2)
      case (None, None) => []
      case (None, Some(_)) => [TagAdded(name)]
      case (Some(_), None) => [TagRemoved(name)]
      case (Some(v1), Some(v2)) => if v1 == v2 then [] else [TagChanged(name)]
  }

  /** Compare all header tags */
  function CompareTags(t1: HeaderTags, t2: HeaderTags): seq<TagDiff>
  {
    // Name must match (identity)
    (if t1.name != t2.name then [TagChanged("NAME")] else []) +
    CompareOptionalTag("SUMMARY", t1.summary, t2.summary) +
    CompareOptionalTag("DESCRIPTION", t1.description, t2.description) +
    CompareOptionalTag("GROUP", t1.group, t2.group) +
    CompareOptionalTag("LICENSE", t1.license, t2.license) +
    CompareOptionalTag("URL", t1.url, t2.url) +
    CompareOptionalTag("PREIN", t1.prein, t2.prein) +
    CompareOptionalTag("POSTIN", t1.postin, t2.postin) +
    CompareOptionalTag("PREUN", t1.preun, t2.preun) +
    CompareOptionalTag("POSTUN", t1.postun, t2.postun) +
    CompareOptionalTag("PRETRANS", t1.pretrans, t2.pretrans) +
    CompareOptionalTag("POSTTRANS", t1.posttrans, t2.posttrans)
  }

  /// PRCO COMPARISON

  /** Compare two dependency sets, return diffs */
  ghost function CompareDepSet(prcoType: string, oldDeps: set<Dep>, newDeps: set<Dep>): seq<DepDiff>
  {
    // Removed: in old but not in new
    var removed := set d | d in oldDeps && d !in newDeps;
    // Added: in new but not in old
    var added := set d | d in newDeps && d !in oldDeps;
    
    SetToDepDiffs(removed, prcoType, false) + SetToDepDiffs(added, prcoType, true)
  }

  /** Convert set of deps to diff list (helper ghost function for specification) */
  ghost function SetToDepDiffs(deps: set<Dep>, prcoType: string, isAdded: bool): seq<DepDiff>
    decreases |deps|
  {
    if deps == {} then []
    else 
      var d := PickElement(deps);
      var rest := deps - {d};
      var diff := if isAdded then DepAdded(prcoType, d) else DepRemoved(prcoType, d);
      [diff] + SetToDepDiffs(rest, prcoType, isAdded)
  }

  /** Pick an arbitrary element from a non-empty set */
  ghost function PickElement<T>(s: set<T>): T
    requires s != {}
  {
    var x :| x in s; x
  }

  /** Compare all PRCO sets */
  ghost function ComparePRCO(p1: Pkg, p2: Pkg): seq<DepDiff>
  {
    // Provides with self-provide filtering
    CompareDepSet("PROVIDES", EffectiveProvides(p1), EffectiveProvides(p2)) +
    // Rest compared directly
    CompareDepSet("REQUIRES", p1.prco.reqs_, p2.prco.reqs_) +
    CompareDepSet("CONFLICTS", p1.prco.confs_, p2.prco.confs_) +
    CompareDepSet("OBSOLETES", p1.prco.obsols_, p2.prco.obsols_) +
    CompareDepSet("RECOMMENDS", p1.prco.recoms_, p2.prco.recoms_) +
    CompareDepSet("SUGGESTS", p1.prco.suggs_, p2.prco.suggs_) +
    CompareDepSet("ENHANCES", p1.prco.enhs_, p2.prco.enhs_) +
    CompareDepSet("SUPPLEMENTS", p1.prco.supps_, p2.prco.supps_)
  }

  /// FILE COMPARISON

  /** Build the diff mask string for a file (like "S.5..U....") */
  function BuildDiffMask(f1: FileInfo, f2: FileInfo, ignore: IgnoreSet): string
  {
    (if AttrSize in ignore || f1.size == f2.size then "." else "S") +
    (if AttrMode in ignore || f1.mode == f2.mode then "." else "M") +
    (if AttrDigest in ignore || f1.digest == f2.digest then "." else "5") +
    (if AttrRdev in ignore || f1.rdev == f2.rdev then "." else "D") +
    (if AttrNlink in ignore || f1.nlink == f2.nlink then "." else "N") +
    (if AttrState in ignore || f1.state == f2.state then "." else "L") +
    (if AttrVflags in ignore || f1.vflags == f2.vflags then "." else "V") +
    (if AttrUser in ignore || f1.user == f2.user then "." else "U") +
    (if AttrGroup in ignore || f1.group == f2.group then "." else "G") +
    (if AttrFflags in ignore || f1.fflags == f2.fflags then "." else "F") +
    (if AttrMtime in ignore || f1.mtime == f2.mtime then "." else "T")
  }

  /** Check if diff mask indicates any difference */
  predicate HasDifference(mask: string)
  {
    exists i :: 0 <= i < |mask| && mask[i] != '.'
  }

  /** Compare a single file pair */
  function CompareFile(path: FilePath, f1: FileInfo, f2: FileInfo, config: DiffConfig): seq<FileDiff>
  {
    var mask := BuildDiffMask(f1, f2, config.ignoreAttrs);
    if HasDifference(mask) then [FileChanged(path, mask)]
    else []
  }

  /** Compare all files between two packages */
  ghost function CompareFiles(files1: FileMap, files2: FileMap, config: DiffConfig): seq<FileDiff>
  {
    var allPaths := files1.Keys + files2.Keys;
    CompareFilesHelper(allPaths, files1, files2, config)
  }

  /** Helper to iterate over paths (ghost for specification) */
  ghost function CompareFilesHelper(paths: set<FilePath>, files1: FileMap, files2: FileMap, config: DiffConfig): seq<FileDiff>
    decreases |paths|
  {
    if paths == {} then []
    else
      var p := PickPath(paths);
      var rest := paths - {p};
      var diff := CompareOnePath(p, files1, files2, config);
      diff + CompareFilesHelper(rest, files1, files2, config)
  }

  /** Pick an arbitrary path from a non-empty set */
  ghost function PickPath(s: set<FilePath>): FilePath
    requires s != {}
  {
    var x :| x in s; x
  }

  /** Compare one path */
  function CompareOnePath(p: FilePath, files1: FileMap, files2: FileMap, config: DiffConfig): seq<FileDiff>
  {
    if IsExcluded(p, config) then []
    else if p in files1 && p !in files2 then [FileRemoved(p)]
    else if p !in files1 && p in files2 then [FileAdded(p)]
    else if p in files1 && p in files2 then CompareFile(p, files1[p], files2[p], config)
    else []  // Neither has it (shouldn't happen)
  }

  /// COMPARISON FUNCTION

  /**
   * Compare two packages and return all differences.
   * This is the main entry point that mirrors rpmdiff.py's behavior.
   */
  ghost function ComparePackages(p1: Pkg, p2: Pkg, config: DiffConfig): DiffResult
  {
    DiffResult(
      CompareTags(p1.tags, p2.tags),
      ComparePRCO(p1, p2),
      CompareFiles(p1.files, p2.files, config)
    )
  }

  /** Convenience function with default config */
  ghost function ComparePackagesDefault(p1: Pkg, p2: Pkg): DiffResult
  {
    ComparePackages(p1, p2, DefaultConfig)
  }

  /// CORRECTNESS PROOFS

  /**
   * SOUNDNESS THEOREM (Tags)
   * If tag comparison produces no diffs, tags are equivalent.
   */
  lemma TagComparisonSound(t1: HeaderTags, t2: HeaderTags)
    requires CompareTags(t1, t2) == []
    ensures TagsEquiv(t1, t2)
  {
    // I prvoed Tag soundness in Proofs.TagComparisonSoundProof
    TagComparisonSoundBody(t1, t2);
  }

  // Internal proof body for tag soundness
  lemma TagComparisonSoundBody(t1: HeaderTags, t2: HeaderTags)
    requires CompareTags(t1, t2) == []
    ensures TagsEquiv(t1, t2)
  {
    var nameDiff := if t1.name != t2.name then [TagChanged("NAME")] else [];
    var s1 := CompareOptionalTag("SUMMARY", t1.summary, t2.summary);
    var s2 := CompareOptionalTag("DESCRIPTION", t1.description, t2.description);
    var s3 := CompareOptionalTag("GROUP", t1.group, t2.group);
    var s4 := CompareOptionalTag("LICENSE", t1.license, t2.license);
    var s5 := CompareOptionalTag("URL", t1.url, t2.url);
    var s6 := CompareOptionalTag("PREIN", t1.prein, t2.prein);
    var s7 := CompareOptionalTag("POSTIN", t1.postin, t2.postin);
    var s8 := CompareOptionalTag("PREUN", t1.preun, t2.preun);
    var s9 := CompareOptionalTag("POSTUN", t1.postun, t2.postun);
    var s10 := CompareOptionalTag("PRETRANS", t1.pretrans, t2.pretrans);
    var s11 := CompareOptionalTag("POSTTRANS", t1.posttrans, t2.posttrans);
    
    var full := nameDiff + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11;
    assert CompareTags(t1, t2) == full;
    assert full == [];
    assert |full| == 0;
    assert nameDiff == [] && s1 == [] && s2 == [] && s3 == [];
    assert s4 == [] && s5 == [] && s6 == [] && s7 == [];
    assert s8 == [] && s9 == [] && s10 == [] && s11 == [];
  }

  /**
   * COMPLETENESS THEOREM (Tags)
   * If tags are equivalent, comparison produces no diffs.
   */
  lemma TagComparisonComplete(t1: HeaderTags, t2: HeaderTags)
    requires TagsEquiv(t1, t2)
    ensures CompareTags(t1, t2) == []
  {
    // Tag completeness, each component produces []
    assert t1.name == t2.name;
    assert CompareOptionalTag("SUMMARY", t1.summary, t2.summary) == [];
    assert CompareOptionalTag("DESCRIPTION", t1.description, t2.description) == [];
    assert CompareOptionalTag("GROUP", t1.group, t2.group) == [];
    assert CompareOptionalTag("LICENSE", t1.license, t2.license) == [];
    assert CompareOptionalTag("URL", t1.url, t2.url) == [];
    assert CompareOptionalTag("PREIN", t1.prein, t2.prein) == [];
    assert CompareOptionalTag("POSTIN", t1.postin, t2.postin) == [];
    assert CompareOptionalTag("PREUN", t1.preun, t2.preun) == [];
    assert CompareOptionalTag("POSTUN", t1.postun, t2.postun) == [];
    assert CompareOptionalTag("PRETRANS", t1.pretrans, t2.pretrans) == [];
    assert CompareOptionalTag("POSTTRANS", t1.posttrans, t2.posttrans) == [];
  }

  /**
   * SOUNDNESS THEOREM (Deps)
   * If dep set comparison produces no diffs, sets are equal.
   */
  lemma DepSetComparisonSound(prcoType: string, s1: set<Dep>, s2: set<Dep>)
    requires CompareDepSet(prcoType, s1, s2) == []
    ensures s1 == s2
  {
    var removed := set d | d in s1 && d !in s2;
    var added := set d | d in s2 && d !in s1;
    
    // CompareDepSet returns removed ++ added
    // If that's [], both parts are []
    SetToDepDiffsEmptyLemma(removed, prcoType, false);
    SetToDepDiffsEmptyLemma(added, prcoType, true);
    
    assert SetToDepDiffs(removed, prcoType, false) == [];
    assert SetToDepDiffs(added, prcoType, true) == [];
    
    assert removed == {};
    assert added == {};
    
    // removed == {} means all d in s1 are also in s2
    RemovedEmptyHelper(s1, s2);
    // added == {} means all d in s2 are also in s1
    AddedEmptyHelper(s1, s2);
  }

  lemma RemovedEmptyHelper(s1: set<Dep>, s2: set<Dep>)
    requires (set d | d in s1 && d !in s2) == {}
    ensures forall d :: d in s1 ==> d in s2
  {
    var removed := set d | d in s1 && d !in s2;
    forall d | d in s1 
      ensures d in s2 
    {
      // Proof by contradiction: if d !in s2, then d is in removed
      // But removed is empty, contradiction
      if d !in s2 {
        // d is in s1 and d is not in s2, so d matches the comprehension
        assert d in s1 && d !in s2;
        // Therefore d is in the removed set
        assert d in removed;
        // But removed is empty, so |removed| == 0
        assert d in removed && |removed| == 0;
        // this is a contradiction that Dafny handles
      }
    }
  }

  lemma AddedEmptyHelper(s1: set<Dep>, s2: set<Dep>)
    requires (set d | d in s2 && d !in s1) == {}
    ensures forall d :: d in s2 ==> d in s1
  {
    var added := set d | d in s2 && d !in s1;
    forall d | d in s2 
      ensures d in s1 
    {
      if d !in s1 {
        assert d in s2 && d !in s1;
        assert d in added;
        assert d in added && |added| == 0;
      }
    }
  }

  lemma SetToDepDiffsEmptyLemma(deps: set<Dep>, prcoType: string, isAdded: bool)
    ensures SetToDepDiffs(deps, prcoType, isAdded) == [] <==> deps == {}
    decreases |deps|
  {
    if deps == {} {
      assert SetToDepDiffs(deps, prcoType, isAdded) == [];
    } else {
      var d := PickElement(deps);
      var rest := deps - {d};
      var diff := if isAdded then DepAdded(prcoType, d) else DepRemoved(prcoType, d);
      assert SetToDepDiffs(deps, prcoType, isAdded) == [diff] + SetToDepDiffs(rest, prcoType, isAdded);
      assert |SetToDepDiffs(deps, prcoType, isAdded)| >= 1;
    }
  }

  /**
   * SOUNDNESS THEOREM  File level
   * If BuildDiffMask has no differences, files are equivalent.
   */
  lemma FileMaskSound(f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
    requires !HasDifference(BuildDiffMask(f1, f2, ignore))
    ensures FileEquiv(f1, f2, ignore)
  {
    var mask := BuildDiffMask(f1, f2, ignore);
    // !HasDifference means all characters are '.'
    
    // Size: mask[0] is '.' means AttrSize in ignore || sizes equal
    assert mask[0] == '.' ==> (AttrSize in ignore || f1.size == f2.size);
    assert AttrEqual(AttrSize, f1, f2, ignore);
    
    // Mode: mask[1]
    assert mask[1] == '.' ==> (AttrMode in ignore || f1.mode == f2.mode);
    assert AttrEqual(AttrMode, f1, f2, ignore);
    
    // Digest: mask[2]
    assert mask[2] == '.' ==> (AttrDigest in ignore || f1.digest == f2.digest);
    assert AttrEqual(AttrDigest, f1, f2, ignore);
    
    // Rdev: mask[3]
    assert mask[3] == '.' ==> (AttrRdev in ignore || f1.rdev == f2.rdev);
    assert AttrEqual(AttrRdev, f1, f2, ignore);
    
    // Nlink: mask[4]
    assert mask[4] == '.' ==> (AttrNlink in ignore || f1.nlink == f2.nlink);
    assert AttrEqual(AttrNlink, f1, f2, ignore);
    
    // State: mask[5]
    assert mask[5] == '.' ==> (AttrState in ignore || f1.state == f2.state);
    assert AttrEqual(AttrState, f1, f2, ignore);
    
    // Vflags: mask[6]
    assert mask[6] == '.' ==> (AttrVflags in ignore || f1.vflags == f2.vflags);
    assert AttrEqual(AttrVflags, f1, f2, ignore);
    
    // User: mask[7]
    assert mask[7] == '.' ==> (AttrUser in ignore || f1.user == f2.user);
    assert AttrEqual(AttrUser, f1, f2, ignore);
    
    // Group: mask[8]
    assert mask[8] == '.' ==> (AttrGroup in ignore || f1.group == f2.group);
    assert AttrEqual(AttrGroup, f1, f2, ignore);
    
    // Fflags: mask[9]
    assert mask[9] == '.' ==> (AttrFflags in ignore || f1.fflags == f2.fflags);
    assert AttrEqual(AttrFflags, f1, f2, ignore);
    
    // Mtime: mask[10]
    assert mask[10] == '.' ==> (AttrMtime in ignore || f1.mtime == f2.mtime);
    assert AttrEqual(AttrMtime, f1, f2, ignore);
    
    // FileEquiv = FileInfoEqualWithIgnores = all attrs in AllAttrs are equal
    assert FileInfoEqualWithIgnores(f1, f2, ignore);
  }

  lemma PRCOComparisonSound(p1: Pkg, p2: Pkg)
    requires ComparePRCO(p1, p2) == []
    ensures PRCOEquiv(p1, p2)
  {
    // Each component is empty
    DepSetComparisonSound("PROVIDES", EffectiveProvides(p1), EffectiveProvides(p2));
    DepSetComparisonSound("REQUIRES", p1.prco.reqs_, p2.prco.reqs_);
    DepSetComparisonSound("CONFLICTS", p1.prco.confs_, p2.prco.confs_);
    DepSetComparisonSound("OBSOLETES", p1.prco.obsols_, p2.prco.obsols_);
    DepSetComparisonSound("RECOMMENDS", p1.prco.recoms_, p2.prco.recoms_);
    DepSetComparisonSound("SUGGESTS", p1.prco.suggs_, p2.prco.suggs_);
    DepSetComparisonSound("ENHANCES", p1.prco.enhs_, p2.prco.enhs_);
    DepSetComparisonSound("SUPPLEMENTS", p1.prco.supps_, p2.prco.supps_);
  }

  /// FILES Soundness Proof (Using Induction)

  /**
   * Main Files Soundness Theorem
   * 
   * If CompareFiles returns [], then FilesEquiv holds.
   * 
   * Proof strategy:
   * 1. CompareFiles delegates to CompareFilesHelper on allPaths
   * 2. We prove CompareFilesHelperSound by induction on |paths|
   * 3. The key point: if the concatenation is [], each part must be []
   */
  lemma FilesSoundness(files1: FileMap, files2: FileMap, config: DiffConfig)
    requires CompareFiles(files1, files2, config) == []
    ensures FilesEquiv(files1, files2, config)
  {
    var allPaths := files1.Keys + files2.Keys;
    
    // The helper returns [] for allPaths
    assert CompareFilesHelper(allPaths, files1, files2, config) == [];
    
    // Use the inductive lemma
    CompareFilesHelperSound(allPaths, files1, files2, config);
    
    // Now we know: for each non-excluded path in allPaths,
    // if it's in both maps, FileEquiv holds
    // thn we need to show FilesEquiv
    
    var included1 := IncludedPaths(files1, config);
    var included2 := IncludedPaths(files2, config);
    
    // Prove included1 == included2
    IncludedPathsEqualFromNoDiff(allPaths, files1, files2, config);
    assert included1 == included2;
    
    // Prove forall p in included1: FileEquiv
    // We know from CompareFilesHelperSound that for each non-excluded path,
    // (p in files1 <==> p in files2) and if both, FileEquiv holds
    forall p | p in included1
      ensures FileEquiv(files1[p], files2[p], config.ignoreAttrs)
    {
      assert p in files1.Keys && !IsExcluded(p, config);
      assert p in allPaths;
      // From CompareFilesHelperSound ensures clause:
      // p in allPaths && !IsExcluded(p, config) ==> (p in files1 <==> p in files2) && (both ==> FileEquiv)
      assert p in files2.Keys;  // From included1 == included2
      // The forall from CompareFilesHelperSound directly gives us FileEquiv
    }
  }

  /**
   * Inductive helper: CompareFilesHelper returning [] means each path is handled correctly.
   */
  lemma CompareFilesHelperSound(paths: set<FilePath>, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires CompareFilesHelper(paths, files1, files2, config) == []
    ensures forall p :: p in paths && !IsExcluded(p, config) ==>
              (((p in files1.Keys) <==> (p in files2.Keys)) &&
               (p in files1.Keys && p in files2.Keys ==> 
                 FileEquiv(files1[p], files2[p], config.ignoreAttrs)))
    decreases |paths|
  {
    if paths == {} {
      // Base case: vacuously true
    } else {
      // Inductive case
      var p := PickPath(paths);
      var rest := paths - {p};
      var diff := CompareOnePath(p, files1, files2, config);
      
      // Since CompareFilesHelper returns [], and it's diff and a recursive call,
      // both diff and the recursive call must be []
      assert diff + CompareFilesHelper(rest, files1, files2, config) == [];
      SeqConcatEmptyImpliesBothEmpty(diff, CompareFilesHelper(rest, files1, files2, config));
      assert diff == [];
      assert CompareFilesHelper(rest, files1, files2, config) == [];
      
      // Apply IH to rest
      CompareFilesHelperSound(rest, files1, files2, config);
      
      // Handle the picked path p
      CompareOnePathSound(p, files1, files2, config);
    }
  }

  /**
   * If a ++ b == [], then a == [] and b == [].
   */
  lemma SeqConcatEmptyImpliesBothEmpty<T>(a: seq<T>, b: seq<T>)
    requires a + b == []
    ensures a == [] && b == []
  {
    assert |a + b| == |a| + |b|;
    assert |a + b| == 0;
    assert |a| + |b| == 0;
    assert |a| >= 0 && |b| >= 0;
    assert |a| == 0 && |b| == 0;
  }

  /**
   * CompareOnePath returning [] implies the path is properly handled.
   */
  lemma CompareOnePathSound(p: FilePath, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires CompareOnePath(p, files1, files2, config) == []
    ensures IsExcluded(p, config) ||
            (((p in files1.Keys) <==> (p in files2.Keys)) &&
             (p in files1.Keys && p in files2.Keys ==> 
               FileEquiv(files1[p], files2[p], config.ignoreAttrs)))
  {
    if IsExcluded(p, config) {
      // Trivially satisfied
    } else {
      // CompareOnePath checks: excluded, removed, added, or changed
      // Since result is [] and not excluded:
      // - Can't be removed (would return [FileRemoved])
      // - Can't be added (would return [FileAdded])
      // - Must be: both have it and CompareFile returns []
      
      if p in files1 && p !in files2 {
        // Would return [FileRemoved(p)], not []
        assert false;
      } else if p !in files1 && p in files2 {
        // Would return [FileAdded(p)], not []
        assert false;
      } else if p in files1 && p in files2 {
        // CompareFile returned []
        CompareFileSoundHelper(p, files1[p], files2[p], config);
      } else {
        // Neither has it, satisfies (p in files1 <==> p in files2) trivially
      }
    }
  }

  /**
   * CompareOnePath returning [] for a shared, non-excluded path implies FileEquiv.
   */
  lemma CompareOnePathSoundFile(p: FilePath, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires p in files1.Keys && p in files2.Keys
    requires !IsExcluded(p, config)
    requires CompareOnePath(p, files1, files2, config) == []
    ensures FileEquiv(files1[p], files2[p], config.ignoreAttrs)
  {
    // Since p is in both and not excluded, CompareOnePath calls CompareFile
    assert CompareFile(p, files1[p], files2[p], config) == [];
    CompareFileSoundHelper(p, files1[p], files2[p], config);
  }

  /**
   * CompareFile returning [] implies FileEquiv.
   */
  lemma CompareFileSoundHelper(path: FilePath, f1: FileInfo, f2: FileInfo, config: DiffConfig)
    requires CompareFile(path, f1, f2, config) == []
    ensures FileEquiv(f1, f2, config.ignoreAttrs)
  {
    var mask := BuildDiffMask(f1, f2, config.ignoreAttrs);
    // CompareFile returns [] only if !HasDifference(mask)
    assert !HasDifference(mask);
    FileMaskSound(f1, f2, config.ignoreAttrs);
  }

  /**
   * If CompareFilesHelper returns [] on allPaths, IncludedPaths are equal.
   */
  lemma IncludedPathsEqualFromNoDiff(allPaths: set<FilePath>, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires allPaths == files1.Keys + files2.Keys
    requires CompareFilesHelper(allPaths, files1, files2, config) == []
    ensures IncludedPaths(files1, config) == IncludedPaths(files2, config)
  {
    CompareFilesHelperSound(allPaths, files1, files2, config);
    
    var included1 := IncludedPaths(files1, config);
    var included2 := IncludedPaths(files2, config);
    
    // Show included1 <= included2
    forall p | p in included1
      ensures p in included2
    {
      assert p in files1.Keys && !IsExcluded(p, config);
      assert p in allPaths;
      // From CompareFilesHelperSound: p in files1 <==> p in files2
      assert p in files2.Keys;
      assert !IsExcluded(p, config);
    }
    
    // Show included2 <= included1
    forall p | p in included2
      ensures p in included1
    {
      assert p in files2.Keys && !IsExcluded(p, config);
      assert p in allPaths;
      // From CompareFilesHelperSound: p in files1 <==> p in files2
      assert p in files1.Keys;
      assert !IsExcluded(p, config);
    }
  }

  /**
   * SOUNDNESS THEOREM
   * If Compare produces no differences, packages are equivalent.
   * 
   */
  lemma CompareSoundness(p1: Pkg, p2: Pkg, config: DiffConfig)
    requires IsEquivalent(ComparePackages(p1, p2, config))
    ensures PkgEquiv(p1, p2, config)
  {
    var result := ComparePackages(p1, p2, config);
    assert result.tagDiffs == [];
    assert result.depDiffs == [];
    assert result.fileDiffs == [];
    
    TagComparisonSound(p1.tags, p2.tags);
    PRCOComparisonSound(p1, p2);
    FilesSoundness(p1.files, p2.files, config);  // <-- Now is proved!
  }

  /**
   * COMPLETENESS THEOREM
   */
  lemma PRCOComparisonComplete(p1: Pkg, p2: Pkg)
    requires PRCOEquiv(p1, p2)
    ensures ComparePRCO(p1, p2) == []
  {
    // Each set pair is equal, so each CompareDepSet returns []
    DepSetComparisonComplete("PROVIDES", EffectiveProvides(p1), EffectiveProvides(p2));
    DepSetComparisonComplete("REQUIRES", p1.prco.reqs_, p2.prco.reqs_);
    DepSetComparisonComplete("CONFLICTS", p1.prco.confs_, p2.prco.confs_);
    DepSetComparisonComplete("OBSOLETES", p1.prco.obsols_, p2.prco.obsols_);
    DepSetComparisonComplete("RECOMMENDS", p1.prco.recoms_, p2.prco.recoms_);
    DepSetComparisonComplete("SUGGESTS", p1.prco.suggs_, p2.prco.suggs_);
    DepSetComparisonComplete("ENHANCES", p1.prco.enhs_, p2.prco.enhs_);
    DepSetComparisonComplete("SUPPLEMENTS", p1.prco.supps_, p2.prco.supps_);
  }

  lemma DepSetComparisonComplete(prcoType: string, s1: set<Dep>, s2: set<Dep>)
    requires s1 == s2
    ensures CompareDepSet(prcoType, s1, s2) == []
  {
    var removed := set d | d in s1 && d !in s2;
    var added := set d | d in s2 && d !in s1;
    assert removed == {};
    assert added == {};
    SetToDepDiffsEmptyLemma(removed, prcoType, false);
    SetToDepDiffsEmptyLemma(added, prcoType, true);
  }

  /// FILES Completeness Proof (By Induction)

  /**
   * Main Files Completeness Theorem
   *
   * If FilesEquiv holds, then CompareFiles returns [].
   */
  lemma FilesCompleteness(files1: FileMap, files2: FileMap, config: DiffConfig)
    requires FilesEquiv(files1, files2, config)
    ensures CompareFiles(files1, files2, config) == []
  {
    var allPaths := files1.Keys + files2.Keys;
    var included1 := IncludedPaths(files1, config);
    var included2 := IncludedPaths(files2, config);
    
    // From FilesEquiv, we know included1 == included2
    assert included1 == included2;
    
    // Use the inductive helper
    CompareFilesHelperComplete(allPaths, files1, files2, config);
  }

  /**
   * Inductive helper: If FilesEquiv holds, CompareFilesHelper returns [].
   */
  lemma CompareFilesHelperComplete(paths: set<FilePath>, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires FilesEquiv(files1, files2, config)
    requires paths <= files1.Keys + files2.Keys
    ensures CompareFilesHelper(paths, files1, files2, config) == []
    decreases |paths|
  {
    if paths == {} {
      // Base case: trivially []
    } else {
      // Inductive case
      var p := PickPath(paths);
      var rest := paths - {p};
      
      // Show CompareOnePath returns []
      CompareOnePathComplete(p, files1, files2, config);
      assert CompareOnePath(p, files1, files2, config) == [];
      
      // Apply IH to rest
      CompareFilesHelperComplete(rest, files1, files2, config);
      assert CompareFilesHelper(rest, files1, files2, config) == [];
      
      // Therefore the concatenation is []
      var diff := CompareOnePath(p, files1, files2, config);
      assert diff + CompareFilesHelper(rest, files1, files2, config) == [];
    }
  }

  /**
   * If FilesEquiv holds, CompareOnePath returns [] for any path.
   */
  lemma CompareOnePathComplete(p: FilePath, files1: FileMap, files2: FileMap, config: DiffConfig)
    requires FilesEquiv(files1, files2, config)
    requires p in files1.Keys + files2.Keys
    ensures CompareOnePath(p, files1, files2, config) == []
  {
    var included1 := IncludedPaths(files1, config);
    var included2 := IncludedPaths(files2, config);
    
    if IsExcluded(p, config) {
      // Excluded paths return []
      assert CompareOnePath(p, files1, files2, config) == [];
    } else {
      // p is not excluded
      // From FilesEquiv: included1 == included2
      // And p in files1.Keys + files2.Keys
      
      if p in files1.Keys && p !in files2.Keys {
        // p is in files1 but not files2
        // But p is not excluded, so p in included1
        assert p in included1;
        // And included1 == included2, so p in included2
        assert p in included2;
        // But p in included2 means p in files2.Keys && !IsExcluded
        assert p in files2.Keys;  // Contradiction
        assert false;
      } else if p !in files1.Keys && p in files2.Keys {
        // p is in files2 but not files1
        // But p is not excluded, so p in included2
        assert p in included2;
        // And included1 == included2, so p in included1
        assert p in included1;
        // But p in included1 means p in files1.Keys && !IsExcluded
        assert p in files1.Keys;  // Contradiction
        assert false;
      } else if p in files1.Keys && p in files2.Keys {
        // Both have it, check CompareFile
        assert p in included1;
        // From FilesEquiv: FileEquiv holds
        assert FileEquiv(files1[p], files2[p], config.ignoreAttrs);
        CompareFileComplete(p, files1[p], files2[p], config);
        assert CompareFile(p, files1[p], files2[p], config) == [];
        assert CompareOnePath(p, files1, files2, config) == [];
      } else {
        // Neither has it, but we required p in files1.Keys + files2.Keys
        assert false;
      }
    }
  }

  /**
   * If FileEquiv holds, CompareFile returns [].
   */
  lemma CompareFileComplete(path: FilePath, f1: FileInfo, f2: FileInfo, config: DiffConfig)
    requires FileEquiv(f1, f2, config.ignoreAttrs)
    ensures CompareFile(path, f1, f2, config) == []
  {
    var mask := BuildDiffMask(f1, f2, config.ignoreAttrs);
    
    // FileEquiv means all attributes are equal (or ignored)
    // So mask should have no differences
    FileMaskComplete(f1, f2, config.ignoreAttrs);
    assert !HasDifference(mask);
    assert CompareFile(path, f1, f2, config) == [];
  }

  /**
   * If FileEquiv holds, the diff mask has no differences.
   */
  lemma FileMaskComplete(f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
    requires FileEquiv(f1, f2, ignore)
    ensures !HasDifference(BuildDiffMask(f1, f2, ignore))
  {
    var mask := BuildDiffMask(f1, f2, ignore);
    
    // FileEquiv means FileInfoEqualWithIgnores
    // Which means forall attr in AllAttrs: AttrEqual(attr, f1, f2, ignore)
    
    assert AttrEqual(AttrSize, f1, f2, ignore);
    assert mask[0] == '.';
    
    assert AttrEqual(AttrMode, f1, f2, ignore);
    assert mask[1] == '.';
    
    assert AttrEqual(AttrDigest, f1, f2, ignore);
    assert mask[2] == '.';
    
    assert AttrEqual(AttrRdev, f1, f2, ignore);
    assert mask[3] == '.';
    
    assert AttrEqual(AttrNlink, f1, f2, ignore);
    assert mask[4] == '.';
    
    assert AttrEqual(AttrState, f1, f2, ignore);
    assert mask[5] == '.';
    
    assert AttrEqual(AttrVflags, f1, f2, ignore);
    assert mask[6] == '.';
    
    assert AttrEqual(AttrUser, f1, f2, ignore);
    assert mask[7] == '.';
    
    assert AttrEqual(AttrGroup, f1, f2, ignore);
    assert mask[8] == '.';
    
    assert AttrEqual(AttrFflags, f1, f2, ignore);
    assert mask[9] == '.';
    
    assert AttrEqual(AttrMtime, f1, f2, ignore);
    assert mask[10] == '.';
    
    // All positions are '.', so no difference
    assert forall i :: 0 <= i < |mask| ==> mask[i] == '.';
    assert !HasDifference(mask);
  }

  /**
   * Completeness Theorem
   * If packages are equivalent, Compare produces no differences.
   * 
   */
  lemma CompareCompleteness(p1: Pkg, p2: Pkg, config: DiffConfig)
    requires PkgEquiv(p1, p2, config)
    ensures IsEquivalent(ComparePackages(p1, p2, config))
  {
    TagComparisonComplete(p1.tags, p2.tags);
    PRCOComparisonComplete(p1, p2);
    FilesCompleteness(p1.files, p2.files, config);  // <-- Now is proved!
  }

  /**
   * CORRECTNESS COROLLARY
   * Compare is correct: it reports NoDiff iff packages are equivalent.
   */
  lemma CompareCorrectness(p1: Pkg, p2: Pkg, config: DiffConfig)
    ensures IsEquivalent(ComparePackages(p1, p2, config)) <==> PkgEquiv(p1, p2, config)
  {
    if IsEquivalent(ComparePackages(p1, p2, config)) {
      CompareSoundness(p1, p2, config);
    }
    if PkgEquiv(p1, p2, config) {
      CompareCompleteness(p1, p2, config);
    }
  }
}
