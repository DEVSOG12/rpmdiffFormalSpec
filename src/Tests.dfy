/**
 * Tests.dfy 
 * Unit Tests for RPM Diff Formal Specification
 * 
 * Test cases derived from actual `rpmdiff.py` behavior and
 * Fedora reproducible builds documentation.
 */
module Tests {
  import opened Pkg
  import opened Config
  import opened Equiv
  import opened Compare
  import opened ReproducibleBuilds

  /** Minimal valid header tags */
  const MinimalTags: HeaderTags := HeaderTags(
    name := "hello",
    summary := Some("A hello world program"),
    description := Some("Prints hello world"),
    group := None,
    license := Some("MIT"),
    url := Some("https://example.com"),
    prein := None,
    postin := None,
    preun := None,
    postun := None,
    pretrans := None,
    posttrans := None
  )

  /** Empty PRCO sets */
  const EmptyPRCO: PRCOSets := PRCOSets(
    reqs_ := {},
    provs_ := {},
    confs_ := {},
    obsols_ := {},
    recoms_ := {},
    suggs_ := {},
    enhs_ := {},
    supps_ := {}
  )

  /** Sample file info */
  const SampleFile: FileInfo := FileInfo(
    size := 1024,
    mode := 493,  // 0o755 = rwxr-xr-x
    digest := "abc123def456",
    rdev := 0,
    nlink := 1,
    state := 0,
    vflags := 0,
    user := "root",
    group := "root",
    fflags := 0,
    mtime := 1704067200  // 2024-01-01 00:00:00
  )

  /** Sample version info */
  const SampleVersion: VersionInfo := VersionInfo(
    epoch := None,
    version := "1.0",
    release := "1.fc39"
  )

  /** Create a minimal test package */
  function MakeTestPkg(files: FileMap): Pkg
  {
    Pkg(
      tags := MinimalTags,
      prco := EmptyPRCO,
      files := files,
      versionInfo := SampleVersion
    )
  }

  /// REFLEXIVITY TESTS

  /** A package should be equivalent to itself */
  lemma TestReflexivity()
  {
    var p := MakeTestPkg(map["/usr/bin/hello" := SampleFile]);
    EquivReflexive(p, DefaultConfig);
    assert PkgEquiv(p, p, DefaultConfig);
  }

  /// TAG DIFFERENCE TESTS

  /** Packages with different summaries should not be equivalent */
  lemma TestTagDifference()
  {
    var tags1 := MinimalTags;
    var tags2 := MinimalTags.(summary := Some("Different summary"));
    
    assert !TagsEquiv(tags1, tags2);
  }

  /** Packages with None vs Some tag should differ */
  lemma TestTagAddition()
  {
    var tags1 := MinimalTags.(group := None);
    var tags2 := MinimalTags.(group := Some("Development/Tools"));
    
    var diffs := CompareOptionalTag("GROUP", tags1.group, tags2.group);
    assert diffs == [TagAdded("GROUP")];
  }

  /** Packages with Some vs None tag should differ */
  lemma TestTagRemoval()
  {
    var tags1 := MinimalTags.(group := Some("Development/Tools"));
    var tags2 := MinimalTags.(group := None);
    
    var diffs := CompareOptionalTag("GROUP", tags1.group, tags2.group);
    assert diffs == [TagRemoved("GROUP")];
  }

  /// FILE DIFFERENCE TESTS

  /** File with different size should produce diff mask with 'S' */
  lemma TestFileSizeDiff()
  {
    var f1 := SampleFile;
    var f2 := SampleFile.(size := 2048);
    
    var mask := BuildDiffMask(f1, f2, {});
    assert mask[0] == 'S';  // Size differs
    assert mask[1] == '.';  // Mode same
  }

  /** File with different digest should produce diff mask with '5' */
  lemma TestFileDigestDiff()
  {
    var f1 := SampleFile;
    var f2 := SampleFile.(digest := "different");
    
    var mask := BuildDiffMask(f1, f2, {});
    assert mask[0] == '.';  // Size same
    assert mask[1] == '.';  // Mode same
    assert mask[2] == '5';  // Digest differs
  }

  /** Ignored attributes should show as '.' even when different */
  lemma TestIgnoredAttribute()
  {
    var f1 := SampleFile;
    var f2 := SampleFile.(mtime := 9999999999);
    
    // Without ignore, mtime shows 'T'
    var mask1 := BuildDiffMask(f1, f2, {});
    assert mask1[10] == 'T';
    
    // With ignore, mtime shows '.'
    var mask2 := BuildDiffMask(f1, f2, {AttrMtime});
    assert mask2[10] == '.';
  }

  /// PRCO TESTS

  /** Self-provides should be filtered */
  lemma TestSelfProvideFiltering()
  {
    var selfDep := Dep("hello", {SenseEqual}, "1.0-1.fc39");
    var otherDep := Dep("libhello", {SenseEqual}, "1.0");
    
    var prco := EmptyPRCO.(provs_ := {selfDep, otherDep});
    var pkg := Pkg(
      tags := MinimalTags,
      prco := prco,
      files := map[],
      versionInfo := SampleVersion
    );
    
    var effective := EffectiveProvides(pkg);
    assert selfDep !in effective;
    assert otherDep in effective;
  }

  /// EXCLUSION TESTS

  /** Test PathMatchesPattern for exact path */
  lemma TestExactPathMatch()
  {
    var pattern := ExactPath("/var/log/test.log");
    assert PathMatchesPattern("/var/log/test.log", pattern);
  }

  /** Test PathMatchesPattern for glob prefix */
  lemma TestGlobPrefixMatch()
  {
    var pattern := GlobPrefix("/var/cache/");
    assert PathMatchesPattern("/var/cache/yum/data", pattern);
  }

  /** Test PathMatchesPattern for glob suffix */
  lemma TestGlobSuffixMatch()
  {
    var pattern := GlobSuffix(".pyc");
    // Check that the pattern matches strings ending in .pyc
    var path := "/usr/lib/python/foo.pyc";
    assert path[|path|-4..] == ".pyc";
    assert PathMatchesPattern(path, pattern);
  }

  /// REPRODUCIBILITY TESTS

  /** Only-mtime difference: test file-level equivalence with ignore */
  lemma TestMtimeIgnored()
  {
    var f1 := SampleFile;
    var f2 := SampleFile.(mtime := 1234567890);  // Different mtime
    
    // With mtime ignored, files should be equivalent
    assert FileEquiv(f1, f2, {AttrMtime});
  }

  /** Same file should always be equivalent */
  lemma TestSameFileEquiv()
  {
    var f := SampleFile;
    assert FileEquiv(f, f, {});
    assert FileEquiv(f, f, {AttrMtime});
  }

  // SOUNDNESS/COMPLETENESS Integ TESTS

  /** Test reflexivity via the equivalence lemma */
  lemma TestReflexivityViaLemma()
  {
    var p := MakeTestPkg(map["/usr/bin/hello" := SampleFile]);
    
    // Invoke reflexivity lemma
    EquivReflexive(p, DefaultConfig);
    assert PkgEquiv(p, p, DefaultConfig);
  }

  /** Realistic hello package file */
  const HelloFile: FileInfo := FileInfo(
    size := 239505,
    mode := 33261,  // 0o100755 = -rwxr-xr-x (regular file + 755)
    digest := "7d48aa10444a37d2d0feb1c0f5e3bffa2b2d6deb819c48fad92a1434cb974dff",
    rdev := 0,
    nlink := 1,
    state := -1,  // Normal state from RPM
    vflags := -1,
    user := "root",
    group := "root",
    fflags := 0,
    mtime := 1704067200  // SOURCE_DATE_EPOCH from Fedora
  )

  /** Realistic hello package tags */
  const HelloTags: HeaderTags := HeaderTags(
    name := "hello",
    summary := Some("Prints a greeting"),
    description := Some("The GNU Hello program produces a familiar, friendly greeting."),
    group := Some("Unspecified"),
    license := Some("GPL-3.0-or-later"),
    url := Some("https://www.gnu.org/software/hello/"),
    prein := None,
    postin := None,
    preun := None,
    postun := None,
    pretrans := None,
    posttrans := None
  )

  /** Hello package version */
  const HelloVersion: VersionInfo := VersionInfo(
    epoch := None,
    version := "2.12.2",
    release := "2.fc43"
  )

  /** Sample requires dependencies */
  const HelloRequires: set<Dep> := {
    Dep("libc.so.6()(64bit)", {SenseNone}, ""),
    Dep("libc.so.6(GLIBC_2.17)(64bit)", {SenseNone}, ""),
    Dep("libc.so.6(GLIBC_2.34)(64bit)", {SenseNone}, ""),
    Dep("rtld(GNU_HASH)", {SenseNone}, "")
  }

  /** Test: Identical packages should be equivalent */
  lemma Test_IdenticalPackages_NoDiff()
  {
    var cfg := DefaultConfig;

    var files := map["/usr/bin/hello" := HelloFile];

    var prco := PRCOSets(
      reqs_ := HelloRequires,
      provs_ := {Dep("hello", {SenseEqual}, "2.12.2-2.fc43")},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    var p1 := Pkg(HelloTags, prco, files, HelloVersion);
    var p2 := Pkg(HelloTags, prco, files, HelloVersion);

    // Use reflexivity to establish PkgEquiv
    EquivReflexive(p1, cfg);
    assert PkgEquiv(p1, p2, cfg);

    // Use completeness theorem to connect PkgEquiv ==> IsEquivalent
    CompareCompleteness(p1, p2, cfg);
    var result := ComparePackages(p1, p2, cfg);
    assert IsEquivalent(result);
  }

  // Only mtime changed, mtime ignored ==> still equivalent
  // Matches: rpmdiff with ignore=['T'] returning empty diff

  /** Test: When only mtime differs and mtime is ignored, packages are equivalent */
  lemma Test_MtimeIgnored_StillEquiv()
  {
    // Config that ignores mtime (like Fedora's reproducible policy)
    var cfg := DiffConfig(
      ignoreAttrs := {AttrMtime},
      excludePaths := []
    );

    var f1 := HelloFile;
    var f2 := HelloFile.(mtime := 1767393901);  // Different mtime (99 seconds later)

    var files1 := map["/usr/bin/hello" := f1];
    var files2 := map["/usr/bin/hello" := f2];

    var prco := EmptyPRCO;

    var p1 := Pkg(HelloTags, prco, files1, HelloVersion);
    var p2 := Pkg(HelloTags, prco, files2, HelloVersion);

    // Files differ only in mtime, but mtime is ignored
    assert FileEquiv(f1, f2, cfg.ignoreAttrs);
    
    // Build FilesEquiv explicitly
    assert files1.Keys == files2.Keys == {"/usr/bin/hello"};
    assert forall p :: p in files1 ==> p in files2 && FileEquiv(files1[p], files2[p], cfg.ignoreAttrs);
    assert FilesEquiv(files1, files2, cfg);
    
    // Packages should be equivalent
    assert PkgEquiv(p1, p2, cfg);
    
    // Use completeness theorem
    CompareCompleteness(p1, p2, cfg);
    var result := ComparePackages(p1, p2, cfg);
    assert IsEquivalent(result);
  }

  /** Test: Same setup but without ignoring mtime ==> should differ */
  lemma Test_MtimeNotIgnored_Differs()
  {
    // Config that does NOT ignore mtime
    var cfg := DefaultConfig;  // ignoreAttrs = {}

    var f1 := HelloFile;
    var f2 := HelloFile.(mtime := 1767393901);  // Different mtime

    var files1 := map["/usr/bin/hello" := f1];
    var files2 := map["/usr/bin/hello" := f2];

    var p1 := Pkg(HelloTags, EmptyPRCO, files1, HelloVersion);
    var p2 := Pkg(HelloTags, EmptyPRCO, files2, HelloVersion);

    // Mtime attribute is NOT equal since ignore set is empty
    assert AttrMtime !in cfg.ignoreAttrs;
    assert f1.mtime != f2.mtime;
    assert !AttrEqual(AttrMtime, f1, f2, cfg.ignoreAttrs);

    // The diff mask should show 'T' at position 10
    var mask := BuildDiffMask(f1, f2, cfg.ignoreAttrs);
    assert mask[10] == 'T';
    assert HasDifference(mask);
  }

  // Digest changed (payload difference) ==> must differ
  // payload actually changed

  /** Test: Different digest means packages are NOT equivalent */
  lemma Test_DigestChanged_NotEquiv()
  {
    var cfg := DefaultConfig;

    var f1 := HelloFile;
    var f2 := HelloFile.(digest := "0000000000000000000000000000000000000000000000000000000000000000");

    var files1 := map["/usr/bin/hello" := f1];
    var files2 := map["/usr/bin/hello" := f2];

    var p1 := Pkg(HelloTags, EmptyPRCO, files1, HelloVersion);
    var p2 := Pkg(HelloTags, EmptyPRCO, files2, HelloVersion);

    // Digest attribute is NOT equal since ignore set is empty
    assert AttrDigest !in cfg.ignoreAttrs;
    assert f1.digest != f2.digest;
    assert !AttrEqual(AttrDigest, f1, f2, cfg.ignoreAttrs);

    // The diff mask should show '5' at position 2 (digest)
    var mask := BuildDiffMask(f1, f2, cfg.ignoreAttrs);
    assert mask[2] == '5';
    assert HasDifference(mask);
  }

  // PRCO Changes
  // t1 Real requires change ==> not equivalent
  // t2 Self-provide only ==> should be equivalent (filtered out)

  /** t1 Different requires ==> packages are NOT equivalent */
  lemma Test_RequiresChange_NotEquiv()
  {
    var cfg := DefaultConfig;
    var files := map["/usr/bin/hello" := HelloFile];

    // Old package requires glibc 2.39
    var deps1 := PRCOSets(
      reqs_ := {Dep("glibc", {SenseEqual}, "2.39-2.fc43")},
      provs_ := {},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    // New package requires glibc 2.40 (different!)
    var deps2 := PRCOSets(
      reqs_ := {Dep("glibc", {SenseEqual}, "2.40-1.fc44")},
      provs_ := {},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    var p1 := Pkg(HelloTags, deps1, files, HelloVersion);
    var p2 := Pkg(HelloTags, deps2, files, HelloVersion);

    // Requires differ - the dependency sets are not equal
    assert deps1.reqs_ != deps2.reqs_;
    
    // Use helper lemmas
    DifferentRequiresImpliesNotPRCOEquiv(p1, p2);
    assert !PRCOEquiv(p1, p2);
    NotPRCOEquivImpliesNotPkgEquiv(p1, p2, cfg);
    assert !PkgEquiv(p1, p2, cfg);
  }

  /** t2 Self-provide difference should be IGNORED */
  lemma Test_SelfProvide_Ignored()
  {
    var cfg := DefaultConfig;
    var files := map["/usr/bin/hello" := HelloFile];

    // Self-provide: matches package name + version
    var selfProv := Dep("hello", {SenseEqual}, "2.12.2-2.fc43");

    // Package 1 has the self-provide
    var deps1 := PRCOSets(
      reqs_ := {},
      provs_ := {selfProv},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    // Package 2 does NOT have the self-provide
    var deps2 := EmptyPRCO;

    var p1 := Pkg(HelloTags, deps1, files, HelloVersion);
    var p2 := Pkg(HelloTags, deps2, files, HelloVersion);

    // Raw provides differ
    assert deps1.provs_ != deps2.provs_;

    // But EffectiveProvides filters out self-provides!
    // SelfProvide for p1 is ("hello", "2.12.2-2.fc43")
    assert SelfProvide(p1) == Dep("hello", {SenseEqual}, "2.12.2-2.fc43");
    assert selfProv == SelfProvide(p1);
    
    // EffectiveProvides removes it
    assert EffectiveProvides(p1) == {};
    assert EffectiveProvides(p2) == {};
    
    // So PRCO should be equivalent
    assert PRCOEquiv(p1, p2);
    
    // And packages should be equivalent
    assert PkgEquiv(p1, p2, cfg);
  }

  /** Test: Self-provide with EXTRA provides should still work */
  lemma Test_SelfProvide_WithOtherProvides()
  {
    var cfg := DefaultConfig;
    var files := map["/usr/bin/hello" := HelloFile];

    var selfProv := Dep("hello", {SenseEqual}, "2.12.2-2.fc43");
    var otherProv := Dep("hello-greeting", {SenseEqual}, "1.0");

    // Package 1 has self-provide + another provide
    var deps1 := PRCOSets(
      reqs_ := {},
      provs_ := {selfProv, otherProv},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    // Package 2 has only the other provide (self filtered)
    var deps2 := PRCOSets(
      reqs_ := {},
      provs_ := {otherProv},
      confs_ := {},
      obsols_ := {},
      recoms_ := {},
      suggs_ := {},
      enhs_ := {},
      supps_ := {}
    );

    var p1 := Pkg(HelloTags, deps1, files, HelloVersion);
    var p2 := Pkg(HelloTags, deps2, files, HelloVersion);

    // EffectiveProvides filters self-provide
    assert EffectiveProvides(p1) == {otherProv};
    assert EffectiveProvides(p2) == {otherProv};
    
    // Packages should be equivalent
    assert PRCOEquiv(p1, p2);
    assert PkgEquiv(p1, p2, cfg);
  }
  
}