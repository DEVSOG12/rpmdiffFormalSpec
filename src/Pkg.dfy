/**
 * Pkg.dfy 
 * This is an Abstract Package Model for RPM Diff Verification
 * 
 * This module defines the abstract representation of an RPM package,
 * modeling exactly the fields that `rpmdiff.py` compares. We treat
 * librpm and python3-rpm as a trusted parsing layer.
 * 
 * Trust Boundary: we assume here that the parser correctly extracts these 
 * fields from the binary RPM format. Our formal guarantees apply from this
 * abstract Pkg model upward.
 */
module Pkg {

  /// BASIC TYPES

  /** Optional string value (Some/None pattern) */
  datatype Option<T> = Some(value: T) | None

  /** Dependency sense flags (corresponds to RPMSENSE_*) */
  datatype Sense = SenseLess | SenseGreater | SenseEqual | SenseNone
  
  /** Combined sense can have multiple flags */
  type SenseFlags = set<Sense>

  /// HEADER TAGS (from TAGS constant in `rpmdiff.py`)

  /**
   * HeaderTags represents the single-value tags that rpmdiff compares.
   * From rpmdiff.py:
   *   TAGS = (NAME, SUMMARY, DESCRIPTION, GROUP, LICENSE, URL,
   *           PREIN, POSTIN, PREUN, POSTUN, PRETRANS, POSTTRANS)
   */
  datatype HeaderTags = HeaderTags(
    name: string,
    summary: Option<string>,
    description: Option<string>,
    group: Option<string>,
    license: Option<string>,
    url: Option<string>,
    prein: Option<string>,    // %pre script
    postin: Option<string>,   // %post script  
    preun: Option<string>,    // %preun script
    postun: Option<string>,   // %postun script
    pretrans: Option<string>, // %pretrans script
    posttrans: Option<string> // %posttrans script
  )

  /// PRCO DEPENDENCIES (Provides/Requires/Conflicts/Obsoletes/...)

  /**
   * A single dependency entry: (name, flags, version)
   * This corresponds to the triples extracted by __comparePRCOs
   */
  datatype Dep = Dep(
    depName: string,
    flags: SenseFlags,
    version: string
  )

  /**
   * The PRCO sets from `rpmdiff.py`:
   *   PRCO = ('REQUIRES', 'PROVIDES', 'CONFLICTS', 'OBSOLETES',
   *           'RECOMMENDS', 'SUGGESTS', 'ENHANCES', 'SUPPLEMENTS')
   * 
   * Field names use '_' suffix to avoid Dafny reserved keywords.
   */
  datatype PRCOSets = PRCOSets(
    reqs_: set<Dep>,     // REQUIRES
    provs_: set<Dep>,    // PROVIDES
    confs_: set<Dep>,    // CONFLICTS
    obsols_: set<Dep>,   // OBSOLETES
    recoms_: set<Dep>,   // RECOMMENDS
    suggs_: set<Dep>,    // SUGGESTS
    enhs_: set<Dep>,     // ENHANCES
    supps_: set<Dep>     // SUPPLEMENTS
  )

  /// FILE METADATA (from __FILEIDX in `rpmdiff.py`)

  /**
   * File attributes that rpmdiff compares.
   * From __FILEIDX:
   *   ['S', 'size'], ['M', 'mode'], ['5', 'digest'], ['D', 'rdev'],
   *   ['N', 'nlink'], ['L', 'state'], ['V', 'vflags'], ['U', 'user'],
   *   ['G', 'group'], ['F', 'fflags'], ['T', 'mtime']
   */
  datatype FileInfo = FileInfo(
    size: int,
    mode: int,
    digest: string,  // Usually MD5 or SHA256 hash
    rdev: int,       // Device type (for special files)
    nlink: int,      // Number of hard links
    state: int,      // RPM file state
    vflags: int,     // Verify flags
    user: string,    // Owner username
    group: string,   // Owner group
    fflags: int,     // File flags
    mtime: int       // Modification time
  )

  /** File path type alias for clarity */
  type FilePath = string

  /** The file map: path -> metadata */
  type FileMap = map<FilePath, FileInfo>

  // PACKAGE VERSION INFO (for self-provide filtering)

  /**
   * Version information needed for self-provide filtering.
   * Self-provides like "name = epoch:version-release" are filtered out.
   */
  datatype VersionInfo = VersionInfo(
    epoch: Option<int>,
    version: string,
    release: string
  )

  // PACKAGE ABSTRACTION

  /**
   * Pkg represents everything `rpmdiff.py` actually inspects about a package.
   * This is our primary abstraction - all reasoning happens at this level.
   */
  datatype Pkg = Pkg(
    tags: HeaderTags,
    prco: PRCOSets,
    files: FileMap,
    versionInfo: VersionInfo  // Needed for self-provide filtering
  )

  /// HELPER FUNCTIONS

  /** Get the self-provide dependency (name = epoch:version-release) */
  function SelfProvide(pkg: Pkg): Dep
  {
    var epochStr := match pkg.versionInfo.epoch
      case Some(e) => IntToString(e) + ":"
      case None => "";
    var fullVersion := epochStr + pkg.versionInfo.version + "-" + pkg.versionInfo.release;
    Dep(pkg.tags.name, {SenseEqual}, fullVersion)
  }

  /** 
   * Filter out self-provides from provides set.
   * `From rpmdiff.py` __comparePRCOs: filters entry != oldNV/newNV
   */
  function FilterSelfProvides(provs: set<Dep>, selfProvide: Dep): set<Dep>
  {
    set d | d in provs && d != selfProvide
  }

  /** Get provides after filtering self-provides */
  function EffectiveProvides(pkg: Pkg): set<Dep>
  {
    FilterSelfProvides(pkg.prco.provs_, SelfProvide(pkg))
  }

  // Simple int to string for epoch as Dafny doesn't have built-in :(
  function IntToString(n: int): string
    decreases if n < 0 then 1 - n else n
  {
    if n < 0 then "-" + IntToString(-n)
    else if n < 10 then [DigitToChar(n)]
    else IntToString(n / 10) + [DigitToChar(n % 10)]
  }

  function DigitToChar(n: int): char
    requires 0 <= n < 10
  {
    ('0' as int + n) as char
  }
}
