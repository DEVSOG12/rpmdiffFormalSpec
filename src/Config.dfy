/**
 * Config.dfy
 * Configuration for RPM Diff Comparison
 * 
 * Models the --ignore and --exclude options from `rpmdiff.py`
 * that control which attributes or files are compared.
 */
module Config {
  import opened Pkg

  // FILE ATTRIBUTE FLAGS (from __FILEIDX)

  /**
   * Attribute identifiers that can be ignored.
   * Corresponds to the first element of __FILEIDX entries.
   */
  datatype FileAttr = 
    | AttrSize    // 'S'
    | AttrMode    // 'M'  
    | AttrDigest  // '5'
    | AttrRdev    // 'D'
    | AttrNlink   // 'N'
    | AttrState   // 'L'
    | AttrVflags  // 'V'
    | AttrUser    // 'U'
    | AttrGroup   // 'G'
    | AttrFflags  // 'F'
    | AttrMtime   // 'T'

  /** Set of attributes to ignore during comparison */
  type IgnoreSet = set<FileAttr>

  /// PATH EXCLUSION PATTERNS

  /**
   * Exclusion pattern for glob representation.
   * In practice, these are shell glob patterns like:
   *   /usr/share/man/
   *   .pyc
   *   /var/cache/
   */

  datatype ExcludePattern = 
    | ExactPath(path: string)           // Matches exact path
    | GlobSuffix(suffix: string)        // Matches *suffix (e.g., *.pyc)
    | GlobPrefix(prefix: string)        // Matches prefix* (e.g., /var/cache/*)
    | GlobContains(substring: string)   // Matches *substring*

  type ExcludeList = seq<ExcludePattern>

  /// COMPARISON CONFIGURATION

  /**
   * DiffConfig holds all configuration that affects comparison behavior.
   * This corresponds to the ignore= and exclude= parameters in rpmdiff.py
   */
  datatype DiffConfig = DiffConfig(
    ignoreAttrs: IgnoreSet,    // File attributes to ignore (--ignore)
    excludePaths: ExcludeList  // Path patterns to exclude (--exclude)
  )

  /** Default configuration (compare everything) */
  const DefaultConfig: DiffConfig := DiffConfig({}, [])

  /// EXCLUSION PREDICATES

  /**
   * Check if a path matches an exclusion pattern.
   * Mirrors the _excluded method in `rpmdiff.py`
   */
  predicate PathMatchesPattern(path: FilePath, pattern: ExcludePattern)
  {
    match pattern
      case ExactPath(p) => path == p
      case GlobSuffix(suffix) => |path| >= |suffix| && path[|path|-|suffix|..] == suffix
      case GlobPrefix(prefix) => |path| >= |prefix| && path[..|prefix|] == prefix
      case GlobContains(sub) => ContainsSubstring(path, sub)
  }

  /** Check if string contains substring */
  predicate ContainsSubstring(s: string, sub: string)
  {
    exists i {:trigger s[i..i+|sub|]} :: 0 <= i <= |s| - |sub| && s[i..i+|sub|] == sub
  }

  /**
   * Check if a path matches any parent directory pattern.
   * From `rpmdiff.py`: "for parent in f.parents: if parent.match(glob)"
   */
  predicate PathOrParentMatchesPattern(path: FilePath, pattern: ExcludePattern)
  {
    PathMatchesPattern(path, pattern) ||
    (match pattern
      case ExactPath(p) => 
        // Check if p is a prefix directory of path
        |p| < |path| && path[..|p|] == p && (|p| == 0 || path[|p|] == '/')
      case _ => false
    )
  }

  /**
   * Check if a file should be excluded based on config.
   * Direct translation of `rpmdiff.py` _excluded method.
   */
  predicate IsExcluded(path: FilePath, config: DiffConfig)
  {
    exists pattern :: pattern in config.excludePaths && 
      PathOrParentMatchesPattern(path, pattern)
  }

  /** Get paths that should be compared (not excluded) */
  function IncludedPaths(files: FileMap, config: DiffConfig): set<FilePath>
  {
    set p | p in files.Keys && !IsExcluded(p, config)
  }

  /// ATTRIBUTE COMPARISON WITH IGNORES

  /**
   * Compare a single file attribute, respecting ignores.
   * Returns true if attributes are considered equal.
   */
  predicate AttrEqual(attr: FileAttr, f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
  {
    attr in ignore ||  // Ignored attributes are always as equal
    match attr
      case AttrSize => f1.size == f2.size
      case AttrMode => f1.mode == f2.mode
      case AttrDigest => f1.digest == f2.digest
      case AttrRdev => f1.rdev == f2.rdev
      case AttrNlink => f1.nlink == f2.nlink
      case AttrState => f1.state == f2.state
      case AttrVflags => f1.vflags == f2.vflags
      case AttrUser => f1.user == f2.user
      case AttrGroup => f1.group == f2.group
      case AttrFflags => f1.fflags == f2.fflags
      case AttrMtime => f1.mtime == f2.mtime
  }

  /** All attributes list for iteration */
  const AllAttrs: seq<FileAttr> := [
    AttrSize, AttrMode, AttrDigest, AttrRdev, AttrNlink,
    AttrState, AttrVflags, AttrUser, AttrGroup, AttrFflags, AttrMtime
  ]

  /**
   * Check if two files are equal considering ignored attributes.
   */
  predicate FileInfoEqualWithIgnores(f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
  {
    forall attr :: attr in AllAttrs ==> AttrEqual(attr, f1, f2, ignore)
  }

  /// HELPER LEMMAS FOR EXCLUSION PROOFS

  /**
   * When excludePaths is empty, nothing is excluded.
   */
  lemma EmptyExcludePathsMeansNothingExcluded(path: FilePath, config: DiffConfig)
    requires config.excludePaths == []
    ensures !IsExcluded(path, config)
  {
    // IsExcluded requires exists pattern in excludePaths...
    // but excludePaths is empty, so then no such pattern exists
  }

  /**
   * When excludePaths is empty, IncludedPaths equals files.Keys.
   */
  lemma EmptyExcludePathsMeansAllIncluded(files: FileMap, config: DiffConfig)
    requires config.excludePaths == []
    ensures IncludedPaths(files, config) == files.Keys
  {
    forall p | p in files.Keys
      ensures p in IncludedPaths(files, config)
    {
      EmptyExcludePathsMeansNothingExcluded(p, config);
    }
  }

  /**
   * If an attribute differs and is not ignored, files are not equal.
   */
  lemma AttrDiffersImpliesNotEqual(attr: FileAttr, f1: FileInfo, f2: FileInfo, ignore: IgnoreSet)
    requires attr in AllAttrs
    requires !AttrEqual(attr, f1, f2, ignore)
    ensures !FileInfoEqualWithIgnores(f1, f2, ignore)
  {
    // FileInfoEqualWithIgnores requires ALL attrs equal
    // we have one that's not equal, so the forall fails
  }
}
