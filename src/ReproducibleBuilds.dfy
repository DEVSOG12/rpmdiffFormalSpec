/**
 * ReproducibleBuilds.dfy 
 * based on Fedora Reproducible Builds Policy
 * 
 * This module captures the Fedora reproducible builds policy:
 * which fields are EXPECTED to potentially differ and which
 * should be identical for a "reproducible" package.
 * 
 * Reference: https://docs.fedoraproject.org/en-US/reproducible-builds/
 */
module ReproducibleBuilds {
  import opened Pkg
  import opened Config
  import opened Equiv

  /// KNOWN NON-REPRODUCIBLE FIELDS

  /**
   * Fields that are known to vary between builds and are typically
   * ignored or specially handled for reproducibility checking:
   * 
   * - BUILDTIME: Timestamp of when package was built
   * - BUILDHOST: Hostname of build machine  
   * - COOKIE: Build cookie
   * - SIGMD5/SIGPGP/SIGGPG: Signatures (different keys)
   * - ARCHIVESIZE: May vary due to compression
   * - CHANGELOGTIME: Changelog timestamps
   * - OPTFLAGS: Build optimization flags
   */

  /**
   * The reproducible configuration ignores mtime by default,
   * as file modification times are a common source of non-reproducibility.
   */
  const ReproducibleConfig: DiffConfig := DiffConfig(
    {AttrMtime},  // Ignore mtime for reproducibility
    []            // No path exclusions by default
  )

  /**
   * Strict configuration for comparing absolutely everything.
   */
  const StrictConfig: DiffConfig := DefaultConfig

  /// REPRODUCIBILITY LEVELS

  /**
   * Packages are byte-for-byte equivalent.
   * Though this is the gold standard but often unachievable :_(
   */
  predicate StrictlyIdentical(p1: Pkg, p2: Pkg)
  {
    PkgEquiv(p1, p2, StrictConfig)
  }

  /**
   * Packages are reproducible
   * non-deterministic fields like mtime.
   */
  predicate Reproducible(p1: Pkg, p2: Pkg)
  {
    PkgEquiv(p1, p2, ReproducibleConfig)
  }

  /**
   * Packages are functionally equivalent (same behavior)
   * even if metadata differs. This ignores more fields.
   */
  const FunctionalConfig: DiffConfig := DiffConfig(
    {AttrMtime, AttrUser, AttrGroup},  // Ownership often doesn't matter
    []
  )

  predicate FunctionallyEquivalent(p1: Pkg, p2: Pkg)
  {
    PkgEquiv(p1, p2, FunctionalConfig)
  }

  /// HIERARCHY OF EQUIVALENCES

  /**
   * Strictly identical implies reproducible.
   */
  lemma StrictImpliesReproducible(p1: Pkg, p2: Pkg)
    requires StrictlyIdentical(p1, p2)
    ensures Reproducible(p1, p2)
  {
    IgnoresMonotonic(p1, p2, StrictConfig, ReproducibleConfig);
  }

  /**
   * Reproducible implies functionally equivalent.
   */
  lemma ReproducibleImpliesFunctional(p1: Pkg, p2: Pkg)
    requires Reproducible(p1, p2)
    ensures FunctionallyEquivalent(p1, p2)
  {
    IgnoresMonotonic(p1, p2, ReproducibleConfig, FunctionalConfig);
  }

  /// COMMON REPRODUCIBILITY ISSUES (from Fedora docs)

  /**
   * Common problems that cause non-reproducibility:
   * 
   * 1. Timestamps embedded in files (mtime, __pycache__, etc.)
   * 2. Build path differences (/builddir/build/BUILD/...)
   * 3. Hostname/username in files
   * 4. Random/non-deterministic ordering (Python dicts pre-3.7, etc.)
   * 5. Parallel build race conditions
   */

  /**
   * A timestamp-only difference occurs when packages differ
   * only in mtime-related attributes.
   */
  predicate OnlyTimestampDifference(p1: Pkg, p2: Pkg)
  {
    // Must be equivalent ignoring mtime
    Reproducible(p1, p2) &&
    // But not strictly identical
    !StrictlyIdentical(p1, p2)
  }

  /**
   * Example: Check if a specific file only differs in mtime.
   */
  predicate FileOnlyMtimeDiff(f1: FileInfo, f2: FileInfo)
  {
    // All attributes match except possibly mtime
    f1.size == f2.size &&
    f1.mode == f2.mode &&
    f1.digest == f2.digest &&
    f1.rdev == f2.rdev &&
    f1.nlink == f2.nlink &&
    f1.state == f2.state &&
    f1.vflags == f2.vflags &&
    f1.user == f2.user &&
    f1.group == f2.group &&
    f1.fflags == f2.fflags
    // mtime may or may not match
  }

  /// DIGEST-BASED EQUIVALENCE

  /**
   * For reproducibility, the most critical attribute is the digest.
   * If digests match, content is identical regardless of other metadata.
   */
  predicate ContentIdentical(f1: FileInfo, f2: FileInfo)
  {
    f1.digest == f2.digest
  }

  /**
   * Content-only comparison config.
   * Only compares file digests, ignoring all other attributes.
   */
  const ContentOnlyConfig: DiffConfig := DiffConfig(
    {AttrSize, AttrMode, AttrRdev, AttrNlink, AttrState, 
     AttrVflags, AttrUser, AttrGroup, AttrFflags, AttrMtime},
    []
  )

  /**
   * Packages have identical content if all file digests match.
   */
  predicate ContentEquivalent(p1: Pkg, p2: Pkg)
  {
    PkgEquiv(p1, p2, ContentOnlyConfig)
  }

  /**
   * Content equivalence is the weakest form but guarantees
   * that actual file contents are identical.
   */
  lemma ReproducibleImpliesContentEquivalent(p1: Pkg, p2: Pkg)
    requires Reproducible(p1, p2)
    ensures ContentEquivalent(p1, p2)
  {
    IgnoresMonotonic(p1, p2, ReproducibleConfig, ContentOnlyConfig);
  }
}
