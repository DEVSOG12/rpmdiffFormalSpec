import argparse
import json
import sys
from typing import Any

try:
    import rpm
except ImportError:
    print("Error: python3-rpm not installed", 
          file=sys.stderr)
    sys.exit(1)


# Header tags to extract (matches rpmdiff.py TAGS)
TAGS = [
    ('name', rpm.RPMTAG_NAME),
    ('summary', rpm.RPMTAG_SUMMARY),
    ('description', rpm.RPMTAG_DESCRIPTION),
    ('group', rpm.RPMTAG_GROUP),
    ('license', rpm.RPMTAG_LICENSE),
    ('url', rpm.RPMTAG_URL),
    ('prein', rpm.RPMTAG_PREIN),
    ('postin', rpm.RPMTAG_POSTIN),
    ('preun', rpm.RPMTAG_PREUN),
    ('postun', rpm.RPMTAG_POSTUN),
    ('pretrans', rpm.RPMTAG_PRETRANS),
    ('posttrans', rpm.RPMTAG_POSTTRANS),
]

# PRCO types to extract
PRCO_TYPES = [
    'REQUIRES', 'PROVIDES', 'CONFLICTS', 'OBSOLETES',
    'RECOMMENDS', 'SUGGESTS', 'ENHANCES', 'SUPPLEMENTS'
]

# File attributes (matches rpmdiff.py __FILEIDX)
FILE_ATTRS = [
    'size', 'mode', 'digest', 'rdev', 'nlink',
    'state', 'vflags', 'user', 'group', 'fflags', 'mtime'
]


def byte_to_string(val: Any) -> str:
    """Convert bytes to string if needed."""
    if isinstance(val, bytes):
        return val.decode('utf-8', errors='replace')
    return str(val) if val is not None else None


def sense_to_list(sense: int) -> list:
    """Convert RPMSENSE flags to list of sense names."""
    result = []
    if sense & rpm.RPMSENSE_LESS:
        result.append("SenseLess")
    if sense & rpm.RPMSENSE_GREATER:
        result.append("SenseGreater")
    if sense & rpm.RPMSENSE_EQUAL:
        result.append("SenseEqual")
    if not result:
        result.append("SenseNone")
    return result


def extract_header_tags(hdr) -> dict:
    """Extract header tags matching our HeaderTags datatype."""
    tags = {}
    for name, tag_id in TAGS:
        val = hdr[tag_id]
        if val is None:
            tags[name] = {"type": "None"}
        else:
            tags[name] = {"type": "Some", "value": byte_to_string(val)}
    return tags


def extract_prco(hdr, prco_type: str) -> list:
    """Extract PRCO dependencies as list of Dep records."""
    try:
        names = hdr[prco_type]
        flags = hdr[prco_type[:-1] + 'FLAGS']
        versions = hdr[prco_type[:-1] + 'VERSION']
    except ValueError:
        # Tag not supported
        return []
    
    if names is None:
        return []
    
    # Handle single entry case
    if not isinstance(names, list):
        names = [names]
    if not isinstance(flags, list):
        flags = [flags]
    if not isinstance(versions, list):
        versions = [versions]
    
    deps = []
    for name, flag, ver in zip(names, flags, versions):
        deps.append({
            "depName": byte_to_string(name),
            "flags": sense_to_list(flag),
            "version": byte_to_string(ver) or ""
        })
    return deps


def extract_prco_sets(hdr) -> dict:
    """Extract all PRCO sets."""
    return {
        prco_type.lower(): extract_prco(hdr, prco_type)
        for prco_type in PRCO_TYPES
    }


def extract_files(hdr) -> dict:
    """Extract file map with all attributes."""
    files = {}
    try:
        for f in rpm.files(hdr):
            file_info = {}
            for attr in FILE_ATTRS:
                val = getattr(f, attr, None)
                if isinstance(val, bytes):
                    val = val.hex()
                file_info[attr] = val
            files[f.name] = file_info
    except Exception as e:
        print(f"Warning: Error extracting files: {e}", file=sys.stderr)
    return files


def extract_version_info(hdr) -> dict:
    """Extract version info for self-provide calculation."""
    epoch = hdr[rpm.RPMTAG_EPOCH]
    return {
        "epoch": {"type": "Some", "value": epoch} if epoch else {"type": "None"},
        "version": hdr[rpm.RPMTAG_VERSION] or "",
        "release": hdr[rpm.RPMTAG_RELEASE] or ""
    }


def extract_package(rpm_path: str) -> dict:
    """
    Extract complete package metadata to JSON matching our Pkg datatype.
    """
    ts = rpm.TransactionSet()
    ts.setVSFlags(rpm._RPMVSF_NOSIGNATURES)
    
    try:
        with open(rpm_path, 'rb') as fd:
            hdr = ts.hdrFromFdno(fd)
    except Exception as e:
        raise RuntimeError(f"Failed to read RPM: {rpm_path}: {e}")
    
    return {
        "tags": extract_header_tags(hdr),
        "prco": extract_prco_sets(hdr),
        "files": extract_files(hdr),
        "versionInfo": extract_version_info(hdr)
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("rpms", nargs="+", help="RPM file(s) to extract")
    parser.add_argument("--diff", action="store_true",
                       help="When given two RPMs, output both for comparison")
    
    args = parser.parse_args()
        
    if args.diff and len(args.rpms) == 2:
        result = {
            "old": extract_package(args.rpms[0]),
            "new": extract_package(args.rpms[1])
        }
    elif len(args.rpms) == 1:
        result = extract_package(args.rpms[0])
    else:
        result = [extract_package(rpm_path) for rpm_path in args.rpms]
    
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
