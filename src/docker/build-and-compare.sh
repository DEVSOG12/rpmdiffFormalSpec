#!/bin/bash
set -e

# Build 1
echo "Building RPM (first build)..."
rpmbuild -bb /root/rpmbuild/SPECS/hello-world.spec 2>/dev/null
cp /root/rpmbuild/RPMS/*/hello-world-*.rpm /workspace/build1.rpm
echo "  → build1.rpm created"

# Clean and rebuild
echo "Cleaning and rebuilding (second build)..."
rm -rf /root/rpmbuild/BUILD/*
rm -rf /root/rpmbuild/BUILDROOT/*

# Add a small delay to potentially get different mtimes
sleep 2

rpmbuild -bb /root/rpmbuild/SPECS/hello-world.spec 2>/dev/null
cp /root/rpmbuild/RPMS/*/hello-world-*.rpm /workspace/build2.rpm
echo "  → build2.rpm created"

# Extract metadata
echo ""
echo "Extracting RPM metadata..."
python3 /usr/local/bin/extract_pkg.py /workspace/build1.rpm > /workspace/build1.json
python3 /usr/local/bin/extract_pkg.py /workspace/build2.rpm > /workspace/build2.json
echo "  → build1.json and build2.json created"

# Compare
echo ""
echo "Comparing packages..."
python3 /usr/local/bin/extract_pkg.py /workspace/build1.rpm /workspace/build2.rpm --diff > /workspace/diff.json

echo ""
echo "Results"
echo ""

# Check if packages are identical
if python3 -c "
import json
with open('/workspace/diff.json') as f:
    diff = json.load(f)
    
has_diff = False

# Check tags
if diff.get('tagDiffs'):
    has_diff = True
    print('Tag differences:')
    for d in diff['tagDiffs']:
        print(f'  - {d}')

# Check PRCO  
if diff.get('prcoDiffs'):
    has_diff = True
    print('PRCO differences:')
    for d in diff['prcoDiffs']:
        print(f'  - {d}')

# Check files
if diff.get('fileDiffs'):
    has_diff = True
    print('File differences:')
    for d in diff['fileDiffs']:
        print(f'  - {d}')

if not has_diff:
    print('Packages are equivalent (no differences found)')
    exit(0)
else:
    print('')
    print('Packages have Diffs')
    exit(1)
"; then
    exit 0
else
    exit 1
fi

echo ""
echo "Output Files"
echo "  /workspace/build1.rpm  - First build"
echo "  /workspace/build2.rpm  - Second build"
echo "  /workspace/build1.json - First build metadata (JSON)"
echo "  /workspace/build2.json - Second build metadata (JSON)"
echo "  /workspace/diff.json   - Comparison result"
