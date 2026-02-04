# Fedora-based RPM build environment for reproducibility testing
FROM fedora:39

# Install RPM build tools and Python dependencies
RUN dnf install -y \
    rpm-build \
    rpmdevtools \
    rpmlint \
    python3 \
    python3-pip \
    python3-rpm \
    gcc \
    make \
    diffutils \
    jq \
    && dnf clean all

# Set up RPM build tree
RUN rpmdev-setuptree

# Create workspace
WORKDIR /workspace

# Copy the extract script
COPY src/extract_pkg.py /usr/local/bin/extract_pkg.py
RUN chmod +x /usr/local/bin/extract_pkg.py

# Copy spec file and sources
COPY docker/hello-world.spec /root/rpmbuild/SPECS/
COPY docker/hello.c /root/rpmbuild/SOURCES/
COPY docker/Makefile.hello /root/rpmbuild/SOURCES/Makefile

# Copy the build script
COPY docker/build-and-compare.sh /usr/local/bin/build-and-compare.sh
RUN chmod +x /usr/local/bin/build-and-compare.sh

# Default command
CMD ["/bin/bash"]
