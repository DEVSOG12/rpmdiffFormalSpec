Name:           hello-world
Version:        1.0
Release:        1%{?dist}
Summary:        Simple Hello World program for reproducibility testing

License:        MIT
URL:            https://example.com/hello

Source0:        hello.c
Source1:        Makefile

BuildRequires:  gcc
BuildRequires:  make

%description
A simple Hello World program used for testing RPM build reproducibility
with the Dafny formal verification framework.

%prep
# Copy sources to build directory
cp %{SOURCE0} .
cp %{SOURCE1} .

%build
make %{?_smp_mflags}

%install
make install DESTDIR=%{buildroot}

%files
%{_bindir}/hello

%changelog
* Mon Jan 01 2024 Test User <test@example.com> - 1.0-1
- Initial package for reproducibility testing
