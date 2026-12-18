# `make` builds ./leap from the assembly under checker/asm/ and the harness under checker/harness/, with the tools
# at hand (python3, gcc, GNU as and ld, llvm-objdump, objcopy), and compares the written code and tables of what it
# built with those of the binary of record, checker/bin/leap (checker/build.sh). It can be run again: the maker works
# in a fresh temporary folder. To check that the binary of record itself comes out again byte for byte, with the
# tool versions of the make record: bash checker/remake.sh . <a new folder>.

leap:
	bash checker/build.sh

clean:
	rm -f leap leap.make.log leap.new

.PHONY: leap clean
