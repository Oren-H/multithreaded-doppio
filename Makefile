# `make` builds ./checker from the assembly text under text/ and the harness under assembly/harness/, with the
# tools at hand (python3, gcc, GNU as and ld, llvm-objdump, objcopy), and compares the written code and tables of
# what it built with those of the binary of record (assembly/build.sh). To check that the binary of record itself
# comes out again byte for byte, with the tool versions of the make record: bash assembly/remake.sh . <a new folder>.

checker:
	bash assembly/build.sh $(CURDIR)/checker

clean:
	rm -f checker checker.make.log

.PHONY: checker clean
