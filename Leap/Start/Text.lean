module

public import AsmRead

/-!
# The start code of the binary, as Lean reads it

`checker/start/_start.s` is the code the kernel enters: it reads the command line, opens the input and reads it to
its end, maps the work region, makes the two calls of the checker and exits with its answer. The command below reads
it with the reader of the checker's own text (`AsmRead/`), as that text is read (the MANIFEST against its sha256, the file against its line of the MANIFEST, every label,
instruction and table line through Kraken's own parser, the instruction forms against the same list of allowed
instructions), in the reader's open form: the start code calls eight routines that are not in this set, the
checker's two entries and the six system calls of `checker/start/os.s`.

Declared under `ConLecheX86.Text.Start`: `code`, `rodata`, `labels`, `rodataLabels`, `fns`, `lines`,
`rodataLines`, `manifestSha`, `files`, `outside` and `fn._start`.
-/

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Start from "../../checker/start/MANIFEST"
  sha256 "3371b68900e1cb07690199c4e81e17d44822920e59f5367f2bdfe2d1a26c9769"
  allowed "../../tools/asmread/allowed-instructions.tsv"
  outside ["cl_fold", "cl_parse", "os_exit", "os_madvise", "os_mmap", "os_openat", "os_read", "os_write"]

end ConLecheX86.Text
