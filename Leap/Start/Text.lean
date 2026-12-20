module

public import Leap.AsmReader

/-!
# The start code of the binary, as Lean reads it

`checker/start/_start.s` is the code the kernel enters: it reads the command line, opens and maps the input, maps
the work region, calls the checker and exits with its answer. The command below reads it as `Leap/Asm.lean` reads
the checker's files (the MANIFEST against its sha256, the file against its line of the MANIFEST, every label,
instruction and table line through Kraken's own parser, the instruction forms against the same list of allowed
instructions), in the reader's open form: the start code calls nine routines that are not in this set, the
checker's three entries and the six system calls of `checker/start/os.s`.

Declared under `ConLecheX86.Text.Start`: `code`, `rodata`, `labels`, `rodataLabels`, `fns`, `lines`,
`rodataLines`, `manifestSha`, `files`, `outside` and `fn._start`.
-/

@[expose] public section

namespace ConLecheX86.Text

asm_text_open Start from "../../checker/start/MANIFEST"
  sha256 "8bb8da42ef31ca7aaeb42386070c807f4c667a06fb66412c0b226b035ed04a1b"
  allowed "../AsmReader/allowed-instructions.tsv"
  outside ["cl_check", "cl_fold", "cl_parse", "os_exit", "os_fstat", "os_madvise", "os_mmap", "os_openat",
    "os_write"]

end ConLecheX86.Text
