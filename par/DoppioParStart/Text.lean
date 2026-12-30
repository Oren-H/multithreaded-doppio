import AsmRead

/-!
# The start code of `doppio-par`, as Lean reads it

`checker/par/start/_start.s`, read as the release's start code is read (`Doppio/Start/Text.lean`): the MANIFEST against its
sha256, the file against its line of the MANIFEST, every label, instruction and table line through Kraken's own parser, the
instruction forms against the list of allowed ones. The code calls twelve routines that are not in this file: the checker's
`cl_parse` and `cl_fold`, the worker's `rg_cl_fold`, and the nine system calls of `checker/par/start/os.s`.
-/

namespace Doppio.Par.Text

asm_text_open Start from "../../checker/par/start/MANIFEST"
  sha256 "09691d1e5ef1d5e491c1b36466d482d9c09b52963497e585303972c5fa733a16"
  allowed "../../tools/asmread/allowed-instructions.tsv"
  outside ["cl_fold", "cl_parse", "os_clone", "os_exit", "os_madvise", "os_mmap", "os_openat", "os_prctl", "os_read",
    "os_wait4", "os_write", "rg_cl_fold"]

end Doppio.Par.Text
