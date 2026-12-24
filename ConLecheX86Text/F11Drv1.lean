module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Drv1 from "../text/F11Drv1/MANIFEST"
  sha256 "6c605f4e5ccef214db8e170ca31f2c33ac19e8705d44443c7fc8fc22857331ea"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_reject", "env_find_table", "ib_alloc", "ib_block_nest_ctx", "ib_check_block_classes", "ib_check_ctors", "ib_check_inds", "ib_check_positivity", "ib_class_seeds", "ib_nest_seeds", "ib_nest_tbl", "lvl_zeroness"]

end ConLecheX86.Text
