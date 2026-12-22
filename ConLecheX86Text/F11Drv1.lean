module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Drv1 from "../text/F11Drv1/MANIFEST"
  sha256 "c5f20df953d644540d5b9907c428a29a99f0bf1b553407217bf9e793f389223d"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject", "env_find_table", "ib_alloc", "ib_block_nest_ctx", "ib_block_tables", "ib_check_block_classes", "ib_check_block_tail", "ib_check_ctors", "ib_check_inds", "ib_check_positivity", "ib_class_seeds", "ib_crec_make", "ib_is_rec", "ib_name_nodup", "ib_nest_seeds", "ib_nest_tbl", "ib_reduce_members", "lvl_zeroness", "ovl_pop_to", "ovl_push"]

end ConLecheX86.Text
