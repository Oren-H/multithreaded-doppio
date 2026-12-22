module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11Gen1 from "../text/F11Gen1/MANIFEST"
  sha256 "dbd6c7cb0506b8fa003416567a3d3322b6198123c18b2ed7537d0c1c56fcd53b"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["abs_range", "ib_alloc", "ib_close_tele", "ib_family_key_checks", "ib_inst_pis_with", "ib_open_pis", "ib_target_major_nfs", "ib_target_major_of", "ib_target_pi_doms_with", "infer", "mk_app_n", "spine_fill", "spine_len", "st_mk_app", "st_mk_bvar", "st_mk_const", "st_mk_fvar", "st_mk_lam", "st_mk_llist", "st_mk_lzero", "st_mk_nanon", "st_mk_pi", "st_mk_sort"]

end ConLecheX86.Text
