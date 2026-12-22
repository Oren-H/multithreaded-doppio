module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F9Decl2 from "../text/F9Decl2/MANIFEST"
  sha256 "973fff3d3ebf02aaa7fa01d2725ef06cd9436bd1422479fad129eb76e3ebbeb3"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["check_axiom", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "cl_exhausted", "ib_check_ind_decl"]

end ConLecheX86.Text
