module

public import AsmRead

@[expose] public section

namespace ConLecheX86.Text

asm_text_open F11G4T1 from "../text/F11G4T1/MANIFEST"
  sha256 "87dfeb63b670a43dfddac94e9cabc9853e6ca6f5d174ba5e5918d028da2da6f6"
  allowed "../tools/asmread/allowed-instructions.tsv"
  outside ["cl_exhausted", "cl_reject", "ib_alloc", "ib_class_fields_agree", "ib_inst_pis_with", "ib_nest_occ", "ib_open_pis", "ib_pi_binders", "ib_target_class_match", "ib_target_ctor_at"]

end ConLecheX86.Text
