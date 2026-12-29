import AsmRead
import DoppioParAsm.Kind
import DoppioParAsm.Gate
import DoppioParAsm.CounterFold
import DoppioParAsm.EntryText

/-!
# The texts of the proof are the files

The files of `checker/par/asm`, read as the release's text is read (`AsmRead/`: the MANIFEST against its sha256, every file
against its line of the MANIFEST, every line through Kraken's parser, the instruction forms against the list of allowed
ones), hold the code that the proofs here are about.
-/

namespace Doppio.Par.Text

asm_text_open Range from "../../checker/par/asm/MANIFEST"
  sha256 "b9107156a3d3c204ed6a6e8b498db346f33ad458a580d73120f8c56c36cc2096"
  allowed "../../tools/asmread/allowed-instructions.tsv"
  outside ["basis_names_ok", "cap_flush", "check_axiom", "check_defn_val", "check_opaque_val", "check_quot",
    "check_thm_val", "cl_decline", "cl_exhausted", "cl_mark", "cl_reject", "decl_stores_string", "env_facts_ok", "env_find",
    "env_install_defn", "env_install_opaque", "env_install_thm", "ib_check_ind_decl", "str_cert_pin", "str_table_ok"]

theorem kindCode_eq_text : kindCode = Range.fn.rg_decl_kind := by rfl
theorem gateCode_eq_text : GateR.code = Range.fn.rg_decl_gate := by rfl
theorem stepCode_eq_text : StepR.code = Range.fn.rg_decl_step := by rfl
theorem foldCode_eq_text : FoldR.codeR = Range.fn.rg_drv_fold := by rfl
theorem entryCode_eq_text : EntryR.code = Range.fn.rg_cl_fold := by rfl

#print axioms kindCode_eq_text
#print axioms gateCode_eq_text
#print axioms stepCode_eq_text
#print axioms foldCode_eq_text
#print axioms entryCode_eq_text

end Doppio.Par.Text
