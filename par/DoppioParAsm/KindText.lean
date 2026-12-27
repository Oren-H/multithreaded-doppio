import AsmRead
import DoppioParAsm.Kind

/-!
# The text of the proof is the file

`checker/par/asm/decl_kind.s`, read as the release's text is read (`AsmRead/`: the MANIFEST against its sha256, the file
against its line of the MANIFEST, every line through Kraken's parser, the instruction forms against the list of allowed
ones), is the code that `DoppioParAsm.Kind` is about.
-/

namespace Doppio.Par.Text

asm_text_open DeclKind from "../../checker/par/asm/decl_kind.MANIFEST"
  sha256 "2fe2812c6df3ed9ff84ef8496b023a71a2ce7306229f3f092f0c7a513cfcfcce"
  allowed "../../tools/asmread/allowed-instructions.tsv"
  outside ["check_axiom", "check_defn_val", "check_opaque_val", "check_quot", "check_thm_val", "cl_exhausted",
    "env_install_defn", "env_install_opaque", "env_install_thm", "ib_check_ind_decl"]

theorem kindCode_eq_text : kindCode = DeclKind.fn.decl_kind := by rfl

#print axioms kindCode_eq_text

end Doppio.Par.Text
