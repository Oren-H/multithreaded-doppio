import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86Text.F2

open Kraken.X64

namespace ConLecheX86.F2.Prove.F7

open ConLecheX86.Text

theorem EtaCert.code_eq_text : EtaCert.code = Version29.fn.eta_cert := by rfl
theorem StructEtaFull.code_eq_text : StructEtaFull.code = F2.fn.struct_eta_full := by rfl
theorem StructEtaExpand.code_eq_text : StructEtaExpand.code = Version29.fn.struct_eta_expand := by rfl
theorem StructEtaCert.code_eq_text : StructEtaCert.code = F2.fn.struct_eta_cert := by rfl

end ConLecheX86.F2.Prove.F7
