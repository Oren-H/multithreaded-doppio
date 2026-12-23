import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP (XHost)
open_if_ns ConLecheX86.Prove.F9.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F9.Decl (DeclShape)
namespace ConLecheX86.F2.Compose.Supply.PartRecOK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply
variable [XHost] {A : ArmsIR}

theorem decodeE_of_recOKR (x : AArgsR A RecK) (h : RecOKR A x.d x.σ x.a) :
    ∀ cvF2 v hh, x.a.r = .defnDecl cvF2 v hh → ((stOR A x.σ).decodeE v).isSome := by
  intro cvF2 v hh he
  have hlive := h.2.2.2
  rw [he] at hlive
  exact hlive.2.2

end ConLecheX86.F2.Compose.Supply.PartRecOK
