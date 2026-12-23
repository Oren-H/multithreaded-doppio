import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR RecOKR stOR)
namespace ConLecheX86.F2.Compose.Values.PartRecFacts
variable [XHost]
theorem valE_of_recOKR (A : ArmsIR) :
    ∀ (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : DS A.C) (k : Nat) (cv : CValH) (v : Handle),
      RecOKR A d σ ⟨k, .opaqueDecl cv v⟩ → ((stOR A σ).decodeE v).isSome :=
  fun _ _ _ _ _ h => h.2.2.2.2.2

end ConLecheX86.F2.Compose.Values.PartRecFacts
