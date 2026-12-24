import ConLecheX86Text.Version26
import ConLecheX86.FlushCone.Cap16.PartBvarSweep
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Flush.Placed

open Kraken.X64

namespace ConLecheX86.F2.Cap16.BvarSweep

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Cap16.BvarSweep
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)

theorem code_eq_text_f2 : ConLecheX86.Cap16.BvarSweep.code = ConLecheX86.Text.F2.fn.cap_bvar_sweep := by rfl

variable [XHost] {I : Iface}

theorem capBvarSweep_meets_f2_at {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.cap_bvar_sweep k) (F : FlushI I) (W : BvarView I)
    (hwr : ∀ (x : LArgs I) (m : Mem 64) (Fr : SepProp),
      m ⊨ I.V x.S x.B x.s x.g ∗ Fr → I.Acc x.S x.B →
      ConLecheX86.Prove.Store.BvarAcc (W.bv x.S x.B x.s x.g)) :
    CapBvarSweepClaim F W :=
  capBvarSweep_meets_code (code_eq_text_f2 ▸ hk) F W hwr

theorem capBvarSweep_meets_f2 {ro : Program} [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro]
    (F : FlushI I) (W : BvarView I)
    (hwr : ∀ (x : LArgs I) (m : Mem 64) (Fr : SepProp),
      m ⊨ I.V x.S x.B x.s x.g ∗ Fr → I.Acc x.S x.B →
      ConLecheX86.Prove.Store.BvarAcc (W.bv x.S x.B x.s x.g)) :
    CapBvarSweepClaim F W := by
  obtain ⟨_, hk⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro)
    ConLecheX86.F2.Flush.Placed.inf_cap_bvar_sweep
  exact capBvarSweep_meets_f2_at hk F W hwr

end ConLecheX86.F2.Cap16.BvarSweep
