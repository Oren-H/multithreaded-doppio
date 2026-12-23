import ConLecheX86.F2.Flush.PromoteStmt
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F9.FlushIface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC)
open ConLecheX86.F2.Flush.Promote (PromoArgs2 capPromoteC2 CapPromoteMeets2)

namespace ConLecheX86.F2.Prove.Cap16.Part119

variable [XHost]

theorem meets_of_pre_sepExists' {α γ : Type} {d : Nat} {entry : Int64} {c : Contract α}
    (P : γ → α → MachineData → SepProp) (hpre : ∀ x t, c.pre x t = ∃∗ w, P w x t)
    (h : ∀ w : γ, ({ c with pre := P w } : Contract α).Meets d entry) : c.Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨a, b, hu, hd, ha, b1, b2, hu2, hd2, hb1, hh, hsep, hk⟩ := hm
  rw [hpre, sepExists_sepConj] at hsep
  obtain ⟨w, hw⟩ := hsep
  exact h w x R ra t ⟨hal, hdf, ⟨a, b, hu, hd, ha, b1, b2, hu2, hd2, hb1, hh, hw, hk⟩⟩ hargs hacc hstk

/-- **What an instantiation supplies** so that `capPromoteC` gives `Callees.promote`, with the stage view's
existential exposed: `Q.M2 ⊢ ∃∗ w, P2 .. w`, and the ghost `gh`, the frame `fr` and the four conditions of
`Contract.Meets.refine` at each witness `w`. -/
structure BridgeW (V : Tables2) (I : Iface) (F : FlushI I) (Q : Parts I F) (γ : Type) where
  /-- The stage view before the part, at a witness of its existential. -/
  P2 : BitVec 64 → BitVec 64 → ConLecheX86.Prove.F1.Decl.DeclImg → I.P.St → I.G → γ → SepProp
  /-- The stage view is the existential over `P2`. -/
  m2 : ∀ S B d s g, Q.M2 S B d s g ⊢ ∃∗ w, P2 S B d s g w
  gh : LArgs I → MachineData → γ → PromoArgs2 V
  /-- The part of the view that `capPromoteC`'s cells do not name. -/
  fr : LArgs I → MachineData → γ → SepProp
  /-- The view at the witness, with the stack, splits into the part's cells and the frame. -/
  pre_split : ∀ y t w, (partC I Q.M2 Q.M3 Q.promote).args y t →
    P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t ⊢
      (capPromoteC2 V).pre (gh y t w) t ∗ fr y t w
  args_ok : ∀ y t w (m : Mem 64) (R : SepProp),
    m ⊨ (P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t) ∗ R →
    (partC I Q.M2 Q.M3 Q.promote).args y t → (partC I Q.M2 Q.M3 Q.promote).acc y t →
    (capPromoteC2 V).args (gh y t w) t
  acc_ok : ∀ y t w (m : Mem 64) (R : SepProp),
    m ⊨ (P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t) ∗ R →
    (partC I Q.M2 Q.M3 Q.promote).args y t → (partC I Q.M2 Q.M3 Q.promote).acc y t →
    (capPromoteC2 V).acc (gh y t w) t
  post_ok : ∀ y t w (m : Mem 64) (R : SepProp),
    m ⊨ (P2 y.S y.B y.d y.s y.g w ∗ ConLecheX86.Prove.F9.Decl.StackCells y.lo t) ∗ R →
    (partC I Q.M2 Q.M3 Q.promote).args y t →
    ∀ s, (capPromoteC2 V).post (gh y t w) t s ∗ fr y t w ⊢ (partC I Q.M2 Q.M3 Q.promote).post y t s

end ConLecheX86.F2.Prove.Cap16.Part119
