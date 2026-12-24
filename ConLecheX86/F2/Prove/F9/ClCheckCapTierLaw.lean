import ConLecheX86.F2.Prove.F9.ClCheckCapTiers
import ConLecheX86.F2.Flush.Tiers2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Flush.Tiers (reads outWords outWords_full)
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Top (FrontGhost FrontOut)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.ClCheckCap (exG frontPure FrontOutT)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

structure TierLaw (I : Iface) (TI : ConLecheX86.F2.Prove.F9.ClCheckCap.TierI I) (tier : I.P.St → I.P.St)
    (Ok : I.P.St → Prop) (Lv : I.P.St → I.G → I.P.Rec → Prop)
    (Xt : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp) where
  GtR : BitVec 64 → BitVec 64 → I.P.St → I.G → I.G → Prop
  Fp : I.P.St → I.G → Prop
  v_out : ∀ S B σ g, (∃ b pb rs, I.P.front b pb = .ok (σ, rs)) → Fp σ g →
    ((TI.tw S B σ g).small = 0 ∨ ConLecheX86.F2.Flush.Tiers.scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A) →
    ((reads S (TI.tw S B σ g) ∗ cellsAt S (outWords (TI.tw S B σ g))) ∗ TI.VT S B σ g) ∗ Xt S B σ g ⊢
      ∃∗ g', ⌜GtR S B σ g g'⌝ ∗ I.V S B (tier σ) g'
  ok : ∀ S B σ g g', GtR S B σ g g' → Ok σ
  live : ∀ S B σ g g' rs r, GtR S B σ g g' → (∃ b pb, I.P.front b pb = .ok (σ, rs)) →
    ((TI.tw S B σ g).small = 0 ∨ ConLecheX86.F2.Flush.Tiers.scrBase (TI.tw S B σ g).P ≤ (TI.tw S B σ g).A) →
    r ∈ rs → I.Live σ g r → Lv (tier σ) g' r
  own : ∀ S B σ g g' rs r, GtR S B σ g g' → (∃ b pb, I.P.front b pb = .ok (σ, rs)) → r ∈ rs → I.Live σ g r → I.Own σ r → I.Own (tier σ) r := by
    intros; exact True.intro
  lo : ∀ S B σ g g' lo, GtR S B σ g g' → I.LoOK g lo → I.LoOK g' lo

end ConLecheX86.F2.Prove.F9.ClCheckCap
