import ConLecheX86.F2.Prove.Head.RegRecrHotBase
import ConLecheX86.F2.Prove.Head.DefnX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}

/-- **The walk's note does not see the table.** -/
def HotNote (hs : W.Stk) (wm : WMem (KView.withEnv W)) : Prop :=
  ∀ (k : (KView.withEnv W).Kept) ws, wm.gen (hs.setHot k ws) = wm.gen k ∧ wm.walk (hs.setHot k ws) = wm.walk k

/-! ## The word as the text reaches it, from the state's end and the place -/

/-! ## The word's halves -/

/-! ## The hit's ways out -/

omit [XHost] in
theorem rcHit_none {P : WmP} {s : MS} {r : RcA} {σ σ1 : RState} {p : Handle} (h : rHotHit P s (r.mI + 1) p σ = .ok (none, σ1)) :
    rcHit P s r p σ = rcBack P s r σ1 := by
  unfold rcHit
  rw [runBind h]

end

end ConLecheX86.F2.Prove.Head
