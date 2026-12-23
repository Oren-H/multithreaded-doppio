import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.G7eIrrelText
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Model2.U5
import ConLecheX86.M3c.Defeq
import ConLecheX86.M3c.PropPW
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.PropIrrel

/-! ## The model -/

noncomputable def propIrrelP (pw : EnvV → Handle → RM (Option PropWhen)) :
    Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe d a b => do
    let pa ← pw fe a
    if pwCode pa = 1 then pure false
    else
      let pb ← pw fe b
      if pwCode pb = 1 then pure false
      else if pwCode pa = 2 ∧ pwCode pb = 2 then pure true
      else ConLecheX86.Model.proofIrrelHF2 fe e k d a b

theorem notPWO_eq (o : Option PropWhen) : M3c.notPWO o = decide (pwCode o = 1) := by
  cases o with
  | none => rfl
  | some pw => cases h : pw.isProp <;> simp [M3c.notPWO, pwCode, h]

theorem isPWO_eq (o : Option PropWhen) : M3c.isPWO o = decide (pwCode o = 2) := by
  cases o with
  | none => rfl
  | some pw => cases h : pw.isProp <;> simp [M3c.isPWO, pwCode, h]

open ConLecheX86.Model.M3c in
/-- **Models' `propIrrelSHF2` in the arm order (the caller's form) is the text's form over `proofPWLHF2`**: the same
`proofPWLHF2` calls (side `b`'s only when side `a`'s answer is not code 1); `notPWO` / `isPWO` of an answer are its
codes 1 / 2; the slow arm is models' `proofIrrelHF2` (other names of the same reads: `Red.view` / `viewE`,
`Red.zeroLF2` / `levelZeroHF2`, `Red.fueled` / `liftFueledH`). -/
theorem propIrrelSH_eq_P :
    (fun _ k fe d a b => M3c.propIrrelSHF2 k fe d a b : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool) =
      propIrrelP (fun fe a => M3c.proofPWLHF2 fe a) := by
  have e1 : (Red.view : Handle → RM NodeE) = viewE := by
    funext h s
    unfold Red.view Red.readS viewE
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind]
    cases s.store.viewE? h <;> rfl
  have e2 : (Red.zeroLF2 : RM Handle) = levelZeroHF2 := by
    funext s; rfl
  have e3 : (Red.fueled : Option Bool → RM Bool) = liftFueledH := by
    funext o; cases o <;> rfl
  funext e k fe d a b
  show M3c.propIrrelSHF2 k fe d a b = _
  unfold M3c.propIrrelSHF2 propIrrelP ConLecheX86.Model.proofIrrelHF2
  rw [e1, e2, e3]
  simp only [notPWO_eq, isPWO_eq, Bool.and_eq_true, decide_eq_true_eq]
  rfl

section Runs
variable {pw : EnvV → Handle → RM (Option PropWhen)} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {a b : Handle}
variable {σ σ1 σ2 σ3 : RState} {pa pb : Option PropWhen}

/-- Side `a`'s answer has code 1: `false`, and `pw b` is not run. -/
theorem pp_false1 (h1 : pw fe a σ = .ok (pa, σ1)) (hc : pwCode pa = 1) :
    propIrrelP pw e k fe d a b σ = .ok (false, σ1) := by
  unfold propIrrelP
  rw [ConLecheX86.Prove.F7.RM.bind_ok h1, if_pos hc]
  rfl

theorem pp_false2 (h1 : pw fe a σ = .ok (pa, σ1)) (hn1 : pwCode pa ≠ 1) (h2 : pw fe b σ1 = .ok (pb, σ2))
    (hc : pwCode pb = 1) : propIrrelP pw e k fe d a b σ = .ok (false, σ2) := by
  unfold propIrrelP
  rw [ConLecheX86.Prove.F7.RM.bind_ok h1, if_neg hn1, ConLecheX86.Prove.F7.RM.bind_ok h2, if_pos hc]
  rfl

theorem pp_true (h1 : pw fe a σ = .ok (pa, σ1)) (h2 : pw fe b σ1 = .ok (pb, σ2))
    (hc2 : pwCode pa = 2 ∧ pwCode pb = 2) : propIrrelP pw e k fe d a b σ = .ok (true, σ2) := by
  have hn1 : pwCode pa ≠ 1 := by rw [hc2.1]; decide
  have hn2 : pwCode pb ≠ 1 := by rw [hc2.2]; decide
  unfold propIrrelP
  rw [ConLecheX86.Prove.F7.RM.bind_ok h1, if_neg hn1, ConLecheX86.Prove.F7.RM.bind_ok h2, if_neg hn2, if_pos hc2]
  rfl

theorem pp_slow (h1 : pw fe a σ = .ok (pa, σ1)) (hn1 : pwCode pa ≠ 1) (h2 : pw fe b σ1 = .ok (pb, σ2))
    (hn2 : pwCode pb ≠ 1) (hc2 : ¬(pwCode pa = 2 ∧ pwCode pb = 2)) {v : Bool}
    (h3 : ConLecheX86.Model.proofIrrelHF2 fe e k d a b σ2 = .ok (v, σ3)) :
    propIrrelP pw e k fe d a b σ = .ok (v, σ3) := by
  unfold propIrrelP
  rw [ConLecheX86.Prove.F7.RM.bind_ok h1, if_neg hn1, ConLecheX86.Prove.F7.RM.bind_ok h2, if_neg hn2, if_neg hc2]
  exact h3

end Runs

/-! ## The machine's tests on the codes -/

theorem pwCode_lt (o : Option PropWhen) : pwCode o < 3 := by
  cases o with
  | none => decide
  | some pw => cases h : pw.isProp <;> simp [pwCode, h]

theorem lo32 {r : BitVec 64} {o : Option PropWhen} (h : r.toNat = pwCode o) :
    (BitVec.setWidth 32 r).toNat = pwCode o := by
  have := pwCode_lt o
  rw [BitVec.toNat_setWidth, h]; exact Nat.mod_eq_of_lt (by omega)

/-- `cmpl $c, %eax; je`: the code is `c`. -/
theorem code_eq {r : BitVec 64} {o : Option PropWhen} (h : r.toNat = pwCode o) (c : Nat)
    (hb : BitVec.setWidth 32 r = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) : pwCode o = c := by
  have e := congrArg BitVec.toNat hb
  rw [lo32 h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at e
  exact e

/-- `cmpl $c, %eax; jne`: the code is not `c`. -/
theorem code_ne {r : BitVec 64} {o : Option PropWhen} (h : r.toNat = pwCode o) (c : Nat)
    (hb : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) (hc : c < 2 ^ 32) : pwCode o ≠ c := by
  intro he
  have e : BitVec.setWidth 32 r = BitVec.ofNat 32 c :=
    BitVec.eq_of_toNat_eq (by rw [lo32 h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, he])
  rw [e] at hb
  simp at hb

section Machine

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

abbrev propPwF (pw : EnvV → Handle → RM (Option PropWhen)) (nd : Nat) : Contract (KArgs V HE) :=
  rmC V { regs := HE.regs, res := resPW, need := nd } (fun x fe _ => pw fe x.e) fuelTop

end Machine

section Caller

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end Caller

end ConLecheX86.F2.Prove.F7.PropIrrel
