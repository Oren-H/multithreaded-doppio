import ConLecheX86.Prove.F7.Pw164Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

/-! ## The tag byte, in the form `cmpb $c, 0(%r15,%r_,8)` leaves it -/

/-! ## Glue between the model's continuations -/

/-- The unwrap at the fuel the text writes (`movl $4, %r11d`): a head that is not a const gives the term
back. -/
theorem uw4_nconst {σ : RState} {fe : EnvV} {e hd : Handle} {v : NodeE}
    (ha : Red.appFnS σ.store e = some hd) (hv : σ.store.viewE? hd = some v)
    (hc : ∀ c us, v ≠ .const c us) : unwrapIdDefsH fe 4 e σ = .ok (e, σ) :=
  uw_nconst (f := 3) ha hv hc

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000

namespace R5L

set_option linter.unusedSectionVars false

/-- `decLH` on a handle that decodes. -/
theorem decLH_run {σ : RState} {u : Handle} {l : Level} (hd : σ.store.decodeL u = some l) :
    decLH u σ = .ok (l, σ) := by
  first
  | (show (match σ.store.decodeL u with
        | some lv => fun s => (Except.ok (lv, s) : Except Stop (Level × RState))
        | none => fun _ => .error .exhausted) σ = .ok (l, σ)
     rw [hd])
  | (show (match σ.store.decodeL u with
        | some lv => (pure lv : RM Level)
        | none => throw .exhausted) σ = .ok (l, σ)
     rw [hd])

/-- The three classes of a `PropWhen` (`lvl_zeroness`'s answer): `never`, `ifAllZero []`, class 2. -/
theorem zcode_cases (p : PropWhen) :
    (ConLecheX86.Prove.Lvl.Zeroness.zcode p = 0 ∧ p = .never) ∨
    (ConLecheX86.Prove.Lvl.Zeroness.zcode p = 1 ∧ p = .ifAllZero []) ∨
    (ConLecheX86.Prove.Lvl.Zeroness.zcode p = 2 ∧ PropWhen.isClass2 p = true) := by
  match p with
  | .never => exact Or.inl ⟨rfl, rfl⟩
  | .ifAllZero [] => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | .ifAllZero (_ :: _) => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The same for a level's class (`zclass l = zcode (zeronessOf l)`, by definition). -/
theorem zclass_cases (l : Level) :
    (ConLecheX86.Prove.Lvl.Zeroness.zclass l = 0 ∧ Level.zeronessOf l = .never) ∨
    (ConLecheX86.Prove.Lvl.Zeroness.zclass l = 1 ∧ Level.zeronessOf l = .ifAllZero []) ∨
    (ConLecheX86.Prove.Lvl.Zeroness.zclass l = 2 ∧ PropWhen.isClass2 (Level.zeronessOf l) = true) :=
  zcode_cases (Level.zeronessOf l)

theorem isClass2_never : PropWhen.isClass2 .never = false := rfl
theorem isClass2_nil : PropWhen.isClass2 (.ifAllZero []) = false := rfl
theorem isNever_nil : (PropWhen.ifAllZero []).isNever = false := rfl
theorem isProp_nil : (PropWhen.ifAllZero []).isProp = true := rfl

/-- The tag byte of the level node a handle decodes through. -/
def ltag : Level → Nat
  | .zero => 16 | .succ _ => 17 | .max .. => 18 | .imax .. => 19 | .param _ => 20

theorem zeroness_of_tag16 {l : Level} (h : ltag l = 16) : Level.zeronessOf l = .ifAllZero [] := by
  cases l <;> first | rfl | (exfalso; simp only [ltag] at h; lia)

theorem zeroness_of_tag17 {l : Level} (h : ltag l = 17) : Level.zeronessOf l = .never := by
  cases l <;> first | rfl | (exfalso; simp only [ltag] at h; lia)

theorem class2_of_tag20 {l : Level} (h : ltag l = 20) :
    PropWhen.isClass2 (Level.zeronessOf l) = true := by
  cases l <;> first | rfl | (exfalso; simp only [ltag] at h; lia)

/-- A byte widened to 32 bits: its number. -/
theorem sw32_toNat (v : BitVec 8) : (BitVec.setWidth 32 v).toNat = v.toNat := by
  have := v.isLt
  simp only [BitVec.toNat_setWidth]
  lia

/-- **`lvl_zeroness`'s answer as the two tests read it**: the class is `0`, `1` or `2`, so the low 32 bits
of `rax` are the class itself. -/
theorem zlow (l : Level) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l))
      = BitVec.ofNat 32 (ConLecheX86.Prove.Lvl.Zeroness.zclass l) := by
  rcases zclass_cases l with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl

theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    lia
  rw [e4]

/-- **The three pushed words out of the stack area**, in the spelling the stepper uses: it folds the three
offsets, so the cells come back at `r - 8#64`, `r - 16#64` and `r - 24#64`, and `xsep` does not cancel those
against the iterated `r - 8#64 - 8#64 - 8#64` that three `peel8`s leave. -/
theorem peel24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have e8 : (r - 8#64).toNat = r.toNat - 8 := rsp_sub8_toNat _ (by lia)
  have e16 : (r - 8#64 - 8#64).toNat = r.toNat - 16 := by
    rw [rsp_sub8_toNat _ (by rw [e8]; lia), e8]
    lia
  rw [peel8 (show lo.toNat + 8 ≤ r.toNat by lia),
    peel8 (show lo.toNat + 8 ≤ (r - 8#64).toNat by rw [e8]; lia),
    peel8 (show lo.toNat + 8 ≤ (r - 8#64 - 8#64).toNat by rw [e16]; lia),
    show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

end R5L

end ConLecheX86.Prove.F7.Pw164
