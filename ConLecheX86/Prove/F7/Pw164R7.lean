import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.Prove.F7.PropPwLsubSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

/-! ## The model's class step, as `rfl` equations -/

/-- `decLH` on a handle that decodes. -/
theorem decLH_run {σ : RState} {u : Handle} {l : Level} (hd : σ.store.decodeL u = some l) :
    decLH u σ = .ok (l, σ) := by
  first
  | (show (match σ.store.decodeL u with
        | some l => (.ok (l, σ) : Except Stop (Level × RState))
        | none => .error .exhausted) = .ok (l, σ)
     rw [hd])
  | (unfold decLH
     simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure,
       Except.bind, hd, StateT.pure])

/-! ## The zero-ness class as the three `PropWhen` shapes -/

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

/-! ## The substitution list of a class-2 datum -/

/-- Every level of an L_LIST that the view reads decodes (`prop_pw_lsub` asks this of its arguments). -/
theorem lsDecodes {st : Store} (hwf : st.WF) {us : Handle} {vs : List Handle}
    (hv : st.viewLs? us = some vs) : ∀ v ∈ vs, (st.decodeL v).isSome := by
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeLs_isSome_of_view hwf hv)
  obtain ⟨hs', hv', -, hll⟩ := ConLecheX86.Link.decodeLs_inv hls
  rw [hv] at hv'
  cases hv'
  have h1 := ConLecheX86.Link.decodeLList_isSome st vs
  rw [hll] at h1
  intro v hvm
  exact List.all_eq_true.mp h1.symm v hvm

/-! ## The tag of a level node -/

/-! ## Small machine facts -/

/-- `shrq $32` of a word below `2 ^ 32` is zero. -/
theorem shr32_zero {v : BitVec 64} (h : v.toNat < 2 ^ 32) : v >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-! ## The regions -/

section Regions

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000

/-- The return cell may be read and written at the hot path's stack pointer. -/
theorem ret_cell7 {lo r r' : BitVec 64} (harea : StackArea lo r) (hsp : r' = r) :
    X86WP.RdOK r' 8 ∧ X86WP.WrOK r' 8 := by
  obtain ⟨h1, h2⟩ := harea.guard (slack := 0) (by have := harea.1; omega)
  subst hsp
  constructor
  · simpa using h1
  · simpa using h2

/-- A class-2 datum is not `never`. -/
theorem isNever_of_class2 {p : PropWhen} (h : PropWhen.isClass2 p = true) : p.isNever = false := by
  match p with
  | .never => exact absurd h (by decide)
  | .ifAllZero [] => exact absurd h (by decide)
  | .ifAllZero (_ :: _) => rfl

/-- A class-2 datum is not "always zero", so `prop_pw` answers code 1 for it. -/
theorem isProp_of_class2 {p : PropWhen} (h : PropWhen.isClass2 p = true) : p.isProp = false := by
  match p with
  | .never => exact absurd h (by decide)
  | .ifAllZero [] => exact absurd h (by decide)
  | .ifAllZero (_ :: _) => rfl

/-- A const node's handle has a nonzero low half: `ConstOK` gives `0 < h < 2 ^ 32`. -/
theorem constOK_low_ne {fe : EnvV} {σ : RState} {lps : List Handle} {us h : Handle} {r : BitVec 64}
    (hh : r.toNat = h) (hc : ConstOK fe σ lps us h) : BitVec.setWidth 32 r ≠ 0#32 := by
  obtain ⟨c, ci, hpos, hlt, -⟩ := hc
  intro he
  have h0 := congrArg BitVec.toNat he
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h0
  simp only [handle_eq] at hh hpos hlt
  omega

end Regions

end ConLecheX86.Prove.F7.Pw164
