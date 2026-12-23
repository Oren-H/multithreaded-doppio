import ConLecheX86.Prove.F7.IotaRecBase
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F5c.ConstAtC
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import AsmRead
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.Prove.F7.IotaRec.RC

open ConLecheX86.Prove.F7

/-! ## The model of region C -/

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat)

/-- The continuation of the level comparison's answer (`fueled`: `none` declines). -/
def contL (after : RM Bool) (o : Option Bool) : RM Bool := do
  if ← Red.fueled o then after else pure false

end Model

/-! ## Runs of the monad -/

section Runs

variable {α β : Type}

end Runs

section Leq

variable {A B : List Handle} {i : Nat} {σ σ' : RState} {after : RM Bool}

end Leq

section Pin

variable {γ : Type} {lps us A pins : List Handle} {t : Nat} {kont : List Handle → RM γ}

end Pin

/-! ## Part 2: facts of the store and the environment that region C reads (no frame) -/

section Store

/-- The elements of a level list decode (the store is well formed). -/
theorem ls_decode {st : Store} (hwf : st.WF) {h : Nat} {L : List Handle} (hv : st.viewLs? h = some L) :
    ∀ u ∈ L, (st.decodeL u).isSome := by
  have hd := ConLecheX86.Link.decodeLs_isSome_of_view hwf hv
  obtain ⟨us, hus⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hs, hv', -, hdl⟩ := ConLecheX86.Link.decodeLs_inv hus
  rw [hv] at hv'
  cases hv'
  have := ConLecheX86.Link.decodeLList_isSome st L
  rw [hdl] at this
  intro u hu
  exact List.all_eq_true.mp this.symm u hu

end Store

/-! ## A u32 load inside a word list (the text's `movl (%rax,%rbx,4)` over the arena or ENV) -/

section Load

end Load

/-! ## The environment's lists -/

section EnvLists

end EnvLists

/-! ## The model at the cuts of region C -/

section ModelC

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {cv : CValH} {mI rP : Nat} {args : Array Handle}
  {cj usj : Handle} {cnP : Nat} {rl : RecRuleH} {margs : Array Handle} {usL cmpLvls : List Handle}

/-- A run that depends on the first part's result only. -/
theorem bind_congr_run {α β : Type} {m m' : RM α} {f : α → RM β} {σ σ' : RState} (h : m σ = m' σ') :
    (m >>= f) σ = (m' >>= f) σ' := by
  show (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) = (do let p ← m' σ'; f p.1 p.2)
  rw [h]

end ModelC

/-! ## The cuts of region C -/

section CutsC

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

end CutsC

/-! ## The access facts at a cut -/

section Acc

variable [XHost]

/-- The frame's 256 bytes (the frame, the pushes, the return cell) are writable. -/
theorem frame_wr {lo r b : BitVec 64} (ha : StackArea lo r) (hb : b.toNat + 248 = r.toNat)
    (hl : lo.toNat ≤ b.toNat) : WrOK b 256 := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := b.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  omega

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : KArgs (KView.withEnv W) IRA) (t : MachineData)

end Acc

/-! ## The memory opened for the reads: the arena and the recursor's area as word lists, the rest opaque -/

section Open

variable [XHost] (W : KView)

end Open

/-! ## The frame words after a store (slots of other cuts unchanged) -/

section FrameSet

variable [XHost]

end FrameSet

/-! ## The block CC (`b14c`) -/

section CC

variable [XHost]

variable (W : KView) (K : EnvV → Nat → Bool → KnotH)

end CC

section LeqR

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- A span of the stack area is writable. -/
theorem stack_wr {lo r a : BitVec 64} {m : Nat} (ha : StackArea lo r) (hl : lo.toNat ≤ a.toNat)
    (hn : a.toNat + m ≤ r.toNat + 8) : WrOK a m := by
  obtain ⟨_, h2, hw⟩ := ha
  refine hw.within ?_
  have := a.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]
  omega

omit [XHost] in
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
theorem ob_false {v : Option Bool} {r : BitVec 64} (h : r.toNat = obCode v)
    (hb : BitVec.setWidth 32 r = 0#32) : v = some false := by
  rcases v with _ | ⟨_ | _⟩
  · exfalso; have e : r = 2#64 := BitVec.eq_of_toNat_eq (by simpa [obCode] using h); subst e; revert hb; decide
  · rfl
  · exfalso; have e : r = 1#64 := BitVec.eq_of_toNat_eq (by simpa [obCode] using h); subst e; revert hb; decide

omit [XHost] in
theorem ob_true {v : Option Bool} {r : BitVec 64} (h : r.toNat = obCode v)
    (hb2 : (BitVec.setWidth 32 r == 2#32) = false) (hb : (BitVec.setWidth 32 r == 0#32) = false) :
    v = some true := by
  rcases v with _ | ⟨_ | _⟩
  · exfalso; have e : r = 2#64 := BitVec.eq_of_toNat_eq (by simpa [obCode] using h); subst e; revert hb2; decide
  · exfalso; have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa [obCode] using h); subst e; revert hb; decide
  · rfl

omit [XHost] in
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := hpick_region_of_pts32 (Q := (a ↦₃₂ v) ∗ emp) (F := emp) (SepProp.entails_refl _)
  rw [sepConj_emp, sepConj_emp] at h
  exact h

omit [XHost] in
/-- u32 cells give their bytes. -/
theorem words32_region (a : BitVec 64) (cs : List (BitVec 32)) (h : 4 * cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a cs ⊢ memRegion a (4 * cs.length) := by
  induction cs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons w cs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons, show 4 * (cs.length + 1) = 4 + 4 * cs.length by omega,
      memRegion_split a 4 (4 * cs.length) (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (pts32_region a w) (ih (a + 4#64) (by simp only [List.length_cons] at h; omega))

omit [XHost] in
/-- `andq $-8`: the multiple of 8 at or below. -/
theorem mask8 (a : BitVec 64) : (a &&& 18446744073709551608#64).toNat = 8 * (a.toNat / 8) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551608#64).toNat = 18446744073709551608 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551608) % 2 ^ 3 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551608) / 2 ^ 3 = a.toNat / 8 := by
    rw [Nat.and_div_two_pow, show (18446744073709551608 : Nat) / 2 ^ 3 = 2 ^ 61 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; omega
  omega

omit [XHost] in
/-- `andq $-16`: the multiple of 16 at or below. -/
theorem mask16 (a : BitVec 64) : (a &&& 18446744073709551600#64).toNat = 16 * (a.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551600#64).toNat = 18446744073709551600 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551600) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551600) / 2 ^ 4 = a.toNat / 16 := by
    rw [Nat.and_div_two_pow, show (18446744073709551600 : Nat) / 2 ^ 4 = 2 ^ 60 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; omega
  omega

omit [XHost] in
theorem region_cat {a c : BitVec 64} {i j : Nat} (hc : a + BitVec.ofNat 64 i = c) (hij : i + j ≤ 2 ^ 64) :
    memRegion a (i + j) = memRegion a i ∗ memRegion c j := by
  rw [← hc, memRegion_split a i j hij]

omit [XHost] in
/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

omit [XHost] in
theorem exitS_exP {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P : SepProp} {α : Type}
    {φ : α → Prop} {Q : α → SepProp} (hent : P ⊢ ∃∗ y, ⌜φ y⌝ ∗ Q y)
    (h : ∀ y, φ y → ExitS E a s (SepProp.Satisfies (Q y))) : ExitS E a s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hP, hk⟩ := hm
  obtain ⟨y, hy⟩ := hent hh hP
  dsimp only at hy
  rw [pure_sepConj] at hy
  exact h y hy.1 m ⟨hh, hy.2, hk⟩

end LeqR

end ConLecheX86.Prove.F7.IotaRec.RC
