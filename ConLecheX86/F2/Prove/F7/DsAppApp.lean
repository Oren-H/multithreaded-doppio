import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.SpineWalk
import ConLecheX86.F2.Prove.F7.DsRoom
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.SpineWalkR
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2 tag_app_iff)

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

namespace DsAppApp

/-! ## The scratch slot as a 32-bit cell -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- An eight-byte cell as a 32-bit cell and four opaque bytes. -/
theorem cell8_split32 (a w : BitVec 64) :
    (a ↦₆₄ w) ⊢ ∃∗ v : BitVec 32, ((a ↦₃₂ v) ∗ memRegion (a + 4#64) 4) := by
  refine entails_trans (pointsTo64_memRegion a w) ?_
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split a 4 4 (by decide)]
  refine entails_trans (sepConj_mono_left (memRegion_four a)) ?_
  rw [sepExists_sepConj]
  exact entails_refl _

/-- And back. -/
theorem cell8_join32 (a : BitVec 64) (v : BitVec 32) :
    ((a ↦₃₂ v) ∗ memRegion (a + 4#64) 4) ⊢ ∃∗ w : BitVec 64, a ↦₆₄ w := by
  rw [← memRegion_eight, show (8 : Nat) = 4 + 4 from rfl, memRegion_split a 4 4 (by decide)]
  exact sepConj_mono_left (pts32_region a v)

/-! ## The spine readers -/

section Readers

open ConLecheX86.F2.Prove.F5.Spine (appArgsAccS_app appArgsAccS_other appFnS_app appFnS_other
  numArgsS_app numArgsS_other app_kids tag_app_iff)

omit [XHost] in
theorem viewE_run {h : Handle} {σ : RState} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := by
  unfold viewE
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]
  rw [hv]
  rfl

omit [XHost] in
theorem readS_run {α : Type} {f : Store → Option α} {σ : RState} {a : α} (hf : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  unfold Red.readS
  dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]
  rw [hf]
  rfl

omit [XHost] in
theorem appArgs_run {h : Handle} {σ : RState} {as : List Handle}
    (hf : Red.appArgsAccS σ.store h [] = some as) : Red.appArgs h σ = .ok (as, σ) := readS_run hf

omit [XHost] in
theorem appFn_run {h : Handle} {σ : RState} {f : Handle} (hf : Red.appFnS σ.store h = some f) :
    Red.appFn h σ = .ok (f, σ) := readS_run hf

omit [XHost] in
/-- The argument list of a spine exists wherever its count does. -/
theorem appArgs_of_numArgs {st : Store} :
    ∀ (h : Handle) (n : Nat) (acc : List Handle) {kk : Nat},
      Red.numArgsS st h n = some kk → ∃ as, Red.appArgsAccS st h acc = some as := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n acc kk hk
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [numArgsS_app hv hfh] at hk
          obtain ⟨as, has⟩ := ih f hfh (n + 1) (a :: acc) hk
          exact ⟨as, by rw [appArgsAccS_app hv hfh]; exact has⟩
        · rw [Red.numArgsS, hv] at hk; simp only [hfh, ite_false] at hk; cases hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        exact ⟨acc, appArgsAccS_other hv hna acc⟩

omit [XHost] in
/-- The count is the length of the argument list. -/
theorem len_eq_numArgs {st : Store} :
    ∀ (h : Handle) (n : Nat) (acc : List Handle) {kk : Nat} {as : List Handle},
      Red.numArgsS st h n = some kk → Red.appArgsAccS st h acc = some as →
      as.length + n = kk + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n acc kk as hk ha
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [numArgsS_app hv hfh] at hk
          rw [appArgsAccS_app hv hfh] at ha
          have := ih f hfh (n + 1) (a :: acc) hk ha
          simp only [List.length_cons] at this
          lia
        · rw [Red.numArgsS, hv] at hk; simp only [hfh, ite_false] at hk; cases hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [numArgsS_other hv hna] at hk
        rw [appArgsAccS_other hv hna] at ha
        cases hk; cases ha
        lia

omit [XHost] in
/-- **The argument list does not change when the store only grows**: the readers are pure reads. This is what
lets the code fill the buffers AFTER the heads' `defeq`, although the model reads both argument lists before
it. -/
theorem appArgsAccS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) (acc : List Handle) {as : List Handle},
      Red.appArgsAccS st h acc = some as → Red.appArgsAccS st' h acc = some as := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc as hf
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [appArgsAccS_app hv hfh] at hf
          rw [appArgsAccS_app (hx.viewE? hv) hfh]
          exact ih f hfh (a :: acc) hf
        · rw [Red.appArgsAccS, hv] at hf; simp only [hfh, ite_false] at hf; cases hf
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [appArgsAccS_other hv hna] at hf
        rw [appArgsAccS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
/-- The same for the count. -/
theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) (n : Nat) {kk : Nat},
      Red.numArgsS st h n = some kk → Red.numArgsS st' h n = some kk := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n kk hf
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [numArgsS_app hv hfh] at hf
          rw [numArgsS_app (hx.viewE? hv) hfh]
          exact ih f hfh (n + 1) hf
        · rw [Red.numArgsS, hv] at hf; simp only [hfh, ite_false] at hf; cases hf
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [numArgsS_other hv hna] at hf
        rw [numArgsS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
/-- The same for the head. -/
theorem appFnS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ (h : Handle) {f : Handle}, Red.appFnS st h = some f → Red.appFnS st' h = some f := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro f hf
    cases hv : st.viewE? h with
    | none => rw [Red.appFnS, hv] at hf; cases hf
    | some v =>
      by_cases hav : ∃ g a, v = .app g a
      · obtain ⟨g, a, rfl⟩ := hav
        by_cases hgh : g < h
        · rw [appFnS_app hv hgh] at hf
          rw [appFnS_app (hx.viewE? hv) hgh]
          exact ih g hgh hf
        · rw [Red.appFnS, hv] at hf; simp only [hgh, ite_false] at hf; cases hf
      · have hna : ∀ g a, v ≠ .app g a := fun g a he => hav ⟨g, a, he⟩
        rw [appFnS_other hv hna] at hf
        rw [appFnS_other (hx.viewE? hv) hna]
        exact hf

omit [XHost] in
theorem numArgs_le {st : Store} :
    ∀ (h : Handle) (n : Nat) {kk : Nat}, Red.numArgsS st h n = some kk → kk ≤ n + h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n kk hk
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hfh : f < h
        · rw [numArgsS_app hv hfh] at hk
          have hfh3 : f + 1 ≤ h := hfh
          have hle : kk ≤ n + 1 + f := ih f hfh (n + 1) hk
          have e : n + 1 + f = n + (f + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 f]
          rw [e] at hle
          exact Nat.le_trans hle (Nat.add_le_add_left hfh3 n)
        · rw [Red.numArgsS, hv] at hk; simp only [hfh, ite_false] at hk; cases hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [numArgsS_other hv hna] at hk
        cases hk
        lia

end Readers

/-! ## The model's run on the `app`/`app` arm -/

/-- The tail of arm 7 after the heads' `defeq` has answered `true`. -/
noncomputable def tlList (e : Bool) (kn : KnotH) (fe : EnvV) (d : Nat) (a b : Handle)
    (as₁ as₂ : List Handle) : RM Bool := do
  if ← defEqListH fe e kn d as₁ as₂ then pure true else M3c.stuckIrrelHF2 e kn fe d a b

omit [XHost] in
/-- **Arm 7 of `defeqStuckH`**, down to the heads' `defeq`. -/
theorem m_arm7 (e : Bool) (kn : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) (σ : RState)
    {f1 y1 f2 y2 : Handle} {as₁ as₂ : List Handle} {h₁ h₂ : Handle}
    (hva : σ.store.viewE? a = some (.app f1 y1)) (hvb : σ.store.viewE? b = some (.app f2 y2))
    (ha1 : Red.appArgsAccS σ.store a [] = some as₁)
    (ha2 : Red.appArgsAccS σ.store b [] = some as₂)
    (hlen : as₁.length = as₂.length)
    (hf1 : Red.appFnS σ.store a = some h₁) (hf2 : Red.appFnS σ.store b = some h₂) :
    M3c.defeqStuckHF2 e kn fe d a b σ =
      (do if ← kn.defeq d h₁ h₂ then tlList e kn fe d a b as₁ as₂
          else M3c.stuckIrrelHF2 e kn fe d a b) σ := by
  rw [M3c.defeqStuckHF2]
  rw [RM.bind_ok (viewE_run hva)]
  try dsimp only
  rw [RM.bind_ok (viewE_run hvb)]
  try dsimp only
  rw [RM.bind_ok (appArgs_run ha1)]
  try dsimp only
  rw [RM.bind_ok (appArgs_run ha2)]
  try dsimp only
  rw [if_pos hlen]
  rw [RM.bind_ok (appFn_run hf1)]
  try dsimp only
  rw [RM.bind_ok (appFn_run hf2)]
  rfl

omit [XHost] in
/-- **Arm 7 with spines of different lengths**: straight to `stuckIrrel`. -/
theorem m_arm7_ne (e : Bool) (kn : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) (σ : RState)
    {f1 y1 f2 y2 : Handle} {as₁ as₂ : List Handle}
    (hva : σ.store.viewE? a = some (.app f1 y1)) (hvb : σ.store.viewE? b = some (.app f2 y2))
    (ha1 : Red.appArgsAccS σ.store a [] = some as₁)
    (ha2 : Red.appArgsAccS σ.store b [] = some as₂)
    (hlen : as₁.length ≠ as₂.length) :
    M3c.defeqStuckHF2 e kn fe d a b σ = M3c.stuckIrrelHF2 e kn fe d a b σ := by
  rw [M3c.defeqStuckHF2]
  rw [RM.bind_ok (viewE_run hva)]
  try dsimp only
  rw [RM.bind_ok (viewE_run hvb)]
  try dsimp only
  rw [RM.bind_ok (appArgs_run ha1)]
  try dsimp only
  rw [RM.bind_ok (appArgs_run ha2)]
  try dsimp only
  rw [if_neg hlen]

omit [XHost] in
/-- The tail when the comparison of the two argument lists answers `true`. -/
theorem m_tl_true {e : Bool} {kn : KnotH} {fe : EnvV} {d : Nat} {a b : Handle}
    {as₁ as₂ : List Handle} {σ σ' : RState}
    (h : defEqListH fe e kn d as₁ as₂ σ = .ok (true, σ')) :
    tlList e kn fe d a b as₁ as₂ σ = .ok (true, σ') := by
  rw [tlList, RM.bind_ok h]
  rfl

omit [XHost] in
/-- The tail when the comparison of the two argument lists answers `false`: `stuck_irrel` on the state it reached. -/
theorem m_tl_false {e : Bool} {kn : KnotH} {fe : EnvV} {d : Nat} {a b : Handle}
    {as₁ as₂ : List Handle} {σ σ' : RState}
    (h : defEqListH fe e kn d as₁ as₂ σ = .ok (false, σ')) :
    tlList e kn fe d a b as₁ as₂ σ = M3c.stuckIrrelHF2 e kn fe d a b σ' := by
  rw [tlList, RM.bind_ok h]
  rfl

omit [XHost] in
/-- `(y & -16).toNat = 16 * (y.toNat / 16)`: what `andq $-16, %rcx` computes. -/
theorem and_m16_toNat (y : BitVec 64) :
    (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

omit [XHost] in
theorem spine_bnd {ln hh : Nat} (h1 : ln ≤ hh) (h2 : hh < 2 ^ 32) : 8 * ln + 15 < 2 ^ 64 := by lia

omit [XHost] in
/-- What `leaq 15(,%r13,8), %rcx` computes. -/
theorem mul8_add15_toNat {r : BitVec 64} {ln : Nat} (hr : r.toNat = ln) (hb : 8 * ln + 15 < 2 ^ 64) :
    (r * 8#64 + 15#64).toNat = 8 * ln + 15 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  lia

/-! ## The frame with the scratch slot split -/

/-- `DsMem` with the scratch slot as a 32-bit cell and four opaque bytes: the form `b6` steps in
(`movl %edx, (%rsp)` writes 32 bits, `movl (%rsp), %edi` reads them back). -/
def DsMem32 (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (v : BitVec 32) : SepProp :=
  ((sp ↦₃₂ v) ∗ memRegion (sp + 4#64) 4) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (sp.toNat - x.lo.toNat)) ∗ R

theorem dsMem_split (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (w0 : BitVec 64) :
    DsMem V x R ra t sp xi φ w0 ⊢ ∃∗ v : BitVec 32, DsMem32 V x R ra t sp xi φ v := by
  simp only [DsMem, DsMem32]
  refine entails_trans (sepConj_mono_left (cell8_split32 sp w0)) ?_
  rw [sepExists_sepConj]
  exact entails_refl _

theorem dsMem_join (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (v : BitVec 32) :
    DsMem32 V x R ra t sp xi φ v ⊢ ∃∗ w : BitVec 64, DsMem V x R ra t sp xi φ w := by
  simp only [DsMem, DsMem32]
  refine entails_trans (sepConj_mono_left (cell8_join32 sp v)) ?_
  rw [sepExists_sepConj]
  exact entails_refl _

/-- The cut table's memory from the stepped form: the scratch slot is eight bytes again. -/
theorem dsMem_join_sat {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData}
    {sp : BitVec 64} {xi : KImg V} {φ : Nat} {v : BitVec 32} {m : DataMem}
    (hm : SepProp.Satisfies (DsMem32 V x R ra t sp xi φ v) m) :
    ∃ w, SepProp.Satisfies (DsMem V x R ra t sp xi φ w) m := by
  obtain ⟨hh, ⟨w, hw⟩, hkm⟩ := SepProp.Satisfies.mono (dsMem_join V x R ra t sp xi φ v) hm
  exact ⟨w, hh, hw, hkm⟩

def DsMemC (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (v u : BitVec 32) : SepProp :=
  ((sp ↦₃₂ v) ∗ ((sp + 4#64) ↦₃₂ u)) ∗
    ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (sp.toNat - x.lo.toNat)) ∗ R

theorem dsMemC_split_sat {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData}
    {sp : BitVec 64} {xi : KImg V} {φ : Nat} {v : BitVec 32} {m : DataMem}
    (hm : SepProp.Satisfies (DsMem32 V x R ra t sp xi φ v) m) :
    ∃ u, SepProp.Satisfies (DsMemC V x R ra t sp xi φ v u) m := by
  have h : DsMem32 V x R ra t sp xi φ v ⊢ ∃∗ u : BitVec 32, DsMemC V x R ra t sp xi φ v u := by
    simp only [DsMem32, DsMemC]
    refine entails_trans (sepConj_mono_left (sepConj_mono_right (memRegion_four (sp + 4#64)))) ?_
    rw [sepConj_sepExists, sepExists_sepConj]
    exact entails_refl _
  obtain ⟨hh, ⟨u, hu⟩, hkm⟩ := SepProp.Satisfies.mono h hm
  exact ⟨u, hh, hu, hkm⟩

theorem dsMemC_join_sat {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t : MachineData}
    {sp : BitVec 64} {xi : KImg V} {φ : Nat} {v u : BitVec 32} {m : DataMem}
    (hm : SepProp.Satisfies (DsMemC V x R ra t sp xi φ v u) m) :
    ∃ w, SepProp.Satisfies (DsMem V x R ra t sp xi φ w) m := by
  refine dsMem_join_sat V (v := v) (SepProp.Satisfies.mono ?_ hm)
  simp only [DsMem32, DsMemC]
  exact sepConj_mono_left (sepConj_mono_right (pts32_region _ u))

/-- Weakening the assertion of a `wpS` goal. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

end DsAppApp

open DsAppApp

open ConLecheX86.F2.Prove.F7.SpineWalk (endCode) in
open ConLecheX86.F2.Prove.F7.SpineWalk.InDi in
/-- The loop of `spine_len` inline on the first node (`defeq_stuck__aa_sl`), with its end label, inside `code`. -/
theorem aa_sl_at {k : Nat} (hk : XInfixAt code k) :
    ∃ k', XInfixAt (walkK "defeq_stuck__aa_sl" "defeq_stuck__aa_sl_one" "defeq_stuck__aa_k" .r13) k' := by
  have e : code = (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ b6o ++ b6p ++ b6) ++
      (walkCode "defeq_stuck__aa_sl" "defeq_stuck__aa_sl_one" .r13 ++ (endCode "defeq_stuck__aa_k" ++ b6k.tail)) ++
      (b6b ++ b6m ++ b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j ++ b8 ++ b9 ++ b10 ++ b10o ++ b11 ++ b12) := by
    simp only [code, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, walkK_of hk.append_left.append_right⟩

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The first loop's odd exit `defeq_stuck__aa_sl_one` inside `code`. -/
theorem aa_one_at {k : Nat} (hk : XInfixAt code k) :
    ∃ k', XInfixAt (oneCode "defeq_stuck__aa_sl_one" "defeq_stuck__aa_k" .r13) k' := by
  have e : code = (b0 ++ b1 ++ b4 ++ b4a ++ b5) ++ oneCode "defeq_stuck__aa_sl_one" "defeq_stuck__aa_k" .r13 ++
      (b6p ++ b6 ++ b6a ++ b6k ++ b6b ++ b6m ++ b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j ++ b8 ++ b9 ++ b10 ++ b10o ++ b11 ++ b12) := by
    simp only [code, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, hk.append_left.append_right⟩

open ConLecheX86.F2.Prove.F7.SpineWalk (endCode) in
open ConLecheX86.F2.Prove.F7.SpineWalk.InSi in
/-- The loop of `spine_len` inline on the second node (`defeq_stuck__ab_sl`), with its end label, inside `code`. -/
theorem ab_sl_at {k : Nat} (hk : XInfixAt code k) :
    ∃ k', XInfixAt (walkK "defeq_stuck__ab_sl" "defeq_stuck__ab_sl_one" "defeq_stuck__ab_k" .rax) k' := by
  have e : code = (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ b6o ++ b6p ++ b6 ++ b6a ++ b6k) ++
      (walkCode "defeq_stuck__ab_sl" "defeq_stuck__ab_sl_one" .rax ++ (endCode "defeq_stuck__ab_k" ++ b6m.tail)) ++
      (b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j ++ b8 ++ b9 ++ b10 ++ b10o ++ b11 ++ b12) := by
    simp only [code, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, walkK_of hk.append_left.append_right⟩

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The second loop's odd exit `defeq_stuck__ab_sl_one` inside `code`. -/
theorem ab_one_at {k : Nat} (hk : XInfixAt code k) :
    ∃ k', XInfixAt (oneCode "defeq_stuck__ab_sl_one" "defeq_stuck__ab_k" .rax) k' := by
  have e : code = (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ b6o) ++ oneCode "defeq_stuck__ab_sl_one" "defeq_stuck__ab_k" .rax ++
      (b6 ++ b6a ++ b6k ++ b6b ++ b6m ++ b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j ++ b8 ++ b9 ++ b10 ++ b10o ++ b11 ++ b12) := by
    simp only [code, List.append_assoc]; rfl
  rw [e] at hk
  exact ⟨_, hk.append_left.append_right⟩

/-- `defeq_stuck__app_app` (`b6`) inside `code`. -/
theorem app_app_at {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b6 (k + (b0 ++ b1 ++ b4 ++ b4a ++ b5).length + (b6o ++ b6p).length) :=
  X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
      (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left hk)))))))))))

open ConLecheX86.F2.Prove.F7.SpineWalk in
/-- The label of the first loop, where `defeq_stuck__app_app` falls through. -/
theorem aa_sl_head {k : Nat} (hk : XInfixAt code k) :
    Kraken.Labels.label! "defeq_stuck__aa_sl" =
      Host.addrOf (k + (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ b6o ++ b6p ++ b6).length) := by
  have e : code = (b0 ++ b1 ++ b4 ++ b4a ++ b5 ++ b6o ++ b6p ++ b6) ++ b6a ++
      (b6k ++ b6b ++ b6m ++ b7 ++ b7f ++ b7g ++ b7h ++ b7i ++ b7j ++ b8 ++ b9 ++ b10 ++ b10o ++ b11 ++ b12) := by
    simp only [code, List.append_assoc]
  rw [e] at hk
  exact X86WP.Loop.label_head hk.append_left.append_right rfl

/-! ## The region -/

set_option maxHeartbeats 1000000 in
theorem r_app_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hK : KnotMeets V K n)
    (hlast : (DqLast.lastC V K n).Meets 0 (Kraken.Labels.label! "dq_last"))
    (hrefl : ∀ fe f e d a σ, (K fe (f + 1) e).defeq d a a σ = .ok (true, σ))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (va vb : NodeE) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t)
      (.appApp va vb) := by
  have hb := app_app_at hk
  intro s hpre m hmem
  obtain ⟨⟨hregs, hst, hva, hvb⟩, hta, htb, hdi0, hsi0, hdx0⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have hbx : s.regs.rbx.toBitVec.toNat = x.a.a := hregs.2.1
  have hbp : s.regs.rbp.toBitVec.toNat = x.a.b := hregs.2.2.1
  have hr12 : s.regs.r12.toBitVec.toNat = x.a.d := hregs.2.2.2.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := hregs.2.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hrepσ : KRep V x.fe x.x x.σ := hst.2.2.1
  have hgeo : KGeom V x.x x.x := hst.2.2.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hroom; lia
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsa40 : StackAt 40 t.regs.rsp.toBitVec := harea.guard (slack := 40) (by lia)
  have hrd48 : RdOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]; simpa using hsa40.1
  have hwr48 : WrOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]; simpa using hsa40.2
  have hm1 := SepProp.Satisfies.mono (dsMem_split V x R ra t s.regs.rsp.toBitVec x.x x.φ w0) hm0
  obtain ⟨hh, ⟨v0, hv0⟩, hkm⟩ := hm1
  have hm32 : SepProp.Satisfies (DsMem32 V x R ra t s.regs.rsp.toBitVec x.x x.φ v0) m :=
    ⟨hh, hv0, hkm⟩
  obtain ⟨u0, hm⟩ := dsMemC_split_sat V hm32
  clear hv0 hkm hm0 hm32
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b6) (l := "defeq_stuck__app_app")
    (M := SepProp.Satisfies (DsMemC V x R ra t s.regs.rsp.toBitVec x.x x.φ v0 u0))
    hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key _ _) hm ?_
  simp only [DsMemC]
  xrun hk stops ["defeq_stuck__aa_sl"]
  refine X86WP.Loop.nil_exit ((aa_sl_head hk).trans (by first | rfl | (congr 1; simp only [List.length_append]; lia))) ?_
  obtain ⟨kw, hkw⟩ := aa_sl_at hk
  obtain ⟨kw1, hkw1⟩ := aa_one_at hk
  refine ConLecheX86.F2.Prove.F7.SpineWalk.InDi.walk_knot V hkw hkw1 (Or.inr (Or.inr (Or.inr rfl)))
    x x.x x.σ x.φ emp
    (((s.regs.rsp.toBitVec ↦₃₂ v0) ∗ ((s.regs.rsp.toBitVec + 4#64) ↦₃₂ u0)) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
    _ x.a.a _ _ ?hmem ?h15 ?hrdx ?hc0 ?he hrepσ hacc0 ?hret
  case hmem =>
    simp only [KAt, emp_sepConj]
    xent
  case h15 => show _ = x.B; rw [h15]; exact hB
  case hrdx => exact hdi0
  case hc0 => first | rfl | simp [Reg64s.get64]
  case he =>
    obtain ⟨fa, ya, hva7⟩ := (tag_app_iff va).mp hta
    exact ⟨fa, ya, hva7 ▸ hva⟩
  case hret =>
    intro fl1 vh1 vk1 k1 h1 hk1 hf1 hsome1 hrdx1 hrax1 m1 hm1
    xgoto hk hm1
    simp only [KAt, emp_sepConj]
    xrun hk stops ["defeq_stuck__ab_sl"]
    obtain ⟨kv, hkv⟩ := ab_sl_at hk
    obtain ⟨kv1, hkv1⟩ := ab_one_at hk
    refine ConLecheX86.F2.Prove.F7.SpineWalk.InSi.walk_knot V hkv hkv1 (Or.inl rfl)
      x x.x x.σ x.φ emp
      (((s.regs.rsp.toBitVec ↦₃₂ v0) ∗
        ((s.regs.rsp.toBitVec + 4#64) ↦₃₂ u0)) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
      _ x.a.b _ _ ?hmem2 ?h152 ?hrdx2 ?hc02 ?he2 hrepσ hacc0 ?hret2
    case hmem2 =>
      simp only [KAt, emp_sepConj]
      xent
    case h152 => show _ = x.B; rw [h15]; exact hB
    case hrdx2 => exact hsi0
    case hc02 => first | rfl | simp [Reg64s.get64]
    case he2 =>
      obtain ⟨fb, yb, hvb7⟩ := (tag_app_iff vb).mp htb
      exact ⟨fb, yb, hvb7 ▸ hvb⟩
    case hret2 =>
      intro fl2 vh2 vk2 k2 h2 hk2 hf2 hsome2 hrdx2 hrax2 m2 hm2
      xgoto hk hm2
      obtain ⟨fa, ya, hva7⟩ := (tag_app_iff va).mp hta
      obtain ⟨fb, yb, hvb7⟩ := (tag_app_iff vb).mp htb
      subst hva7
      subst hvb7
      obtain ⟨as₁, ha1⟩ := appArgs_of_numArgs x.a.a 0 [] hk1
      obtain ⟨as₂, ha2⟩ := appArgs_of_numArgs x.a.b 0 [] hk2
      have hl1 : as₁.length = k1 := by
        have := len_eq_numArgs x.a.a 0 [] hk1 ha1; simpa using this
      have hl2 : as₂.length = k2 := by
        have := len_eq_numArgs x.a.b 0 [] hk2 ha2; simpa using this
      simp only [KAt, emp_sepConj]
      xrun hk
      case ht =>
        have hne : (vk1 == vk2) = false := by assumption
        have hk12 : k1 ≠ k2 := by
          intro he
          have e1 : vk1.toNat = k1 := hrax1
          have e2 : vk2.toNat = k2 := hrax2
          have heq : vk1 = vk2 :=
            BitVec.eq_of_toNat_eq (by rw [e1, e2, he])
          simp [heq] at hne
        have hSI : StuckTail V K n x x.σ := by
          intro v σ' hrun
          show MRun V K n x x.σ = .ok (v, σ')
          simp only [MRun]
          rw [m_arm7_ne _ _ _ _ _ _ _ hva hvb ha1 ha2 (by lia)]
          exact hrun
        xcut (Cut.irrel x.σ x.x x.φ)
        case pre =>
          refine ⟨⟨hsp, hbx, hbp, hr12, h14, h15, ?_, hkept, hal⟩, hst, hSI⟩
          first | rfl | exact hdf | assumption
        case mem =>
          refine dsMemC_join_sat V (v := v0) (u := u0) ?_
          simp only [DsMemC]
          xsep hm
        case meas => exact (by decide : (10 : Nat) < 20)
      xrun hk
      have h1live : LiveE x.σ.store h1 := hsome1
      have h2live : LiveE x.σ.store h2 := hsome2
      have h1lt : h1 < 2 ^ 32 := h1live.lt32 hrep0.1.wf
      have h2lt : h2 < 2 ^ 32 := h2live.lt32 hrep0.1.wf
      refine F2.Prove.F7.wpS_callK _
        (F := ((s.regs.rsp.toBitVec ↦₃₂ v0) ∗
            ((s.regs.rsp.toBitVec + 4#64) ↦₃₂ u0)) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
        (by xtgt) hK.defeq { x with a := (⟨h1, h2, x.a.d⟩ : HHD) }
        ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, emp_sepConj]
        xent
      case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
      case hregs => exact ⟨hrdx1, hrdx2, hdx0, h1live, h2live⟩
      case hrep => exact hrepσ
      case hn => exact hφn
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc0
      case hxacc => trivial
      case harea =>
        have hbel := harea.below (n := 48) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hbel
      case hal => exact hal
      case hdf => first | rfl | exact hdf | assumption
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
        exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))
      case hret =>
        intro s3 v3 σ3 x3 φ3 hrun3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        have hlen12 : as₁.length = as₂.length := by
          have heq : vk1 = vk2 := by assumption
          have e1 : vk1.toNat = k1 := hrax1
          have e2 : vk2.toNat = k2 := hrax2
          have hkk : k1 = k2 := by rw [← e1, ← e2, heq]
          rw [hl1, hl2, hkk]
        have hrun3' : (K x.fe n x.e).defeq x.a.d h1 h2 x.σ = .ok (v3, σ3) := hrun3
        have hrax3 : s3.regs.rax.toBitVec.toNat = v3.toNat := hres3
        have hrep3' : KRep V x.fe x3 σ3 := hrep3
        have hgeo3' : KGeom V x.x x3 := hgeo3
        have hext3' : x.σ.store.Ext σ3.store := hext3
        have hext3'_pk := hext3_pk
        have hφ3' : φ3 ≤ x.φ := hφ3
        have hMeq : MRun V K n x x.σ =
            (if v3 then tlList x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b as₁ as₂
              else M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b) σ3 := by
          simp only [MRun]
          rw [m_arm7 _ _ _ _ _ _ _ hva hvb ha1 ha2 hlen12 hf1 hf2]
          exact RM.bind_ok hrun3'
        simp only [KAt, emp_sepConj]
        xrun hk stops ["defeq_stuck__room"]
        case ht =>
          have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
          have hv3 : v3 = false := resB_false hrax3 hz
          rw [hv3, if_neg (show ¬((false : Bool) = true) by decide)] at hMeq
          have hSI : StuckTail V K n x σ3 := by
            intro v σ' hrun
            show MRun V K n x x.σ = .ok (v, σ')
            rw [hMeq]
            exact hrun
          xcut (Cut.irrel σ3 x3 φ3)
          case pre =>
            refine ⟨⟨hsp, hbx, hbp, hr12, h14, h15, ?_, hkept, hal⟩,
              ⟨hst.1, hst.2.1, hrep3', hgeo3', hext3', hφ3', hext3'_pk, hroom⟩, hSI⟩
            first | rfl | exact hdf | assumption
          case mem =>
            refine dsMemC_join_sat V (v := v0) (u := u0) ?_
            simp only [DsMemC]
            xsep hm
          case meas => exact (by decide : (10 : Nat) < 20)
        have hnz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
        have hv3 : v3 = true := resB_true hrax3 hnz
        rw [hv3, if_pos (rfl : (true : Bool) = true)] at hMeq
        have hr13n : vk1.toNat = as₁.length := by
          have e1 : vk1.toNat = k1 := hrax1
          rw [e1, hl1]
        have hlen_le : as₁.length ≤ x.a.a := by
          have hle0 : k1 ≤ 0 + x.a.a := numArgs_le x.a.a 0 hk1
          rw [hl1]; simpa using hle0
        have hbnd : 8 * as₁.length + 15 < 2 ^ 64 := spine_bnd hlen_le ha32
        have hmul : (vk1 * 8#64 + 15#64).toNat = 8 * as₁.length + 15 :=
          mul8_add15_toNat hr13n hbnd
        have hrcxn : (vk1 * 8#64 + 15#64 &&& 18446744073709551600#64).toNat =
            16 * ((8 * as₁.length + 15) / 16) := by
          rw [and_m16_toNat, hmul]
        have htr : ∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d as₁ as₂ σ3 = .ok (true, σ') →
            TrueTail V K n x σ' := by
          intro σ' h
          show MRun V K n x x.σ = .ok (true, σ')
          rw [hMeq]
          exact m_tl_true h
        have htail : ∀ σ', defEqListH x.fe x.e (K x.fe n x.e) x.a.d as₁ as₂ σ3 = .ok (false, σ') →
            StuckTail V K n x σ' := by
          intro σ' h v σ'' hrun
          show MRun V K n x x.σ = .ok (v, σ'')
          rw [hMeq, m_tl_false h]
          exact hrun
        have hX7 := room_hX7 hk
        have hb7 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7 (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) :=
          X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left hX7))))
        have hb7f0 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ((k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b5).length + (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m).length) + ConLecheX86.F2.Prove.F7.DefeqStuck.b7.length) :=
          X86WP.Loop.infix_right_at (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
            (X86WP.infix_append_left hX7)))) rfl
        intro mr hmr
        rw [X86WP.Loop.label_head hb7 rfl]
        refine X86WP.runs_of_wpS_cont hb7 hmr ?_
        have hsa : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 x.a.a := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbx]
        have hsb : BitVec.setWidth 32 s.regs.rbp.toBitVec = BitVec.ofNat 32 x.a.b := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp]
        refine wpS_ent (P' := DsMemAB V x R ra t s.regs.rsp.toBitVec x3 φ3) ?_ ?_
        · simp only [DsMemAB]
          first | (rw [hsa, hsb]; xent) | xent
        have hna1 : Red.numArgsS x.σ.store x.a.a 0 = some as₁.length := by rw [hl1]; exact hk1
        have hnb1 : Red.numArgsS x.σ.store x.a.b 0 = some as₂.length := by rw [hl2]; exact hk2
        have hk1p : 1 ≤ as₁.length := by
          rw [hl1]
          obtain (⟨w9, hw9, hna9, -⟩ | ⟨-, -, -, -, h9, -⟩) := ConLecheX86.F2.Prove.F5.Spine.numArgsS_cases hk1
          · rw [hva] at hw9; cases hw9; exact absurd rfl (hna9 fa ya)
          · exact h9
        refine room_tail V K hk n hK hlast hrefl x R ra t _ σ3 x3 φ3 as₁ as₂ _
          ⟨hsp, hbx, hbp, hr12, h14, h15, rfl, hkept, hal⟩
          ⟨hst.1, hst.2.1, hrep3', hgeo3', hext3', hφ3', hext3'_pk, hroom⟩
          hr13n hrcxn (appArgsAccS_ext hext3' x.a.a [] ha1) (appArgsAccS_ext hext3' x.a.b [] ha2)
          (numArgsS_ext hext3' x.a.a 0 hna1) (numArgsS_ext hext3' x.a.b 0 hnb1)
          hlen12.symm htr htail ?_ hk1p
        intro sd hsd
        rw [← X86WP.Loop.label_head hb7f0 rfl]
        exact hsd

end ConLecheX86.F2.Prove.F7.DefeqStuck
