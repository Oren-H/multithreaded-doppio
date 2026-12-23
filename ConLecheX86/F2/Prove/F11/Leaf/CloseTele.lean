import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open ConLecheX86.Prove.F11.Leaf hiding mkLZeroK mkLParamK mkLListK mkPiK mkFVarIK inst1IK abs1IK absRangeK lvlLeqK
  lpsHasK paramLevelsG ctorResidG structDomsG fieldSortsG closeTeleG whnfTeleK
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTele
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode (code)

/-! ## The buffer's memory -/

theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Four owned bytes are one 32-bit cell. -/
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

/-- A 32-bit cell is four owned bytes. -/
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `4 k` owned bytes are `k` 32-bit cells. -/
theorem region_words32 (a : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro (P := fun ws => ⌜ws.length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a ws) [])
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega)]
    refine entails_trans (sepConj_mono (memRegion_four a) (ih (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws => ⌜ws.length = k + 1⌝ ∗
      X86WP.Heap.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

/-- `k` 32-bit cells are `4 k` owned bytes. -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by simp at hk; omega))

/-- The size of the buffer: `(4n + 19) & -16`. -/
def cOf (n : Nat) : Nat := 16 * ((4 * n + 19) / 16)

theorem cOf_ge (n : Nat) : 4 * (n + 1) ≤ cOf n := by unfold cOf; omega
theorem cOf_le (n : Nat) : cOf n ≤ 4 * n + 19 := by unfold cOf; omega
theorem cOf_mod (n : Nat) : cOf n % 16 = 0 := by unfold cOf; omega

/-- The buffer carved from the top of the stack area below `r`: `n + 1` cells (contents any), the pad, the rest of
the area. -/
theorem carve {lo r : BitVec 64} {n : Nat} (h : lo.toNat + cOf n ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = n + 1⌝ ∗
      (X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 (cOf n)) ws ∗
        memRegion (r - BitVec.ofNat 64 (cOf n) + BitVec.ofNat 64 (4 * (n + 1))) (cOf n - 4 * (n + 1)) ∗
        memRegion lo ((r - BitVec.ofNat 64 (cOf n)).toNat - lo.toNat)) := by
  have hr := r.isLt
  have hc := cOf_ge n
  rw [memRegion_split_below (n := cOf n) h]
  have e1 : r.toNat - cOf n - lo.toNat = (r - BitVec.ofNat 64 (cOf n)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (cOf n)) (4 * (n + 1)) (cOf n - 4 * (n + 1)) (by omega)
  rw [show 4 * (n + 1) + (cOf n - 4 * (n + 1)) = cOf n by omega] at e2
  rw [e2, sepConj_assoc]
  refine entails_trans (sepConj_mono_left (region_words32 _ (n + 1) (by omega))) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  refine entails_trans ?_ (sepExists_intro ws)
  rw [sepConj_assoc]
  exact entails_refl _

/-- The buffer given back to the stack area. -/
theorem uncarve {lo r : BitVec 64} {n : Nat} {ws : List (BitVec 32)} (h : lo.toNat + cOf n ≤ r.toNat)
    (hl : ws.length = n + 1) :
    X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 (cOf n)) ws ∗
        memRegion (r - BitVec.ofNat 64 (cOf n) + BitVec.ofNat 64 (4 * (n + 1))) (cOf n - 4 * (n + 1)) ∗
        memRegion lo ((r - BitVec.ofNat 64 (cOf n)).toNat - lo.toNat) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have hc := cOf_ge n
  rw [memRegion_split_below (n := cOf n) h]
  have e1 : r.toNat - cOf n - lo.toNat = (r - BitVec.ofNat 64 (cOf n)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (cOf n)) (4 * (n + 1)) (cOf n - 4 * (n + 1)) (by omega)
  rw [show 4 * (n + 1) + (cOf n - 4 * (n + 1)) = cOf n by omega] at e2
  rw [e2, sepConj_assoc]
  refine sepConj_mono_left ?_
  have := words32_region (r - BitVec.ofNat 64 (cOf n)) ws (by omega)
  rwa [hl] at this

/-- **Carving the buffer in a WP goal**: the stack area `[lo, r)` of the memory becomes the buffer at `r - c` (any
`n + 1` cells), the pad and the rest of the area. -/
theorem wpS_carve [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {lo r c : BitVec 64} {n : Nat} (h : lo.toNat + cOf n ≤ r.toNat) (hc : c = BitVec.ofNat 64 (cOf n))
    (hP : P ⊢ memRegion lo (r.toNat - lo.toNat) ∗ F)
    (hw : ∀ ws : List (BitVec 32), ws.length = n + 1 →
      wpS p Q E s (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 (r - c) ws ∗
        memRegion (r - c + BitVec.ofNat 64 (4 * (n + 1))) (cOf n - 4 * (n + 1)) ∗
        memRegion lo ((r - c).toNat - lo.toNat)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left (carve (n := n) h))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  subst hc
  exact hw ws hws.1 m ⟨hh, hws.2, hk⟩

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem area_split40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 40) 40 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 40) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have : 3 ≤ (Node.e e).words := by
        cases e <;> simp only [Node.words] <;> (try split) <;> omega
      omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h4⟩

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The memory at the return: the return cell, the four saved words and the pad given back to the stack area. -/
theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame5 h40]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- The saved registers and the pad below the return cell (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem u32s_getD (hs : List Handle) (j : Nat) (hj : j < hs.length) :
    (u32s hs).getD j 0#32 = BitVec.ofNat 32 hs[j] := by
  simp [u32s, List.getD_eq_getElem?_getD, hj]

theorem zx32 {h : Nat} (hh : h < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 h)).toNat = h := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem take_set_succ {α : Type} (ws : List α) (j : Nat) (hj : j < ws.length) (a : α) :
    (ws.set j a).take (j + 1) = ws.take j ++ [a] := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih j (by simp at hj; omega)]

/-- The saved registers and the pad in the form relative to the pad's address `b`. -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

/-- The return memory in the frame's `b`-relative form. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by bv_omega
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by bv_omega
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by bv_omega
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by bv_omega
  have e5 : b + 40#64 - 40#64 = b := by bv_omega
  have := @ret_mem m (b + 40#64) lo ra v1 v2 v3 v4 A B C R h40
  rw [e1, e2, e3, e4, e5] at this
  exact this hm

theorem zext32 {v : BitVec 64} {n : Nat} (h : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]
  omega

/-- The buffer given back to the stack area, from the buffer's base `a`. -/
theorem uncarve_at {lo a : BitVec 64} {n : Nat} {ws : List (BitVec 32)} (h : lo.toNat ≤ a.toNat)
    (ha : a.toNat + cOf n < 2 ^ 64) (hl : ws.length = n + 1) :
    X86WP.Heap.pointsToWords32 a ws ∗ memRegion (a + BitVec.ofNat 64 (4 * (n + 1))) (cOf n - 4 * (n + 1)) ∗
        memRegion lo (a.toNat - lo.toNat) ⊢
      memRegion lo ((BitVec.ofNat 64 (cOf n) + a).toNat - lo.toNat) := by
  have hc := cOf_le n
  have e : BitVec.ofNat 64 (cOf n) + a - BitVec.ofNat 64 (cOf n) = a := by bv_omega
  have hr : (BitVec.ofNat 64 (cOf n) + a).toNat = a.toNat + cOf n := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := uncarve (lo := lo) (r := BitVec.ofNat 64 (cOf n) + a) (ws := ws) (by rw [hr]; omega) hl
  rw [e] at this
  exact this

/-! ## The model's runs at the tier -/

section Regions

variable (T : TierI)

/-- The model's whole run. -/
noncomputable abbrev MS (x : KArgs T.V ClA) : RM Handle := @closeTelescopeF2 RState T.I x.a.ds x.a.i x.a.body

noncomputable abbrev goR (x : KArgs T.V ClA) (j : Nat) (pre : List Handle) : RM Handle :=
  @closeTelescopeGoF2 RState T.I x.a.i j (x.a.ds.drop j) x.a.body >>= @piAll RState T.I pre

noncomputable abbrev piR (pre : List Handle) (b : Handle) : RM Handle := @piAll RState T.I pre b

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  | room
  | dom (j : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (pre : List Handle) (ws : List (BitVec 32))
  | pis (j : Nat) (σc : RState) (xc : KImg V) (φc : Nat) (ds' : List Handle) (inner : Handle)
      (ws : List (BitVec 32))

variable [XHost]

def Base (x : KArgs T.V ClA) (t s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec = x.a.L ∧ s.regs.rbp.toBitVec.toNat = x.a.ds.length ∧ s.regs.r12.toBitVec.toNat = x.a.i ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧ x.a.ds.length < 2 ^ 61 ∧
  RdOK x.a.L (4 * x.a.ds.length) ∧ (∀ h ∈ x.a.ds, LiveE x.σ.store h) ∧ LiveE x.σ.store x.a.body

def RoomPre (x : KArgs T.V ClA) (t s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
  s.regs.rcx.toBitVec.toNat = cOf x.a.ds.length ∧ s.regs.r13.toBitVec.toNat = x.a.body ∧
  KRep T.V x.fe x.x x.σ ∧ KAcc T.V x.S x.B x.x

def DomPre (x : KArgs T.V ClA) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat)
    (pre : List Handle) (ws : List (BitVec 32)) (s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (cOf x.a.ds.length) ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.lim.toNat + cOf x.a.ds.length + 40 ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.r13.toBitVec.toNat = j ∧ j ≤ x.a.ds.length ∧
  pre.length = j ∧ ws.length = x.a.ds.length + 1 ∧ ws.take j = u32s pre ∧
  ws.getD x.a.ds.length 0#32 = BitVec.ofNat 32 x.a.body ∧ (∀ h ∈ pre, LiveE σc.store h) ∧
  MS T x x.σ = goR T x j pre σc ∧ KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧ x.σ.store.Ext σc.store ∧
  φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc T.V x.S x.B xc

def PisPre (x : KArgs T.V ClA) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat)
    (ds' : List Handle) (inner : Handle) (ws : List (BitVec 32)) (s : MachineData) : Prop :=
  Base T x t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (cOf x.a.ds.length) ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.lim.toNat + cOf x.a.ds.length + 40 ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.r13.toBitVec.toNat = j ∧ j ≤ x.a.ds.length ∧
  ds'.length = x.a.ds.length ∧ ws.length = x.a.ds.length + 1 ∧ ws.take x.a.ds.length = u32s ds' ∧
  s.regs.rax.toBitVec.toNat = inner ∧ LiveE σc.store inner ∧ (∀ h ∈ ds', LiveE σc.store h) ∧
  MS T x x.σ = piR T (ds'.take j) inner σc ∧ KRep T.V x.fe xc σc ∧ KGeom T.V x.x xc ∧
  x.σ.store.Ext σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧ KAcc T.V x.S x.B xc

def cuts (nd : Nat) (x : KArgs T.V ClA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab
    | .entry => "ib_close_tele"
    | .room => "ib_close_tele__room"
    | .dom .. => "ib_close_tele__dom"
    | .pis .. => "ib_close_tele__pis"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (closeTeleG T nd).args x s ∧ (closeTeleG T nd).acc x s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .room => RoomPre T x t
    | .dom j σc xc φc pre ws => DomPre T x t j σc xc φc pre ws
    | .pis j σc xc φc ds' inner ws => PisPre T x t j σc xc φc ds' inner ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((closeTeleG T nd).pre x t.noMem ∗ R))
    | .room => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ IbList x.a.L (u32s x.a.ds) ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .dom _ _ xc φc _ ws => fun s => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ IbList x.a.L (u32s x.a.ds) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.ds.length + 1)))
          (cOf x.a.ds.length - 4 * (x.a.ds.length + 1))) ∗ R))
    | .pis _ _ xc φc _ _ ws => fun s => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ IbList x.a.L (u32s x.a.ds) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.ds.length + 1)))
          (cOf x.a.ds.length - 4 * (x.a.ds.length + 1))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66
    | .room => fun _ => 2 ^ 65
    | .dom j .. => fun _ => 2 ^ 64 - j
    | .pis j .. => fun _ => j

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 40 ≤ nd) (x : KArgs T.V ClA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((closeTeleG T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlds, hlb, hn32⟩, hrep, hφn, hφt, hlim,
    hneed⟩, ⟨hacc, hLacc, harea⟩, hrs⟩ := hpre
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hlo40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ IbList x.a.L (u32s x.a.ds) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [closeTeleG, rmC, hsp]
    rw [← hsp, area_split40 hlo40]
    xent
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by omega)
  xrun hk
  xcut .room
  · unfold RoomPre Base
    have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
    have h4 : (s.regs.rsi.toBitVec * 4#64 + 19#64).toNat = 4 * x.a.ds.length + 19 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsi]; omega
    refine ⟨⟨hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, hsi, hdx, ?_, ?_, by rw [hrt]; exact hal,
      by rw [hrt]; exact hlo40, by rw [hrt]; exact harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩, by rw [hrt], ?_, ?_, hrep, hacc⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
    · show (s.regs.rsi.toBitVec * 4#64 + 19#64 &&& 18446744073709551600#64).toNat = _
      rw [and_m16_toNat', h4]; rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = _
      have := (BitVec.setWidth 32 s.regs.rcx.toBitVec).isLt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hcx]
  · simp only [FrameCells]
    have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
    rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_room {k : Nat} (hk : XInfixAt code k) (nd : Nat) (x : KArgs T.V ClA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((closeTeleG T nd).Outcome 0 x R ra t) .room := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
    hsp, hcx, h13, hrep, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hacc.1.1
  refine wpS_ent (P' := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
    ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗ KCells T.V x.S x.B x.x ∗ IbList x.a.L (u32s x.a.ds) ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ?_ ?_
  · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell, hS', hsp]
    xent
  have hrep32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlb
  xstep 20
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end T.V GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  have hlt1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hlt2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim) s.regs.rcx.toBitVec = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1 hlt2
  have hsub : (s.regs.rsp.toBitVec - x.lim).toNat = s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
    simp only [BitVec.toNat_sub]; have := x.lim.isLt; omega
  have hroom : x.lim.toNat + cOf x.a.ds.length ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hcl := cOf_le x.a.ds.length
  have hcg := cOf_ge x.a.ds.length
  have hcb : s.regs.rcx.toBitVec = BitVec.ofNat 64 (cOf x.a.ds.length) := by
    apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hP : (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec).toNat = s.regs.rsp.toBitVec.toNat - cOf x.a.ds.length := by
    rw [hcb]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrsp40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK (s.regs.rsp.toBitVec - s.regs.rcx.toBitVec) (4 * (x.a.ds.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hP]; have := x.lo.isLt; omega
  refine wpS_carve (lo := x.lo) (r := s.regs.rsp.toBitVec) (c := s.regs.rcx.toBitVec) (n := x.a.ds.length)
    (F := ?F1) (by omega) hcb (by xent) fun ws hwl => ?_
  xrun hk
  xcut (.dom 0 x.σ x.x x.φ [] (ws.set s.regs.rbp.toBitVec.toNat (BitVec.setWidth 32 s.regs.r13.toBitVec)))
  · unfold DomPre Base
    refine ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
      by rw [hcb, hsp], by rw [hP]; omega, by omega, rfl, Nat.zero_le _, rfl, by rw [List.length_set, hwl], rfl, ?_,
      by simp, ?_, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hacc⟩
    · rw [hbp, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h13]
    · simp only [goR, MS, List.drop_zero]
      exact congrFun (@close_eq RState T.I x.a.ds x.a.i x.a.body) x.σ
  · simp only [FrameCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS'] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_dom {k : Nat} (hk : XInfixAt code k) (nd : Nat) {na : Nat} (hna : na + 8 ≤ cStackSlack)
    (habs : (absRangeK T na).Meets 0 (Kraken.Labels.label! "abs_range")) (x : KArgs T.V ClA) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) (pre : List Handle)
    (ws : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((closeTeleG T nd).Outcome 0 x R ra t) (.dom j σc xc φc pre ws) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
    hsp, hlsp, hlt, h13, hjn, hpl, hwl, hwt, hwn, hlp, hrun, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hcl := cOf_le x.a.ds.length
  have hcg := cOf_ge x.a.ds.length
  have hcm := cOf_mod x.a.ds.length
  have htl := t.regs.rsp.toBitVec.isLt
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 - cOf x.a.ds.length := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hLr : RdOK s.regs.rbx.toBitVec (4 * x.a.ds.length) := hbx ▸ hLacc
  have hbw : WrOK s.regs.rsp.toBitVec (4 * (x.a.ds.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := x.lo.isLt; omega
  refine wpS_ent (P' := FrameCells ra t ∗
        ((KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ IbList s.regs.rbx.toBitVec (u32s x.a.ds) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.ds.length + 1)))
          (cOf x.a.ds.length - 4 * (x.a.ds.length + 1))) ∗ R)) ?_ ?_
  · rw [hbx]; exact SepProp.entails_refl _
  simp only [FrameCells]
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 48 + cOf x.a.ds.length) (by unfold cStackSlack at hlim; omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + cOf x.a.ds.length) = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
      unfold cStackSlack at hlim; omega
    rwa [e] at h1
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hneed' : x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rcases Nat.lt_or_ge j x.a.ds.length with hj | hj
  · have hj1 : s.regs.r13.toBitVec.toNat < (u32s x.a.ds).length := by simp only [u32s, List.length_map]; omega
    have hj2 : s.regs.r13.toBitVec.toNat < ws.length := by omega
    have hdl : LiveE σc.store x.a.ds[j] := (hlds _ (List.getElem_mem hj)).ext hext
    have hd32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hdl
    xrun hk
    rotate_left
    · rename_i he _
      exfalso
      have := congrArg BitVec.toNat he
      omega
    xcallK habs with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨x.a.ds[j], x.a.i, j, 0⟩⟩ : KArgs T.V HNNN)
      (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, h12, h13, rfl, hdl⟩
      show (BitVec.setWidth 64 ((u32s x.a.ds).getD s.regs.r13.toBitVec.toNat 0#32)).toNat = _
      rw [h13, u32s_getD _ _ hj, zx32 hd32]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.dom (j + 1) σ1 x1 φ1 (pre ++ [v])
        (ws.set s.regs.r13.toBitVec.toNat (BitVec.setWidth 32 s1.regs.rax.toBitVec)))
      · unfold DomPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
          hsp, hlsp, hlt, ?_, by omega, by simp [hpl], by rw [List.length_set, hwl], ?_, ?_, ?_, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = j + 1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h13]; omega
        · rw [h13, take_set_succ _ _ (by omega), hwt]
          simp only [u32s, List.map_append, List.map_cons, List.map_nil]
          congr 2
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']
        · rw [h13, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hwn
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hlp h hh).ext hext1
          · rw [List.mem_singleton.1 hh]; exact hvl
        · rw [hrun]
          simp only [goR]
          rw [List.drop_eq_getElem_cons hj, @go_cons_bind RState T.I]
          exact RM.bind_ok hm1
      · simp only [FrameCells]
        rw [hbx] at hm
        xsep hm
      all_goals omega
  · have hjeq : j = x.a.ds.length := by omega
    subst hjeq
    have hj2 : s.regs.rbp.toBitVec.toNat < ws.length := by omega
    have hbl : LiveE σc.store x.a.body := hlb.ext hext
    have hb32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hbl
    xrun hk
    · rename_i he
      exfalso
      have : s.regs.r13.toBitVec = s.regs.rbp.toBitVec := BitVec.eq_of_toNat_eq (by omega)
      simp [this] at he
    xcallK habs with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨x.a.body, x.a.i, x.a.ds.length, 0⟩⟩ :
      KArgs T.V HNNN) (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, h12, hbp, rfl, hbl⟩
      show (BitVec.setWidth 64 (ws.getD s.regs.rbp.toBitVec.toNat 0#32)).toNat = _
      rw [hbp, hwn, zx32 hb32]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.pis x.a.ds.length σ1 x1 φ1 pre v ws)
      · unfold PisPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
          hsp, hlsp, hlt, h13, Nat.le_refl _, hpl, hwl, hwt, hv', hvl, fun h hh => (hlp h hh).ext hext1, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        rw [hrun]
        simp only [goR, piR]
        rw [List.drop_of_length_le (Nat.le_refl _), @go_nil_bind RState T.I, List.take_of_length_le (by omega)]
        exact RM.bind_ok hm1
      · simp only [FrameCells]
        rw [hbx] at hm
        xsep hm
      all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_pis {k : Nat} (hk : XInfixAt code k) (nd : Nat) {np : Nat} (hnp : np + 8 ≤ cStackSlack)
    (hpi : (mkPiK T np).Meets 0 (Kraken.Labels.label! "st_mk_pi")) (x : KArgs T.V ClA) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (σc : RState) (xc : KImg T.V) (φc : Nat) (ds' : List Handle)
    (inner : Handle) (ws : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((closeTeleG T nd).Outcome 0 x R ra t) (.pis j σc xc φc ds' inner ws) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
    hsp, hlsp, hlt, h13, hjn, hdl, hwl, hwt, hax, hil, hdsl, hrun, hrep, hgeo, hext, hφ, hext_pk, hacc⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hcl := cOf_le x.a.ds.length
  have hcg := cOf_ge x.a.ds.length
  have hcm := cOf_mod x.a.ds.length
  have htl := t.regs.rsp.toBitVec.isLt
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 - cOf x.a.ds.length := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK s.regs.rsp.toBitVec (4 * (x.a.ds.length + 1)) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := x.lo.isLt; omega
  have hi32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hil
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    xrun hk
    · exfalso
      have : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13]; rfl)
      have he := ‹(s.regs.r13.toBitVec == 0#64) = false›
      simp [this] at he
    have hRC : (s.regs.rbp.toBitVec * 4#64 + 19#64 &&& 18446744073709551600#64) =
        BitVec.ofNat 64 (cOf x.a.ds.length) := by
      apply BitVec.eq_of_toNat_eq
      have h4 : (s.regs.rbp.toBitVec * 4#64 + 19#64).toNat = 4 * x.a.ds.length + 19 := by
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbp]; omega
      rw [and_m16_toNat', h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [hRC]
    have hb : t.regs.rsp.toBitVec = (BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec) + 40#64 := by
      rw [hsp]; bv_omega
    rw [frame_rel hb]
    simp only [FrameS]
    have hbN : (BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec).toNat =
        s.regs.rsp.toBitVec.toNat + cOf x.a.ds.length := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hsr, -⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by omega)
    rw [hb, show BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 40 =
      BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec by bv_omega] at hsr
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_ret T.V inner σc xc φc ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, ⟨hax, hil⟩, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
    · show BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; bv_omega
    · show MS T x x.σ = _
      rw [hrun]; rfl
    · rw [hb]
      refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
        (A := KCells T.V x.S x.B xc) (B := KnotWords x.S x.lim φc x.e)
        (C := IbList x.a.L (u32s x.a.ds)) (by rw [← hb]; omega) (SepProp.Satisfies.mono ?_ hm)
      have hu := uncarve_at (lo := x.lo) (a := s.regs.rsp.toBitVec) (n := x.a.ds.length) (ws := ws)
        (by unfold cStackSlack at hlim; omega) (by omega) hwl
      refine SepProp.entails_trans (Q := (X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec ws ∗
          memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * (x.a.ds.length + 1)))
            (cOf x.a.ds.length - 4 * (x.a.ds.length + 1)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (((BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          memRegion (BitVec.ofNat 64 (cOf x.a.ds.length) + s.regs.rsp.toBitVec) 8 ∗
          KCells T.V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗ IbList x.a.L (u32s x.a.ds) ∗ R)) (by xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hu) ?_
      xent
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hr13 : (s.regs.r13.toBitVec - 1#64).toNat = j := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h13]; omega
    have hj2 : (s.regs.r13.toBitVec - 1#64).toNat < ws.length := by omega
    xrun hk
    rotate_left
    · exfalso
      have := congrArg BitVec.toNat ‹s.regs.r13.toBitVec = 0#64›
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hdj : j < ds'.length := by omega
    have hdl' : LiveE σc.store ds'[j] := hdsl _ (List.getElem_mem hdj)
    have hd32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hdl'
    have hwj : ws.getD j 0#32 = BitVec.ofNat 32 ds'[j] := by
      have e : (ws.take x.a.ds.length).getD j 0#32 = ws.getD j 0#32 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show j < x.a.ds.length by omega)]
      rw [← e, hwt, u32s_getD _ _ hdj]
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := 48 + cOf x.a.ds.length) (by unfold cStackSlack at hlim; omega)
      have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + cOf x.a.ds.length) = s.regs.rsp.toBitVec - 8#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
        unfold cStackSlack at hlim; omega
      rwa [e] at h1
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    xcallK hpi with (⟨x.S, x.B, x.fe, xc, σc, φc, x.e, x.lo, x.lim, ⟨ds'[j], inner⟩⟩ : KArgs T.V HH) (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, zext32 hax hi32, hdl', hil⟩
      show (BitVec.setWidth 64 (ws.getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)).toNat = _
      rw [hr13, hwj, zx32 hd32]
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; omega
    case htop => show φc ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      simp only [KAt]
      xrun hk
      xcut (.pis j σ1 x1 φ1 ds' v ws)
      · unfold PisPre Base
        refine ⟨⟨rfl, hkept, h14, h15, hbx, hbp, h12, hS, hB, hal, hlo40, harea, hlim, hφt, hn32, hLacc, hlds, hlb⟩,
          hsp, hlsp, hlt, hr13, by omega, hdl, hwl, hwt, hv', hvl, fun h hh => (hdsl h hh).ext hext1, ?_, hrep1,
          hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hacc.of_geom hgeo1⟩
        rw [hrun]
        simp only [piR]
        rw [@piAll_take_succ RState T.I ds' j hdj]
        exact RM.bind_ok hm1
      · xsep hm
      all_goals omega

end Regions

/-- **`ib_close_tele` meets its contract.** The code the reader reads from the pinned text of `ib_close_tele`, placed anywhere in any host program, meets `closeTeleG T nd` for every own need `nd ≥ 40`, whenever the code at
`abs_range` and `st_mk_pi` meets theirs at a need `c` with `c + 64 ≤ cStackSlack`: the call returns `rax` = the
value of `closeTelescope ds i body` with the new state's image in memory, or ends at a give-up (a callee's, or
`cl_exhausted` when the buffer of `n + 1` u32 below the frame would go below the limit word). -/
theorem ib_close_tele_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k)
    (c nd : Nat) (hnd : 40 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (har : (absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (closeTeleG T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
      | .entry => r_entry T hk nd hnd x R ra t
      | .room => r_room T hk nd x R ra t
      | .dom j σc xc φc pre ws => r_dom T hk nd (by omega) har x R ra t j σc xc φc pre ws
      | .pis j σc xc φc ds' inner ws => r_pis T hk nd (by omega) hpi x R ra t j σc xc φc ds' inner ws) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11.Leaf.CloseTele
