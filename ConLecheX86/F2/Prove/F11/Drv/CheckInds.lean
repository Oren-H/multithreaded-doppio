import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.Store.Bits
import X86WP.Heap.Store
import X86WP.Heap.Lend
import X86WP.Heap.Words
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G4.PartFeR
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Drv.CheckInds
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckIndsCode (code)

theorem code_eq_textF2 : code = ConLecheX86.Text.F2.fn.ib_check_inds := by rfl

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

theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by simp at hk; omega))

/-- The size of the sorts' buffer: `(4k + 15) & -16`. -/
def cB (k : Nat) : Nat := 16 * ((4 * k + 15) / 16)

theorem cB_ge (k : Nat) : 4 * k ≤ cB k := by unfold cB; omega
theorem cB_le (k : Nat) : cB k ≤ 4 * k + 15 := by unfold cB; omega
theorem cB_mod (k : Nat) : cB k % 16 = 0 := by unfold cB; omega

/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat' (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-- The buffer carved from the top of the stack area below `r`: `k` cells (contents any), the pad, the rest. -/
theorem carve {lo r : BitVec 64} {k : Nat} (h : lo.toNat + cB k ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗
      (X86WP.Heap.pointsToWords32 (r - BitVec.ofNat 64 (cB k)) ws ∗
        memRegion (r - BitVec.ofNat 64 (cB k) + BitVec.ofNat 64 (4 * k)) (cB k - 4 * k) ∗
        memRegion lo ((r - BitVec.ofNat 64 (cB k)).toNat - lo.toNat)) := by
  have hr := r.isLt
  have hc := cB_ge k
  rw [memRegion_split_below (n := cB k) h]
  have e1 : r.toNat - cB k - lo.toNat = (r - BitVec.ofNat 64 (cB k)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (cB k)) (4 * k) (cB k - 4 * k) (by omega)
  rw [show 4 * k + (cB k - 4 * k) = cB k by omega] at e2
  rw [e2, sepConj_assoc]
  refine entails_trans (sepConj_mono_left (region_words32 _ k (by omega))) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => ?_
  refine entails_trans ?_ (sepExists_intro ws)
  rw [sepConj_assoc]
  exact entails_refl _

/-- The buffer given back to the stack area, from the buffer's base `a`. -/
theorem uncarve_at {lo a : BitVec 64} {k : Nat} {ws : List (BitVec 32)} (h : lo.toNat ≤ a.toNat)
    (ha : a.toNat + cB k < 2 ^ 64) (hl : ws.length = k) :
    X86WP.Heap.pointsToWords32 a ws ∗ memRegion (a + BitVec.ofNat 64 (4 * k)) (cB k - 4 * k) ∗
        memRegion lo (a.toNat - lo.toNat) ⊢
      memRegion lo ((a + BitVec.ofNat 64 (cB k)).toNat - lo.toNat) := by
  have hc := cB_ge k
  have hr : (a + BitVec.ofNat 64 (cB k)).toNat = a.toNat + cB k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hr, show a.toNat + cB k - lo.toNat = (a.toNat - lo.toNat) + (4 * k + (cB k - 4 * k)) by omega,
    memRegion_split lo _ _ (by omega), memRegion_split _ (4 * k) _ (by omega)]
  have e1 : lo + BitVec.ofNat 64 (a.toNat - lo.toNat) = a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e1]
  refine entails_trans (sepConj_mono_left (words32_region a ws (by omega))) ?_
  rw [hl]
  xent

/-- **Carving the buffer in a WP goal**. -/
theorem wpS_carve [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {lo r c : BitVec 64} {k : Nat} (h : lo.toNat + cB k ≤ r.toNat) (hc : c = BitVec.ofNat 64 (cB k))
    (hP : P ⊢ memRegion lo (r.toNat - lo.toNat) ∗ F)
    (hw : ∀ ws : List (BitVec 32), ws.length = k →
      wpS p Q E s (SepProp.Satisfies ((X86WP.Heap.pointsToWords32 (r - c) ws ∗
        memRegion (r - c + BitVec.ofNat 64 (4 * k)) (cB k - 4 * k) ∗
        memRegion lo ((r - c).toNat - lo.toNat)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left (carve (k := k) h))) hm
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨ws, hws⟩, hk⟩ := hm'
  dsimp only at hws
  rw [sepConj_assoc, pure_sepConj] at hws
  subst hc
  exact hw ws hws.1 m ⟨hh, hws.2, hk⟩

/-! ## WP and memory facts -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- An existential at the front of the memory assertion. -/
theorem wpS_ex [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {α : Type} {P : α → SepProp} (h : ∀ a, wpS p Q E s (SepProp.Satisfies (P a))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ a, P a)) := by
  intro m ⟨hh, ⟨a, ha⟩, hk⟩
  exact h a m ⟨hh, ha, hk⟩

/-- A pure fact at the front of the memory assertion. -/
theorem wpS_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem sat_ex {α : Type} {P : α → SepProp} {m : DataMem} (a : α) (h : m ⊨ P a) : m ⊨ ∃∗ x, P x := by
  obtain ⟨hh, hp, hk⟩ := h
  exact ⟨hh, ⟨a, hp⟩, hk⟩

theorem sat_pure {φ : Prop} {P : SepProp} {m : DataMem} (hφ : φ) (h : m ⊨ P) : m ⊨ ⌜φ⌝ ∗ P := by
  obtain ⟨hh, hp, hk⟩ := h
  refine ⟨hh, ?_, hk⟩
  rw [pure_sepConj]; exact ⟨hφ, hp⟩

/-- **Lending at the memory**: what `Own` lends (`Lend.Lends`) holds of the memory in its place. -/
theorem sat_lend {O L F : SepProp} {m : DataMem} (hl : Lends O L) (h : m ⊨ O ∗ F) : m ⊨ L ∗ F := by
  obtain ⟨H, hO, hm⟩ := Lend.sat_narrow h
  obtain ⟨h₁, h₂, hd, rfl, hp, hl', hL, hsub⟩ := hl H hO
  have hm2 : m ⊨ exactly h₁ ∗ (exactly h₂ ∗ F) := by
    have := SepProp.Satisfies.mono (sepConj_mono_left (Lend.exactly_union_split hd)) hm
    rwa [sepConj_assoc] at this
  have hm3 := Lend.sat_toRO hp hm2
  have hm4 : m ⊨ exactly hl' ∗ (exactly (Lend.roImage h₁) ∗ (exactly h₂ ∗ F)) := by
    have := SepProp.Satisfies.mono
      (sepConj_mono_left (Lend.exactly_dup (fun a c hc => Lend.roImage_cells_ro hp hc) hsub)) hm3
    rwa [sepConj_assoc] at this
  have hm6 := (SepProp.Satisfies.drop_mid (SepProp.Satisfies.drop_mid hm4))
  exact SepProp.Satisfies.mono (sepConj_mono_left (Lend.exactly_le hL)) hm6

/-- A word list made read-only. -/
theorem sat_ro {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp} {m : DataMem}
    (h : m ⊨ (a ↦₆₄* ws) ∗ F) : m ⊨ (a ↦₆₄ᵣ* ws) ∗ F :=
  sat_lend (Lends.pointsToWords64 a ws) h

/-- A word list made read-only, found by an entailment. -/
theorem sat_ro_ent {a : BitVec 64} {ws : List (BitVec 64)} {P F : SepProp} {m : DataMem}
    (he : P ⊢ (a ↦₆₄* ws) ∗ F) (h : m ⊨ P) : m ⊨ (a ↦₆₄ᵣ* ws) ∗ F :=
  sat_ro (SepProp.Satisfies.mono he h)

/-- The buffer given back, found by an entailment. -/
theorem sat_uncarve {lo a : BitVec 64} {k : Nat} {ws : List (BitVec 32)} {P F : SepProp} {m : DataMem}
    (h1 : lo.toNat ≤ a.toNat) (h2 : a.toNat + cB k < 2 ^ 64) (hl : ws.length = k)
    (he : P ⊢ (X86WP.Heap.pointsToWords32 a ws ∗ memRegion (a + BitVec.ofNat 64 (4 * k)) (cB k - 4 * k) ∗
        memRegion lo (a.toNat - lo.toNat)) ∗ F) (h : m ⊨ P) :
    m ⊨ memRegion lo ((a + BitVec.ofNat 64 (cB k)).toNat - lo.toNat) ∗ F :=
  SepProp.Satisfies.mono (entails_trans he (sepConj_mono_left (uncarve_at h1 h2 hl))) h

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem u32s_rsi (hs : List Handle) (hpos : 0 < hs.length) (h32 : hs.getD 0 0 < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 ((Leaf.u32s hs).getD 0 0#32))).toNat = hs.getD 0 0 := by
  cases hs with
  | nil => simp at hpos
  | cons h t =>
    have h32' : (h : Nat) < 2 ^ 32 := h32
    show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 h))).toNat = h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32',
      Nat.mod_eq_of_lt (Nat.lt_trans h32' (by decide)), Nat.mod_eq_of_lt h32']

theorem getD_get {α : Type} (l : List α) (j : Nat) (d : α) (h : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, h]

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

/-! ## The chunks -/

theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    (ROCells R ∗ (a ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro_give h hh x, fun x => ro_take h hh x⟩)

theorem roAcc_mem [XHost] {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

theorem roAcc_rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by omega)

theorem InRO.cons {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (c : BitVec 64 × List (BitVec 64))
    (h : InRO R a rec) : InRO (c :: R) a rec := by
  obtain ⟨c', hc, o, h1, h2, h3⟩ := h
  exact ⟨c', List.mem_cons_of_mem _ hc, o, h1, h2, h3⟩

theorem InRO.head (a : BitVec 64) (rec : List (BitVec 64)) (R : RO) : InRO ((a, rec) :: R) a rec :=
  ⟨(a, rec), List.mem_cons_self, 0, by simp, by simp, by simp⟩

theorem csIn_cons {R : RO} {b : Blk} {a : BitVec 64} {c : CValH × Nat} (d : BitVec 64 × List (BitVec 64))
    (h : G2.CsIn R b a c) : G2.CsIn (d :: R) b a c := by
  obtain ⟨cw, h1, h2⟩ := h
  exact ⟨cw, InRO.cons d h1, h2⟩

theorem msIn_cons {R : RO} {b : Blk} {cs a : BitVec 64} {ms : MemberShape} (d : BitVec 64 × List (BitVec 64))
    (h : G2.MsIn R b cs a ms) : G2.MsIn (d :: R) b cs a ms := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨e, InRO.cons d h1, h2, h3, h4, h5, h6, h7, h8, fun j hj => csIn_cons d (h9 j hj)⟩

theorem lpsIn_cons {R : RO} {L : BitVec 64} {lps : List Handle} (d : BitVec 64 × List (BitVec 64))
    (h : LpsIn R L lps) : LpsIn (d :: R) L lps := by
  obtain ⟨lw, h1, h2⟩ := h
  exact ⟨lw, InRO.cons d h1, h2⟩

/-- **The new header stands for the new block**: a copy of `p`'s header with `SH_RESSORT` = `s` and the flag word
kept but for bit 1, put in front of the chunks. -/
theorem shapeHdr_ws {R : RO} {b : Blk} {p : BlockShape} {hdr hdr1 : List (BitVec 64)} (r1 : BitVec 64)
    (s : Handle) (bb : Bool) (hs : G2.ShapeHdr R b p hdr) (hl1 : hdr1.length = 9)
    (hj : ∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) (hs2 : (hi32 hdr1 2).toNat = s)
    (hb : ∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i) :
    G2.ShapeHdr ((r1, hdr1) :: R) b { p with resSort := s, isProp := bb } hdr1 := by
  obtain ⟨-, hK, hNP, -, hL, hLps, hMs⟩ := hs
  refine ⟨hl1, ?_, ?_, hs2, ?_, ?_, ?_⟩
  · have e := hj 0 (by decide) (by decide)
    simp only [ShK, lo32] at hK ⊢; rw [e]; exact hK
  · have e := hj 1 (by decide) (by decide)
    simp only [hi32] at hNP ⊢; rw [e]; exact hNP
  · simp only [ShLarge] at hL ⊢; rw [hb 0 (by decide)]; exact hL
  · rw [hj 4 (by decide) (by decide)]; exact lpsIn_cons _ hLps
  · intro i hi
    simp only [G2.shCtors, G2.shMembers]
    rw [hj 7 (by decide) (by decide), hj 6 (by decide) (by decide)]
    exact msIn_cons _ (hMs i hi)

/-! ## The store's handles, kept when the store grows -/

theorem liveL_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : Leaf.LiveL st h) : Leaf.LiveL st' h := by
  unfold Leaf.LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]; rfl

theorem liveNm_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : Leaf.LiveNm st h) : Leaf.LiveNm st' h := by
  unfold Leaf.LiveNm at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [ConLecheX86.Link.decodeN_ext hx hv]; rfl

theorem cvLiveN_ext {st st' : Store} {cv : CValH} (hx : st.Ext st') (h : G2.CVLiveN st cv) :
    G2.CVLiveN st' cv :=
  ⟨h.1.ext hx, liveNm_ext hx h.2.1, fun n hn => liveNm_ext hx (h.2.2 n hn)⟩

theorem shapeLive_ext {st st' : Store} {p : BlockShape} (hx : st.Ext st') (h : G2.ShapeLive st p) :
    G2.ShapeLive st' p :=
  ⟨fun ms hm => ⟨cvLiveN_ext hx (h.1 ms hm).1, (h.1 ms hm).2.1.ext hx,
      fun c hc => cvLiveN_ext hx ((h.1 ms hm).2.2 c hc)⟩,
    liveL_ext hx h.2.1, fun n hn => liveNm_ext hx (h.2.2 n hn)⟩

theorem decodeL_ext' {st st' : Store} {h : Handle} (hx : st.Ext st') (hd : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeL_ext hx hu]; rfl

theorem liveL_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) : Leaf.LiveL st h := by
  unfold Leaf.LiveL
  cases hv : st.viewL? h with
  | none => rw [Store.decodeL, hv] at hd; simp at hd
  | some v => rfl

theorem lt32_of_decodeL {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeL h).isSome) : h < 2 ^ 32 := by
  have hne : st.viewL? h ≠ none := by
    intro h0
    rw [Store.decodeL, h0] at hd
    simp at hd
  obtain ⟨v, hv⟩ : ∃ v, st.node? h = some v := by
    unfold Store.viewL? at hne
    split at hne
    · exact ⟨_, ‹_›⟩
    · exact absurd rfl hne
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  omega

/-! ## The model, one step at a time -/

section Model

theorem bind_inv {α β : Type} {x : RM α} {f : α → RM β} {σ σ' : RState} {v : β}
    (h : (x >>= f) σ = .ok (v, σ')) : ∃ a σ1, x σ = .ok (a, σ1) ∧ f a σ1 = .ok (v, σ') := by
  cases hx : x σ with
  | error e => rw [RM.bind_err hx] at h; cases h
  | ok p =>
    obtain ⟨a, σ1⟩ := p
    exact ⟨a, σ1, rfl, by rw [RM.bind_ok hx] at h; exact h⟩

theorem fail_ne {α : Type} {e : CheckError} {σ σ' : RState} {v : α}
    (h : (@fail RState α e) σ = .ok (v, σ')) : False := by
  cases h

theorem cst_fst {I : IndCtx RState} {n : Nat} {cv : CValH} {σ σ' : RState} {v : CValH × Handle}
    (h : @checkSumTele RState I n cv σ = .ok (v, σ')) : v.1 = cv := by
  unfold checkSumTele at h
  obtain ⟨r, σ1, -, h⟩ := bind_inv h
  rcases r with _ | ⟨_, body⟩
  · exact (fail_ne h).elim
  · obtain ⟨tg, σ2, -, h⟩ := bind_inv h
    split at h
    · obtain ⟨vs, σ3, -, h⟩ := bind_inv h
      rcases vs with _ | s
      · cases h
      · cases h; rfl
    · exact (fail_ne h).elim

theorem cbt_fst {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {ms : MemberShape}
    {σ σ' : RState} {v : CValH × Handle}
    (h : @checkBlockTeleF2 RState I mode fe nP ms σ = .ok (v, σ')) : v.1 = ms.cvT := by
  unfold checkBlockTeleF2 at h
  obtain ⟨_, σ1, -, h⟩ := bind_inv h
  obtain ⟨⟨cvTa, s⟩, σ2, h2, h⟩ := bind_inv h
  have e := cst_fst h2
  obtain ⟨r, σ3, -, h⟩ := bind_inv h
  rcases r with _ | q
  · exact (fail_ne h).elim
  · obtain ⟨srt, σ4, -, h⟩ := bind_inv h
    split at h
    · cases h; exact e
    · exact (fail_ne h).elim

theorem withSort_eq {I : IndCtx RState} {p p1 : BlockShape} {s : Handle} {σ σ' : RState}
    (h : @BlockShape.withSortF2 RState I p s σ = .ok (p1, σ')) :
    ∃ b, p1 = { p with resSort := s, isProp := b } := by
  unfold BlockShape.withSortF2 at h
  obtain ⟨z, σ1, -, h⟩ := bind_inv h
  obtain ⟨eq, σ2, -, h⟩ := bind_inv h
  cases h
  exact ⟨_, rfl⟩

/-- `blockCapsAt`'s answer at a member: its lists and counts (the two flags any). -/
theorem caps_eq {I : IndCtx RState} {p : BlockShape} {mi : Nat} {isRec : Bool} {ms : MemberShape}
    {caps : IndCapsH} {σ σ' : RState} (hm : p.members[mi]? = some ms)
    (h : @blockCapsAt RState I p mi isRec σ = .ok (caps, σ')) :
    ∃ e nz, caps = IndCapsH.mk e p.memberNames p.nP ms.nIdx (ms.ctors.map (·.1.name)) nz none := by
  unfold blockCapsAt at h
  obtain ⟨nz, σ1, -, h⟩ := bind_inv h
  rw [hm] at h
  dsimp only at h
  rcases hc : ms.ctors with _ | ⟨c, _ | ⟨c', cs'⟩⟩ <;> rw [hc] at h <;> cases h
  · exact ⟨false, nz, rfl⟩
  · exact ⟨_, nz, rfl⟩
  · exact ⟨false, nz, rfl⟩

variable (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)

/-- **The members' telescopes run in order**: `ss` the sorts, each former checked at its telescope. -/
def TR : List MemberShape → RState → List Handle → RState → Prop
  | [], σ, ss, σ' => ss = [] ∧ σ' = σ
  | ms :: l, σ, ss, σ' => ∃ s σ1 ss', ss = s :: ss' ∧
      @checkBlockTeleF2 RState I mode fe nP ms σ = .ok ((ms.cvT, s), σ1) ∧ TR l σ1 ss' σ'

variable {I mode fe nP}

theorem TR.nil (σ : RState) : TR I mode fe nP [] σ [] σ := ⟨rfl, rfl⟩

theorem TR.snoc {l : List MemberShape} {σ σ1 σ2 : RState} {ss : List Handle} {ms : MemberShape} {s : Handle}
    (h : TR I mode fe nP l σ ss σ1) (hc : @checkBlockTeleF2 RState I mode fe nP ms σ1 = .ok ((ms.cvT, s), σ2)) :
    TR I mode fe nP (l ++ [ms]) σ (ss ++ [s]) σ2 := by
  induction l generalizing σ ss with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, σ2, [], rfl, hc, rfl, rfl⟩
  | cons m l ih =>
    obtain ⟨s', σ', ss', rfl, h1, h2⟩ := h
    exact ⟨s', σ', ss' ++ [s], rfl, h1, ih h2⟩

theorem TR.teles {l : List MemberShape} {σ σ' : RState} {ss : List Handle} (h : TR I mode fe nP l σ ss σ') :
    @checkBlockTelesF2 RState I mode fe nP l σ = .ok ((l.map (·.cvT)).zip ss, σ') := by
  induction l generalizing σ ss with
  | nil => obtain ⟨rfl, rfl⟩ := h; rfl
  | cons m l ih =>
    obtain ⟨s', σ1, ss', rfl, h1, h2⟩ := h
    show (do let r ← @checkBlockTeleF2 RState I mode fe nP m σ; _) = _
    rw [h1]
    show (do let rs ← @checkBlockTelesF2 RState I mode fe nP l σ1; _) = _
    rw [ih h2]
    rfl

/-- **After the formers' stage**: every run of the cons from the state after `ib_with_sort` is a run of the whole. -/
theorem stage1 {p p1 : BlockShape} {isRec : Bool} {ms₀ : MemberShape} {rest : List MemberShape}
    {σ0 σ1 σk σA σW : RState} {s₀ : Handle} {ss : List Handle}
    (hm : p.members = ms₀ :: rest)
    (h0 : @checkBlockTeleF2 RState I mode fe p.nP ms₀ σ0 = .ok ((ms₀.cvT, s₀), σ1))
    (hr : TR I mode fe p.nP rest σ1 ss σk)
    (hA : @checkBlockAgreeF2 RState I mode fe p.nP ms₀.cvT s₀ ((rest.map (·.cvT)).zip ss) σk = .ok ((), σA))
    (hW : @BlockShape.withSortF2 RState I p s₀ σA = .ok (p1, σW)) (v : EnvV) (σ' : RState)
    (hc : @consBlockInds RState I p1 isRec (p.members.map (·.declared)) 0 fe σW = .ok (v, σ')) :
    @checkBlockIndsF2 RState I mode fe p isRec σ0 = .ok ((v, p1), σ') := by
  unfold checkBlockIndsF2
  rw [hm]
  rw [hm] at hc
  show (do let r ← @checkBlockTeleF2 RState I mode fe p.nP ms₀ σ0; _) = _
  rw [h0]
  show (do let r ← @checkBlockTelesF2 RState I mode fe p.nP rest σ1; _) = _
  rw [hr.teles]
  show (do let r ← @checkBlockAgreeF2 RState I mode fe p.nP ms₀.cvT s₀ _ σk; _) = _
  rw [hA]
  show (do let r ← @BlockShape.withSortF2 RState I p s₀ σA; _) = _
  rw [hW]
  show (do let r ← @consBlockInds RState I p1 isRec _ 0 fe σW; _) = _
  rw [hc]
  rfl

/-- **The push loop's run** after `i` members: every run of the rest of the cons from the state and view after them
is a run of the whole. -/
def DoneP (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe0 : EnvV) (σ0 : RState) (p p1 : BlockShape) (isRec : Bool) (i : Nat) (fei : EnvV) (σi : RState) :
    Prop :=
  ∀ v σ', @consBlockInds RState I p1 isRec ((p.members.map (·.declared)).drop i) i fei σi = .ok (v, σ') →
    @checkBlockIndsF2 RState I mode fe0 p isRec σ0 = .ok ((v, p1), σ')

theorem DoneP.step {fe0 fei : EnvV} {σ0 σi σc : RState} {p p1 : BlockShape} {isRec : Bool} {i : Nat}
    {caps : IndCapsH} (hi : i < p.members.length) (hd : DoneP I mode fe0 σ0 p p1 isRec i fei σi)
    (hc : @blockCapsAt RState I p1 i isRec σi = .ok (caps, σc)) :
    DoneP I mode fe0 σ0 p p1 isRec (i + 1) (fei.pushOvl (.indInfo p.members[i].declared caps))
      (IndCtx.bumpGen σc) := by
  intro v σ' h
  apply hd v σ'
  have hl : i < (p.members.map (·.declared)).length := by simpa using hi
  rw [List.drop_eq_getElem_cons hl]
  show (do let caps ← @blockCapsAt RState I p1 i isRec; _) σi = _
  rw [RM.bind_ok hc]
  simp only [List.getElem_map]
  exact h

theorem DoneP.last {fe0 fei : EnvV} {σ0 σi : RState} {p p1 : BlockShape} {isRec : Bool} {i : Nat}
    (hi : i = p.members.length) (hd : DoneP I mode fe0 σ0 p p1 isRec i fei σi) :
    @checkBlockIndsF2 RState I mode fe0 p isRec σ0 = .ok ((fei, p1), σi) := by
  apply hd fei σi
  rw [List.drop_of_length_le (by simp [hi])]
  rfl

end Model

theorem pure_inv {σ σ' : RState} {v : Unit} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  cases h; rfl

theorem node?_ext' {st st' : Store} {h : Handle} {v : Node} (hx : st.Ext st') (hv : st.node? h = some v) :
    st'.node? h = some v := by
  unfold Store.node? at hv ⊢
  cases he : st.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some e => rw [he] at hv; rw [hx.nodes h e he]; exact hv

/-- A region cut in two at a given address. -/
theorem msplit (a b : BitVec 64) (i j n : Nat) (hn : i + j = n) (hb : b = a + BitVec.ofNat 64 i)
    (h : n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b j := by
  subst hb; subst hn; exact memRegion_split a i j h

/-- The descriptor's 64 bytes as `ib_check_inds` writes them: words 0, the two halves of word 1, word 2, words 3..7. -/
theorem split64 (D : BitVec 64) : memRegion D 64 = memRegion D 8 ∗ (memRegion (D + 8#64) 4 ∗
    (memRegion (D + 12#64) 4 ∗ (memRegion (D + 16#64) 8 ∗ memRegion (D + 24#64) 40))) := by
  rw [msplit D (D + 8#64) 8 56 64 rfl rfl (by decide),
    msplit (D + 8#64) (D + 12#64) 4 52 56 rfl (by bv_omega) (by decide),
    msplit (D + 12#64) (D + 16#64) 4 48 52 rfl (by bv_omega) (by decide),
    msplit (D + 16#64) (D + 24#64) 8 40 48 rfl (by bv_omega) (by decide)]

theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (hk : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 (8 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pointsTo64_memRegion a v) (ih (a + 8#64) (by simp at hk; omega))

/-- Two 32-bit cells are the 64-bit word of their halves. -/
theorem halves_eq (a : BitVec 64) (x y : BitVec 32) :
    (a ↦₆₄ BitVec.ofNat 64 (x.toNat + 2 ^ 32 * y.toNat)) = ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) := by
  rw [pointsTo64_halves]
  have hx := x.isLt; have hy := y.isLt
  congr 2
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

/-- The descriptor's eight words from its written parts. -/
theorem desc_eq (D w0 w2 : BitVec 64) (x y : BitVec 32) (rest : List (BitVec 64)) :
    (D ↦₆₄* (w0 :: BitVec.ofNat 64 (x.toNat + 2 ^ 32 * y.toNat) :: w2 :: rest)) =
      ((D ↦₆₄ w0) ∗ (((D + 8#64) ↦₃₂ x) ∗ (((D + 12#64) ↦₃₂ y) ∗ (((D + 16#64) ↦₆₄ w2) ∗
        ((D + 24#64) ↦₆₄* rest))))) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, halves_eq, sepConj_assoc]
  rw [show D + 8#64 + 4#64 = D + 12#64 by bv_omega, show D + 8#64 + 8#64 = D + 16#64 by bv_omega,
    show D + 16#64 + 8#64 = D + 24#64 by bv_omega]

theorem w1_lo (x y : BitVec 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 (x.toNat + 2 ^ 32 * y.toNat))).toNat = x.toNat := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem w1_hi (x y : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (x.toNat + 2 ^ 32 * y.toNat) >>> 32)).toNat = y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem capsW0_toNat (v : IndCapsH) : (G2.capsW0 v).toNat = 4 + 2 ^ 16 * v.eta.toNat + 2 ^ 17 * v.neverZero.toNat := by
  unfold G2.capsW0
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h1 := Bool.toNat_le v.eta; have h2 := Bool.toNat_le v.neverZero
  omega

theorem capsW3_toNat (v : IndCapsH) (h1 : v.nparams < 2 ^ 32) (h2 : v.nIdx < 2 ^ 32) :
    (G2.capsW3 v).toNat = v.nparams + 2 ^ 32 * v.nIdx := by
  unfold G2.capsW3; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

/-- A conversion of a part of the memory, the rest found by an entailment. -/
theorem sat_conv {X Y P F : SepProp} {m : DataMem} (he : P ⊢ X ∗ F) (hxy : X ⊢ Y) (h : m ⊨ P) : m ⊨ Y ∗ F :=
  SepProp.Satisfies.mono (entails_trans he (sepConj_mono_left hxy)) h

/-- The room's bytes after one member: the old junk, the descriptor, the two capability lists, as one span. -/
theorem junk_push (r1 D rt1 rt2 : BitVec 64) (dw aw cw : List (BitVec 64)) (hdw : dw.length = 8)
    (h1 : r1.toNat + 72 ≤ D.toNat) (h2 : rt1.toNat = D.toNat + 64)
    (h3 : rt2.toNat = rt1.toNat + 8 * aw.length + 8 * cw.length) :
    memRegion (r1 + 72#64) (D.toNat - (r1.toNat + 72)) ∗ ((D ↦₆₄* dw) ∗
        G2.WRCells [(rt1, aw), (rt1 + BitVec.ofNat 64 (8 * aw.length), cw)]) ⊢
      memRegion (r1 + 72#64) (rt2.toNat - (r1.toNat + 72)) := by
  have hD := D.isLt; have hr2 := rt2.isLt
  rw [msplit (r1 + 72#64) D (D.toNat - (r1.toNat + 72)) (64 + (8 * aw.length + 8 * cw.length))
      (rt2.toNat - (r1.toNat + 72)) (by omega)
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega),
    msplit D rt1 64 (8 * aw.length + 8 * cw.length) _ rfl
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega),
    msplit rt1 (rt1 + BitVec.ofNat 64 (8 * aw.length)) (8 * aw.length) (8 * cw.length) _ rfl rfl (by omega)]
  simp only [G2.WRCells, sepConj_emp]
  refine sepConj_mono (entails_refl _) (sepConj_mono ?_ ?_)
  · have := words64_region D dw (by omega); rwa [hdw] at this
  · exact sepConj_mono (words64_region _ _ (by omega)) (words64_region _ _ (by omega))

/-- The five frame words below the return cell as stack bytes. -/
theorem frame5r (r v0 v1 v2 v3 v4 : BitVec 64) :
    (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ⊢
      memRegion r 40 := by
  refine entails_trans ?_ (words64_region r [v0, v1, v2, v3, v4] (by simp))
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show r + 8#64 + 8#64 = r + 16#64 by bv_omega, show r + 16#64 + 8#64 = r + 24#64 by bv_omega,
    show r + 24#64 + 8#64 = r + 32#64 by bv_omega]
  exact entails_refl _

theorem area_split40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 40) 40 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 40) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The cut table -/

section Regions

variable [XHost] (T : TierI) (FA : RO → BitVec 64 → BlockShape → Prop)

/-- The members' count `k`. -/
abbrev nK (a : IArgs T CiA) : Nat := a.a.p.members.length

/-- The saved `isRec` word (`[rsp]`). -/
abbrev iw (a : IArgs T CiA) : BitVec 64 := BitVec.ofNat 64 a.a.isRec.toNat

structure GT where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  ss : List Handle
  ws : List (BitVec 32)

structure GP where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  fe : EnvV
  r1 : BitVec 64
  hdr : List (BitVec 64)
  hdr1 : List (BitVec 64)
  p1 : BlockShape

inductive Cut (T : TierI) | entry | room | tele (g : GT T) | push (g : GP T)

/-- The saved registers and the `isRec` word below the return cell (`t` the entry). -/
def FrameW (a : IArgs T CiA) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ iw T a)

/-- What holds at every cut after the entry. -/
def Base (nd : Nat) (a : IArgs T CiA) (t s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ciIC T FA nd).args a s0 ∧ (ciIC T FA nd).acc a s0

/-- What `ib_with_sort` answered (`withSortIC`'s out), at the new block `p1`. -/
def WsOut (a : IArgs T CiA) (hdr hdr1 : List (BitVec 64)) (p1 : BlockShape) : Prop :=
  InRO a.a.R a.a.pa hdr ∧ G2.ShapeHdr a.a.R a.a.b a.a.p hdr ∧ hdr1.length = 9 ∧
    (∀ j, j ≠ 2 → j ≠ 3 → hdr1.getD j 0#64 = hdr.getD j 0#64) ∧ lo32 hdr1 2 = lo32 hdr 2 ∧
    (hi32 hdr1 2).toNat = p1.resSort ∧ hi32 hdr1 3 = hi32 hdr 3 ∧ (lo32 hdr1 3).getLsbD 1 = p1.isProp ∧
    (∀ i, i ≠ 1 → (lo32 hdr1 3).getLsbD i = (lo32 hdr 3).getLsbD i)

def RoomPre (nd : Nat) (h0 : List (BitVec 64)) (a : IArgs T CiA) (t s : MachineData) : Prop :=
  Base T FA nd a t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec.toNat = cB (nK T a) ∧ 0 < nK T a ∧ InRO a.a.R a.a.pa h0 ∧ G2.ShapeHdr a.a.R a.a.b a.a.p h0

def TelePre (nd : Nat) (h0 : List (BitVec 64)) (a : IArgs T CiA) (t : MachineData) (g : GT T) (s : MachineData) :
    Prop :=
  Base T FA nd a t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (cB (nK T a)) ∧
    a.lim.toNat + cB (nK T a) + 40 ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.rbp.toBitVec.toNat = cB (nK T a) ∧ s.regs.r12.toBitVec.toNat = g.i ∧
    s.regs.r13.toBitVec = G2.MsAddr h0 g.i ∧ g.i < nK T a ∧ InRO a.a.R a.a.pa h0 ∧
    G2.ShapeHdr a.a.R a.a.b a.a.p h0 ∧ g.ss.length = g.i ∧ g.ws.length = nK T a ∧ g.ws.take g.i = Leaf.u32s g.ss ∧
    (∀ h ∈ g.ss, (g.σ.store.decodeL h).isSome) ∧
    TR T.I a.a.mode a.fe a.a.p.nP (a.a.p.members.take g.i) a.σ g.ss g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    (∀ ms ∈ a.a.p.members.take g.i, 3 * (a.a.p.nP + ms.nIdx) < 2 ^ 32)

def PushPre (nd : Nat) (a : IArgs T CiA) (t : MachineData) (g : GP T) (s : MachineData) : Prop :=
  Base T FA nd a t s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧
    a.lim.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rbx.toBitVec = g.r1 ∧
    s.regs.r12.toBitVec.toNat = g.i ∧ s.regs.r13.toBitVec = G2.MsAddr g.hdr g.i ∧ g.i < nK T a ∧
    WsOut T a g.hdr g.hdr1 g.p1 ∧ (∃ s b, g.p1 = { a.a.p with resSort := s, isProp := b }) ∧
    G2.ShapeIn ((g.r1, g.hdr1) :: a.a.R) a.a.b g.r1 g.p1 ∧ FA ((g.r1, g.hdr1) :: a.a.R) g.r1 g.p1 ∧
    G2.ShapeLive g.σ.store g.p1 ∧
    DoneP T.I a.a.mode a.fe a.σ a.a.p g.p1 a.a.isRec g.i g.fe g.σ ∧
    KRep T.V g.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.r1.toNat ∧ g.r1.toNat + 72 ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
    (∀ ms ∈ a.a.p.members, 3 * (a.a.p.nP + ms.nIdx) < 2 ^ 32)

/-- The reduction state's cells, the room, the chunks and BLOCK, at the image `x`, the fuel `φ`, the top `rt`. -/
abbrev Core (a : IArgs T CiA) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells)

def cuts2 (nd : Nat) (h0 : List (BitVec 64)) (a : IArgs T CiA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "ib_check_inds"
    | .room => "ib_check_inds__room"
    | .tele _ => "ib_check_inds__tele"
    | .push _ => "ib_check_inds__push"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ciIC T FA nd).args a s ∧ (ciIC T FA nd).acc a s ∧
        RdOK s.regs.rsp.toBitVec 8
    | .room => RoomPre T FA nd h0 a t
    | .tele g => TelePre T FA nd h0 a t g
    | .push g => PushPre T FA nd a t g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ciIC T FA nd).pre a t.noMem ∗ R))
    | .room => fun _ => SepProp.Satisfies (FrameW T a ra t ∗
        ((Core T a a.x a.φ a.rt ∗ memRegion a.lo ((t.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat)) ∗ R))
    | .tele g => fun s => SepProp.Satisfies (FrameW T a ra t ∗
        ((Core T a g.x g.φ g.rt ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗
        (IbList s.regs.rsp.toBitVec g.ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * nK T a))
          (cB (nK T a) - 4 * nK T a)) ∗ R))
    | .push g => fun s => SepProp.Satisfies (FrameW T a ra t ∗
        ((Core T a g.x g.φ g.rt ∗ (memRegion a.rt (g.r1.toNat - a.rt.toNat) ∗ (g.r1 ↦₆₄ᵣ* g.hdr1) ∗
            memRegion (g.r1 + 72#64) (g.rt.toNat - (g.r1.toNat + 72))) ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66
    | .room => fun _ => 2 ^ 65
    | .tele g => fun _ => 2 ^ 64 - g.i
    | .push g => fun _ => 2 ^ 62 - g.i

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (h0 : List (BitVec 64)) (a : IArgs T CiA)
    (hin0 : InRO a.a.R a.a.pa h0) (hsh0 : G2.ShapeHdr a.a.R a.a.b a.a.p h0) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts2 T FA nd h0 a R ra t).Region ((ciIC T FA nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hrs⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hshape, hlive⟩, hsi, hdecl, hnode, hfa, -⟩, hrep, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hroa, hba⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hlo40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hl9 : h0.length = 9 := hsh0.1
  have hin0' := hin0
  have hrd0 := roAcc_rd hroa hin0
  rw [← hdi] at hin0 hrd0
  rw [hl9] at hrd0
  have hk0 : (lo32 h0 0).toNat = nK T a := hsh0.2.1
  have hk32 : nK T a < 2 ^ 32 := hk0 ▸ (lo32 h0 0).isLt
  have hkv : (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0))).toNat = nK T a := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hk0
  have hiw : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = iw T a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hsi]
    simp only [iw, BitVec.toNat_ofNat]
    cases a.a.isRec <;> rfl
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 40) 40 ∗
    ((Core T a a.x a.φ a.rt ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* h0) ∗
      memRegion a.lo ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [ciIC, ibC, hsp, Core, MachineData.noMem]
    rw [← hsp, area_split40 hlo40]
    conv => lhs; rw [← ro_eq hin0]
    xent
  obtain ⟨hsr, hsw⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard (by omega)
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  ·
    have hne : (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0)) == 0#64) = false := by assumption
    have hpos : 0 < nK T a := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0))).toNat ≠ 0 :=
        fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    xcut .room
    · have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
      refine ⟨⟨hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, ?_, ?_, by rw [hrt]; exact hal,
        ⟨s, hsp, hargs, hacc⟩⟩, by rw [hrt], hdi, ?_, hpos, hin0', hsh0⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0)) * 4#64 + 15#64 &&&
          18446744073709551600#64).toNat = _
        have h4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0)) * 4#64 + 15#64).toNat =
            4 * nK T a + 15 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, hkv, BitVec.toNat_ofNat]; omega
        rw [and_m16_toNat', h4]; rfl
    · simp only [FrameW, Core] at hm ⊢
      have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
      rw [hrt, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← ro_eq hin0]
      rw [hiw] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_room {k : Nat} (hk : XInfixAt code k) (nd : Nat) (h0 : List (BitVec 64)) (a : IArgs T CiA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T FA nd h0 a R ra t).Region ((ciIC T FA nd).Outcome 0 a R ra t) .room := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, hsp, hbx, hbp, hpos, hin0, hsh0⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, hshape, hlive⟩, -, -, -, -⟩, hrep, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hroa, hba⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS' ▸ hka.1.1
  have hl9 : h0.length = 9 := hsh0.1
  have hin0' := hin0
  have hrd0 := roAcc_rd hroa hin0
  rw [← hbx] at hin0 hrd0
  rw [hl9] at hrd0
  have htl := t.regs.rsp.toBitVec.isLt
  have hrsp40 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [Core, KnotWords, LimitCell]
  rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS'], ← ro_eq hin0]
  xstep 20
  · xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  · xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent))
  have hlt1 : s.regs.rsp.toBitVec.ult a.lim = false := by assumption
  have hlt2 : BitVec.ult (s.regs.rsp.toBitVec - a.lim) s.regs.rbp.toBitVec = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt1 hlt2
  have hsub : (s.regs.rsp.toBitVec - a.lim).toNat = s.regs.rsp.toBitVec.toNat - a.lim.toNat := by
    simp only [BitVec.toNat_sub]; have := a.lim.isLt; omega
  have hroomB : a.lim.toNat + cB (nK T a) ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hcl := cB_le (nK T a)
  have hcg := cB_ge (nK T a)
  have hcb : s.regs.rbp.toBitVec = BitVec.ofNat 64 (cB (nK T a)) := by
    apply BitVec.eq_of_toNat_eq; rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold cStackSlack at hlim
  refine wpS_carve (lo := a.lo) (r := s.regs.rsp.toBitVec) (c := s.regs.rbp.toBitVec) (k := nK T a)
    (F := ?F1) (by omega) hcb (by rw [← hsp]; xent) fun ws hwl => ?_
  xrun hk
  xcut (.tele ⟨0, a.σ, a.x, a.φ, a.rt, [], ws⟩)
  · refine ⟨⟨hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, by rw [hcb, hsp], by omega, hbx, hbp,
      rfl, ?_, hpos, hin0', hsh0, rfl, hwl, by simp, by simp, TR.nil _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
      Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom, by simp⟩
    simp [G2.MsAddr, G2.shMembers]
  · simp only [Core, KnotWords, LimitCell]
    rw [Nat.sub_self, memRegion_zero]
    rw [show s.regs.r14.toBitVec + 56#64 = a.S + 56#64 by rw [hS'], ro_eq hin0] at hm
    xsep hm
  all_goals omega

set_option maxHeartbeats 16000000 in
theorem r_tele {k : Nat} (hk : XInfixAt code k) (nd nt ng nw : Nat) (hsl : 72 + nd ≤ cStackSlack)
    (hle : nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd)
    (htl : (ConLecheX86.F2.Prove.F11.G2.teleC T nt).Meets 0 (Kraken.Labels.label! "ib_check_tele"))
    (hag : (ConLecheX86.F2.Prove.F11.G2.agreeC T ng).Meets 0 (Kraken.Labels.label! "ib_check_agree"))
    (hws : (withSortIC T nw).Meets 0 (Kraken.Labels.label! "ib_with_sort"))
    (h0 : List (BitVec 64)) (a : IArgs T CiA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GT T) :
    (cuts2 T FA nd h0 a R ra t).Region ((ciIC T FA nd).Outcome 0 a R ra t) (.tele g) := by
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, hsp, hlt, hbx, hbp, h12, h13, hilt, hin0,
    hsh0, hssl, hwl, hwt, hssd, htr, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hnb⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, hshape, hlive⟩, hsi, hdecl, hnode, hfa, htopb⟩, -, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hroa, hba⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hl9 : h0.length = 9 := hsh0.1
  have hin0' := hin0
  have hrd0 := roAcc_rd hroa hin0
  rw [← hbx] at hin0 hrd0
  rw [hl9] at hrd0
  have hk0 : (lo32 h0 0).toNat = nK T a := hsh0.2.1
  have hk32 : nK T a < 2 ^ 32 := hk0 ▸ (lo32 h0 0).isLt
  have hcl := cB_le (nK T a)
  have hcg := cB_ge (nK T a)
  have hcm := cB_mod (nK T a)
  have htl' := t.regs.rsp.toBitVec.isLt
  unfold cStackSlack at hlim hsl
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 - cB (nK T a) := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbw : WrOK s.regs.rsp.toBitVec (4 * nK T a) := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := a.lo.isLt; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 48 + cB (nK T a)) (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (48 + cB (nK T a)) = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
      omega
    rwa [e] at h1
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hiK : g.i < a.a.p.members.length := hilt
  have hlv := shapeLive_ext hext hlive
  simp only [Core]
  rw [← ro_eq hin0]
  xrun hk
  refine ConLecheX86.F2.Prove.F11.G2.wpS_callIX T (F := ?F1) (by xtgt) htl
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨a.a.toShA, g.i⟩⟩ : IArgs T G2.TeleA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt, G2.teleSig]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    refine ⟨⟨?_, hshape, hlv⟩, hiK, ⟨h0, hin0', hsh0, ?_⟩, htopb⟩
    · show s.regs.rbx.toBitVec = a.a.pa
      exact hbx
    · show s.regs.r13.toBitVec = _
      exact h13
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (32 + nt) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => exact ⟨hroa, hba⟩
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
    obtain ⟨hv, hvd⟩ := hres1
    have hv' : s1.regs.rax.toBitVec.toNat = v.2 := hv
    dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
    have hgi : a.a.p.members.getD g.i default = a.a.p.members[g.i] := by
      simp [List.getD_eq_getElem?_getD, hiK]
    rw [hgi] at hM1
    have hv1 := cbt_fst hM1
    have hvlt : v.2 < 2 ^ 32 := lt32_of_decodeL hrep1.1 hvd
    have hwv : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v.2 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv']
    have hkv : (BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0))).toNat = nK T a := by
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hk0
    have hr12 : (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1 := by
      rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; omega
    have hM1' : @checkBlockTeleF2 RState T.I a.a.mode a.fe a.a.p.nP a.a.p.members[g.i] g.σ =
        .ok ((a.a.p.members[g.i].cvT, v.2), σ1) := by
      rw [← hv1]; exact hM1
    have htr1 : TR T.I a.a.mode a.fe a.a.p.nP (a.a.p.members.take (g.i + 1)) a.σ (g.ss ++ [v.2]) σ1 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiK]
      exact TR.snoc htr hM1'
    have hws1 : (g.ws.set g.i (BitVec.ofNat 32 v.2)).take (g.i + 1) = Leaf.u32s (g.ss ++ [v.2]) := by
      rw [take_set_succ _ _ (by omega), hwt]; simp [Leaf.u32s]
    have hssd1 : ∀ h ∈ g.ss ++ [v.2], (σ1.store.decodeL h).isSome := by
      intro h hh
      rcases List.mem_append.mp hh with hh | hh
      · exact decodeL_ext' hext1 (hssd h hh)
      · rw [List.mem_singleton] at hh; rw [hh]; exact hvd
    have hbi : 3 * (a.a.p.nP + a.a.p.members[g.i].nIdx) < 2 ^ 32 := by
      simpa [List.getD_eq_getElem?_getD, hiK] using hx1
    have hnb1 : ∀ ms ∈ a.a.p.members.take (g.i + 1), 3 * (a.a.p.nP + ms.nIdx) < 2 ^ 32 := by
      intro ms hms
      rw [List.take_add_one, List.getElem?_eq_getElem hiK, Option.toList_some] at hms
      rcases List.mem_append.mp hms with hms | hms
      · exact hnb ms hms
      · rw [List.mem_singleton] at hms; rw [hms]; exact hbi
    delta IAt
    dsimp only
    xrun hk
    ·
      have hne : (s.regs.r12.toBitVec + 1#64 == BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0))) =
          false := by assumption
      have hi1 : g.i + 1 < nK T a := by
        have h1 := beq_eq_false_iff_ne.1 hne
        have h2 : g.i + 1 ≠ nK T a := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hr12, hkv]; exact h))
        omega
      xcut (.tele ⟨g.i + 1, σ1, x1, φ1, rt1, g.ss ++ [v.2], g.ws.set g.i (BitVec.ofNat 32 v.2)⟩)
      · refine ⟨⟨by first | rfl | exact hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, hsp, hlt, hbx,
          hbp, hr12, ?_, hi1, hin0', hsh0, by simp [hssl], by simp [hwl], hws1, hssd1, htr1, hrep1,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans hrt hrt1, hroom1,
          hnb1⟩
        show s.regs.r13.toBitVec + 40#64 = _
        rw [h13]; simp only [G2.MsAddr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [h12, hwv] at hm
        simp only [G2.teleSig, Core] at hm ⊢
        rw [← junk_join hrt hrt1, ← ro_eq hin0]
        xsep hm
      · omega
    ·
      have heq : s.regs.r12.toBitVec + 1#64 = BitVec.setWidth 64 (BitVec.setWidth 32 (h0.getD 0 0#64 >>> 0)) := by
        assumption
      have hik : g.i + 1 = nK T a := by rw [← hr12, ← hkv, heq]
      have hws' : g.ws.set g.i (BitVec.ofNat 32 v.2) = Leaf.u32s (g.ss ++ [v.2]) := by
        rw [← hws1, List.take_of_length_le (by simp [hwl]; omega)]
      have hssl' : (g.ss ++ [v.2]).length = nK T a := by simp [hssl]; omega
      have hss32 : ∀ h ∈ g.ss ++ [v.2], (σ1.store.decodeL h).isSome ∧ h < 2 ^ 32 :=
        fun h hh => ⟨hssd1 h hh, lt32_of_decodeL hrep1.1 (hssd1 h hh)⟩
      rw [h12, hwv, hws']
      xcallI hag with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
          ⟨a.a.toShA, s.regs.rsp.toBitVec, g.ss ++ [v.2]⟩⟩ : IArgs T G2.AgreeA) (frame := F2)
      case hmem =>
        simp only [IAt, G2.agreeSig, G2.teleSig]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs =>
        refine ⟨⟨hbx, hshape, shapeLive_ext (ConLecheX86.Model.Store.Ext.trans hext hext1) hlive⟩, rfl, hssl', by simp, hss32⟩
      case hrep => exact hrep1
      case htop => exact Nat.le_trans (Nat.le_trans hφ1 hφ) hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (64 + ng) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
      case hxacc => exact ⟨hroa, by rw [hssl']; exact RdOK.of_wr hbw⟩
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        dsimp only at hM2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        delta IAt
        dsimp only
        simp only [G2.agreeSig]
        have hul : 0 < (Leaf.u32s (g.ss ++ [v.2])).length := by simp [Leaf.u32s]
        have hrdb : RdOK s.regs.rsp.toBitVec (4 * nK T a) := RdOK.of_wr hbw
        xrun hk
        have hs0m : (g.ss ++ [v.2]).getD 0 0 ∈ g.ss ++ [v.2] := by
          rw [getD_get _ _ _ (by simp)]; exact List.getElem_mem _
        have hs0d : (σ2.store.decodeL ((g.ss ++ [v.2]).getD 0 0)).isSome := decodeL_ext' hext2 (hssd1 _ hs0m)
        have hs032 := (hss32 _ hs0m).2
        have hrsi : (BitVec.setWidth 32 (BitVec.setWidth 64 ((Leaf.u32s (g.ss ++ [v.2])).getD 0 0#32))).toNat =
            (g.ss ++ [v.2]).getD 0 0 := u32s_rsi _ (by simp) hs032
        xcallI hws with (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨a.a.toShA, (g.ss ++ [v.2]).getD 0 0⟩⟩ : IArgs T WsA) (frame := F3)
        case hmem =>
          simp only [IAt]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          exact ⟨⟨hbx, hshape, shapeLive_ext (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hlive⟩, hrsi, hs0d, hs032⟩
        case hrep => exact hrep2
        case htop => exact Nat.le_trans (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)) hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nw + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hroom2
        case hacc => exact hka2
        case hracc => exact hra.mono (Nat.le_trans (Nat.le_trans hrt hrt1) hrt2) hroom2.le2
        case hxacc => exact ⟨hroa, hba⟩
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
        case hret =>
          intro s3 p1 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
          dsimp only at hM3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
          delta IAt
          dsimp only
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine wpS_ex fun hdr => wpS_ex fun hdr1 => ?_
          simp only [sepConj_assoc, sepConj_pure_left_comm]
          refine wpS_pure fun ⟨hrax, hrt23, hinH, hshH, hl1, hj, h2, hs2, h3, hb1, hb⟩ => ?_
          have hrax' : s3.regs.rax.toBitVec = rt2 := hrax
          clear hrax
          subst hrax'
          have hwr2 : WrOK s3.regs.rax.toBitVec 72 := by
            have := (hra.mono (Nat.le_trans (Nat.le_trans hrt hrt1) hrt2) hroom2.le2).2.2.2
            refine this.within ?_
            rw [BitVec.sub_self]; have := hroom3.le2; simp only [BitVec.toNat_ofNat]; omega
          xrun hk
          obtain ⟨bb, rfl⟩ := withSort_eq hM3
          obtain ⟨ms₀, rest, hmr⟩ : ∃ ms₀ rest, a.a.p.members = ms₀ :: rest := by
            rcases hmm : a.a.p.members with _ | ⟨ms₀, rest⟩
            · simp only [nK, hmm, List.length_nil] at hilt; omega
            · exact ⟨ms₀, rest, rfl⟩
          have htrk := htr1
          rw [List.take_of_length_le (by simp only [nK] at hik; omega), hmr] at htrk
          obtain ⟨s₀', σ1', ss'', hss, hc0, hr⟩ := htrk
          cases v2
          have hA : @checkBlockAgreeF2 RState T.I a.a.mode a.fe a.a.p.nP ms₀.cvT s₀'
              ((rest.map (·.cvT)).zip ss'') σ1 = .ok ((), σ2) := by
            rw [hmr, hss] at hM2; exact hM2
          have hW : @BlockShape.withSortF2 RState T.I a.a.p s₀' σ2 =
              .ok ({ a.a.p with resSort := (g.ss ++ [v.2]).getD 0 0, isProp := bb }, σ3) := by
            rw [hss] at hM3 ⊢; exact hM3
          have hcb : s.regs.rbp.toBitVec = BitVec.ofNat 64 (cB (nK T a)) := by
            apply BitVec.eq_of_toNat_eq; rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hl3 := shapeLive_ext (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hext3) hlive
          xcut (.push ⟨0, σ3, x3, φ3, rt3, a.fe, s3.regs.rax.toBitVec, hdr, hdr1,
            { a.a.p with resSort := (g.ss ++ [v.2]).getD 0 0, isProp := bb }⟩)
          · refine ⟨⟨by first | rfl | exact hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, ?_, by omega,
              rfl, rfl, ?_, Nat.lt_of_le_of_lt (Nat.zero_le _) hilt, ⟨hinH, hshH, hl1, hj, h2, hs2, h3, hb1, hb⟩, ⟨_, bb, rfl⟩,
              ⟨hdr1, InRO.head _ _ _, shapeHdr_ws _ _ _ hshH hl1 hj hs2 hb⟩,
              hfa _ hdr hdr1 _ bb hinH hshH hl1 hj h2 hs2 h3 hb1 hb,
              ⟨hl3.1, liveL_of_decodeL (decodeL_ext' hext3 hs0d), hl3.2.2⟩, ?_, hrep3,
              ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2) hgeo3, hka3,
              ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hext3,
              Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk) hext3_pk), Nat.le_trans (Nat.le_trans hrt hrt1) hrt2,
              hrt23, hroom3,
              fun ms hms => hnb1 ms (by rw [List.take_of_length_le (Nat.le_of_eq hik.symm)]; exact hms)⟩
            · show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec = _
              rw [hcb, hsp]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
            · show hdr1.getD 6 0#64 = _
              simp only [G2.MsAddr, G2.shMembers]; rw [hj 6 (by decide) (by decide)]; simp
            · intro v' σ' hc
              rw [List.drop_zero] at hc
              exact stage1 hmr hc0 hr hA hW v' σ' hc
          · simp only [IbList] at hm
            have hm1 := sat_ro_ent (a := s3.regs.rax.toBitVec) (ws := hdr1) (by xent) hm
            have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by omega
            have hm2 := sat_uncarve (lo := a.lo) (a := s.regs.rsp.toBitVec) (k := nK T a)
              (ws := Leaf.u32s (g.ss ++ [v.2])) hlo (by omega) (by simp only [Leaf.u32s, List.length_map]; exact hssl')
              (by xent) hm1
            rw [show s.regs.rbp.toBitVec + s.regs.rsp.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 (cB (nK T a)) by
              rw [hcb, BitVec.add_comm]]
            simp only [Core]
            rw [← junk_join (Nat.le_trans hrt hrt1) hrt2, ← junk_join hrt hrt1, ← ro_eq hin0]
            xsep hm2
          · omega

set_option maxHeartbeats 16000000 in
theorem r_push {k : Nat} (hk : XInfixAt code k) (nd na nc nm np : Nat) (hsl : 72 + nd ≤ cStackSlack)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd) (CR : T.V.Env → BitVec 64 → CInfoH → Prop)
    (hall : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hca : (ConLecheX86.F2.Prove.F11.G2.capsC T FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push"))
    (h0 : List (BitVec 64)) (a : IArgs T CiA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GP T) :
    (cuts2 T FA nd h0 a R ra t).Region ((ciIC T FA nd).Outcome 0 a R ra t) (.push g) := by
  obtain ⟨gi, gσ, gx, gφ, grt, gfe, r1, hdr, hdr1, p1⟩ := g
  xenter hk
  obtain ⟨⟨hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, hsp, hlt, hbx, h12, h13, hilt,
    ⟨hinH, hshH, hl1, hj, h2, hs2, h3, hb1, hb⟩, ⟨sR, bP, hp1⟩, hshI, hfa1, hlv1, hdone, hrep, hgeo, hka, hext, hφ, hext_pk,
    hrt, hr172, hroom, hnb⟩ := hpre
  dsimp only at *
  subst hp1
  obtain ⟨-, -, ⟨⟨-, hshape, hlive⟩, hsi, hdecl, hnode, hfa, htop⟩, -, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hroa, hba⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have htl' := t.regs.rsp.toBitVec.isLt
  unfold cStackSlack at hlim hsl
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hfw : WrOK s.regs.rsp.toBitVec 48 := by
    refine harea.2.2.within ?_
    rw [BitVec.toNat_sub, hrspN]; have := a.lo.isLt; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := 48) (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]
      omega
    rwa [e] at h1
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hiK : gi < a.a.p.members.length := hilt
  have hra' := hra.mono (Nat.le_trans hrt (by omega)) hroom.le2
  have hr1r : RdOK r1 72 := by
    refine RdOK.within_wr (hra.2.2.2) ?_
    have := hroom.le2; have := a.rt.isLt; have := r1.isLt
    rw [BitVec.toNat_sub]; omega
  simp only [FrameW, Core]
  rw [← hsp]
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hall (⟨a.S, a.B, gfe, gx, gσ, gφ, a.lo, a.lim, a.rb, grt, a.rl, ⟨64⟩⟩ : IArgs T G2.AlA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => rfl
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra'
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    have e1 := pure_inv hM1
    subst e1
    delta IAt
    dsimp only
    simp only [sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pure fun ⟨hrax, hrt1'⟩ => ?_
    have hrax' : s1.regs.rax.toBitVec = grt := hrax
    clear hrax
    subst hrax'
    rw [show round8 64 = 64 from rfl] at hrt1' ⊢
    rw [split64]
    have hDw : WrOK s1.regs.rax.toBitVec 64 := by
      refine hra'.2.2.2.within ?_
      rw [BitVec.sub_self]; have := hroom1.le2; simp only [BitVec.toNat_ofNat]; omega
    have hD8 : WrOK s1.regs.rax.toBitVec 8 := hDw.within (by rw [BitVec.sub_self]; simp)
    have hD24 : WrOK (s1.regs.rax.toBitVec + 24#64) 40 := hDw.within (by
      rw [X86WP.bv_add_sub_cancel_left]; simp)
    have hrsN : (iw T a).toNat = a.a.isRec.toNat := by
      simp only [iw, BitVec.toNat_ofNat]; cases a.a.isRec <;> rfl
    xrun hk
    refine F2.Prove.F11.wpS_callIW _ (F := ?F2) (by xtgt) hca
      (⟨a.S, a.B, gfe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨⟨a.a.mode, (r1, hdr1) :: a.a.R, a.a.b, r1, { a.a.p with resSort := sR, isProp := bP }⟩, gi, a.a.isRec,
          s1.regs.rax.toBitVec⟩⟩ : IArgs T G2.CapsA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [IAt, G2.capsSig, ROCells]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨⟨hbx, hshI, hlv1⟩, h12, ?_, rfl, hfa1⟩
      show (BitVec.setWidth 32 (iw T a)).toNat = _
      simp only [iw]; cases a.a.isRec <;> rfl
    case hrep => exact hrep1
    case htop => exact Nat.le_trans (Nat.le_trans hφ1 hφ) hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (48 + nc) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom1
    case hw => trivial
    case hacc => exact hka1
    case hracc => exact hra.mono (show a.rt.toNat ≤ rt1.toNat by omega) hroom1.le2
    case hxacc => exact ⟨⟨by rw [hl1]; exact hr1r, hroa⟩, hD8, hD24⟩
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      dsimp only at hM2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      delta IAt
      dsimp only
      simp only [G2.capsSig, G2.capsOut, sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_ex fun aw => wpS_ex fun cw => ?_
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pure fun ⟨haw, hcw, hrt2'⟩ => ?_
      obtain ⟨e, hine, hel, he0, he0h, he1, he1h, he2h, hlps, hcs⟩ := hshH.2.2.2.2.2.2 gi hiK
      have hine' : InRO a.a.R s.regs.r13.toBitVec e := by rw [h13]; exact hine
      have hrde : RdOK s.regs.r13.toBitVec (8 * 5) := by have := roAcc_rd hroa hine'; rwa [hel] at this
      simp only [ROCells]
      rw [← ro_eq hine']
      xrun hk
      simp only [BitVec.ushiftRight_zero]
      have hms : a.a.p.members[gi] ∈ a.a.p.members := List.getElem_mem hiK
      obtain ⟨ee, nz, hv2⟩ := caps_eq (p := { a.a.p with resSort := sR, isProp := bP })
        (List.getElem?_eq_getElem hiK) hM2
      subst hv2
      have hl2 := shapeLive_ext (ConLecheX86.Model.Store.Ext.trans hext hext2) hlive
      have hl2m := hl2.1 _ hms
      obtain ⟨hd1, hd2⟩ := hdecl _ hms
      have hd2' : a.a.p.members[gi].declared.lps = a.a.p.members[gi].cvT.lps := hd2
      have hnP : a.a.p.nP < 2 ^ 32 := hshH.2.2.1 ▸ (hi32 hdr 1).isLt
      have hnI : a.a.p.members[gi].nIdx < 2 ^ 32 := he1h ▸ (hi32 e 1).isLt
      have hW1 : WrOK rt1 (a.rl.toNat - rt1.toNat) := (hra.mono (show a.rt.toNat ≤ rt1.toNat by omega)
        hroom1.le2).2.2.2
      have haw1 : RdOK rt1 (8 * aw.length) := RdOK.of_wr (hW1.within (by
        rw [BitVec.sub_self]; have := hroom2.le2; simp only [BitVec.toNat_ofNat]; omega))
      have hcw1 : RdOK (rt1 + BitVec.ofNat 64 (8 * aw.length)) (8 * cw.length) := RdOK.of_wr (hW1.within (by
        have := hroom2.le2; have := rt1.isLt
        rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega))
      have hwf2 : σ2.store.WF := hrep2.1.wf
      have hdesc : G2.DescAt a.a.b a.a.R [(rt1, aw), (rt1 + BitVec.ofNat 64 (8 * aw.length), cw)]
          [G2.capsW0 (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
              a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none), BitVec.ofNat 64 ((BitVec.setWidth 32 (e.getD 0 0#64)).toNat +
              2 ^ 32 * (BitVec.setWidth 32 (e.getD 1 0#64)).toNat), e.getD 3 0#64, G2.capsW3 (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
              a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none), rt1,
              rt1 + BitVec.ofNat 64 (8 * aw.length), 0#64, 0#64]
          (.indInfo a.a.p.members[gi].declared (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
              a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none)) := by
        refine ⟨rfl, ?_, ?_, ?_, Or.inl ?_, ?_, hnP, hnI, Or.inr (Or.inr ⟨_, List.mem_cons_self, rfl, haw⟩),
          Or.inr (Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, hcw⟩), rfl, rfl⟩
        · show (G2.capsW0 _).toNat = _
          rw [capsW0_toNat]; rfl
        · show (BitVec.setWidth 32 (BitVec.ofNat 64 _)).toNat = _
          rw [w1_lo, hd1]; exact he0
        · show (BitVec.setWidth 32 (BitVec.ofNat 64 _ >>> 32)).toNat = _
          rw [w1_hi]; exact he1
        · show a.a.b.LpsL (e.getD 3 0#64) _
          rw [hd2']; exact hlps
        · show (G2.capsW3 _).toNat = _
          exact capsW3_toNat _ hnP hnI
      have hcl : G2.CInfoLive σ2.store (.indInfo a.a.p.members[gi].declared (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
              a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none)) := by
        refine ⟨⟨⟨?_, hl2m.2.1⟩, ?_, ?_⟩, ?_, ?_⟩
        · rw [hd1]; exact hl2m.1.1.1
        · rw [hd1]; exact hl2m.1.2.1
        · rw [hd2']; exact hl2m.1.2.2
        · intro n hn
          obtain ⟨ms', hms', rfl⟩ := List.mem_map.1 hn
          exact (hl2.1 ms' hms').1.2.1
        · intro n hn
          obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hn
          exact (hl2m.2.2 c' hc').2.1
      refine ConLecheX86.F2.Prove.F11.G2.wpS_callIX T (F := ?F3) (by xtgt) hcm
        (⟨a.S, a.B, gfe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
          ⟨s1.regs.rax.toBitVec, [G2.capsW0 (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none), BitVec.ofNat 64 ((BitVec.setWidth 32 (e.getD 0 0#64)).toNat +
              2 ^ 32 * (BitVec.setWidth 32 (e.getD 1 0#64)).toNat), e.getD 3 0#64, G2.capsW3 (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none), rt1,
              rt1 + BitVec.ofNat 64 (8 * aw.length), 0#64, 0#64],
            .indInfo a.a.p.members[gi].declared
              (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none),
            a.a.b, a.a.R, [(rt1, aw), (rt1 + BitVec.ofNat 64 (8 * aw.length), cw)]⟩⟩ : IArgs T G2.CmA)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [IAt]
        rw [desc_eq]
        simp only [G2.WRCells]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact ⟨rfl, rfl, hdesc, hcl, htop⟩
      case hrep => exact hrep2
      case htop => exact Nat.le_trans (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)) hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom => exact hroom2
      case hacc => exact hka2
      case hracc => exact hra.mono (show a.rt.toNat ≤ rt2.toNat by omega) hroom2.le2
      case hxacc => exact ⟨RdOK.of_wr hDw, hba, hroa, haw1, hcw1, trivial⟩
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s3 v3 σ3 x3 φ3 rt3 hM3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hx3
        dsimp only at hM3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hx3
        have e3 := pure_inv hM3
        subst σ3
        delta IAt
        dsimp only
        simp only [sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_pure fun hrt3e => ?_
        subst rt3
        xrun hk
        refine F2.Prove.F11.wpS_callIW _ (F := ?F4) (by xtgt) hop
          (⟨a.S, a.B, gfe, x3, σ2, φ3, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨s3.regs.rax.toBitVec, .indInfo a.a.p.members[gi].declared
              (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none)⟩⟩ : IArgs T G2.OvA)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom hx3 ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          simp only [IAt]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          refine ⟨rfl, ?_, ConLecheX86.Compose.Bridge.ovl_pushOK_of_desc hwf2 hdesc hcl⟩
          obtain ⟨vn, hvn⟩ := hnode _ hms
          refine ⟨vn, ?_⟩
          show σ2.store.node? a.a.p.members[gi].declared.name = _
          rw [hd1]; exact node?_ext' (ConLecheX86.Model.Store.Ext.trans hext hext2) hvn
        case hrep => exact hrep3
        case htop => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))) hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hroom3
        case hacc => exact hka3
        case hracc => exact hra.mono (show a.rt.toNat ≤ rt2.toNat by omega) hroom3.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any hm' (by xent))))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
        case hret =>
          intro s4 v4 σ4 x4 φ4 rt4 hM4 _ hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
          dsimp only at hM4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
          have e4 : σ4 = @IndCtx.bumpGen RState T.I σ2 := by
            first
              | simpa [bumpLGen] using hM4.symm
              | simpa [bumpLGen, modify, modifyGet, StateT.modifyGet] using hM4.symm
              | exact (congrArg Prod.snd (Except.ok.inj hM4)).symm
          subst σ4
          delta IAt
          dsimp only
          simp only [sepConj_assoc, sepConj_pure_left_comm]
          refine wpS_pure fun hrt4e => ?_
          subst rt4
          have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; bv_omega
          have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
          have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; bv_omega
          have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
          have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; bv_omega
          have hr1r' : RdOK s.regs.rbx.toBitVec (8 * hdr1.length) := by rw [hbx, hl1]; exact hr1r
          have hk0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr1.getD 0 0#64 >>> 0))).toNat = nK T a := by
            rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hj 0 (by decide) (by decide)]
            exact hshH.2.1
          have hk32 : nK T a < 2 ^ 32 := by
            have := (BitVec.setWidth 32 (hdr1.getD 0 0#64 >>> 0)).isLt
            rw [← hk0, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))]; exact this
          have hr12 : (s.regs.r12.toBitVec + 1#64).toNat = gi + 1 := by
            rw [BitVec.toNat_add, h12]; simp only [BitVec.toNat_ofNat]; omega
          have hd1' := DoneP.step hiK hdone hM2
          have hbs : (@IndCtx.bumpGen RState T.I σ2).store = σ2.store := by
            first
              | rw [T.bumpGen_eq]
              | rw [← T.store_eq, T.store_bumpGen, T.store_eq]
              | simp [T.bumpGen_eq, T.store_eq]
          have hext2b := hext2
          rw [← hbs] at hext2b
          have hpk4 : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store (@IndCtx.bumpGen RState T.I σ2).store a.x.img x4.img :=
            ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) (ConLecheX86.Model.Store.Ext.trans hext2 (ConLecheX86.Model.Store.Ext.trans hext3 hext4))
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (ConLecheX86.Model.Store.Ext.trans hext3 hext4) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk))
          have hr72 : r1.toNat + 72 ≤ s1.regs.rax.toBitVec.toNat := hr172
          rw [e8, e16, e24, e32, e0, ← hbx]
          xrun hk
          ·
            have hne : (s.regs.r12.toBitVec + 1#64 ==
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr1.getD 0 0#64 >>> 0))) = false := by assumption
            have hi1 : gi + 1 < nK T a := by
              have h1 := beq_eq_false_iff_ne.1 hne
              have h2 : gi + 1 ≠ nK T a := fun h => h1 (BitVec.eq_of_toNat_eq (by rw [hr12, hk0]; exact h))
              omega
            xcut (.push ⟨gi + 1, @IndCtx.bumpGen RState T.I σ2, x4, φ4, rt2,
              gfe.pushOvl (.indInfo a.a.p.members[gi].declared
              (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none)),
              r1, hdr, hdr1, { a.a.p with resSort := sR, isProp := bP }⟩)
            · refine ⟨⟨by first | rfl | exact hdf, hkept, h14, h15, hS, hB, hal, ⟨s0, hs0, hargs, hacc⟩⟩, hsp, hlt,
                hbx, hr12, ?_, hi1, ⟨hinH, hshH, hl1, hj, h2, hs2, h3, hb1, hb⟩, ⟨sR, bP, rfl⟩, hshI, hfa1,
                shapeLive_ext hext2b hlv1, hd1', hrep4,
                ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2) hgeo3) hgeo4, hka4,
                ConLecheX86.Model.Store.Ext.trans hext hext2b,
                Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))), hpk4, hrt,
                show r1.toNat + 72 ≤ rt2.toNat by omega, hroom4, hnb⟩
              show s.regs.r13.toBitVec + 40#64 = _
              rw [h13]; simp only [G2.MsAddr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            · rw [hbx] at hm
              have hm2 := sat_conv (by xent) (junk_push r1 s1.regs.rax.toBitVec rt1 rt2 _ aw cw (by rfl) hr72
                hrt1' hrt2') hm
              simp only [FrameW, Core]
              rw [← hsp, e8, e16, e24, e32, e0, ← ro_eq hine']
              xsep hm2
            · omega
          ·
            have heq : s.regs.r12.toBitVec + 1#64 =
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr1.getD 0 0#64 >>> 0)) := by assumption
            have hik : gi + 1 = a.a.p.members.length := by
              have := congrArg BitVec.toNat heq; rw [hr12, hk0] at this; exact this
            xend
            have hs40 : (s.regs.rsp.toBitVec + 40#64).toNat = s.regs.rsp.toBitVec.toNat + 40 := by
              rw [← e0]; omega
            refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (gfe.pushOvl (.indInfo a.a.p.members[gi].declared
              (IndCapsH.mk ee (BlockShape.memberNames { a.a.p with resSort := sR, isProp := bP }) a.a.p.nP
                a.a.p.members[gi].nIdx (a.a.p.members[gi].ctors.map (fun c : CValH × Nat => c.1.name)) nz none)),
              { a.a.p with resSort := sR, isProp := bP }) (@IndCtx.bumpGen RState T.I σ2) x4 φ4 rt2 ?_
              (by first | rfl | exact hdf)
              ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
              ⟨DoneP.last hik hd1', ⟨shapeLive_ext hext2b hlv1, hnb⟩, hrep4,
                ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2) hgeo3) hgeo4, hka4,
                ConLecheX86.Model.Store.Ext.trans hext hext2b,
                Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))), hpk4,
                show a.rt.toNat ≤ rt2.toNat by omega, hroom4⟩ ?_
            · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
              rw [e0]; bv_omega
            · rw [hbx] at hm
              have hm2 := sat_conv (by xent) (junk_push r1 s1.regs.rax.toBitVec rt1 rt2 _ aw cw (by rfl) hr72
                hrt1' hrt2') hm
              have hm3 := sat_conv (by xent) (frame5r s.regs.rsp.toBitVec (iw T a) t.regs.r13.toBitVec
                t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec) hm2
              have hm4 := sat_conv (by xent) (pointsTo64_memRegion (s.regs.rsp.toBitVec + 40#64) ra.toBitVec) hm3
              dsimp only
              simp only [sepExists_sepConj_left, sepExists_sepConj_right]
              refine sat_ex r1 (sat_ex rt2 (sat_ex hdr (sat_ex hdr1 ?_)))
              simp only [sepConj_assoc, sepConj_pure_left_comm]
              refine sat_pure ⟨hrt, by omega, Nat.le_refl _, hbx, hinH, hshH.1, hl1, hj, h2, hs2, h3, hb1, hb⟩ ?_
              rw [e0, msplit a.lo s.regs.rsp.toBitVec (s.regs.rsp.toBitVec.toNat - a.lo.toNat) 40
                ((s.regs.rsp.toBitVec + 40#64).toNat - a.lo.toNat) (by omega)
                (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                (by omega), ← ro_eq hine']
              xsep hm4

end Regions

/-- **The code of `ib_check_inds` meets `ciIC T FA nd`** (relative to the seven callees' contracts at needs `≤ nd`,
and to `72 + nd ≤ cStackSlack`). -/
theorem ci_meets_code [XHost] (T : TierI) {k : Nat} (hk : XInfixAt code k) (nd nt ng nw na nc nm np : Nat)
    (hle : nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd)
    (hsl : 72 + nd ≤ cStackSlack)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop)
    (htl : (ConLecheX86.F2.Prove.F11.G2.teleC T nt).Meets 0 (Kraken.Labels.label! "ib_check_tele"))
    (hag : (ConLecheX86.F2.Prove.F11.G2.agreeC T ng).Meets 0 (Kraken.Labels.label! "ib_check_agree"))
    (hws : (withSortIC T nw).Meets 0 (Kraken.Labels.label! "ib_with_sort"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hca : (ConLecheX86.F2.Prove.F11.G2.capsC T FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ciIC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_inds") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal0, hdf, _⟩ := hcall
  obtain ⟨-, -, ⟨⟨-, ⟨h0, hin0, hsh0⟩, -⟩, -⟩, -⟩ := id hargs
  obtain ⟨hnt, hng, hnw, hna, hnc, hnm, hnp⟩ := hle
  exact (cuts2 T FA nd h0 x R ra t).runs_label (fun
      | .entry => r_entry T FA hk nd h0 x hin0 hsh0 R ra t
      | .room => r_room T FA hk nd h0 x R ra t
      | .tele g => r_tele T FA hk nd nt ng nw hsl ⟨hnt, hng, hnw⟩ htl hag hws h0 x R ra t g
      | .push g => r_push T FA hk nd na nc nm np hsl ⟨hna, hnc, hnm, hnp⟩ CR hal hca hcm hop h0 x R ra t g)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal0, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

/-- **`ib_check_inds` meets `ciIC T FA nd`.** The code the reader reads from the pinned text of `ib_check_inds`, placed anywhere in any host program, meets `ciIC T FA nd` (M4b's `checkBlockInds mode fe p isRec` at the
tier's context `T.I`, in the F11 form `ibC`), whenever the code at the seven callees meets their contracts at needs
`≤ nd` and `72 + nd ≤ cStackSlack`: the call returns `rax` = the new SHAPE `p1` (in the room, read only) with the
four pushes' view and the new state's image in memory, or ends at a give-up (a callee's, the buffer below the limit
word, `k = 0`). -/
theorem ib_check_inds_meets [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_inds k) (nd nt ng nw na nc nm np : Nat)
    (hle : nt ≤ nd ∧ ng ≤ nd ∧ nw ≤ nd ∧ na ≤ nd ∧ nc ≤ nd ∧ nm ≤ nd ∧ np ≤ nd)
    (hsl : 72 + nd ≤ cStackSlack)
    (CR : T.V.Env → BitVec 64 → CInfoH → Prop) (FA : RO → BitVec 64 → BlockShape → Prop)
    (htl : (ConLecheX86.F2.Prove.F11.G2.teleC T nt).Meets 0 (Kraken.Labels.label! "ib_check_tele"))
    (hag : (ConLecheX86.F2.Prove.F11.G2.agreeC T ng).Meets 0 (Kraken.Labels.label! "ib_check_agree"))
    (hws : (withSortIC T nw).Meets 0 (Kraken.Labels.label! "ib_with_sort"))
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hca : (ConLecheX86.F2.Prove.F11.G2.capsC T FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hcm : (ConLecheX86.F2.Prove.F11.G2.crecMakeIC T CR nm).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hop : (ConLecheX86.F2.Prove.F11.G2.ovlPushICN T CR np).Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ciIC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_inds") :=
  ci_meets_code T (code_eq_textF2 ▸ hk) nd nt ng nw na nc nm np hle hsl CR FA htl hag hws hal hca hcm hop

end ConLecheX86.F2.Prove.F11.Drv.CheckInds
