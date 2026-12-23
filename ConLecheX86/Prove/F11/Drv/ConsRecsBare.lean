import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Compose.Bridge.Ovl
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Drv.ConsRecsBare

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.ConsRecsBareCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model, one push at a time -/

section Model

end Model

/-! ## Small facts -/

/-- A copy of a record of the chunks is one with the chunks (`ro_take`, `ro_give`). -/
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

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [this, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e1, e2]

/-- **The frame of the entry**: the 5 words below `r` (four pushes, the pad), the area below them. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have hk : ∀ c : Nat, c ≤ 40 → (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    intro c hc; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [split8 (q := r - 8#64) (BitVec.sub_add_cancel _ _).symm (by omega)]
  rw [split8 (q := r - 16#64) (by bv_omega) (by rw [hk 8 (by omega)]; omega)]
  rw [split8 (q := r - 24#64) (by bv_omega) (by rw [hk 16 (by omega)]; omega)]
  rw [split8 (q := r - 32#64) (by bv_omega) (by rw [hk 24 (by omega)]; omega)]
  rw [split8 (q := r - 40#64) (by bv_omega) (by rw [hk 32 (by omega)]; omega)]

/-- A word list is owned bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; omega
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; omega
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- Eight owned bytes are a word. -/
theorem region8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  intro h hh
  rw [memRegion_holds (by decide)] at hh
  obtain ⟨bs, hbl, rfl⟩ := hh
  obtain ⟨w, hw⟩ := bytesW_W64_surj bs hbl
  refine ⟨w, ?_⟩
  show (a ↦₆₄ w).holds _
  rw [pointsTo64_eq, ← bytesW_W64, hw]
  exact pointsToBytes_holds.mpr ⟨by omega, rfl⟩

/-- `8 n` owned bytes are `n` words. -/
theorem region_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := region8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by omega) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

/-! ## The records -/

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-! ## The regions -/

end ConLecheX86.Prove.F11.Drv.ConsRecsBare
