import ConLecheX86.F2.Prove.Lvl.ZwwCode
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

namespace ConLecheX86.F2.Prove.Lvl.Zww

/-! ## The frame -/

namespace Top

/-- `toNat` of a stack pointer `n` bytes down, with `n` inside the area. -/
theorem toNat_sub_lit {r : BitVec 64} {n : Nat} (hn : n ≤ r.toNat) (hn' : n < 2 ^ 64) :
    (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

theorem unit_of_bytes (bs : List (BitVec 8)) (hl : bs.length = 4) : ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem four (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  rintro h ⟨bs, hb⟩
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨v, hv⟩ := unit_of_bytes bs hb.1
  refine ⟨v, ?_⟩
  show (a ↦₃₂ v).holds h
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e, hv]; exact hb.2

theorem pts_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `4 k` owned bytes are `k` units. -/
theorem region_units (a : BitVec 64) (k : Nat) (hk : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a ws := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact entails_trans (pure_intro (P := emp) (rfl : ([] : List (BitVec 32)).length = 0))
      (sepExists_intro (P := fun ws => ⌜ws.length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a ws) [])
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia)]
    refine entails_trans (sepConj_mono (four a) (ih (a + BitVec.ofNat 64 4) (by lia))) ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws => ⌜ws.length = k + 1⌝ ∗ X86WP.Heap.pointsToWords32 a ws) (v :: ws))
    rw [sepConj_left_comm]
    refine pure_elim fun hl => ?_
    refine entails_trans ?_ (pure_intro (by simp [hl]))
    exact entails_refl _

/-- `k` units are `4 k` owned bytes. -/
theorem units_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; lia)]
    exact sepConj_mono (pts_region a v) (ih (a + 4#64) (by simp at hk; lia))

/-- The list's units are the 262,144 bytes of the frame. -/
theorem list_region {a : BitVec 64} {ws : List (BitVec 32)} (h : ws.length = 65536) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a 262144 := by
  have e := units_region a ws (by rw [h]; decide)
  rwa [h] at e

/-- In a satisfied assertion the frame's bytes are one unit and 65,535 more. -/
theorem sat_frame {m : DataMem} {P Q : SepProp} {a : BitVec 64} (hm : m ⊨ P ∗ memRegion a 262144 ∗ Q) :
    ∃ (v : BitVec 32) (ws : List (BitVec 32)), ws.length = 65535 ∧ m ⊨ P ∗ ((a ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) ws) ∗ Q := by
  have E : P ∗ memRegion a 262144 ∗ Q ⊢ ∃∗ ws : List (BitVec 32), ⌜ws.length = 65536⌝ ∗ (P ∗ X86WP.Heap.pointsToWords32 a ws ∗ Q) := by
    refine entails_trans (sepConj_mono_right (sepConj_mono (region_units a 65536 (by decide)) (entails_refl Q))) ?_
    rw [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 32) =>
      ⌜ws.length = 65536⌝ ∗ (P ∗ X86WP.Heap.pointsToWords32 a ws ∗ Q)) ws)
    rw [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _
  obtain ⟨hh, ⟨ws, hq⟩, hk⟩ := Satisfies.mono E hm
  simp only [pure_sepConj] at hq
  obtain ⟨hl, hq⟩ := hq
  rcases ws with _ | ⟨v, ws⟩
  · exact absurd hl (by decide)
  · refine ⟨v, ws, by simpa using hl, hh, ?_, hk⟩
    rw [X86WP.Heap.pointsToWords32_cons] at hq
    exact hq

/-- The frame at the top of the stack area: the saved register, the list, the return cell of the walk's call. -/
theorem splitF {lo r : BitVec 64} (h : lo.toNat + 262160 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 262152#64) 262144 ∗
      memRegion (r - 262160#64) 8 ∗ memRegion lo ((r - 262160#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := toNat_sub_lit (n := 8) (by lia) (by decide)
  have eF : (r - 262152#64).toNat = r.toNat - 262152 := toNat_sub_lit (n := 262152) (by lia) (by decide)
  rw [split8 (by lia)]
  have h1 := memRegion_split_below (lo := lo) (r := r - 8#64) (n := 262144) (by lia)
  rw [h1, show r - 8#64 - BitVec.ofNat 64 262144 = r - 262152#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (r - 8#64).toNat - 262144 - lo.toNat = (r - 262152#64).toNat - lo.toNat by lia,
    split8 (r := r - 262152#64) (by lia), show r - 262152#64 - 8#64 = r - 262160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem gbb (r : BitVec 64) : r - 262152#64 - (8 : BitVec 64) = r - 262160#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem gb4 (r : BitVec 64) : r - 262148#64 = r - 262152#64 + 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The empty list. -/
theorem klist_nil (st : Store) (m : Level) {ws : List (BitVec 32)} (h : ws.length = 65535) : KList st m (0#32 :: ws) := by
  refine ⟨by simp [h], by simp, fun i h1 h2 => ?_⟩
  simp at h2
  lia

/-- The list gives the frame's bytes back. -/
theorem lcells_region (x : Args) (L : BitVec 64) : LCells x L ⊢ memRegion L 262144 := by
  refine sepExists_elim fun ks => pure_elim fun h => ?_
  exact list_region h.1

theorem lcells_nil (x : Args) (L : BitVec 64) {ws : List (BitVec 32)} (h : ws.length = 65535) :
    (L ↦₃₂ 0#32) ∗ X86WP.Heap.pointsToWords32 (L + 4#64) ws ⊢ LCells x L := by
  refine entails_trans ?_ (sepExists_intro (P := fun ks : List (BitVec 32) =>
    ⌜KList x.st x.m ks⌝ ∗ X86WP.Heap.pointsToWords32 L ks) (0#32 :: ws))
  exact pure_intro (klist_nil x.st x.m h)

end Top

/-! ## The routine -/

variable [XHost]

inductive TCut | entry

/-- What the entry knows, at the caller's state `t`. -/
structure TPre (x : Args) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  args : allC.args x t.noMem
  acc : allC.acc x t.noMem
  stk : StackAt 0 t.regs.rsp.toBitVec

def tcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab | .entry => "lvl_zww_all"
  pre | .entry => fun s => s = t
  mem
    | .entry => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (allC.pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

set_option maxHeartbeats 8000000 in
/-- The guard, the frame with the empty list, the walk's call, the return. -/
theorem top_entry {k : Nat} (hk : XInfixAt a0 k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "lvl_zww_all_go")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hp : TPre x t) :
    (tcuts x R ra t).Region (allC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨h14, h15, hdi, hsi, hst, hP⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hp
  have hroom : x.lo.toNat + 262160 ≤ x.lim.toNat := hst.2.2.2.2
  simp only at h14 h15 hdi hsi hrB hrS hsa
  simp only [allC, walkC, Cells, MachineData.noMem]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  cases hcmp : s.regs.rsp.toBitVec.ult x.lim
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hcmp
      exact hcmp
    have hrl := s.regs.rsp.toBitVec.isLt
    obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 262160) hsa (by lia)
    have eF : (s.regs.rsp.toBitVec - 262152#64).toNat = s.regs.rsp.toBitVec.toNat - 262152 :=
      Top.toNat_sub_lit (n := 262152) (by lia) (by decide)
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
      have := hwrF.sub 262152 8 (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 262160 + BitVec.ofNat 64 262152 = s.regs.rsp.toBitVec - 8#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hwL : WrOK (s.regs.rsp.toBitVec - 262152#64) 262144 := by
      have := hwrF.sub 8 262144 (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 262160 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 262152#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hwL0 : WrOK (s.regs.rsp.toBitVec - 262152#64) 4 := by
      have := hwL.sub 0 4 (by lia)
      rwa [show s.regs.rsp.toBitVec - 262152#64 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 262152#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hsa60 : StackArea x.lo (s.regs.rsp.toBitVec - 262160#64) :=
      StackArea.below (n := 262160) hsa (by lia)
    have hst60 : StackAt 0 (s.regs.rsp.toBitVec - 262160#64) := StackArea.guard hsa60 (by have := hsa60.1; lia)
    rw [Top.splitF (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
    intro mm hmm
    have hm2 : mm ⊨ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗
        memRegion (s.regs.rsp.toBitVec - 262152#64) 262144 ∗ (memRegion (s.regs.rsp.toBitVec - 262160#64) 8 ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 262160#64).toNat - x.lo.toNat) ∗
          X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ R) := by
      xsep hmm
    obtain ⟨v0, ws, hl, hm3⟩ := Top.sat_frame hm2
    clear hm2 hmm
    revert mm
    show wpS _ _ _ _ (SepProp.Satisfies _)
    xrun hk
    all_goals (try exact absurd (hcmp.symm.trans ‹s.regs.rsp.toBitVec.ult x.lim = true›) Bool.false_ne_true)
    have hrr : RdOK s.regs.rsp.toBitVec 8 := by
      have := hrdF.sub 262160 8 (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 262160 + BitVec.ofNat 64 262160 = s.regs.rsp.toBitVec by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
      have := hrdF.sub 262152 8 (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 262160 + BitVec.ofNat 64 262152 = s.regs.rsp.toBitVec - 8#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hrL : RdOK (s.regs.rsp.toBitVec - 262152#64) 262144 := by
      have := hrdF.sub 8 262144 (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 262160 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 262152#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    xcallHe hgo with x (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← h14, ← h15, Top.gbb, Top.gb4]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
        (Top.lcells_nil x _ hl)))))
      xent
    case hal => show (s.regs.rsp.toBitVec - 262152#64).toNat % 16 = 0; rw [eF]; lia
    case hdf => exact hdf
    case hargs =>
      simp only [goC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨h14, h15, hdi, hsi, hst, hP⟩
    case hacc =>
      simp only [goC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hrB, h14 ▸ hrS, ?_⟩, hrL, hwL⟩
      rw [Top.gbb]; exact hsa60
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 262152#64 - (8 : BitVec 64))
      rw [Top.gbb]; exact hst60
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goC, walkC, Cells, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres1
      simp only [goC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc]
      rw [Top.gbb]
      xrun hk
      xend
      refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, sysv_ret_mem (by decide) ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, hres1⟩
      · show s.regs.rsp.toBitVec + 8#64 = s.regs.rsp.toBitVec + 8
        rfl
      · show m ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 0#64) 0 ∗
          ((X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
            memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        rw [memRegion_zero, emp_sepConj, Top.splitF (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
        refine SepProp.Satisfies.mono (entails_trans (?hin : _ ⊢ LCells x (s.regs.rsp.toBitVec - 262152#64) ∗ ?G)
          (entails_trans (sepConj_mono_left (Top.lcells_region x _)) ?hout)) hm
        case hin => xent
        case hout => xent
  · xrun hk
    all_goals (try exact absurd (hcmp.symm.trans ‹s.regs.rsp.toBitVec.ult x.lim = false›) (by decide))
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, any_of (by xent) hm⟩

/-- **`lvl_zww_all` meets its contract**, given the walk's. -/
theorem all_meets_code {k : Nat} (hk : XInfixAt allCode k)
    (hgo : goC.Meets 0 (Kraken.Labels.label! "lvl_zww_all_go")) : allC.Meets 0 (Kraken.Labels.label! "lvl_zww_all") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (tcuts x R ra t).runs_label (fun | .entry => top_entry hk hgo x R ra t ⟨hal, hdf, hargs, hacc, hstk⟩) .entry rfl rfl hmem

end ConLecheX86.F2.Prove.Lvl.Zww
