import ConLecheX86.Prove.F1.Rn.RnLineC
import ConLecheX86.Prove.F1.Rn.RnLinePl
import ConLecheX86.Prove.F1.Rn.RnInd
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnLine

variable [XHost]

omit [XHost] in
theorem plCode_le (pl : LinePayload) : plCode pl ≤ 24 := by
  cases pl with
  | name r => cases r <;> exact Nat.le_of_ble_eq_true rfl
  | level r => cases r <;> exact Nat.le_of_ble_eq_true rfl
  | expr r => cases r <;> exact Nat.le_of_ble_eq_true rfl
  | decl d => cases d <;> exact Nat.le_of_ble_eq_true rfl
  | header => exact Nat.le_of_ble_eq_true rfl
  | absent => exact Nat.le_of_ble_eq_true rfl

omit [XHost] in
theorem renPl_self {m : RenMap} {pl : LinePayload} (h : plCode pl = 7 ∨ plCode pl = 15 ∨ plCode pl = 16 ∨ plCode pl = 24) :
    renPl m pl = pl := by
  cases pl with
  | name r => cases r <;> simp [plCode] at h
  | level r => cases r <;> simp [plCode] at h
  | expr r => cases r <;> first | rfl | (simp [plCode] at h)
  | decl d => cases d <;> simp [plCode] at h
  | header => rfl
  | absent => rfl

omit [XHost] in
/-- A line without an index key: the kinds of code 17 to 22. -/
theorem idx_none {base : BitVec 64} {L : List (BitVec 8)} {wi : LImg} {pl : LinePayload} {idx : Option (IdxKey × Nat)}
    (h : RecAt base L wi pl idx) (h17 : 17 ≤ plCode pl) (h24 : plCode pl ≠ 24) : idx = none := by
  have hc := h.code
  have hcls := cls_cases (plCode pl)
  rcases idx with _ | ⟨_ | _ | _, i⟩
  · rfl
  · have := hcls.1 hc.symm; omega
  · have := hcls.2.1 hc.symm; omega
  · have := hcls.2.2.1 hc.symm; omega

omit [XHost] in
/-- The entry's stack room, split as the later cuts hold it: the callee's return cell above its room. -/
theorem room_split (r : BitVec 64) {dc : Nat} (hdc : dc + 16 < 2 ^ 64) :
    memRegion (r - 8#64 - BitVec.ofNat 64 (dc + 8)) (dc + 8) =
      memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 dc) dc ∗ memRegion (r - 8#64 - 8#64) 8 := by
  have e1 : r - 8#64 - BitVec.ofNat 64 (dc + 8) = r - 8#64 - 8#64 - BitVec.ofNat 64 dc := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  rw [e1, memRegion_split _ dc 8 (by omega)]
  congr 2
  generalize BitVec.ofNat 64 dc = D; bv_omega

/-- A post with one ghost value, opened. -/
theorem wpS_open1 {α : Type} {pr : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS pr Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    wpS pr Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  intro m ⟨hp, hh, hk⟩
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h a hh.1 m ⟨hp, hh.2, hk⟩

set_option hygiene false in
/-- The memory at a cut, from the memory after the push. -/
macro "rmem " h:ident : tactic => `(tactic| (
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by bv_omega
  rw [room_split _ hdc] at $h:ident
  try rw [e8]
  xsep $h:ident))

set_option maxHeartbeats 2000000 in
theorem r_entry {k0 : Nat} (hk : XInfixAt code k0) (dc : Nat) (hind : indC.Meets dc (Kraken.Labels.label! "rn_ind"))
    (x : RnArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dc x R ra t).Region (lineC.Outcome (dc + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hargs, hacc, hal, hstk, hdc⟩ := hpre
  have hargs0 := hargs
  obtain ⟨hdi0, hrec, hne23, hT, hcnt⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨⟨hS, hLA, hIA, hRA⟩, hTa⟩ := hacc0
  have hl12 := hrec.len
  have hdi1 : s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 1280#64 := by rw [hdi, h14]; exact hdi0
  have hdi2 : s.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 := by rw [hdi]; exact hdi0
  have hLR : WrOK s.regs.rdi.toBitVec (8 * 12) := by rw [hdi2]; exact hS.sub 1280 96 (by omega)
  have hstk0 : StackAt (dc + 16) t.regs.rsp.toBitVec := hsp ▸ hstk
  have hal0 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hsp ▸ hal
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    refine hstk.2.within ?_
    have e : s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 16)) =
        BitVec.ofNat 64 (dc + 8) := by
      rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hcd : ∀ {c : Nat}, c < 2 ^ 64 → x.wi.lr.getD 0 0#64 = BitVec.ofNat 64 c → plCode x.pl = c := by
    intro c hc h
    have h1 := plAt_code_pj hrec.words
    rw [← h1]
    show (x.wi.lr.getD 0 0#64).toNat = c
    rw [h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  have hnd : ∀ {c : Nat}, c < 2 ^ 64 → (x.wi.lr.getD 0 0#64 == BitVec.ofNat 64 c) = false → plCode x.pl ≠ c := by
    intro c hc h e
    have h1 := plAt_code_pj hrec.words
    have : x.wi.lr.getD 0 0#64 = BitVec.ofNat 64 c := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact h1.trans e
    rw [this] at h; simp at h
  have hreg : ∀ {st : MachineData}, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → st.regs.rbp = s.regs.rbp →
      st.regs.r12 = s.regs.r12 → st.regs.r13 = s.regs.r13 → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 →
      st.df = false → st.regs.rbx = s.regs.rdi → Call dc x t st := by
    intro st a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨⟨by rw [a1, hsp], a2.trans hbp, a3.trans h12, a4.trans h13, a5.trans h14, a6.trans h15, a7,
      ⟨rfl, rfl, rfl, rfl⟩, by rw [a8]; exact hdi2⟩, hargs, hacc, hal0, hstk0, hdc⟩
  have hbase : segBase t.regs.r14.toBitVec x.wi false = s.regs.rdi.toBitVec := hdi2.symm
  have hbind : ∀ {st : MachineData}, (plCode x.pl = 7 ∨ plCode x.pl = 15 ∨ plCode x.pl = 16 ∨ plCode x.pl = 24) →
      Call dc x t st → (cuts dc x R ra t).pre (.bind x.wi) st := by
    intro st hc hcall
    exact ⟨hcall, by omega, by rw [renPl_self hc]; exact hrec.words, hrec.word1, Reworded.refl _⟩
  simp only [show lineC.pre x t.noMem = RecCells t.regs.r14.toBitVec x.wi ∗ IdCells t.regs.r14.toBitVec x.ids ∗
    TabCells t.regs.r14.toBitVec x.T from rfl, RecCells]
  rw [← h14, ← hdi1]
  xrun hk
  · xcut (.last x.wi false 2 2 3)
    · have hc := hcd (c := 10) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 2) (k := 3) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 2 2)
    · have hc := hcd (c := 4) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 2) (k := 2) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 2 2)
    · have hc := hcd (c := 5) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 2) (k := 2) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 1 2)
    · have hc := hcd (c := 3) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 1) (k := 2) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 1 2)
    · have hc := hcd (c := 8) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 1) (k := 2) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 1 1)
    · have hc := hcd (c := 1) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 1) (k := 1) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 1 1)
    · have hc := hcd (c := 2) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 1) (k := 1) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 2 1 1)
    · have hc := hcd (c := 6) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 2) (n := 1) (k := 1) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.bind x.wi)
    · exact hbind (by have := hcd (c := 7) (by omega) (by assumption); omega) (hreg rfl rfl rfl rfl rfl rfl hdf rfl)
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.bind x.wi)
    · exact hbind (by have := hcd (c := 15) (by omega) (by assumption); omega) (hreg rfl rfl rfl rfl rfl rfl hdf rfl)
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.bind x.wi)
    · exact hbind (by have := hcd (c := 16) (by omega) (by assumption); omega) (hreg rfl rfl rfl rfl rfl rfl hdf rfl)
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.bind x.wi)
    · exact hbind (by have := hcd (c := 24) (by omega) (by assumption); omega) (hreg rfl rfl rfl rfl rfl rfl hdf rfl)
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 4 2 3)
    · have hc := hcd (c := 11) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 4) (n := 2) (k := 3) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 4 2 3)
    · have hc := hcd (c := 12) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 4) (n := 2) (k := 3) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut (.last x.wi false 3 3 3)
    · have hc := hcd (c := 13) (by omega) (by assumption)
      obtain ⟨f1, f2, f3, -, -, -⟩ := last_facts (a := 3) (n := 3) (k := 3) hrec hT (by rw [hc]; simp [groups])
      exact ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, by rw [hbase], trivial, trivial, trivial, trivial, trivial, f3,
        Reworded.refl _, by omega, f1, fun h => f2.trans (hrec.word1 h)⟩
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · xcut .two
    · refine ⟨hreg rfl rfl rfl rfl rfl rfl hdf rfl, ?_⟩
      have := hnd (c := 22) (by omega) (by assumption); have := hnd (c := 10) (by omega) (by assumption)
      have := hnd (c := 4) (by omega) (by assumption); have := hnd (c := 5) (by omega) (by assumption)
      have := hnd (c := 3) (by omega) (by assumption); have := hnd (c := 8) (by omega) (by assumption)
      have := hnd (c := 1) (by omega) (by assumption); have := hnd (c := 2) (by omega) (by assumption)
      have := hnd (c := 6) (by omega) (by assumption); have := hnd (c := 7) (by omega) (by assumption)
      have := hnd (c := 15) (by omega) (by assumption); have := hnd (c := 16) (by omega) (by assumption)
      have := hnd (c := 24) (by omega) (by assumption); have := hnd (c := 11) (by omega) (by assumption)
      have := hnd (c := 12) (by omega) (by assumption); have := hnd (c := 13) (by omega) (by assumption)
      have := hrec.ne; have := plCode_le x.pl
      omega
    · simp only [Mem, RecCells]
      rw [← hbx, ← h14, ← hdi1]
      rmem hm
  · have hc := hcd (c := 22) (by omega) (by assumption)
    have hal1 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := al16 rfl hal
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
    have hstk1 : StackAt dc (s.regs.rsp.toBitVec - 8#64 - 8#64) := by rw [e16]; exact stk16 hstk0
    have hw16 : WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 := hstk1.ret_below
    rw [room_split _ hdc]
    xcallHe hind with x (frame := F)
    case hd => omega
    case hmem =>
      simp only [indC, RecCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [← hdi1]
      xent
    case hal => exact hal1
    case hdf => exact hdf
    case hargs => exact ⟨hdi1, hrec, hc, hT⟩
    case hacc =>
      show RecAcc s.regs.r14.toBitVec x.wi ∧ TabAcc s.regs.r14.toBitVec
      rw [h14]; exact ⟨⟨hS, hLA, hIA, hRA⟩, hTa⟩
    case hstk => exact hstk1
    case hend => intro _ _ _ hends _; exact False.elim hends
    case hret =>
      intro s' _
      simp only [indC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine wpS_open1 (fun wi1 hwi1 => ?_)
      obtain ⟨hrec1, hrw1⟩ := hwi1
      have hidx := idx_none hrec (by omega) (by omega)
      xrun hk
      xcut (.ret wi1 x.T)
      · refine ⟨⟨by rw [← hsp], hbp, h12, h13, h14, h15, rfl, hkept, hdi2⟩, hal0, hstk0, hdc, ?_, ?_, ?_, hrw1⟩
        · rw [hidx] at hrec1 ⊢; exact hrec1
        · rw [hidx]; trivial
        · rw [hidx]; exact hT
      · simp only [Mem]
        rw [← h14, ← hbx, show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by bv_omega]
        xsep hm

end ConLecheX86.Prove.F1.Rn.RnLine
