import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc NumGeom numW numW_toNat oWn wnWords KeyLe)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says raise_lt raise_ge bwClearC)
open ConLecheX86.F2.Prove.Walk.Wn (setEnts setEnts_ok)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode area_step numCells_two setMark setMark_ok)

namespace ConLecheX86.F2.Prove.F11.NestOccTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccCode
open ConLecheX86.F2.Prove.F11.NestOccGo
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

def Fresh (c c' : NumSt) : Prop :=
  (∀ P : Nat → Nat → BitVec 32 → Prop, Memo (Says (2 ^ 32) 65535 c'.num P) c'.num c') ∧ c'.wk.mark = c.wk.mark

omit [XHost] in
theorem Fresh.raise {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) : Fresh c { c with num := c.num + 1 } :=
  ⟨fun _ => Memo.start h hN fun k r hk => Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r hk, rfl⟩

omit [XHost] in
theorem Fresh.cleared {c : NumSt} (h : NumOK c) (ht : c.wk.turn.toNat + 1 < 2 ^ 32) : Fresh c c.cleared :=
  ⟨fun _ => Memo.cleared h.wk ht fun k r hk => Says.oldP (N := 1) (M := 0) (by decide) (by decide) (by decide) k r hk, rfl⟩

omit [XHost] in
theorem numW_raise {N : Nat} (hN : N + 1 < 2 ^ 16) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat (by lia), numW_toNat hN, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem numW_wrap {N : Nat} (hN : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat hN, numW_toNat (by decide), BitVec.toNat_ofNat]
  lia

def TopMem (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
    KDoorCells t.regs.r14.toBitVec x.w.lim c ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)

/-- The registers of a cut: those of the entry. -/
def Same (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

def Later (x : NestOccNArgs) (t : MachineData) (y : NestOccNArgs) (s : MachineData) : Prop :=
  (∃ c : NumSt, NumOK c ∧ y = { x with w := { x.w with c := c } }) ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8

abbrev NestDoor (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := Again nestOccNK 0 Later (Kraken.Labels.label! "ib_nest_occ_b") x R ra t st

abbrev NestFin (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW nestOccNK NestDoor 0 x R ra t st

def NFrame (ra : Int64) (t : MachineData) (r : BitVec 64) (e : BitVec 32) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    ((r - 72#64) ↦₆₄ t.regs.r8.toBitVec) ∗ memRegion (r - 80#64) 8 ∗ ((r - 88#64) ↦₆₄ BitVec.setWidth 64 e)

omit [XHost] in
theorem area_top12 (lo r : BitVec 64) (h : lo.toNat + 96 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 72#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 96#64) 8 ∗
      memRegion lo ((r - 96#64).toNat - lo.toNat) := by
  have h0 := area_step (lo := lo) (r := r) 0 8 rfl (by lia)
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r] at h0
  rw [h0, area_step 8 16 rfl (by lia), area_step 16 24 rfl (by lia), area_step 24 32 rfl (by lia), area_step 32 40 rfl (by lia), area_step 40 48 rfl (by lia), area_step 48 56 rfl (by lia),
    area_step 56 64 rfl (by lia), area_step 64 72 rfl (by lia), area_step 72 80 rfl (by lia), area_step 80 88 rfl (by lia), area_step 88 96 rfl (by lia)]

abbrev NEnt (x : NestOccNArgs) (t : MachineData) : Prop := t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccNK.args x t ∧ nestOccNK.acc x t ∧ RdOK t.regs.rsp.toBitVec 8

inductive Cut | entry | run (c : NumSt) | full (c : NumSt) (e : BitVec 32)

def cuts (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_nest_occ__door"
    | .run _ => "ib_nest_occ__run"
    | .full _ _ => "ib_nest_occ__full"
  pre
    | .entry => fun s => Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccNK.args x t ∧ nestOccNK.acc x t ∧
        RdOK t.regs.rsp.toBitVec 8
    | .run c => fun s => Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccNK.args x t ∧
        nestOccNK.acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh x.w.c c
    | .full c _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ NEnt x t ∧ NumOK c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (nestOccNK.pre x t.noMem ∗ R))
    | .run c => fun _ => SepProp.Satisfies (TopMem x R ra t c)
    | .full c e => fun _ => SepProp.Satisfies (NFrame ra t t.regs.rsp.toBitVec e ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 8 ∗ memRegion x.w.lo ((t.regs.rsp.toBitVec - 96#64).toNat - x.w.lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗ KWalkCells t.regs.r14.toBitVec x.w.lim c ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)
  meas
    | .entry => fun _ => 2
    | .run _ => fun _ => 1
    | .full _ _ => fun _ => 0

theorem cuts_pre_run (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) :
    (cuts x R ra t).pre (.run c) s = (Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccNK.args x t ∧
        nestOccNK.acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh x.w.c c) := rfl

theorem cuts_mem_run (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (d : DataMem) :
    (cuts x R ra t).mem (.run c) s d = SepProp.Satisfies (TopMem x R ra t c) d := rfl

/-! ## The outcome -/

theorem top_post {x : NestOccNArgs} {t st : MachineData} (c : NumSt) (ha : KDoorAfter x.w.c c) :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
      KDoorCells t.regs.r14.toBitVec x.w.lim c ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ⊢ nestOccNK.post x t st :=
  fun h hp => ⟨c, (pure_intro ha) h hp⟩

/-- **A return of `ib_nest_occ`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : NestOccNArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (c : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : KDoorAfter x.w.c c)
    (hres : st.regs.rax.toBitVec = if noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
        (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64)
    (hm : st.dmem ⊨ TopMem x R ra t c) :
    NestFin x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (top_post (st := st) c ha))) hm

theorem top_end {x : NestOccNArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : NestFin x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, hm⟩)

omit [XHost] in
/-- The names list opened: the cells of one `vs` with its pure facts (the list sits second in the contract's cells). -/
theorem sat_openT {α : Type} {A D G F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ ((D ∗ C a ∗ G) ∗ F) := by
  have e : (D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) = ∃∗ a, ⌜φ a⌝ ∗ (D ∗ C a ∗ G) := by
    rw [sepExists_sepConj, sepConj_sepExists]
    congr
    funext a
    rw [sepConj_assoc, sepConj_pure_left_comm]
  rw [e] at hm
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_openT {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A D G F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ ((D ∗ C a ∗ G) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_openT hm; h a hφ m hm'

omit [XHost] in
theorem area_top80 (lo r : BitVec 64) (h : lo.toNat + 80 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ (memRegion (r - 80#64) 64 ∗ memRegion lo ((r - 80#64).toNat - lo.toNat))) := by
  have hr := r.isLt
  have h16 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h80 : (r - 80#64).toNat = r.toNat - 80 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [ConLecheX86.Prove.F11.NestOccGo.area_top2 lo r (by lia)]
  have e : (r - 16#64).toNat - lo.toNat = ((r - 80#64).toNat - lo.toNat) + 64 := by lia
  have a : lo + BitVec.ofNat 64 ((r - 80#64).toNat - lo.toNat) = r - 80#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, h80]; lia
  rw [e, memRegion_split lo _ 64 (by lia), a, sepConj_comm (memRegion lo _)]

/-- The names list handed back. -/
theorem topMem_close {x : NestOccNArgs} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} {vs : List (BitVec 32)}
    (hφ : vs.map BitVec.toNat = x.names ∧ RdOK x.nA (4 * vs.length)) {d : DataMem}
    (h : d ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.nA ↦₃₂ᵣ* vs) ∗
      KDoorCells t.regs.r14.toBitVec x.w.lim c ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)) :
    d ⊨ TopMem x R ra t c :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left
    (fun h hp => ⟨vs, (pure_intro hφ) h hp⟩))))) h

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (NestFin x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hrsi, hrdx, hrcx, hr8, hsaved, hdf, hkept⟩, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hnA, hlen, hlen60, hve, ⟨hno, hslack⟩, hlo96⟩ := id hargs
  have hlo80 : x.w.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hB, hS, ⟨hwn, hgeo, hwk⟩, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hwn hgeo
  rw [← hsp] at hSA hlo80
  have h3640 : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := hS.sub 3640 4 (by decide)
  have h3640r : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr h3640
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  simp only [nestOccNK, KDoorCells, KWalkCells, NumCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hc
    have hnx : x.w.c.num + 1 < 2 ^ 16 := raise_lt hno.num hc
    xcutm (Cut.run { x.w.c with num := x.w.c.num + 1 })
    · rw [cuts_pre_run]
      exact ⟨⟨hsp, hrdi, hrsi, hrdx, hrcx, hr8, hsaved, hdf, Kept.intro⟩, hal, hargs, hacc, hrR, Fresh.raise hno hnx⟩
    · rw [cuts_mem_run]
      simp only [TopMem, KDoorCells, KWalkCells, NumCells]
      rw [← hsp, ← h14, ← h15, ← numW_raise hnx]
      xsep hm
    · show 1 < 2
      decide
  ·
    rename_i hc
    have hnx : ¬ x.w.c.num + 1 < 2 ^ 16 := raise_ge hno.num hc
    obtain ⟨c0, hc0⟩ : ∃ c0 : NumSt, c0 = { x.w.c with num := 0 } := ⟨_, rfl⟩
    have e0 : numW x.w.c.num + 65536#32 = numW c0.num := by rw [hc0]; exact numW_wrap hno.num hnx
    have e1 : x.w.c.old = c0.old := by rw [hc0]
    have e2 : x.w.c.wn = c0.wn := by rw [hc0]
    have e3 : x.w.c.wk = c0.wk := by rw [hc0]
    have ecl : c0.cleared = x.w.c.cleared := by rw [hc0]; rfl
    have esp : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have esp80 : s.regs.rsp.toBitVec - 16#64 - 64#64 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h16n : (s.regs.rsp.toBitVec - BitVec.ofNat 64 16).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [area_top80 x.w.lo s.regs.rsp.toBitVec hlo80, e0, e1, e2, e3]
    xcallHe hclr with c0 (frame := F)
    case hd => decide
    case hmem =>
      simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [esp, esp80]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨by rw [← e2]; exact hno.len, hgeo⟩
    case hacc => exact ⟨hS, hwn⟩
    case hstk =>
      show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [esp]
      exact (hSA.below (n := 16) (by lia)).guard (slack := 64) (by rw [h16n]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      have hg : GiveUpAt t (Kraken.Labels.label! "cl_exhausted") s' := ⟨GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩
      repeat (first | exact Runs.done (Or.inl (top_end hg hm')) | replace hm' := ConLecheX86.Prove.F11.NestOccGo.any_absorb hm')
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      rw [esp, esp80, ecl]
      obtain ⟨-, hcx', hdx', hdi', hsi', h8', -, htn⟩ := hφ
      rw [← e3] at htn
      xrun hk
      xcutm (Cut.run x.w.c.cleared)
      · rw [cuts_pre_run]
        exact ⟨⟨hsp, hdi'.trans hrdi, hsi'.trans hrsi, hdx'.trans hrdx, hcx'.trans hrcx, h8'.trans hr8, hsaved, by first | exact hdf | rfl, Kept.intro⟩, hal, hargs, hacc, hrR,
          Fresh.cleared hno htn⟩
      · rw [cuts_mem_run]
        simp only [TopMem, KDoorCells, KWalkCells]
        rw [← hsp, ← h14, ← h15, area_top80 x.w.lo s.regs.rsp.toBitVec hlo80]
        xsep hm
      · show 1 < 2
        decide

/-! ## `ib_nest_occ__run`: the globals, the call of the go, the return -/

def goArgs (x : NestOccNArgs) (t : MachineData) (c : NumSt) (vs : List (BitVec 32)) : NArgs :=
  { w := { x.w with c := c }, p := x.nA, as := vs, flo := t.regs.rdx.toBitVec, fhi := t.regs.rcx.toBitVec }

set_option maxHeartbeats 2000000 in
theorem r_run {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (hgo : ConLecheX86.F2.Prove.F11.NestOccGo.Met (2 ^ 32))
    (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (cuts x R ra t).Region (NestFin x R ra t) (.run c) := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hrsi, hrdx, hrcx, hr8, hsaved, hdf, hkept⟩, hal, hargs, hacc, hrR, hfr⟩ := hpre
  obtain ⟨hwf, har, hnA, hlen, hlen60, hve, ⟨hno, hslack⟩, hlo96⟩ := id hargs
  obtain ⟨hB, hS, hN, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hN
  rw [← h15] at hB
  rw [← hsp] at hSA hlo96 hrR
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  have hrlt := s.regs.rsp.toBitVec.isLt
  simp only [TopMem, HsRO]
  refine wpS_openT (fun vs hφ => ?_)
  simp only [KDoorCells, KWalkCells]
  obtain ⟨Z0, eZ0, eZ0'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c
  rw [← hsp, ← h14, ← h15, area_top12 x.w.lo s.regs.rsp.toBitVec hlo96, eZ0]
  have hWs : WrOK (s.regs.rsp.toBitVec - 96#64) 104 := hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hS.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  have hvl : vs.length = x.names.length := by rw [← hφ.1, List.length_map]
  have hsp96 : s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp96' : s.regs.rsp.toBitVec - 88#64 - 8#64 = s.regs.rsp.toBitVec - 96#64 := hsp96
  have h96n : (s.regs.rsp.toBitVec - 96#64).toNat = s.regs.rsp.toBitVec.toNat - 96 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat =
      (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat := by
    rw [hr8, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hdi32' : (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat < 2 ^ 32 := BitVec.isLt _
  xrun hk
  refine wpS_callDoor (D := 8) ?htgt hgo (x := goArgs x t (setEnts c 0#32) vs)
    (W := OwnLeft (noccQ (goArgs x t (setEnts c 0#32) vs)) ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.nA ↦₃₂ᵣ* vs)) { x.w with c := setEnts c 0#32 } s.regs.r14.toBitVec
      (s.regs.rsp.toBitVec - 96#64))
    (F := NFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R) (by decide) (by decide) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ hw
    have h := own_door hw
    simp only [goArgs, callEntry, Reg64s.get64, Reg64s.set64] at h ⊢
    rw [hsp96] at h ⊢
    exact h
  case hmem =>
    simp only [noccGoC, goArgs, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp96, hsp96', eZ0']
    simp only [NFrame]
    rw [← hbx, ← hbp, ← h12, ← h13, ← hrdi, ← hrsi, ← hrdx, ← hrcx, ← hr8]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [noccGoC, goArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, ⟨⟨setEnts_ok (hfr.1 fun _ _ _ => True).ok _, rfl, (hfr.1 fun _ _ _ => True).pos, (hfr.1 _).first, (hfr.1 _).second⟩, hslack⟩, by rw [hrdi, hnA],
      by rw [hrsi, hlen, hvl], by rw [hvl]; exact hlen60, by rw [hrdx], by rw [hrcx]⟩
    · rw [hdi32]; exact hdi32'
    · rw [hdi32]; exact hdi32'
    · rw [hdi32]; exact hve
  case hacc =>
    simp only [noccGoC, goArgs, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp96]
    exact ⟨⟨hB, hS, hN, hSA.below (by lia)⟩, hφ.2⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp96]
    exact (hSA.below (n := 96) (by lia)).guard (by rw [h96n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (top_end hg (any_absorb (any_absorb hm'))))
  case hret =>
    intro s'' hres
    refine wpS_open0 (fun c1 hφ1 => ?_)
    simp only [goArgs, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    obtain ⟨Z1, eZ1, eZ1'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c1
    rw [hsp96, hsp96', eZ1]
    simp only [NFrame]
    have hres' := hres
    simp only [noccGoC] at hres'
    xnorm_at hres'
    have hv : noccV (goArgs x t (setEnts c 0#32) vs) (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat =
        noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
          (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat := by
      simp only [noccV, goArgs, IbList.hs]
      rw [hφ.1, hdi32]
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 96#64 = 0#64 := by simpa using hz
      rw [h0] at h96n
      simp at h96n
      lia
    xrun hk
    xend
    have hw : BitVec.setWidth 32 (BitVec.setWidth 64 c.wk.ents) = c.wk.ents := by simp
    refine top_ret (setEnts c1 c.wk.ents) (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ Kept.intro (setEnts_ok hφ1.memo.ok _)
      (by xnormt; rw [hres', hv]) ?_
    apply topMem_close hφ
    simp only [KDoorCells, KWalkCells]
    rw [← hsp, ← h14, ← h15, area_top12 x.w.lo s.regs.rsp.toBitVec hlo96, eZ1']
    try rw [hw] at hm
    refine Satisfies.mono (?_ : _ ⊢ _) hm
    xent
  case hback =>
    intro s'' b1 b2 b3 b4
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    refine wpS_conseq (M' := fun m => ∃ c1 : NumSt, NumOK c1 ∧ (m ⊨ ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (NFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗
      memRegion x.w.lo ((s.regs.rsp.toBitVec - 96#64).toNat - x.w.lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.nA ↦₃₂ᵣ* vs) ∗
      KWalkCells s.regs.r14.toBitVec x.w.lim c1 ∗ R))) (fun m hm => ?_) ?_
    · simp only [Reg64s.get64] at hm
      rw [show s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 96#64 from hsp96] at hm
      unfold OwnLeft at hm
      have h1 : m ⊨ (memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ (x.nA ↦₃₂ᵣ* vs)) ∗
          ((∃∗ c' : NumSt, ⌜KAfter (noccQ (goArgs x t (setEnts c 0#32) vs)) (setEnts c 0#32) c'⌝ ∗ KWalkCells s.regs.r14.toBitVec x.w.lim c') ∗
            (memRegion x.w.lo ((s.regs.rsp.toBitVec - 96#64).toNat - x.w.lo.toNat) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (NFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R)))) := by
        refine Satisfies.mono (Entails.of_eq ?_) hm
        generalize (∃∗ c' : NumSt, ⌜KAfter (noccQ (goArgs x t (setEnts c 0#32) vs)) (setEnts c 0#32) c'⌝ ∗ KWalkCells s.regs.r14.toBitVec x.w.lim c') = N
        ac_rfl
      obtain ⟨c1, hc1, h2⟩ := open0 h1
      refine ⟨c1, hc1.memo.ok, Satisfies.mono (Entails.of_eq ?_) h2⟩
      ac_rfl
    refine wpS_exists fun c1 => wpS_prop fun hc1 => ?_
    rw [← g14]
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    xstep 2
    xcut (.full c1 c.wk.ents)
    · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, ⟨hal, hargs, hacc, hsp ▸ hrR⟩, hc1⟩
    · rw [g14] at hm
      rw [← hsp, ← h14, ← h15]
      have hnames : (x.nA ↦₃₂ᵣ* vs) ⊢ HsRO x.nA x.names := fun h hp => ⟨vs, (pure_intro hφ) h hp⟩
      refine Satisfies.mono (entails_trans (?_ : _ ⊢ (x.nA ↦₃₂ᵣ* vs) ∗ (NFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗
        memRegion x.w.lo ((s.regs.rsp.toBitVec - 96#64).toNat - x.w.lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.w.ws) ∗ KWalkCells s.regs.r14.toBitVec x.w.lim c1 ∗
        ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)) (entails_trans (sepConj_mono_left hnames) (Entails.of_eq ?_))) hm
      · exact Entails.of_eq (by ac_rfl)
      · ac_rfl

set_option maxHeartbeats 1000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (x : NestOccNArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (e : BitVec 32) (hstk : StackOK 0 t) :
    (cuts x R ra t).Region (NestFin x R ra t) (.full c e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, ⟨hal, hargs, hacc, hrR⟩, hc⟩ := hpre
  obtain ⟨hwf, har, hnA, hlen, hlen60, hve, ⟨hno, hslack⟩, hlo96⟩ := id hargs
  obtain ⟨hB, hS, hN, hSA⟩ := id hacc
  have hr8 := t.regs.rsp.toBitVec.isLt
  rw [← h14] at hS
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hWs : WrOK s.regs.rsp.toBitVec 96 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 96 := RdOK.of_wr hWs
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by decide)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 80#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 72#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 64#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 56#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a88 : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := hsp.symm
  have a96 : t.regs.rsp.toBitVec - 96#64 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [NFrame, KWalkCells]
  rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88, ht, ← h14, ← h15, eZ]
  xrun hk
  refine again_exit (y := { x with w := { x.w with c := setMark (setEnts c e) (c.wk.mark - 1#64) } }) (fun st h => Or.inl (Or.inr h)) (fun _ => ⟨⟨_, setMark_ok (setEnts_ok hc _) _, rfl⟩, rfl, rfl, rfl⟩)
    (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf ⟨hwf, har, hnA, hlen, hlen60, hve, ⟨setMark_ok (setEnts_ok hc _) _, hslack⟩, ?_⟩ ?_ hstk ?_
  · xnormt; rw [← ht]; exact hlo96
  · show KWalkAcc _ _
    unfold KWalkAcc
    xnormt
    rw [← ht, h15, h14]
    exact ⟨hB, h14 ▸ hS, hN, hSA⟩
  · simp only [nestOccNK, KDoorCells, KWalkCells, MachineData.noMem]
    xnormt
    rw [← ht, area_top12 x.w.lo t.regs.rsp.toBitVec hlo96, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88, a96, eZ']
    xent

theorem nestOcc_met {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (hgo : ConLecheX86.F2.Prove.F11.NestOccGo.Met (2 ^ 32))
    (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    MeetsW nestOccNK NestDoor 0 (Kraken.Labels.label! "ib_nest_occ__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hclr x R ra t
      | .run c => r_run hk hleaf hgo x R ra t c
      | .full c e => r_full hk x R ra t c e hstk)
    .entry rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hal,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11.NestOccTop
