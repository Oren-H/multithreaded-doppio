import ConLecheX86.F2.Prove.F1.Gap.View
import ConLecheX86.F2.Prove.F1.PsLines2MaskMem
import ConLecheX86.F2.Prove.Walk.JmpTail
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.Gap

variable {V : Tables2} {W : RestView} [XHost]

/-- `ps_lines`' contract for the calls whose word `S_XMLIM` is one of `P`. -/
def atXl (P : Nat → Prop) (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) :=
  { psLinesG V W room with args := fun x t => (psLinesG V W room).args x t ∧ P x.q.ids.xl }

/-- What holds of every call holds of these. -/
theorem atXl_of {P : Nat → Prop} {room : Room} {dc : Nat} {e : Int64} (h : (psLinesG V W room).Meets dc e) : (atXl P V W room).Meets dc e :=
  fun x R ra t hc ha hacc hstk => h x R ra t hc ha.1 hacc hstk

def atNone (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) :=
  { psLinesG V W room with args := fun x t => (psLinesG V W room).args x t ∧ x.q.ids.xl ≤ x.q.ids.ne }

theorem atXl_none {room : Room} {dc : Nat} {e : Int64} (h : (atNone V W room).Meets dc e) : (atXl (· = 0) V W room).Meets dc e :=
  fun x R ra t hc ha hacc hstk => h x R ra t hc ⟨ha.1, by rw [show x.q.ids.xl = 0 from ha.2]; exact Nat.zero_le _⟩ hacc hstk

/-- `ps_pick`. -/
def pickCode : Program := ⸨prog|
ps_pick:
  cmpq $0, 4048(%r14)
  jne ps_lines
  jmp ps_plain⸩

theorem word_zero {xl : Nat} (h : xl ≤ 2 ^ 28) : BitVec.ofNat 64 xl = 0#64 ↔ xl = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this; lia
  · rintro rfl; rfl

/-- The one place where a run is taken up: the entry. -/
inductive PickCut | entry

/-- The memory beside the word. -/
def PickRest (room : Room) (dc : Nat) (x : LsArgsG V W) (R : SepProp) (ra : Int64) (s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dc) dc ∗ R ∗
    ((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro) ∗
    ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord x.k.g) ∗ MaskScr s.regs.r14.toBitVec ∗ ConLecheX86.Hand.Prove.F1.Far.FarCells s.regs.r14.toBitVec x.k.F ∗ chunkCells x.k.cs ∗
    StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.q.img ∗ V.cells s.regs.r14.toBitVec x.q.vi ∗ W.cells s.regs.r14.toBitVec x.q.wi ∗
    ((s.regs.r14.toBitVec + 1024#64) ↦₆₄ x.q.ids.nm.base) ∗ ((s.regs.r14.toBitVec + 1032#64) ↦₆₄ x.q.ids.lv.base) ∗ ((s.regs.r14.toBitVec + 1040#64) ↦₆₄ x.q.ids.ex.base) ∗
    ((s.regs.r14.toBitVec + 1048#64) ↦₆₄ BitVec.ofNat 64 x.q.ids.nn) ∗ ((s.regs.r14.toBitVec + 1056#64) ↦₆₄ BitVec.ofNat 64 x.q.ids.nl) ∗
    ((s.regs.r14.toBitVec + 1064#64) ↦₆₄ BitVec.ofNat 64 x.q.ids.ne) ∗ ((s.regs.r14.toBitVec + 1072#64) ↦₆₄ BitVec.ofNat 64 x.q.ids.cap) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 x.q.ids.nm.base x.q.ids.nm.cells) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.q.ids.lv.base x.q.ids.lv.cells) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.q.ids.ex.base x.q.ids.ex.cells) ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.xmB x.q.ids.ex.base) x.q.ids.exm) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (ConLecheX86.Prove.F1.Apply.lmB s.regs.r14.toBitVec) x.q.ids.lvm) ∗ ((s.regs.r14.toBitVec + 4036#64) ↦₃₂ BitVec.ofNat 32 x.q.ids.tab.n) ∗
    ((s.regs.r14.toBitVec + 3133440#64) ↦₆₄* ConLecheX86.F2.Prove.F1.Masks.packs x.q.ids.tab.keys x.q.ids.tab.bits)

/-- What holds there, and the memory. -/
def pickCuts (room : Room) (dc : Nat) (x : LsArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts PickCut where
  lab | .entry => "ps_pick"
  pre | .entry => fun s => s.regs = t.regs ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.df = false ∧ (psLinesG V W room).args x s ∧ (psLinesG V W room).acc x s ∧ StackAt dc s.regs.rsp.toBitVec
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dc) dc ∗ ((psLinesG V W room).pre x s.noMem ∗ R))
  meas | .entry => fun _ => 0

/-- One of the two routines takes the call as it is. -/
theorem pick_to {P : Nat → Prop} {room : Room} {dc : Nat} {e : Int64} (hdc : dc + 8 < 2 ^ 64) (h : (atXl P V W room).Meets dc e) {x : LsArgsG V W} {R : SepProp} {ra : Int64} {t s : MachineData}
    (hregs : s.regs = t.regs) (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : (psLinesG V W room).args x s) (hP : P x.q.ids.xl)
    (hacc : (psLinesG V W room).acc x s) (hstk : StackAt dc s.regs.rsp.toBitVec)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dc) dc ∗ ((psLinesG V W room).pre x s.noMem ∗ R))
    {Q : MachineState → Prop} (hQ : ∀ st, (psLinesG V W room).Outcome dc x R ra t st → Q st) : Runs e s Q := by
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  refine ConLecheX86.F2.Prove.Walk.jmp_tail h (C := psLinesG V W room) (x := x) (y := x) (F := SepProp.emp) (R := R) (ra := ra) (t := t) (by rw [hregs])
    ⟨by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs]⟩
    hkept hdf hal (by lia) (by rw [SepProp.emp_sepConj]; exact hm) ⟨hargs, hP⟩ hacc hstk (fun u => ?_) (fun _ _ => trivial) (fun a u he => ?_) hQ
  · rw [SepProp.sepConj_emp]
    show (psLinesG V W room).post x s.noMem u ⊢ (psLinesG V W room).post x t.noMem u
    simp only [psLinesG, MachineData.noMem, h14, h15]
    exact Entails.refl _
  · obtain ⟨h1, h2, h3, h4, h5⟩ := he
    exact ⟨h1, h2.trans h14, h3.trans h15, h4, Kept.trans' hkept h5⟩

theorem pick_entry {k : Nat} (hk : XInfixAt pickCode k) (room : Room) {dc : Nat} (hdc : dc + 8 < 2 ^ 64)
    (hl : (atXl (· ≠ 0) V W room).Meets dc (Kraken.Labels.label! "ps_lines"))
    (hp : (atXl (· = 0) V W room).Meets dc (Kraken.Labels.label! "ps_plain")) (x : LsArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) :
    (pickCuts room dc x R ra t).Region ((psLinesG V W room).Outcome dc x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hkept, hal, hdf, hargs, hacc, hstk⟩ := hpre
  have hxl := word_zero hargs.2.2.2.1.1.masks.lim
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.2.2.1.1.1
  have hbox : ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dc) dc ∗ ((psLinesG V W room).pre x s.noMem ∗ R)) =
      (((s.regs.r14.toBitVec + 4048#64) ↦₆₄ BitVec.ofNat 64 x.q.ids.xl) ∗ PickRest room dc x R ra s) := by
    simp only [PickRest, psLinesG, PCellsG, PCells, IdCells, MaskCells, MachineData.noMem]; ac_rfl
  rw [hbox] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    refine exit_runs (fun m hm' => ?_)
    rw [← hbox] at hm'
    refine pick_to hdc hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ hst => Or.inl hst)
    · exact hregs
    · exact hkept
    · exact hal
    · exact hdf
    · exact hargs
    · intro e; rw [hxl.2 e] at hz; exact absurd hz (by decide)
    · exact hacc
    · exact hstk
    · exact hm'
  ·
    rename_i hz
    refine exit_runs (fun m hm' => ?_)
    rw [← hbox] at hm'
    refine pick_to hdc hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ hst => Or.inl hst)
    · exact hregs
    · exact hkept
    · exact hal
    · exact hdf
    · exact hargs
    · exact hxl.1 hz
    · exact hacc
    · exact hstk
    · exact hm'

/-- **`ps_pick` meets `ps_lines`' contract** on every host that holds its code: `ps_lines` answers for the files whose expressions have masks, `ps_plain` for the others. -/
theorem ps_pick_meets_code {k : Nat} (hk : XInfixAt pickCode k) (room : Room) {dc : Nat} (hdc : dc + 8 < 2 ^ 64)
    (hl : (atXl (· ≠ 0) V W room).Meets dc (Kraken.Labels.label! "ps_lines"))
    (hp : (atXl (· = 0) V W room).Meets dc (Kraken.Labels.label! "ps_plain")) :
    (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (pickCuts room dc x R ra t).runs_label (fun | .entry => pick_entry hk room hdc hl hp x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, hal, hdf, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap
