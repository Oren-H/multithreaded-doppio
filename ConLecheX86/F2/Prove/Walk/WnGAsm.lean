import ConLecheX86.F2.Prove.Walk.WnGBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells keyN goNC goWC NArgs)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

theorem goN_of_regions {V : Tables2} {dm dd : Nat}
    (hreg : ∀ (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (goMC V dm true dd).args x t.noMem → (goMC V dm true dd).acc x t.noMem → StackOK dd t → dd < 2 ^ 64 →
      (dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat) →
      t.regs.rsp.toBitVec.toNat % 16 = 8 → Wn.IsPlace x.pl → ∀ c, (cuts V dd x R ra t).Region (Post V dm dd x R ra t) c) :
    MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n") := by
  refine meets_ownW (fun _ _ _ => rfl) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dd x R ra t).runs_label (hreg x R ra t hargs.1.1 hacc hstk hdd hargs.1.2 hal (hargs.2 ▸ Wn.isPlace_slot _)) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs.2⟩ hmem
  · exact MeetsW.of_large hdd _

theorem goN_induct {V : Tables2} {dm : Nat}
    (h : ∀ dd, GoBelow V dm dd → MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n")) :
    ∀ dd, MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact h dd fun dd' hd => ih dd' hd

/-! ## The caller's shape -/

/-- The ghosts of a call in the walk's own shape. -/
def ofN {V : Tables2} (y : NArgs V) : GoMArgs V where
  st := y.st
  img := y.img
  vi := y.vi
  As := y.As
  vs := y.vs
  top := y.top
  k := y.k
  E := y.E
  ws := ⟨y.gen, y.ws, y.c48, y.nst⟩
  wbase := y.wbase
  gen := BitVec.ofNat 32 y.nst.num
  lim := y.lim
  mi := true
  q := y.B
  b := y.b
  r := y.r
  mark := y.nst.wk.mark

omit [XHost] in
/-- The number as a word. -/
theorem num_word {N : Nat} (h : N < 2 ^ 16) : (BitVec.ofNat 32 N).toNat = N := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)

omit [XHost] in
/-- The two shapes of the walk's cells. -/
theorem cells_shape {V : Tables2} (S : BitVec 64) (y : NArgs V) (g : BitVec 32) (m : MemN) :
    WalkCellsM S (ofN y) g m = MarkLaw y.nst.wk.mark y.lim m ∗ ConLecheX86.F2.Prove.Walk.WalkCellsM S y.toGoArgs m.gen m.ws m.c48 ∗ NumCells S m.nst := by
  simp only [WalkCellsM, WalkCells, StateCells, OldPart, ofN, ConLecheX86.F2.Prove.Walk.WalkCellsM, ConLecheX86.F2.Prove.Walk.WalkCells,
    ConLecheX86.F2.Prove.Walk.StateCells]
  generalize NumCells S m.nst = N0
  generalize MarkLaw y.nst.wk.mark y.lim m = L0
  generalize (S + 56#64) ↦₆₄ y.lim = A1
  generalize (S + 448#64) ↦₆₄ y.top = A2
  generalize (S + 456#64) ↦₆₄ BitVec.ofNat 64 y.k = A3
  generalize (S + 532#64) ↦₃₂ m.gen = A4
  generalize (S + 928#64) ↦₆₄ y.wbase = A5
  generalize y.wbase ↦₆₄* m.ws = A6
  generalize (S + 3840#64) ↦₆₄ m.c48 = A7
  generalize ConLecheX86.Prove.Store.pointsToWords32 (y.top - BitVec.ofNat 64 (4 * y.vs.length)) y.vs = A8
  ac_rfl

omit [XHost] in
theorem pull_law (A B L C : SepProp) : (A ∗ B ∗ L ∗ C) = L ∗ (A ∗ B ∗ C) := by ac_rfl

abbrev BackN {V : Tables2} (dd : Nat) (y : NArgs V) : SepProp → Int64 → MachineData → MachineState → Prop := Back dd (ofN y)

theorem goNC_of {V : Tables2} {dm dd : Nat} {e : Int64} (h : MeetsW (goRC V dm dd) (Back dd) dd e) : MeetsW (goNC V dm dd) (BackN dd) dd e := by
  refine MeetsW.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨⟨hok, hvok, hAD, hk, hk0, htop, hdi, hdec, hsi, hcut, hr13, hn1, hwl, hwb, hsl, hnum, hinv, hinw, hold, hlim, hrsp, hfit, hsh, hrm⟩, hmk⟩ := hargs
  have hN : (BitVec.ofNat 32 y.nst.num).toNat = y.nst.num := num_word hnum.num
  refine ⟨ofN y, SepProp.emp, ?_, ?_, hacc, fun s => ?_, fun _ _ => trivial, fun _ _ he => he, fun ra st hb => by rw [emp_sepConj] at hb; exact hb⟩
  · simp only [goNC, goWC, goRC, goMC]
    rw [sepConj_emp, cells_shape, pull_law _ _ (MarkLaw _ _ _) _, MarkLaw, pure_sepConj_of_true ⟨rfl, hmk⟩]
    exact Entails.of_eq (by simp only [ofN])
  · exact ⟨⟨hok, hvok, hAD, hk, fun _ => ⟨hk0.1, hk, hk0.2⟩, fun _ => trivial, htop, hdi, hdec, hsi, hcut, hwl, hwb, fun _ => rfl,
      fun _ => ⟨hnum, hN.symm, by show 1 ≤ (BitVec.ofNat 32 y.nst.num).toNat; rw [hN]; exact hn1, by show NInvQ _ _ _ _ _ (BitVec.ofNat 32 y.nst.num).toNat _; rw [hN]; exact hinv, hold,
        by show Wn.WkInv _ _ _ _ _ (BitVec.ofNat 32 y.nst.num).toNat _; rw [hN]; exact hinw⟩,
      hsl, hlim, hrsp, fun _ => by show _ = keyN 0 _ (BitVec.ofNat 32 y.nst.num).toNat; rw [hN]; exact hr13, hfit, hsh⟩, hrm⟩
  · simp only [goNC, goWC, goRC, goMC]
    rw [sepConj_emp]
    refine SepProp.sepExists_elim fun st' => SepProp.sepExists_elim fun img' => SepProp.sepExists_elim fun vi' => SepProp.sepExists_elim fun m' => ?_
    refine SepProp.pure_elim fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hva', hgr, hwl', ⟨h1, h2, h3, h4, h5, h6⟩, hsl'⟩ := hφ
    rw [cells_shape, pull_law _ _ (MarkLaw _ _ _) _, MarkLaw]
    refine SepProp.pure_elim fun hlaw => ?_
    have h2' : m'.nst.num = y.nst.num := h2.trans hN
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st')
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img')
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi')
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro m'.gen)
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro m'.ws)
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro m'.c48)
    refine SepProp.entails_trans ?_ (SepProp.sepExists_intro m'.nst)
    exact SepProp.pure_intro ⟨hrun, hok', hvok', hva', hgr, hwl', hsl', h2', h1, by rw [h2]; exact h4, by rw [h2]; exact h6, h5, hlaw.1⟩

end ConLecheX86.F2.Prove.Walk.GoN
