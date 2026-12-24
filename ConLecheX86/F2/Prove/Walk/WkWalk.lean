import ConLecheX86.F2.Prove.Walk.WnC
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.WkBackC
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (DoorW doorWords doorCellsE doorReg doorT door_in door_out door_acc)

namespace ConLecheX86.F2.Prove.Walk.Wn

variable [XHost]

/-- The one cut: the entry. -/
def wwcuts (V : Tables2) (en : BitVec 32) (dm dd : Nat) (x : NArgs (doorT V en)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "wk_walk_n"
  pre _ s := s.regs = t.regs ∧ s.df = false
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goDC (doorT V en) en dm dd).pre x t.noMem ∗ R))
  meas _ _ := 0

def goWRest {V : Tables2} (S B : BitVec 64) (x : NArgs V) : SepProp :=
  StoreCells2 B S x.img ∗ V.cells S x.vi ∗ ((S + 448#64) ↦₆₄ x.top) ∗ ((S + 456#64) ↦₆₄ BitVec.ofNat 64 x.k) ∗ ((S + 532#64) ↦₃₂ x.gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗
    (x.wbase ↦₆₄* x.ws) ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ ((S + 3840#64) ↦₆₄ x.c48) ∗
    ((S + 3640#64) ↦₃₂ numW x.nst.num) ∗ ((S + 3644#64) ↦₃₂ numW x.nst.old) ∗ ((S + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗ ((S + oWn) ↦₆₄* x.nst.wn) ∗
    ((S + 3896#64) ↦₃₂ x.nst.wk.tree) ∗ ((S + 3900#64) ↦₃₂ x.nst.wk.turn) ∗ ((S + 3936#64) ↦₆₄ x.nst.wk.acct) ∗ ((S + 3944#64) ↦₆₄ x.nst.wk.took) ∗ ((S + 3912#64) ↦₃₂ x.nst.wk.kept) ∗ ((S + 3904#64) ↦₃₂ x.nst.wk.ser) ∗ ((S + 3908#64) ↦₃₂ x.nst.wk.ents) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oNd) ↦₆₄* x.nst.wk.nodes) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk1) ↦₆₄* x.nst.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)) ∗
    ((S + ConLecheX86.Hand.Kept.WkTab.oWk) ↦₆₄* x.nst.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront))

theorem goW_open {V : Tables2} (dm dd : Nat) (x : NArgs V) (t : MachineData) :
    (goWC V dm dd).pre x t = ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ x.nst.wk.mark) ∗ goWRest t.regs.r14.toBitVec t.regs.r15.toBitVec x) := by
  show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 ∗ NumCells t.regs.r14.toBitVec x.nst = _
  unfold goWRest WalkCellsM WalkCells StateCells NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  ac_rfl

def NArgs.under {V : Tables2} {en : BitVec 32} (x : NArgs (doorT V en)) : NArgs V where
  st := x.st
  img := x.img
  vi := x.vi
  As := x.As
  vs := x.vs
  top := x.top
  k := x.k
  E := x.E
  ws := x.ws
  wbase := x.wbase
  gen := x.gen
  lim := x.lim
  mi := x.mi
  c48 := x.c48
  nst := x.nst
  b := x.b
  B := x.B
  r := x.r

theorem goD_open {V : Tables2} {en : BitVec 32} (dm dd : Nat) (x : NArgs (doorT V en)) (t : MachineData) :
    (goDC (doorT V en) en dm dd).pre x t = doorCellsE t.regs.r14.toBitVec en ∗ (goWC V dm dd).pre x.under t := by
  show StoreCells2 _ _ x.img ∗ (doorCellsE t.regs.r14.toBitVec en ∗ V.cells t.regs.r14.toBitVec x.vi) ∗ WalkCellsM _ x.toGoArgs x.gen x.ws x.c48 ∗ NumCells _ x.nst =
    doorCellsE t.regs.r14.toBitVec en ∗ (StoreCells2 _ _ x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ WalkCellsM _ x.toGoArgs x.gen x.ws x.c48 ∗ NumCells _ x.nst)
  generalize WalkCellsM t.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 = W
  generalize NumCells t.regs.r14.toBitVec x.nst = N
  generalize doorCellsE t.regs.r14.toBitVec en = D
  ac_rfl

theorem goW_goD {V : Tables2} {en : BitVec 32} {dm dd : Nat} {x : NArgs (doorT V en)} {t s : MachineData} :
    (goWC V dm dd).post x.under t s ∗ doorCellsE t.regs.r14.toBitVec en ⊢ (goDC (doorT V en) en dm dd).post x t s := by
  simp only [goWC, sepExists_sepConj_left]
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun c' => sepExists_elim fun nst' => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hφ => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hφ
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (α := (doorT V en).Img) vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right c'
    (Entails.sepExists_right nst' (entails_trans (Entails.of_eq ?_) (pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, Or.inl h8, h9, h10, h11, h12⟩))))))))
  show (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ WalkCellsM _ x.under.toGoArgs gen' ws' c' ∗ NumCells _ nst') ∗ doorCellsE _ en = StoreCells2 _ _ img' ∗ (doorCellsE _ en ∗ V.cells _ vi') ∗ WalkCellsM _ x.under.toGoArgs gen' ws' c' ∗ NumCells _ nst'
  generalize WalkCellsM t.regs.r14.toBitVec x.under.toGoArgs gen' ws' c' = W
  generalize NumCells t.regs.r14.toBitVec nst' = N
  generalize doorCellsE t.regs.r14.toBitVec en = D
  ac_rfl

theorem goD_goD {V : Tables2} {en : BitVec 32} {dm dd : Nat} {x : NArgs (doorT V en)} {t s : MachineData} :
    (goDC V en dm dd).post x.under t s ∗ doorCellsE t.regs.r14.toBitVec en ⊢ (goDC (doorT V en) en dm dd).post x t s := by
  simp only [goDC, sepExists_sepConj_left]
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun c' => sepExists_elim fun nst' => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hφ => ?_
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (α := (doorT V en).Img) vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right c'
    (Entails.sepExists_right nst' (entails_trans (Entails.of_eq ?_) (pure_intro hφ))))))))
  show (StoreCells2 _ _ img' ∗ V.cells _ vi' ∗ WalkCellsM _ x.under.toGoArgs gen' ws' c' ∗ NumCells _ nst') ∗ doorCellsE _ en = StoreCells2 _ _ img' ∗ (doorCellsE _ en ∗ V.cells _ vi') ∗ WalkCellsM _ x.under.toGoArgs gen' ws' c' ∗ NumCells _ nst'
  generalize WalkCellsM t.regs.r14.toBitVec x.under.toGoArgs gen' ws' c' = W
  generalize NumCells t.regs.r14.toBitVec nst' = N
  generalize doorCellsE t.regs.r14.toBitVec en = D
  ac_rfl

theorem outcome_under {V : Tables2} {en : BitVec 32} {dm dd : Nat} {x : NArgs (doorT V en)} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : (goDC V en dm dd).Outcome dd x.under (doorCellsE t.regs.r14.toBitVec en ∗ R) ra t st) : (goDC (doorT V en) en dm dd).Outcome dd x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hmem⟩, hk, hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left goD_goD
  · refine Or.inr ⟨he, Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

theorem wpS_words {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B : SepProp} {S : BitVec 64}
    (h : ∀ w, wpS p Q E s (Satisfies (doorWords S w ∗ (A ∗ B)))) : wpS p Q E s (Satisfies (A ∗ (doorReg S ∗ B))) := fun m hm => by
  have h1 : m ⊨ (∃∗ w, doorWords S w) ∗ (A ∗ B) := Satisfies.mono (entails_trans (Entails.of_eq (by ac_rfl : A ∗ (doorReg S ∗ B) = doorReg S ∗ (A ∗ B))) (sepConj_mono_left (door_out S))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨g, ⟨w, h2⟩, h3⟩ := h1
  exact h w m ⟨g, h2, h3⟩

set_option maxHeartbeats 2000000 in
theorem r_mark {V : Tables2} {en : BitVec 32} {dm dd : Nat} {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_walk_n k) (hgo : Whole.MeetsW (goNC V dm dd) (GoN.BackN dd) dd (Kraken.Labels.label! "inst_rev_go_n"))
    (hold : (goWC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n")) (hback : WkBackN V en dm dd)
    (hdd : dd < 2 ^ 64) (x : NArgs (doorT V en)) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (goDC (doorT V en) en dm dd).args x t.noMem) (hacc : (goDC (doorT V en) en dm dd).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK dd t) (i : Unit) :
    (wwcuts V en dm dd x R ra t).Region ((goDC (doorT V en) en dm dd).Outcome dd x R ra t) i := by
  xenter hk
  obtain ⟨hr, hdf⟩ := hpre
  obtain ⟨tr, tz, tst, tdf, tm⟩ := t
  obtain ⟨sr, sz, sst, sdf, sm⟩ := s
  simp only at hr hdf
  subst hr
  have hwS : WrOK sr.r14.toBitVec 4096 := hacc.1.1
  obtain ⟨w1, w2, w3, w4, w5, -, -⟩ := door_acc hwS
  have hargsW : (goWC V dm dd).args x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) := hargs.1
  rw [goD_open, goW_open]
  show wpS _ _ _ _ (Satisfies ((sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (((doorReg sr.r14.toBitVec ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗
    (((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((sr.r14.toBitVec + 96#64) ↦₆₄ x.nst.wk.mark) ∗ goWRest sr.r14.toBitVec sr.r15.toBitVec x.under))) ∗ R)))
  generalize hG : goWRest sr.r14.toBitVec sr.r15.toBitVec x.under = G
  refine wpS_conseq (M' := Satisfies (((sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd) ∗ (doorReg sr.r14.toBitVec ∗ (((sr.r14.toBitVec + 4020#64) ↦₃₂ en) ∗
    ((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((sr.r14.toBitVec + 96#64) ↦₆₄ x.nst.wk.mark) ∗ G ∗ R)))) (fun m hm => Satisfies.mono (Entails.of_eq (by ac_rfl)) hm) ?_
  refine wpS_words fun w => ?_
  unfold doorWords
  xrun hk
  ·
    refine exit_runs (fun m' hm' => ?_)
    refine jmp_tail (c := goWC V dm dd) (C := goDC (doorT V en) en dm dd) hold (y := x.under) (x := x) (F := doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) (R := R) (ra := ra)
      (t := ⟨sr, tz, tst, tdf, tm⟩) ?_ ?_ Kept.intro ?_ ?_ (Nat.le_of_lt hdd) ?_ ?_ ?_ ?_
      (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun _ h => Or.inl h)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hdf
    · exact hal
    rotate_left
    · exact hargsW
    · exact hacc
    · exact hstk
    · refine entails_trans (sepConj_mono_right (sepConj_mono_left (door_in _ _))) ?_
      show (goWC V dm dd).post x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) u ∗ doorCellsE sr.r14.toBitVec en ⊢ _
      exact goW_goD
    · exact h
    show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goWC V dm dd).pre x.under _ ∗ ((doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ R))
    rw [goW_open]
    show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((sr.r14.toBitVec + 96#64) ↦₆₄ x.nst.wk.mark) ∗
      goWRest sr.r14.toBitVec sr.r15.toBitVec x.under)) ∗ ((doorWords sr.r14.toBitVec w ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ R))
    rw [hG]
    unfold doorWords
    xsep hm'
  ·
    rename_i hc
    have hle : x.lim.toNat ≤ x.nst.wk.mark.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hc; exact hc
    refine exit_runs (fun m' hm' => ?_)
    refine jmp_tailW (c := goNC V dm dd) (X := GoN.BackN dd) (C := goDC (doorT V en) en dm dd) hgo (y := x.under) (x := x)
      (F := doorWords sr.r14.toBitVec (doorAtN ⟨sr, tz, tst, tdf, tm⟩ w.bp) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) (R := R) (ra := ra)
      (t := ⟨sr, tz, tst, tdf, tm⟩) ?_ ?_ Kept.intro ?_ ?_ (Nat.le_of_lt hdd) ?_ ?_ ?_ ?_
      (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun _ h => Or.inl h) (fun st hb => ?_)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hdf
    · exact hal
    rotate_left
    · exact ⟨hargsW, hle⟩
    · exact hacc
    · exact hstk
    · refine entails_trans (sepConj_mono_right (sepConj_mono_left (door_in _ _))) ?_
      show (goWC V dm dd).post x.under (MachineData.noMem ⟨sr, tz, tst, tdf, tm⟩) u ∗ doorCellsE sr.r14.toBitVec en ⊢ _
      exact goW_goD
    · exact h
    rotate_left
    · show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((goWC V dm dd).pre x.under _ ∗
        ((doorWords sr.r14.toBitVec (doorAtN ⟨sr, tz, tst, tdf, tm⟩ w.bp) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ R))
      rw [goW_open]
      show m' ⊨ (sr.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (sr.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((((sr.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((sr.r14.toBitVec + 96#64) ↦₆₄ x.nst.wk.mark) ∗
        goWRest sr.r14.toBitVec sr.r15.toBitVec x.under)) ∗ ((doorWords sr.r14.toBitVec (doorAtN ⟨sr, tz, tst, tdf, tm⟩ w.bp) ∗ ((sr.r14.toBitVec + 4020#64) ↦₃₂ en)) ∗ R))
      rw [hG]
      unfold doorWords doorAtN
      xsep hm'
    ·
      rw [show st.pc = Kraken.Labels.label! "wk_back" from hb.1]
      refine Runs.mono (hback x.under R ra ⟨sr, tz, tst, tdf, tm⟩ w.bp st hargs hacc hstk hdd hal ?_) fun st' h => Or.inl (outcome_under h)
      rw [sepConj_assoc] at hb
      exact hb

theorem walkN_meets {V : Tables2} {en : BitVec 32} {dm dd : Nat} {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_walk_n k)
    (hgo : Whole.MeetsW (goNC V dm dd) (GoN.BackN dd) dd (Kraken.Labels.label! "inst_rev_go_n")) (hold : (goWC V dm dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n")) (hback : WkBackN V en dm dd) :
    (goDC (doorT V en) en dm dd).Meets dd (Kraken.Labels.label! "wk_walk_n") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (wwcuts V en dm dd x R ra t).runs_label (fun i => r_mark hk hgo hold hback hdd x R ra t hargs hacc hal hstk i) () rfl ⟨rfl, hdf⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.Wn
