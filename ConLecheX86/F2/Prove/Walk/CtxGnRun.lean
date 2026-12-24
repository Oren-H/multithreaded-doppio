import ConLecheX86.F2.Prove.Walk.ClBackMeets
import ConLecheX86.F2.Prove.Walk.CtxRunCode
import ConLecheX86.F2.Prove.Walk.WkMark
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link
open ConLecheX86.Hand.Kept.WkTab

namespace ConLecheX86.F2.Prove.Walk.CtxDoor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGn ConLecheX86.F2.Prove.Walk.CtxBack

variable [XHost] {V : Tables2} {e : BitVec 32}

theorem args_toV {top m dd : Nat} {x : GnArgs (doorT V e)} {t : MachineData} (ht : 65534 ≤ top) (h : (ctxGnC (doorT V e) m dd).args x t) : (gnC V top m dd).args (toV x) t := by
  obtain ⟨a1, a2, a3, a4, ⟨a5, a6⟩, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, a4, ⟨a5, Nest.toV a6⟩, a7, a8, Nat.lt_of_lt_of_le a9 ht, a10⟩

/-- The one cut: the entry. -/
def rcuts (V : Tables2) (e : BitVec 32) (m dd : Nat) (x : GnArgs (doorT V e)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "ctx_gn_run"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((gnRunC (doorT V e) m dd).pre x t.noMem ∗ R))
  meas _ _ := 0

def Aside (x : GnArgs (doorT V e)) (dd : Nat) (ra : Int64) (t : MachineData) (R : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    V.cells t.regs.r14.toBitVec x.vi ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗
    ((t.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 277872640#64) x.cw ∗ ((t.regs.r14.toBitVec + 3672#64) ↦₆₄ x.pw.top) ∗
    ((t.regs.r14.toBitVec + 3660#64) ↦₃₂ x.pw.first) ∗ ((t.regs.r14.toBitVec + 3684#64) ↦₃₂ x.pw.left) ∗ ((t.regs.r14.toBitVec + 3664#64) ↦₆₄ x.pw.ser) ∗
    ((t.regs.r14.toBitVec + 54525952#64) ↦₆₄* x.pw.sers) ∗ ((t.regs.r14.toBitVec + 55050240#64) ↦₆₄* x.pw.tab) ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48) ∗
    ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ R

def Steps (x : GnArgs (doorT V e)) (dd : Nat) (ra : Int64) (t : MachineData) (R : SepProp) (v : BitVec 64) (w : DoorW) : SepProp :=
  ((t.regs.r14.toBitVec + 4000#64) ↦₆₄ v) ∗ (Wn.NumCells t.regs.r14.toBitVec x.pw.nst ∗ (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (doorAt t.regs.r14.toBitVec w e ∗ Aside x dd ra t R)))

theorem steps_of_entry {m dd : Nat} {x : GnArgs (doorT V e)} {R : SepProp} {ra : Int64} {t : MachineData} {h : DataMem}
    (hm : h ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((gnRunC (doorT V e) m dd).pre x t.noMem ∗ R)) :
    ∃ v w, h ⊨ Steps x dd ra t R v w := by
  have h1 : h ⊨ ConLecheX86.F2.Prove.Ctx.placeDeep t.regs.r14.toBitVec ∗ (doorReg t.regs.r14.toBitVec ∗ (Wn.NumCells t.regs.r14.toBitVec x.pw.nst ∗ (((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      (((t.regs.r14.toBitVec + 4020#64) ↦₃₂ e) ∗ Aside x dd ra t R)))) := by
    refine Satisfies.mono (Entails.of_eq ?_) hm
    show _ ∗ _ ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ ((doorReg t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 4020#64) ↦₃₂ e)) ∗ V.cells t.regs.r14.toBitVec x.vi) ∗
      CxCellsB t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ R) = _
    simp only [Aside, CxCellsB, LiftCells, PwCellsB, ConLecheX86.F2.Prove.Ctx.PlaceCells]
    ac_rfl
  have h2 := Satisfies.mono (sepConj_mono (ConLecheX86.F2.Prove.Ctx.placeDeep_out _) (sepConj_mono_left (door_out _))) h1
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at h2
  obtain ⟨hh, ⟨a, b, h3⟩, h4⟩ := h2
  first
    | exact ⟨a, b, hh, by unfold Steps doorAt; refine Entails.of_eq ?_ _ h3; ac_rfl, h4⟩
    | exact ⟨b, a, hh, by unfold Steps doorAt; refine Entails.of_eq ?_ _ h3; ac_rfl, h4⟩

theorem walk_of_steps {top m dd : Nat} {x : GnArgs (doorT V e)} {R : SepProp} {ra : Int64} {t : MachineData} {v : BitVec 64} {w : DoorW} (hv : x.lim.toNat ≤ v.toNat) :
    Steps x dd ra t R v w ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((gnC V top m dd).pre (toV x) t.noMem ∗ (doorAt t.regs.r14.toBitVec w e ∗ R)) := by
  refine entails_trans (sepConj_mono_left (ConLecheX86.F2.Prove.Ctx.placeFloor_in hv)) (Entails.of_eq ?_)
  show _ = _ ∗ _ ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ _)
  simp only [Aside, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceFl]
  ac_rfl

theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h
  exact Nat.le_of_not_lt h

set_option maxHeartbeats 4000000 in
theorem r_run {k kb : Nat} (hk : XInfixAt CtxRunCode.code_ctx_gn_run k) (hkb : XInfixAt ClBackCode.code_ctx_back kb) (hclr : Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {mk dd : Nat}
    (hgn : Whole.MeetsW (ctxGnC V mk dd) (GnBack dd) dd (Kraken.Labels.label! "ctx_gn")) (hold : (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old")) (hdd : dd < 2 ^ 64)
    (x : GnArgs (doorT V e)) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (gnRunC (doorT V e) mk dd).args x t.noMem) (hacc : (gnRunC (doorT V e) mk dd).acc x t.noMem) (hdf : t.df = false)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK dd t) (i : Unit) : (rcuts V e mk dd x R ra t).Region ((gnRunC (doorT V e) mk dd).Outcome dd x R ra t) i := by
  xenter hk
  subst hpre
  have hwS : WrOK s.regs.r14.toBitVec 4096 := hacc.1.state
  obtain ⟨hw1, -, hw3, hw4, hw5, -, hw7⟩ := door_acc hwS
  have hS : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr (hwS.sub 96 8 (by decide))
  have hS' : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.of_wr (hwS.sub 56 8 (by decide))
  have hSd : WrOK (s.regs.r14.toBitVec + 4000#64) 8 := hwS.sub 4000 8 (by decide)
  have hsi0 : s.regs.rsi.toBitVec = 0#64 := hargs.2.1
  have old : ∀ (q : MachineData) (v : BitVec 64) (w : DoorW), q.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s q → q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi → q.df = false → Kept s q →
      x.lim.toNat ≤ v.toNat → (q.dmem ⊨ Steps x dd ra s R v w) → Runs (Kraken.Labels.label! "ctx_gn_old") q ((gnRunC (doorT V e) mk dd).Outcome dd x R ra s) := by
    intro q v w e1 e2 e3 e4 e5 e6 hv hm
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id e2
    have hm' := Satisfies.mono (walk_of_steps (top := absLim) (m := mk) hv) hm
    refine jmp_tail (c := ctxGnOldC V mk dd) (C := gnRunC (doorT V e) mk dd) hold (y := toV x) (x := x) (F := doorAt s.regs.r14.toBitVec w e) (R := R) (ra := ra) (t := s) e1 e2 e6 e5 (by rw [e1]; exact hal)
      (Nat.le_of_lt hdd) ?_ ?_ ?_ (by show StackAt dd _; rw [e1]; exact hstk) (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => GiveUpAt.trans h g5 g6 e6) (fun _ h => h)
    · simp only [gnC, MachineData.noMem, e1, e3, e4, g4, g5, g6] at hm' ⊢
      exact hm'
    · have h := args_toV (top := absLim) (by decide) hargs.1
      simp only [gnC, MachineData.noMem, e1, e3, e4, g4, g5, g6] at h ⊢
      exact h
    · have h : (gnC V absLim mk dd).acc (toV x) s.noMem := hacc
      simp only [gnC, MachineData.noMem, g5, g6] at h ⊢
      exact h
    · have h := post_plain (V := V) (e := e) (top := absLim) (m := mk) (dd := dd) (x := x) (t := s.noMem) (u := u) (w := w) hsi0
      simp only [gnC, MachineData.noMem, e3, e4, g5, g6] at h ⊢
      exact h
  have new : ∀ (q : MachineData) (v : BitVec 64) (w : DoorW), q.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s q → q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi → q.df = false → Kept s q →
      x.lim.toNat ≤ v.toNat → IsDoor w s → (q.dmem ⊨ Steps x dd ra s R v w) → Runs (Kraken.Labels.label! "ctx_gn") q ((gnRunC (doorT V e) mk dd).Outcome dd x R ra s) := by
    intro q v w e1 e2 e3 e4 e5 e6 hv hw hm
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id e2
    have hm' := Satisfies.mono (walk_of_steps (top := 65534) (m := mk) hv) hm
    have hcall : Kraken.X64.SysV.Call dd (Satisfies ((ctxGnC V mk dd).pre (toV x) q.noMem ∗ (doorAt s.regs.r14.toBitVec w e ∗ R))) ra q := by
      refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by show q.regs.rsp.toBitVec.toNat % 16 = 8; rw [e1]; exact hal) e5 (Nat.le_of_lt hdd) ?_
      simp only [gnC, MachineData.noMem, e1, e3, e4, g4, g5, g6] at hm' ⊢
      exact hm'
    refine runs_trans (hgn (toV x) (doorAt s.regs.r14.toBitVec w e ∗ R) ra q hcall ?_ ?_ (by show StackAt dd _; rw [e1]; exact hstk)) (fun st hst => ?_)
    · have h := args_toV (top := 65534) (Nat.le_refl _) hargs.1
      simp only [gnC, MachineData.noMem, e1, e3, e4, g4, g5, g6] at h ⊢
      exact h
    · have h : (gnC V 65534 mk dd).acc (toV x) s.noMem := hacc
      simp only [gnC, MachineData.noMem, g5, g6] at h ⊢
      exact h
    · rcases hst with hst | hX
      · refine Runs.done (ConLecheX86.Prove.Kept.Tail.outcome_tail hst e1 e2 e6 (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => GiveUpAt.trans h g5 g6 e6))
        have h := post_plain (V := V) (e := e) (top := 65534) (m := mk) (dd := dd) (x := x) (t := s.noMem) (u := u) (w := w) hsi0
        simp only [gnC, MachineData.noMem, e3, e4, g5, g6] at h ⊢
        exact h
      · refine back_meets hkb hclr hdd hold x R ra s hargs hacc hal hstk w hw ?_
        obtain ⟨h1, h2, h3, h4, h5, h6, ls, hls, hb, hmb⟩ := hX
        refine ⟨h1, h2.trans g4, h3.trans g5, h4.trans g6, h5, kept_trans e6 h6, ls, by rw [← g5]; exact hls, by
          rw [show hOf s = hOf q by unfold hOf; rw [e3], show cOf s = cOf q by unfold cOf; rw [e4]]; exact hb, ?_⟩
        simp only [BackMem, LSCells, e1, g5, g6] at hmb ⊢
        exact hmb
  intro m0 hm0
  obtain ⟨v, w, hvw⟩ := steps_of_entry hm0
  refine (?_ : wpS _ _ _ s (Satisfies (Steps x dd ra s R v w))) m0 hvw
  have hrd : X86WP.MemRd (Satisfies (Steps x dd ra s R v w)) (s.regs.r14.toBitVec + 96#64) .W64 x.pw.nst.wk.mark := Wn.mark_rd (Entails.of_eq (sepConj_left_comm _ _ _))
  have hh32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := hargs.1.2.2.2.2.2.1
  have hnd : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = s.regs.rdi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]; lia
  unfold Steps doorAt doorWords at hrd ⊢
  xrun hk stops ["ctx_gn", "ctx_gn_old"]
  all_goals
    refine exit_runs (fun m hm => Runs.mono ?_ fun _ h => Or.inl h)
    first
      | exact new _ (s.regs.rsp.toBitVec - 25165824#64) ⟨s.regs.rsp.toBitVec, w.d, s.regs.rbx.toBitVec, s.regs.r12.toBitVec, BitVec.setWidth 32 s.regs.rdi.toBitVec, s.regs.rbp.toBitVec⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hdf
          Kept.intro (le_of_ult_false (by assumption)) ⟨rfl, hnd, rfl, rfl, rfl⟩ (by unfold Steps doorAt doorWords; xsep hm)
      | exact new _ x.lim ⟨s.regs.rsp.toBitVec, w.d, s.regs.rbx.toBitVec, s.regs.r12.toBitVec, BitVec.setWidth 32 s.regs.rdi.toBitVec, s.regs.rbp.toBitVec⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hdf
          Kept.intro (Nat.le_refl _) ⟨rfl, hnd, rfl, rfl, rfl⟩ (by unfold Steps doorAt doorWords; xsep hm)
      | exact old _ (s.regs.rsp.toBitVec - 25165824#64) w rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hdf Kept.intro (le_of_ult_false (by assumption)) (by unfold Steps doorAt doorWords; xsep hm)
      | exact old _ x.lim w rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hdf Kept.intro (Nat.le_refl _) (by unfold Steps doorAt doorWords; xsep hm)

theorem ctxGnRun_meets {k kb : Nat} (hk : XInfixAt CtxRunCode.code_ctx_gn_run k) (hkb : XInfixAt ClBackCode.code_ctx_back kb) (hclr : Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) {mk dd : Nat}
    (hgn : Whole.MeetsW (ctxGnC V mk dd) (GnBack dd) dd (Kraken.Labels.label! "ctx_gn")) (hold : (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old")) (e : BitVec 32) :
    (gnRunC (doorT V e) mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_run") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (rcuts V e mk dd x R ra t).runs_label (fun i => r_run hk hkb hclr hgn hold hdd x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.CtxDoor
