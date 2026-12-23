import ConLecheX86.F2.Prove.Walk.LiftGoECuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

/-- A unit that holds a handle, read into a register. -/
theorem unit_val {us : List (BitVec 32)} {j c : Nat} (h : us.getD j 0#32 = BitVec.ofNat 32 c) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = c := by
  rw [h]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__bvar`**. -/
theorem r_bvar {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.ws) (i : Nat) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.bvar i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrdi : s.regs.rdi.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [hdi]
  obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
  have hfo' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hrdi]; exact hfo
  have hspan' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by rw [hrdi]; exact hspan
  have hi16 : i < 2 ^ 16 := by
    have hn := node?_of_viewE hv
    unfold Store.node? at hn
    obtain ⟨ent, he, hen⟩ := Option.map_eq_some_iff.mp hn
    have hfit := hx.img.wf.fits _ _ he
    rw [hen] at hfit
    simpa only [Node.fits, decide_eq_true_eq] using hfit
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hx.stk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    rw [hsp]; exact this
  have h32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hx.h32
  simp only [Mem0, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ← hsp]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact e_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ (Satisfies.mono (by xaf) hm)
    ·
      xend
      have hlt : i < satLbr := by
        have h1 : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult 65535#64 = true := by assumption
        rw [hfo'] at h1
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h1
        simp only [satLbr]
        omega
      refine e_ret (ws := x.ws) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (Nat.le_of_lt hx.d64) ?_ (edge_bvar hv hlt) hw ?_
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = _
        rw [← hdi]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth]
        omega
      · simp only [Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__app`**: the function. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.ws) (ih : Below dd) (f a : Nat) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.app f a) := by
  xenter hk
  obtain ⟨h3, hv⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  have hrbx : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [h3.rbx]
  obtain ⟨hdf, -⟩ := ConLecheX86.F2.Prove.Walk.kids_app hx.img.wf hv
  obtain ⟨-, hff, hf32⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdf
  obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
  have hspan' : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hrbx]; exact hspan
  have hwj : s.regs.rbx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f :=
    unit_val (by rw [hrbx]; exact hfo.1) hf32
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat < x.img.us.length := by
    rw [hhi]; omega
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    ·
      have he : Edge x f := edge_of_ne hx.img hdf (by rw [← hhi]; assumption)
      xcut (.appA f a x.ws)
      · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xsep hm
    ·
      refine ask_kid (x := x) (t := t) (R := R) (ra := ra) (ws := x.ws) (c := f) ih hx
        ⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩ hw hhi hdf (by xtgt) ?_ ?_ ?_
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← h3.r14, ← h3.r15]
        xent
      · intro a' s' hends hm'
        exact Runs.done (Or.inl (e_end hends hm'))
      · intro s' ws' he hw'
        simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        xrun hk
        xcut (.appA f a ws')
        · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, rfl, h3.kept, h3.lim, h3.rbx⟩, hv, he, hw'⟩
        · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__app_a`**: the argument goes to `lift_go_e__last`. -/
theorem r_appA {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (f a : Nat) (ws : List (BitVec 64)) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.appA f a ws) := by
  xenter hk
  obtain ⟨h3, hv, hef, hw⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  have hrbx : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [h3.rbx]
  obtain ⟨-, hda⟩ := ConLecheX86.F2.Prove.Walk.kids_app hx.img.wf hv
  have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hda).2.2
  obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
  have hspan' : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [hrbx]; exact hspan
  have hwj : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    unit_val (by rw [hrbx]; exact hfo.2) ha32
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    xcut (.last a ws)
    · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hhi, hda,
        fun ha => edge_app hx.img.wf hv hef ha, hw⟩
    · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [← h3.r14, ← h3.r15]
      xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
