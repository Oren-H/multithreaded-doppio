import ConLecheX86.F2.Prove.Walk.LiftGoECuts
import ConLecheX86.F2.Prove.Walk.LiftGoRMiss

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

theorem tag_ne {v : NodeE} {n : Nat} {a b : BitVec 8} (ha : a = BitVec.ofNat 8 (tagOf (.e v))) (hb : b = BitVec.ofNat 8 n)
    (h : (a == b) = false) : tagOf (.e v) ≠ n := by
  intro he
  rw [ha, hb, he] at h
  simp at h

theorem tag6 {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by cases v <;> simp_all [tagOf]
theorem tag7 {v : NodeE} (h : tagOf (.e v) = 7) : ∃ ty b, v = .forallE ty b := by cases v <;> simp_all [tagOf]
theorem tag8 {v : NodeE} (h : tagOf (.e v) = 8) : ∃ ty w b, v = .letE ty w b := by cases v <;> simp_all [tagOf]
theorem tag11 {v : NodeE} (h : tagOf (.e v) = 11) : ∃ sn i e, v = .proj sn i e := by cases v <;> simp_all [tagOf]

variable [XHost]

set_option maxHeartbeats 2000000 in
/-- **The region of `lift_go_e__miss`**. -/
theorem r_miss {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hx : Ctx dd x t) (hw : WOK x x.ws) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) .miss := by
  xenter hk
  obtain ⟨⟨hsp0, hsaved, hdf, hkept, hdi⟩, hrdx, hrcx, hnb⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp0]
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hx.dec
  have htag := rMiss_tag hx.img hv
  have hrdi : s.regs.rdi.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [hdi]
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have hkf := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hx.dec).2.1
    rw [hdi]; omega
  have hax : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
    rw [hrdi]; exact htag
  simp only [Mem0, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xnormt
  as_aux_lemma =>
    xstep 3
    ·
      xend
      exact e_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩
        (Satisfies.mono (by ((repeat refine af_cons ?_); exact af_base _)) hm)
    have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      rw [← hsp]; simp only [BitVec.ult, decide_eq_false_iff_not] at h1; omega
    have hdd := hx.room hge
    have hlim := hx.lim
    have hd64 := hx.d64
    have h24 : 24 ≤ dd := by omega
    obtain ⟨hrs, hws⟩ := stack_top hx.stk (n := 24) (by omega)
    rw [← hsp] at hrs hws
    rw [← hsp, room3 _ h24 hd64]
    xnormt
    have hIn : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → s'.regs.rbp = s.regs.rbp →
        s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.df = false → Kept s s' → s'.regs.rbx = s.regs.rdi → In3 x t s' := by
      intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9
      exact ⟨by rw [e1, hsp], e2.trans hbp, e3.trans h12, e4.trans h13, e5.trans h14, e6.trans h15, e7,
        kept_trans hkept e8, hge, e9.trans hdi⟩
    xrun hk
    ·
      rename_i h5
      rw [hax] at h5
      obtain ⟨f, a, rfl⟩ := rMiss_v5 (rMiss_tag_eq (by decide) h5)
      xcut (.app f a)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, hv⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      rename_i hn5 h6
      rw [hax] at h6
      obtain ⟨ty, b, rfl⟩ := tag6 (rMiss_tag_eq (by decide) h6)
      xcut (.bin ty)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, ⟨b, Or.inl hv⟩⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      rename_i hn5 hn6 h7
      rw [hax] at h7
      obtain ⟨ty, b, rfl⟩ := tag7 (rMiss_tag_eq (by decide) h7)
      xcut (.bin ty)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, ⟨b, Or.inr hv⟩⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      rename_i hn5 hn6 hn7 h8
      rw [hax] at h8
      obtain ⟨ty, w, b, rfl⟩ := tag8 (rMiss_tag_eq (by decide) h8)
      xcut (.lett ty w b)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, hv⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      rename_i hn5 hn6 hn7 hn8 h11
      rw [hax] at h11
      obtain ⟨sn, i, e, rfl⟩ := tag11 (rMiss_tag_eq (by decide) h11)
      xcut (.proj sn i e)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, hv⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm
    ·
      rename_i hn5 hn6 hn7 hn8 hn11
      have h1 : tagOf (.e v) ≠ 1 := fun h => by obtain ⟨i, rfl⟩ := (rMiss_tag1 _).mp h; exact hnb i hv
      have hself : Self x t := lw_leaf hv h1 (tag_ne hax rfl hn5) (tag_ne hax rfl hn6) (tag_ne hax rfl hn7)
        (tag_ne hax rfl hn8) (tag_ne hax rfl hn11)
      xcut (.out x.ws)
      · exact ⟨hIn _ rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, hself, hw⟩
      · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
        rw [← hsp, ← hrdx, ← hrcx, ← hbx, ← h14, ← h15]
        xnormt
        xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
