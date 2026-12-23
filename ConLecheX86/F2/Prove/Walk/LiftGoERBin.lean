import ConLecheX86.F2.Prove.Walk.LiftGoECuts
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__bin`**: the binder's type goes to `lift_go_e__last`. -/
theorem r_bin {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.ws) (ty : Nat) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.bin ty) := by
  xenter hk
  obtain ⟨h3, b, hv⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  have hrbx : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [h3.rbx]
  have hkid : x.img.us.getD (ConLecheX86.Prove.Walk.LiftGo.hOf t + 1) 0 = BitVec.ofNat 32 ty ∧
      ConLecheX86.Prove.Walk.LiftGo.hOf t + 3 ≤ x.img.us.length ∧ (x.st.decodeE ty).isSome ∧
      (Edge x ty → Self x t) := by
    rcases hv with hv | hv
    · obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
      exact ⟨hfo.1, hspan, (kids_lam hx.img.wf hv).1, fun h => edge_lam hx.img.wf hv h⟩
    · obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
      exact ⟨hfo.1, hspan, (kids_forallE hx.img.wf hv).1, fun h => edge_forallE hx.img.wf hv h⟩
  obtain ⟨hfo, hspan, hdt, hself⟩ := hkid
  have ht32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hdt).2.2
  have hwj : s.regs.rbx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty :=
    ConLecheX86.F2.Prove.F5.HLB.unit_val (by rw [hrbx]; exact hfo) ht32
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    xcut (.last ty x.ws)
    · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hhi, hdt, hself, hw⟩
    · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [← h3.r14, ← h3.r15]
      xsep hm

set_option maxHeartbeats 1000000 in
/-- **The region of `lift_go_e__proj`**: the structure goes to `lift_go_e__last`. -/
theorem r_proj {k : Nat} (hk : XInfixAt code k) {dd : Nat} (x : LiftEArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.ws) (sn i e : Nat) :
    (cuts dd x R ra t).Region ((liftGoEC dd).Outcome dd x R ra t) (.proj sn i e) := by
  xenter hk
  obtain ⟨h3, hv⟩ := hpre
  obtain ⟨hwS, hwB, -, -, -⟩ := id hx.acc
  rw [← h3.r14] at hwS
  rw [← h3.r15] at hwB
  have hrbx : s.regs.rbx.toBitVec.toNat = ConLecheX86.Prove.Walk.LiftGo.hOf t := by rw [h3.rbx]
  obtain ⟨-, hde⟩ := kids_proj hx.img.wf hv
  have he32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hx.img hde).2.2
  have hs32 : sn < 2 ^ 32 := Nat.lt_trans (kids_lt hx.img.wf hv sn (by simp [Node.kids])) hx.h32
  obtain ⟨-, hfo, hspan, -⟩ := node_words hx.img hv
  have hfo' : u64At x.img.us (ConLecheX86.Prove.Walk.LiftGo.hOf t + 2) = pack sn e ∧
      u64At x.img.us (ConLecheX86.Prove.Walk.LiftGo.hOf t + 6) = BitVec.ofNat 64 i := hfo
  have hspan' : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hrbx]; exact hspan
  have hwj : s.regs.rbx.toBitVec.toNat + 3 < x.img.us.length := by omega
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e := by
    obtain ⟨-, hu3⟩ := ConLecheX86.F2.Prove.F5.HLB.u64At_pack hfo'.1 (by omega) (by omega)
    exact ConLecheX86.F2.Prove.F5.HLB.unit_val (by rw [hrbx]; exact hu3) (by omega)
  simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h3.r14, ← h3.r15]
  as_aux_lemma =>
    xrun hk
    xcut (.last e x.ws)
    · exact ⟨⟨h3.rsp, h3.rbp, h3.r12, h3.r13, h3.r14, h3.r15, h3.df, h3.kept, h3.lim, h3.rbx⟩, hhi, hde,
        fun he => edge_proj hx.img.wf hv he, hw⟩
    · simp only [Mem3, Cells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
      rw [← h3.r14, ← h3.r15]
      xsep hm

end ConLecheX86.F2.Prove.Walk.LiftGoE
