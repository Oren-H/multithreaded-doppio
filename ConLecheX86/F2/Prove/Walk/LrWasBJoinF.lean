import ConLecheX86.F2.Prove.Walk.LrBJoinF
import ConLecheX86.F2.Prove.Walk.LrWasJoinF
import ConLecheX86.F2.Prove.Walk.LrWasBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe three_le_unitsM frame3)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 16000000 in
/-- **Behind the function**: the argument is loaded and asked. -/
theorem r_kwf {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (st : Store) (c : LSt V Λ) (r : Handle) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kw .f κ st c r) := by
  xenter hk
  obtain ⟨hin, hax, hdone, hA⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hdl, hcutT, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  simp only [MachineData.noMem] at hdi32 hdecT hdl hcutT hrsp hsa hva hla
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd κ (Site.f).depth = W := ⟨_, rfl⟩
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  obtain ⟨a, hv, hrb, hd, rfl⟩ := hdone
  have hc := hA.ok
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  have hvc : c.st.viewE? (hOf t) = some (.app κ.c a) := hc.ext.viewE? hv
  have hdecC := decodeE_ext hc.ext hdecT
  obtain ⟨v, hv1, htg, hfl, hspan⟩ := node_at hc.ok hdecC
  rw [hvc] at hv1; cases hv1
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_app hdecC hvc
  have hbxN : s.regs.rbx.toBitVec.toNat = hOf t := by rw [hbx, hrb]
  rw [hW]
  simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
  rw [← h14, ← h15]
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 ≤ c.img.us.length := by
    rw [hbxN]; have := three_le_unitsM (.app κ.c a); show t.regs.rdi.toBitVec.toNat + 3 ≤ _; lia
  have hU : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hbxN]; exact hfl.2
  have ha32 : a < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  xstep 2
  have hA' : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := GoP.kid_val hU ha32
  generalize BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = A at hA' ⊢
  have hAl : A.toNat < c.img.us.length := by
    have := (MkApp.kid_facts2 hc.ok (by rw [hea]; rfl)).2.1; lia
  have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp, hd]; exact hdl
  obtain ⟨va, hva1, -⟩ := node_at hc.ok hea
  have hnA : c.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
  have heaA : c.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
  have hbpA : s.regs.rbp.toBitVec.toNat = κ.d := hbp
  obtain ⟨κ', hκ⟩ : ∃ κ' : Kd, κ' = ⟨a, κ.d, ea, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w0, κ.w1⟩ := ⟨_, rfl⟩
  have hW' : frameL x t ra dd κ' (Site.a).depth = W := by rw [hκ]; exact hW
  have hD : Done x t c.st κ' .a := by
    rw [hκ]
    exact ⟨κ.c, r, hv, by show (BitVec.setWidth 64 _).toNat = r; exact lo32' hax (handle_lt32' hc.ok hA.dec), hd,
      by rw [← hd]; exact ⟨hA.run, hA.fix, hA.dec⟩⟩
  subst hκ
  xrun hk
  ·
    rename_i hbit
    have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hc.ok.arena hnA).mp hbit
    rw [hA'] at hlp
    xcut (.kn .a ⟨a, κ.d, ea, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w0, κ.w1⟩ c)
    · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc, hea, hlp⟩
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      exact hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hc.ok hnA hbit
    have hcut := cut_of_jbe hc.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hcut
    rw [hbpA] at hcut
    xcut (.kl .a ⟨a, κ.d, ea, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w0, κ.w1⟩ c)
    · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc, hea, hlp, hcut⟩
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      exact hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hc.ok hnA hbit
    have hnc := nocut_of_jbe hc.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hnc
    rw [hbpA] at hnc
    refine go_at (R := R) (ra := ra) ih G .a (κ := ⟨a, κ.d, ea, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w0, κ.w1⟩) (c := c) (by xtgt) ⟨hsp, rfl, hbp, h12, h13, h14, h15, hdf, hg⟩ hA' hc hea hlp hnc hD (by show κ.d < _; rw [hd]; exact hdl) ?_ ?_ ?_
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      exact entails_refl _
    · intro st h
      exact Runs.done (Or.inl h)
    · intro s' c' hin' hA'
      xrun hk
      xcut (.kw .a ⟨a, κ.d, ea, BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w0, κ.w1⟩ c.st c' s'.regs.rax.toBitVec.toNat)
      · exact ⟨hin', rfl, hD, hA'⟩
      · exact hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
