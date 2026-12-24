import ConLecheX86.F2.Prove.Walk.LrBProj
import ConLecheX86.F2.Prove.Walk.LrWasProj
import ConLecheX86.F2.Prove.Walk.LrWasBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe three_le_unitsM frame3 frame5 binNode tag_of_eq tag_of_ne
  view_tag5 view_tag8 view_tag11 byte64_eq byte64_ne addr_sub top_addr any_frame any_absorb)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 16000000 in
/-- **A projection: the structure is loaded and asked.** -/
theorem r_proj {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (sn i e : Nat) (w0 w1 : BitVec 64) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.proj sn i e w0 w1) := by
  xenter hk
  obtain ⟨hin,  hv⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hc48, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hc48 hrsp hsa hva hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hsat : satLbr = 65535 := rfl
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd ⟨0, 0, .bvar 0, 0#64, w0, w1⟩ 40 = W := ⟨_, rfl⟩
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hP.ok.arena.len]; exact hP.ok.wf2.cap_le
  obtain ⟨v0, hv1, htg, hfl, hspan⟩ := node_at hP.ok hdecT
  rw [show x.st.viewE? t.regs.rdi.toBitVec.toNat = _ from hv] at hv1; cases hv1
  obtain ⟨-, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_proj hdecT hv
  have hbxN : s.regs.rbx.toBitVec.toNat = hOf t := by rw [hbx]
  have hwu : s.regs.rbx.toBitVec.toNat + 8 ≤ x.img.us.length := by
    rw [hbxN]; show t.regs.rdi.toBitVec.toNat + 8 ≤ _
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hU : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e := by
    rw [hbxN]; exact (GoP.pack_units hfl.1 (by have := (ConLecheX86.F2.Prove.Walk.GoM.proj_kids' hP.ok.wf hv hdecT).1; simp only [Handle, hOf] at this; lia) (handle_lt32 hP.ok.wf hea)).2
  have ha32 : e < 2 ^ 32 := handle_lt32 hP.ok.wf hea
  rw [hW]
  simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
  rw [← h14, ← h15]
  xrun hk
  have hbpA : s.regs.rbp.toBitVec.toNat = dOf t := hbp
  have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl
  have hA' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32)).toNat = e := GoP.kid_val hU ha32
  generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 3) 0#32) = A at hA' ⊢
  have hAl : A.toNat < x.img.us.length := by
    have := (MkApp.kid_facts2 hP.ok (by rw [hea]; rfl)).2.1; lia
  obtain ⟨va, hva1, -⟩ := node_at hP.ok hea
  have hnA : x.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
  have heaA : x.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
  have hW' : frameL x t ra dd ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (Site.x).depth = W := hW
  have hD : Done x t x.st ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ .x := ⟨sn, i, hv, rfl, rfl, rfl⟩
  xrun hk
  ·
    rename_i hbit
    have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hP.ok.arena hnA).mp hbit
    rw [hA'] at hlp
    xcut (.kn .x ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (LSt.init x))
    · exact ⟨⟨hsp, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp⟩
    · rw [hW']
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hP.ok hnA hbit
    have hcut := cut_of_jbe hP.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hcut
    rw [hbpA] at hcut
    xcut (.kl .x ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (LSt.init x))
    · exact ⟨⟨hsp, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp, hcut⟩
    · rw [hW']
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hP.ok hnA hbit
    have hnc := nocut_of_jbe hP.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hnc
    rw [hbpA] at hnc
    refine go_at (R := R) (ra := ra) ih G .x (κ := ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩) (c := LSt.init x) (by xtgt) ⟨hsp, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩ hA' hc0 hea hlp hnc hD (by show dOf t < _; exact hdl) ?_ ?_ ?_
    · rw [hW']
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact entails_refl _ | xent
    · intro st h
      exact Runs.done (Or.inl h)
    · intro s' c' hin' hB
      xrun hk
      xcut (.kw .x ⟨e, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ x.st c' s'.regs.rax.toBitVec.toNat)
      · exact ⟨hin', rfl, hD, hB⟩
      · exact hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
