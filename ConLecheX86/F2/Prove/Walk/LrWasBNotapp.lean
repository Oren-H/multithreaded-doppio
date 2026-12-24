import ConLecheX86.F2.Prove.Walk.LrBNotapp
import ConLecheX86.F2.Prove.Walk.LrWasNotapp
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
/-- **No application: 16 bytes of locals; a projection, the edge of the depth, a `let`; else a binder's type is loaded and asked.** -/
theorem r_notapp {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) .notapp := by
  xenter hk
  obtain ⟨hin, hna⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  obtain ⟨hP, hdi32, hdecT, hlpT, hdl, hcutT, hc48, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hlpT hdl hcutT hc48 hrsp hsa hva hla
  have hc0 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x) := LOK.init hP hva hla
  have hsat : satLbr = 65535 := rfl
  have hroom := G.room.2.2
  have hdd48 : 48 + (dm - 672) ≤ dd := G.dd48
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := G.r48; lia
  refine wpS_words (by lia) hdd fun w0 w1 => ?_
  obtain ⟨W, hW⟩ : ∃ W : SepProp, frameL x t ra dd ⟨0, 0, .bvar 0, 0#64, w0, w1⟩ 40 = W := ⟨_, rfl⟩
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hP.ok.arena.len]; exact hP.ok.wf2.cap_le
  have hsp2 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 40 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨v, hv, htg, hfl, hspan⟩ := node_at hP.ok hdecT
  have hbxN : s.regs.rbx.toBitVec.toNat = hOf t := by rw [hbx]
  have hw3 : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by
    have := three_le_unitsM v; rw [hbxN]; show t.regs.rdi.toBitVec.toNat + 3 ≤ _; lia
  have hw1 : s.regs.rbx.toBitVec.toNat < x.img.us.length := by lia
  rw [show t.regs.rdi.toBitVec.toNat = s.regs.rbx.toBitVec.toNat from hbxN.symm] at htg
  rw [hW]
  simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i h11
    obtain ⟨sn, i, e, rfl⟩ := view_tag11 (tag_of_eq (by lia) htg (byte32_eq (by lia) h11))
    xcut (.proj sn i e w0 w1)
    · exact ⟨⟨hsp2, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩, hv⟩
    · rw [show frameL x t ra dd _ 40 = W from hW]
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  ·
    xend
    exact lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf (any_absorb (any_frame hm))
  ·
    rename_i h11 hed h8
    obtain ⟨u, w, b, rfl⟩ := view_tag8 (tag_of_eq (by lia) htg (byte32_eq (by lia) h8))
    xcut (.letE u w b w0 w1)
    · exact ⟨⟨hsp2, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩, below_edge hbp hed, hv⟩
    · rw [show frameL x t ra dd _ 40 = W from hW]
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  rename_i h11 hed h8
  have hd1 : dOf t + 1 < satLbr := below_edge hbp hed
  obtain ⟨lam, ty, b, rfl⟩ : ∃ (lam : Bool) (ty b : Nat), v = binNode lam ty b := by
    rcases open_shape hP.ok.wf hv hlpT hcutT with ⟨f, a, rfl⟩ | h | ⟨u, w, b, rfl⟩ | ⟨sn, i, e, rfl⟩
    · exact absurd hv (hna f a)
    · exact h
    · exact absurd rfl (tag_of_ne htg (byte32_ne (n := 8) (by lia) h8))
    · exact absurd rfl (tag_of_ne htg (byte32_ne (n := 11) (by lia) h11))
  obtain ⟨-, -, ⟨ea, hea⟩, -⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_bin hdecT hv
  have hU : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty := by rw [hbxN]; cases lam <;> exact hfl.1
  have ha32 : ty < 2 ^ 32 := handle_lt32 hP.ok.wf hea
  have hbpA : s.regs.rbp.toBitVec.toNat = dOf t := hbp
  have hbpl : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hdl
  have hA' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = ty := GoP.kid_val hU ha32
  generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) = A at hA' ⊢
  have hAl : A.toNat < x.img.us.length := by
    have := (MkApp.kid_facts2 hP.ok (by rw [hea]; rfl)).2.1; lia
  obtain ⟨va, hva1, -⟩ := node_at hP.ok hea
  have hnA : x.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
  have heaA : x.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
  have hW' : frameL x t ra dd ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (Site.t).depth = W := hW
  have hD : Done x t x.st ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ .t := ⟨lam, b, hv, rfl, rfl, hd1, rfl⟩
  xrun hk
  ·
    rename_i hbit
    have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hP.ok.arena hnA).mp hbit
    rw [hA'] at hlp
    xcut (.kn .t ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (LSt.init x))
    · exact ⟨⟨hsp2, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp⟩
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
    xcut (.kl .t ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ (LSt.init x))
    · exact ⟨⟨hsp2, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩, hA', hD, hc0, hea, hlp, hcut⟩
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
    refine go_at (R := R) (ra := ra) ih G .t (κ := ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩) (c := LSt.init x) (by xtgt) ⟨hsp2, hbx, hbpA, h12, h13, h14, h15, hdf, hg⟩ hA' hc0 hea hlp hnc hD (by show dOf t < _; exact hdl) ?_ ?_ ?_
    · rw [hW']
      simp only [lrCells, LSt.init, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      rw [← h14, ← h15]
      first | exact entails_refl _ | xent
    · intro st h
      exact Runs.done (Or.inl h)
    · intro s' c' hin' hB
      xrun hk
      xcut (.kw .t ⟨ty, dOf t, ea, t.regs.rdi.toBitVec, w0, w1⟩ x.st c' s'.regs.rax.toBitVec.toNat)
      · exact ⟨hin', rfl, hD, hB⟩
      · exact hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
