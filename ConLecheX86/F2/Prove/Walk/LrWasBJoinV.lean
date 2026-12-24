import ConLecheX86.F2.Prove.Walk.LrBJoinV
import ConLecheX86.F2.Prove.Walk.LrWasJoinV
import ConLecheX86.F2.Prove.Walk.LrWasBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Walk.GoM (node_at cut_of_jbe nocut_of_jbe three_le_unitsM binNode)

open ConLecheX86.F2.Prove.Walk.Wn (keyN slotN)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

set_option maxHeartbeats 16000000 in
/-- **Behind a `let`'s value: the body is loaded and asked, one binder deeper.** -/
theorem r_kwv {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (ih : LrBelow V Λ dm dd) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (st : Store) (c : LSt V Λ) (r : Handle) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kw .v κ st c r) := by
  xenter hk
  obtain ⟨hin, hax, hdone, hA⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hdl, hcutT, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hstk := G.stk
  have hdd := G.dd64
  simp only [MachineData.noMem] at hdi32 hdecT hdl hcutT hrsp hsa hva hla
  obtain ⟨W, hW⟩ := frameL_w0 x t ra dd κ.w1
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp' : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have hroom := G.room.2.2
  have hdd48 : 48 + (dm - 672) ≤ dd := G.dd48
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := G.r48; lia
  obtain ⟨u, b, u', hv, hrb, hd, hd1, hlo, hu⟩ := hdone
  have hc := hA.ok
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact (hsa.of_grow hc.grow).arena
  have hcap : c.img.us.length ≤ 2 ^ 32 := by rw [hc.ok.arena.len]; exact hc.ok.wf2.cap_le
  have hwP : WrOK s.regs.rsp.toBitVec 8 := by
    have := StackOK.wr hstk hdd (j := 40) (n := 8) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from hsp'] at this
  have hvc : c.st.viewE? (hOf t) = some (NodeE.letE u κ.c b) := hc.ext.viewE? hv
  have hdecC := decodeE_ext hc.ext hdecT
  obtain ⟨v0, hv1, htg, hfl, hspan⟩ := node_at hc.ok hdecC
  rw [hvc] at hv1; cases hv1
  obtain ⟨-, -, -, -, -, ⟨ea, hea⟩⟩ := ConLecheX86.F2.Prove.Walk.GoM.kids_letE hdecC hvc
  have hbxN : s.regs.rbx.toBitVec.toNat = hOf t := by rw [hbx, hrb]
  have hwu : s.regs.rbx.toBitVec.toNat + 8 ≤ c.img.us.length := by
    rw [hbxN]; show t.regs.rdi.toBitVec.toNat + 8 ≤ _
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; lia
  have hU : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32 = BitVec.ofNat 32 b := by
    rw [hbxN]; exact (GoP.pack_units hfl.2 (handle_lt32 hc.ok.wf hea) (by decide)).1
  have ha32 : b < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  have hr32 : r < 2 ^ 32 := handle_lt32' hc.ok hA.dec
  have hraxL : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = r := by rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hr32
  rw [show Site.v.depth = 40 from rfl, hW κ rfl, hsp']
  simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
  rw [← h14, ← h15]
  xstep 5
  have hd16 : κ.d + 1 < 2 ^ 16 := by rw [hd]; have : satLbr = 65535 := rfl; lia
  have hbpA : (s.regs.rbp.toBitVec + 1#64).toNat = κ.d + 1 := by
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; lia
  have h13' : ConLecheX86.Hand.Kept.wnStep + s.regs.r13.toBitVec = keyN 0 (κ.d + 1) x.gen.toNat := by rw [BitVec.add_comm, h13]; exact Wn.keyN_deeper (by rw [hd]; exact hd1) hc.memo.2.2.1 (hc.memo.2.1 ▸ hc.memo.1.num)
  generalize s.regs.rbp.toBitVec + 1#64 = B at hbpA ⊢
  have hbpl : B.toNat < satLbr := by rw [hbpA, hd]; exact hd1
  have hA' : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32)).toNat = b := GoP.kid_val hU ha32
  generalize BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 6) 0#32) = A at hA' ⊢
  have hAl : A.toNat < c.img.us.length := by
    have := (MkApp.kid_facts2 hc.ok (by rw [hea]; rfl)).2.1; lia
  obtain ⟨va, hva1, -⟩ := node_at hc.ok hea
  have hnA : c.st.node? A.toNat = some (.e va) := by rw [hA']; exact node?_of_viewE hva1
  have heaA : c.st.decodeE A.toNat = some ea := by rw [hA']; exact hea
  have hW' : frameL x t ra dd ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ (Site.w).depth = (s.regs.rsp.toBitVec ↦₆₄ putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec)) ∗ W := by
    rw [← hsp']; exact hW ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ rfl
  have hD : Done x t c.st ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ .w := by
    exact ⟨u, κ.c, u', r, st, hv, hrb, by show κ.d + 1 = _; rw [hd], hd1,
      by show ((putW κ.w0 4 Width.W32 _).setWidth 32).toNat = u'; rw [lo_put4]; exact hlo,
      by show (((putW κ.w0 4 Width.W32 _) >>> 32).setWidth 32).toNat = r; rw [hi_put4]; exact hraxL,
      hu.later (grown_of hA.wf hA.ok.ok.wf2 hA.ext), by rw [← hd]; exact ⟨hA.run, hA.fix, hA.dec⟩⟩
  xrun hk
  ·
    rename_i hbit
    have hlp := (ConLecheX86.F2.Prove.F9.Lp.rd_lp2 hc.ok.arena hnA).mp hbit
    rw [hA'] at hlp
    xcut (.kn .w ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ c)
    · exact ⟨⟨hsp, hbx, hbpA, h12, h13', h14, h15, hdf, hg⟩, hA', hD, hc, hea, hlp⟩
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hc.ok hnA hbit
    have hcut := cut_of_jbe hc.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hcut
    rw [hbpA] at hcut
    xcut (.kl .w ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ c)
    · exact ⟨⟨hsp, hbx, hbpA, h12, h13', h14, h15, hdf, hg⟩, hA', hD, hc, hea, hlp, hcut⟩
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
      rw [← h14, ← h15]
      first | exact hm | xsep hm
  ·
    rename_i hbit hlt
    have hlp := lp_set hc.ok hnA hbit
    have hnc := nocut_of_jbe hc.ok heaA hbpl rfl hlt
    rw [hA'] at hlp hnc
    rw [hbpA] at hnc
    refine go_at (R := R) (ra := ra) ih G .w (κ := ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩) (c := c) (by xtgt) ⟨hsp, hbx, hbpA, h12, h13', h14, h15, hdf, hg⟩ hA' hc hea hlp hnc hD (by show κ.d + 1 < _; rw [← hbpA]; exact hbpl) ?_ ?_ ?_
    · rw [hW']
      simp only [lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, GoN.OldPart, Wn.NumCells]
      rw [← h14, ← h15]
      first | exact entails_refl _ | xent
    · intro st h
      exact Runs.done (Or.inl h)
    · intro s' c' hin' hA'
      xrun hk
      xcut (.kw .w ⟨b, κ.d + 1, ea, κ.rb, putW κ.w0 4 Width.W32 (BitVec.setWidth 32 s.regs.rax.toBitVec), κ.w1⟩ c.st c' s'.regs.rax.toBitVec.toNat)
      · exact ⟨hin', rfl, hD, hA'⟩
      · exact hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
