import ConLecheX86.F2.Prove.Walk.LrBMkProj
import ConLecheX86.F2.Prove.Walk.LrWasMkProj
import ConLecheX86.F2.Prove.Walk.LrWasBKid

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoM (node_at frame5 wpS_openMk proj_kids' proj_fits stack_kid any_absorb)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was.B

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

variable [XHost]

set_option maxHeartbeats 16000000 in
/-- **Behind the structure of a projection**: the node is made from its answer. -/
theorem r_kwx {k : Nat} (hk : XInfixAt LrBWasCode.code_inst_lr_was_b k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (κ : Kd) (st : Store) (c : LSt V Λ) (b' : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.kw .x κ st c b') := by
  xenter hk
  obtain ⟨hin, hax, hdone, hA⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hsi1, hcut, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  simp only at hdi32 hdecT hsi1 hcut hrsp hsa hva hla
  obtain ⟨hsp0, hbx0, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hsp0
  have hc := hA.ok
  obtain ⟨hrb, hκd⟩ : κ.rb = t.regs.rdi.toBitVec ∧ κ.d = dOf t := by
    obtain ⟨_, _, _, h1, h2, _⟩ := hdone; exact ⟨h1, h2⟩
  obtain ⟨sn, i, hv, hcont⟩ := proj_done hdecT hdone hA
  have hb' : (c.st.decodeE b').isSome := hA.dec
  have hdd48 : 48 + (dm - 672) ≤ dd := G.dd48
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by have := G.r48; lia
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hb'
  have hb32 : b' < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have hvc : c.st.viewE? (hOf t) = some (.proj sn i κ.c) := hc.ext.viewE? hv
  have hdecC := decodeE_ext hc.ext hdecT
  obtain ⟨hsnh, heh, nn, ee, hdn, hde⟩ := proj_kids' hc.ok.wf hvc hdecC
  have hi64 := proj_fits hc.ok.wf hvc
  simp only [Handle] at hsnh heh
  have hh32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hdi32
  have he32 : κ.c < 2 ^ 32 := Nat.lt_trans heh hh32
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsnh hh32
  obtain ⟨v0, hv1, htg, hfl, hspan⟩ := node_at hc.ok hdecC
  rw [hvc] at hv1; cases hv1
  rw [show (Node.e (.proj sn i κ.c)).units = 8 from rfl] at hspan
  have hfl' : u64At c.img.us (t.regs.rdi.toBitVec.toNat + 2) = pack sn κ.c ∧
      u64At c.img.us (t.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := hfl
  obtain ⟨hu2, -⟩ := GoP.pack_units hfl'.1 hsn32 he32
  have hbxN : s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbx0, hrb]
  have hu6 := hfl'.2
  rw [← hbxN] at hu2 hu6 hspan
  have hsn' : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn := GoP.kid_val hu2 hsn32
  have hi' : (u64At c.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i := by
    rw [hu6, BitVec.toNat_ofNat]; lia
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa.of_grow hc.grow
  have hva2 : V.acc s.regs.r14.toBitVec c.vi := by rw [h14]; exact hc.vacc
  have hS := hsa2.state
  have hB := hsa2.arena
  have hstkM : StackAt (dm - 672) (s.regs.rsp.toBitVec - 8) :=
    (stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [frameL, Site.depth, show ¬ (40 = 24) by decide, ite_false, frame5, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
  rw [← h14, ← h15, ← hsp]
  have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; lia
  xrun hk
  xcallRe cal.proj with (⟨c.st, c.img, c.vi⟩ : MkArgs2 V)
  case frame =>
    exact t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
      (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
      (t.regs.rsp.toBitVec - 32#64) ↦₆₄ κ.w1 ∗ s.regs.rsp.toBitVec ↦₆₄ κ.w0 ∗
      GoN.Was.WalkCellsM s.regs.r14.toBitVec x.toGoMArgs x.gen c.ws ∗
      Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R
  case room => exact dd - 40
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hc.ok, hc.vok, cal.decl _ _ _ hc.vok, by rw [hsn', hdn]; rfl, by rw [hrdx]; exact hb'⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa2, hva2, trivial⟩
  case hstk => exact hstkM
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h14'.trans h14) (h15'.trans h15) hdf'
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))))
  case hret =>
    intro s2 _
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
    refine wpS_openMk (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hrun, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hsn', hi', hrdx] at hrun
    obtain ⟨-, hxt, hdr⟩ := mkProj2_spec hc.ok.wf hdn heb hrun
    have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', vi', c.ws, c.li⟩ :=
      hc.step hok' hvok' (by rw [← h14]; exact hva') hgr hxt
    have hdone' := hcont hrun hok'.wf2 hxt
    xrun hk
    xcut (.out ⟨st', img', vi', c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
    · exact ⟨⟨by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), rfl, hbp.trans hκd, h12, by rw [h13, hκd], h14, h15, rfl, hg⟩, rfl, hdone'.1, hdone'.2, by rw [hdr]; rfl, hc1⟩
    · rw [hsp, h14, h15] at hm
      simp only [frameL, ite_true]
      refine Satisfies.mono (sepConj_mono_left (frame_back _ _ _ _ _ κ.w1 κ.w0 (by lia) hdd)) ?_
      simp only [frame5, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Walk.Lr.Was.B
