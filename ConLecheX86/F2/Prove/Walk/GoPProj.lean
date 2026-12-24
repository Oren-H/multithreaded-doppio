import ConLecheX86.F2.Prove.Walk.GoPVar
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

theorem proj_fits {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) : i < 2 ^ 64 := by
  have hn := node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hent⟩ := hn
  have hf := hwf.fits h ent he
  rw [hent] at hf
  simpa [Node.fits] using hf

variable [XHost]

omit [XHost] in
/-- A projection node's units: 8 (`2 * 4` words), so units h+2..h+7 lie in the image. -/
theorem proj_units {us : List (BitVec 32)} {h sn e : Nat} {i : Nat}
    (hwd : h + (Node.e (.proj sn i e)).units ≤ us.length) : h + 8 ≤ us.length := by
  simpa [Node.units, Node.small, Node.words] using hwd

set_option maxHeartbeats 4000000 in
theorem r_proj_x {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64)
    (sn i e : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.proj_x sn i e y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hy, hrun1, hr32'⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  obtain ⟨hsn, he, nn, ee, hdn, hde⟩ := proj_kids hok.wf hv hdec
  simp only [Handle] at hsn he
  have he32 := handle_lt32 hok.wf hde
  have hi64 := proj_fits hok.wf hv
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsn (handle_lt32 hok.wf hdec)
  obtain ⟨-, -, -, ee', hee'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hde
    hrun1
  have hdecy := decodeE_ext hy.ext hdec
  obtain ⟨v, hvy, -, hfl', hwd', -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  have hu' := pack_units hfl'.1 hsn32 he32
  have hbxB : s.regs.rbx.toBitVec = t.regs.rdi.toBitVec := by rw [hbx]
  have hu2' : y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn := by
    rw [hbxB]; exact hu'.1
  have hi6 : u64At y.img.us (s.regs.rbx.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
    rw [hbxB]; exact hfl'.2
  have hw8' : s.regs.rbx.toBitVec.toNat + 8 ≤ y.img.us.length := by rw [hbxB]; exact proj_units hwd'
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hy' := hy
  rw [← h14] at hy'
  have hS := hsay.state
  have hB := hsay.arena
  have hsnR : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = sn :=
    kid_val hu2' hsn32
  have hiR : (u64At y.img.us (s.regs.rbx.toBitVec.toNat + 6)).toNat = i := by
    rw [hi6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hdxR : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat =
      s.regs.rax.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; lia
  have hdn' := decodeN_ext hy.ext hdn
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rbx.toBitVec 8 2 rfl (by lia)
  obtain ⟨rd2, ra2⟩ := hU.pair s.regs.rbx.toBitVec 24 6 rfl (by lia)
  xrun hk
  xcallRe cal.proj with (⟨y.st, y.img, y.vi⟩ : MkArgs2 V)
  case frame =>
    exact WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48 ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8 - 8 - 8
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨hy.ok, hy.vok, cal.decl _ _ _ hy.vok, ?_, ?_⟩
    · rw [hsnR, hdn']; rfl
    · rw [hdxR, hee']; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hsay, hy'.vacc, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (StackAt.down hstk hdd (by lia)) (by lia) (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hsnR, hiR, hdxR] at hmk
    obtain ⟨hwf', hxt, -⟩ := mkProj2_spec hy.ok.wf hdn' hee' hmk
    xrun hk
    xend
    refine ret_frame hdd (by lia) ⟨st', img', vi', y.gen, y.ws, y.c48⟩ hsp
      (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl
      ⟨rfl, rfl, rfl, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩)
      (go_proj_run hv he hrun1 hmk)
      (hy.step hok' hvok' (by rw [← h14]; exact hva') hgr hwf' hxt) ?_
    show m ⊨ _
    simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    simp only [StoreCells2, WalkCellsM, WalkCells, StateCells] at hm
    xsep hm

omit [XHost] in
/-- The low byte of a unit read through its 64-bit zero extension. -/
theorem proj_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) .proj := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, sn, i, e, hv⟩ := hpre
  dsimp only [goPC, goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsn, he, nn, ee, hdn, hde⟩ := proj_kids hok.wf hv hdec
  simp only [Handle] at hsn he
  have he32 := handle_lt32 hok.wf hde
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  obtain ⟨ve, hve, htage, -, -, -, -⟩ := node_at hok hde
  have hvte := view_tag hve
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hdiN : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hdiB]
  have hsn32 : sn < 2 ^ 32 := Nat.lt_trans hsn (handle_lt32 hok.wf hdec)
  have hu := pack_units hfl.1 hsn32 he32
  have hu3 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 e := by
    have := hu.2; rw [hdiB]; rwa [Nat.add_assoc] at this
  have hw8 : s.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hdiB]; exact proj_units hwd
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e :=
    kid_val hu3 he32
  have hhi' : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32).toNat = e := by
    rw [hu3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he32]
  have hew : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat <
      x.img.us.length := by rw [hhi]; lia
  have hdece : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat =
      some ee := by rw [hhi]; exact hde
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hcT : lbrCut x.st e t.regs.rbp.toBitVec.toNat = false := by
    rw [lbrCut_proj hok.wf hv]; exact hcut
  have hc : lbrCut x.st e s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcT
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0' := hy0
  rw [← h14] at hy0'
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspB]; exact hal
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64 := by rw [e24, hspB]
  simp only [EntryMem, goPC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hspB]
  have hr32 : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xstep 5
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rdi.toBitVec 12 3 rfl (by lia)
  obtain ⟨rd2, ra2⟩ := hU.tag (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)) hew
  xrun hk
  ·
    rename_i htg
    have htag1 : tagOf (.e ve) = 1 := by
      first
      | exact tag_of_eq (n := 1) (by decide) htage (by rw [proj_sw8]; rw [hhi] at htg; exact htg)
      | exact tag_of_eq (n := 1) (by decide) htage (by rw [proj_sw8]; rw [hhi'] at htg; exact htg)
      | exact tag_of_eq (n := 1) (by decide) htage (by rw [hhi] at htg; exact htg)
      | exact tag_of_eq (n := 1) (by decide) htage (by
          simp only [beq_iff_eq, hhi, hhi'] at htg; rw [proj_sw8]; exact htg)
    obtain ⟨jb, hjb⟩ := hvte.1 htag1
    xcut (.proj_xv sn i e)
    · exact ⟨⟨e24t, hdi, hbp, h13, h14, h15, hdf, hkept⟩, hv, hhi, hcT, jb, hjb⟩
    · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
      xsep hm
  ·
    xcallRe (ih (dd - 32) (by lia)) with (child x (Mid.of x) ee)
    case frame =>
      exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [goPC_pre, child, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact he32
      · exact hdece
      · exact hbpL'
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hhi]; exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; lia
      · show Fit x s.regs.rbp.toBitVec.toNat ee
        rw [hbpB]; exact Fit.kidS hfit hdec hv rfl hde
      · show ClassRoom dm (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8).toNat x.img.us
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
        rw [hr32]; exact (hcl.proj_e hok hy0.grow hv (by lia) (by lia)).at hhi
    case hacc => exact child_acc hy0' hsa' hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.down hstk' hdd (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goPC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hhi] at hφ
      obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := e) hde hbpL' hc hφ
      rw [hbp] at hrun1
      xrun hk
      xcut (.proj_x sn i e ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨e24t, hdi, hbp, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hv,
          by rw [← h14]; exact hy1, hrun1, hr32'⟩
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child, Mid.of, callEntry,
          Reg64s.get64, Reg64s.set64] at hm
        rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
        xsep hm

theorem r_proj_xv {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem) (sn i e : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.proj_xv sn i e) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hdiE, hcE, jb, hvb⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, -, -, hkn, -, -, htop, -, hdec, hbpL, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, -, -, hrA⟩ := hacc
  obtain ⟨-, -, nn, ee, -, hde⟩ := proj_kids hok.wf hv hdec
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xstep 1
  refine var_step (y := Mid.of x) hkn htop hy0 hok.wf hvb hde hcE hbpL (Fit.kidS hfit hdec hv rfl hde) hdiE (by rw [hbp])
    (by dsimp only [Mid.of]; xent) (by xent) (by xent) hsa'.arena hsa'.state hrA (fun W C fl hW hrunW => ?_)
  xrun hk
  xcut (.proj_x sn i e (Mid.of x))
  · exact ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hv, hy0, hrunW, hW⟩
  · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
