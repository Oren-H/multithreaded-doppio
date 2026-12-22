import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Store.WordsAt2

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
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64)
    (sn i e : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.proj_x sn i e y) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hge, hv, hy, hrun1, hr32'⟩ := hpre
  dsimp only [goMC, MachineData.noMem] at hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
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
    simp only [BitVec.toNat_setWidth]; omega
  have hdn' := decodeN_ext hy.ext hdn
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  have hrd : RdOK s.regs.rsp.toBitVec 32 := by
    have := StackOK.rd hstk hdd (j := 24) (n := 32) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xrun hk
  xcallRe cal.proj with (⟨y.st, y.img, y.vi⟩ : MkArgs2 V)
  case frame =>
    exact WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48 ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8 - 8 - 8
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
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
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
    exact StackAt.mono (StackAt.down hstk hdd (by omega)) (by omega) (by omega)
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
    refine ret_frame hdd (by omega) ⟨st', img', vi', y.gen, y.ws, y.c48⟩ hsp
      (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; bv_omega) rfl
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
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) .proj := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, sn, i, e, hv⟩ := hpre
  dsimp only [goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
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
      x.img.us.length := by rw [hhi]; omega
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
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
  have e24t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64 := by rw [e24, hspB]
  simp only [EntryMem, goMC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  xstep 3
  ·
    xend
    exact exh_out h14 h15 hdf hkept (by xdrop hm)
  rename_i hg
  have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
  have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspB]; exact hge'
  have hdd' := hrsp hge
  have hdd'' : s.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat := by rw [hspB]; exact hdd'
  have hr32 : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 32 := by bv_omega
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
    · exact ⟨⟨e24t, hdi, hbp, h13, h14, h15, hdf, hkept⟩, hge, hv, hhi, hcT, jb, hjb⟩
    · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
      xsep hm
  ·
    xcallRe ((ih (dd - 32) (by omega)).2) with (child x (Mid.of x) ee)
    case frame =>
      exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact he32
      · exact hdece
      · exact hbpL'
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hhi]; exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy0' hsa' hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by bv_omega]
      exact StackAt.down hstk' hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hhi] at hφ
      obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := e) hde hbpL' hc hφ
      rw [hbp] at hrun1
      xrun hk
      xcut (.proj_x sn i e ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨e24t, hdi, hbp, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hge, hv,
          by rw [← h14]; exact hy1, hrun1, hr32'⟩
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child, Mid.of, callEntry,
          Reg64s.get64, Reg64s.set64] at hm
        rw [e8, e16, e24, ← h12, ← hbp, ← hbx]
        xsep hm

omit [XHost] in
/-- The cursor's address `top - 4 (j + 1)` (`movl -4(%r8,%rcx,4)` with `rcx = -j`) is cell `n - 1 - j` of the
argument cells at `top - 4 n`. -/
theorem proj_off_neg (top J : BitVec 64) {n j : Nat} (hJ : J.toNat = j) (hj : j < n) (ht : 4 * n ≤ top.toNat) :
    (top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat / 4 = n - 1 - j := by
  have hn := top.isLt
  have hA : (J * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hJ, BitVec.toNat_ofNat]; omega
  have e : top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n)) = BitVec.ofNat 64 (4 * (n - 1 - j)) := by
    rw [BitVec.neg_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, hA, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- `negq` sets ZF exactly when its operand is 0. -/
theorem proj_neg_zero {J : Nat} (hJ : J < 2 ^ 64) (h : -(BitVec.ofNat 64 J) = 0#64) : J = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ] at h1
  omega

set_option maxHeartbeats 8000000 in
theorem r_proj_xv {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (sn i e : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.proj_xv sn i e) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hge, hv, hdiE, hcE, jb, hvb⟩ := hpre
  dsimp only [goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  obtain ⟨hsn, he, nn, ee, hdn, hde⟩ := proj_kids hok.wf hv hdec
  simp only [Handle] at hsn he
  have he32 := handle_lt32 hok.wf hde
  obtain ⟨hjd, hj16⟩ := bvar_facts hok.wf hvb hcE hbpL
  have hjd' : t.regs.rbp.toBitVec.toNat ≤ jb := hjd
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hde
  rw [hvb] at hv'
  cases hv'
  have hdiN : s.regs.rdi.toBitVec.toNat = e := hdiE
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpN]; exact hbpL
  have hcS : lbrCut x.st e s.regs.rbp.toBitVec.toNat = false := by rw [hbpN]; exact hcE
  have hcR : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
    rw [hdiN]; exact hcS
  have hdece : x.st.decodeE s.regs.rdi.toBitVec.toNat = some ee := by rw [hdiN]; exact hde
  have hW : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 jb := by
    rw [hdiN]; exact hfl
  have hWn : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = jb := by
    rw [hW, BitVec.toNat_ofNat]; omega
  have hw1 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by
    have hu : (Node.e (NodeE.bvar jb)).units = 6 := rfl
    rw [hu] at hwd; rw [hdiN]
    exact Nat.lt_of_lt_of_le (by omega) hwd
  have hjN : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec).toNat =
      jb - t.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, hWn, hbpN]; omega
  have hlen : x.vs.length < 2 ^ 62 := by have := x.top.isLt; omega
  have htopN : (x.top - BitVec.ofNat 64 (4 * x.vs.length)).toNat + 4 * x.vs.length = x.top.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0' := hy0
  rw [← h14] at hy0'
  have hsp' : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  have hk64 : x.k < 2 ^ 64 := by omega
  simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
  xstep 5
  ·
    xrun hk
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by bv_omega
    xcallRe ((ih (dd - 32) (by omega)).2) with (child x (Mid.of x) ee)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdiN]; exact he32
      · exact hdece
      · exact hbpL'
      · exact hcR
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy0' hsa' hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
      exact StackAt.down hstk hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hdiN] at hφ
      obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := e) hde hbpL' hcS hφ
      rw [hbp] at hrun1
      xrun hk
      xcut (.proj_x sn i e ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨hsp, hbx, hbp, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hge, hv,
          by rw [← h14]; exact hy1, hrun1, hr32'⟩
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child, Mid.of] at hm
        xsep hm
  · rename_i hjk
    obtain ⟨J, hJdef⟩ : ∃ J, jb - t.regs.rbp.toBitVec.toNat = J := ⟨_, rfl⟩
    rw [hJdef] at hjN
    have hiJ : jb = t.regs.rbp.toBitVec.toNat + J := by omega
    have hJk : J < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hjN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hjk; exact hjk
    have hJn : J < x.vs.length := by omega
    obtain ⟨P, hPdef⟩ : ∃ P, x.vs.length - 1 - J = P := ⟨_, rfl⟩
    have hPJ : P + J + 1 = x.vs.length := by omega
    have hPn : P < x.vs.length := by omega
    have hargw := args_get x.toGoArgs hPn
    obtain ⟨hAs, hAd⟩ := hAD
    have hdw := hAd _ (by rw [args_size]; exact hPn) (by rw [← hAs, args_size]; exact hPn)
    rw [(Array.getElem?_eq_some_iff.1 hargw).2] at hdw
    obtain ⟨vw, -, -, -, hwdw, -, -⟩ := node_at hok hdw
    have hwlen : (x.vs.getD P 0#32).toNat < x.img.us.length := by
      have := Node.units_pos (Node.e vw); exact Nat.lt_of_lt_of_le (by omega) hwdw
    have hN : (-(u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec)).toNat =
        (2 ^ 64 - J) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hjN]
    have hrdiN : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = (x.vs.getD P 0#32).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.vs.getD P 0#32).isLt; omega)]
    have hdw' : x.st.decodeE (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = some x.As[P]! := by
      rw [hrdiN, hdw]; simp only [getElem!_pos x.As P (by rw [← hAs, args_size]; exact hPn)]
    have hwlen' : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < x.img.us.length := by rw [hrdiN]; exact hwlen
    have hargw' : x.args[x.vs.length - 1 - (jb - t.regs.rbp.toBitVec.toNat)]? =
        some (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat := by
      rw [show x.vs.length - 1 - (jb - t.regs.rbp.toBitVec.toNat) = P by omega, hrdiN]; exact hargw
    have hJB : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec = BitVec.ofNat 64 J := by
      apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
    have hw32 : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < 2 ^ 32 := by
      rw [hrdiN]; exact (x.vs.getD P 0#32).isLt
    clear hJdef hPdef hjk
    xstep 3
    rw [proj_off_neg x.top _ hjN hJn htop, show x.vs.length - 1 - J = P by omega]
    clear hN
    xstep 1
    ·
      rename_i h0
      have hJ0 : J = 0 := by
        rw [hJB] at h0; exact proj_neg_zero (by omega) h0
      have hrunW : Run x e (dep t) x.st x.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
        (enter_go (d := t.regs.rbp.toBitVec.toNat) hcE).trans (go_bvar_arg (d := t.regs.rbp.toBitVec.toNat) hvb
          (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
          (Or.inl (by omega)))
      xrun hk
      xcut (.proj_x sn i e (Mid.of x))
      · exact ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hge, hv, hy0, hrunW, hw32⟩
      · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
        xsep hm
    xstep 2
    ·
      rename_i h0 hlb
      have hc := cut_of_jbe hok hdw' hbpL hbpN hlb
      have hrunW : Run x e (dep t) x.st x.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
        (enter_go (d := t.regs.rbp.toBitVec.toNat) hcE).trans (go_bvar_arg (d := t.regs.rbp.toBitVec.toNat) hvb
          (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
          (Or.inr hc))
      xrun hk
      xcut (.proj_x sn i e (Mid.of x))
      · exact ⟨⟨hsp, hbx, hbp, h13, h14, h15, hdf, hkept⟩, hge, hv, hy0, hrunW, hw32⟩
      · simp only [FrameMem, MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
        xsep hm
    xrun hk
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by bv_omega
    xcallRe ((ih (dd - 32) (by omega)).2) with (child x (Mid.of x) ee)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8 - 8 - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdiN]; exact he32
      · exact hdece
      · exact hbpL'
      · exact hcR
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy0' hsa' hwT hrA
    case hstk =>
      show StackAt (dd - 32) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by rw [hsp]; bv_omega]
      exact StackAt.down hstk hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hdiN] at hφ
      obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := e) hde hbpL' hcS hφ
      rw [hbp] at hrun1
      xrun hk
      xcut (.proj_x sn i e ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨hsp, hbx, hbp, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hge, hv,
          by rw [← h14]; exact hy1, hrun1, hr32'⟩
      · simp only [FrameMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, child, Mid.of] at hm
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
