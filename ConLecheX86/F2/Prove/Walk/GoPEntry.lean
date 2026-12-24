import ConLecheX86.F2.Prove.Walk.GoPApp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

variable [XHost]

omit [XHost] in
theorem sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]

omit [XHost] in
/-- The tag byte as the stepper leaves it (`cmpb $n, %al` after `movl 0(%r15,%rdi,4), %eax`). -/
theorem tag8_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} {n : Nat} (hn : n < 256)
    (ht : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 n) : tagOf (.e v) = n :=
  tag_of_eq hn ht ((sw8 _).trans h)

omit [XHost] in
theorem tag8_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} {n : Nat} (hn : n < 256)
    (ht : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 n) = false) : tagOf (.e v) ≠ n :=
  tag_of_ne hn ht (by rw [sw8]; exact h)

open ConLecheX86.F2.Prove.Walk.GoM (rbin_rd32 rbin_rd16 rbin_rd8 rbin_acc)

theorem r_entry {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (_hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  subst hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, -, -, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, -, -, hrA⟩ := hacc
  have hB := hsa.arena
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk hdd
  simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  obtain ⟨v, hv, htag, hfl, hwd, h2, hh32⟩ := node_at hok hdec
  have hu := Node.units_pos (Node.e v)
  simp only [Handle] at hwd
  have hdw : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hvt := view_tag hv
  xstep 1
  refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hdw)
    (rbin_acc 0 0 1 hB hdw (by decide))) OpRdM.imm ?_
  xnorm
  xstep 1
  rotate_left
  ·
    rename_i h5
    obtain ⟨f, a, hva⟩ := hvt.2.1 (tag8_eq (n := 5) (by decide) htag h5)
    rw [hv] at hva
    cases hva
    obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
    simp only [Handle] at hf ha
    have hf32 := handle_lt32 hok.wf hdf'
    have ha32 := handle_lt32 hok.wf hda'
    have hw3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
      have := hwd; simp only [Node.units, Node.small, ite_true] at this; lia
    have hw1 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by lia
    have hw2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (rbin_rd32 (B := s.regs.r15.toBitVec) (us := x.img.us) 4 1 (by xent) hw1 rfl)
      (rbin_acc 4 1 4 hB hw1 (by decide)))) WrM.reg32 ?_
    xnorm
    have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := kid_val hfl.1 hf32
    generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = F at hlo ⊢
    have hfw : F.toNat < x.img.us.length := by rw [hlo]; lia
    have hdecf : x.st.decodeE F.toNat = some ef := by rw [hlo]; exact hdf'
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd16 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hfw)
      (rbin_acc 2 0 2 hB hfw (by decide))) (OpRdM.of_rm RdM.reg16) ?_
    xnorm
    xstep 1
    ·
      rename_i hj
      have hc := nocut_of_jbe hok hdecf hbpL rfl hj
      rw [hlo] at hc
      xrun hk
      xcut (.app_g f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, hv, hlo, hc⟩
      · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    rename_i hj
    have hcf := cut_of_jbe hok hdecf hbpL rfl hj
    rw [hlo] at hcf
    clear hj
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
      (rbin_rd32 (B := s.regs.r15.toBitVec) (us := x.img.us) 8 2 (by xent) hw2 rfl)
      (rbin_acc 8 2 4 hB hw2 (by decide)))) WrM.reg32 ?_
    xnorm
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a := kid_val hfl.2 ha32
    generalize BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = A at hhi ⊢
    have haw : A.toNat < x.img.us.length := by rw [hhi]; lia
    refine wpS_cmp (RdM.mem AddrEq.base_idx_disp (rbin_rd8 (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) haw)
      (rbin_acc 0 0 1 hB haw (by decide))) OpRdM.imm ?_
    xnorm
    xstep 1
    ·
      xrun hk
      xcut (.app_gc f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, hcf, hhi⟩
      · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    rename_i ht1
    rw [hhi] at ht1
    obtain ⟨va, hvax, htaga, -, -, -, -⟩ := node_at hok hda'
    obtain ⟨jb, hvb⟩ := app_tag_bvar hvax htaga ht1
    have hcE : lbrCut x.st a s.regs.rbp.toBitVec.toNat = false :=
      ConLecheX86.Hand.Prove.Walk.LbrApp.lbrCut_app_snd hok.wf hv hcut hcf
    refine var_step (y := Mid.of x) hkn htop hy0 hok.wf hvb hda' hcE hbpL (Fit.kidS hfit hdec hv (Or.inr rfl) hda') hhi rfl
      (by dsimp only [Mid.of]; xent) (by xent) (by xent) hB hsa.state hrA (fun W C fl hW hrunW => ?_)
    xrun hk
    xcut (.app_e f a W.toNat)
    · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, rfl, hW, child_cut hcf, hrunW⟩
    · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  xrun hk
  all_goals try (
    first
    | (rename_i hn5 hj
       xcut .bvar
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.1 (tag8_eq (n := 1) (by decide) htag hj)⟩
       · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hj
       xcut (.bin true)
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.1 (tag8_eq (n := 6) (by decide) htag hj)⟩
       · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hj
       xcut (.bin false)
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.1 (tag8_eq (n := 7) (by decide) htag hj)⟩
       · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hn7 hj
       xcut .lett
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.2.1 (tag8_eq (n := 8) (by decide) htag hj)⟩
       · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hn7 hn8 hj
       xcut .proj
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.2.2 (tag8_eq (n := 11) (by decide) htag hj)⟩
       · simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm))
  rename_i hn5 hn1 hn6 hn7 hn8 hn11
  xend
  refine ret_out hdd (Mid.of x) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ hy0 ?_
  · have h32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    show instRevGoF2 memoNever x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat
      { st := x.st } = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, { st := x.st })
    rw [h32]
    exact go_leaf hv (tag8_ne (by decide) htag hn1) (tag8_ne (by decide) htag
      (by first | exact hn5 | (rw [sw8] at hn5; exact hn5)))
      (tag8_ne (by decide) htag hn6) (tag8_ne (by decide) htag hn7) (tag8_ne (by decide) htag hn8)
      (tag8_ne (by decide) htag hn11)
  · show m ⊨ _
    simp only [MidCells, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xsep hm

set_option maxHeartbeats 4000000 in
/-- The head `app_g` (`f` not cut): `rbx` pushed, the node kept in `rbx`, `f` walked by the call
(whatever its tag), whose return lands at `app_fw`. -/
theorem r_app_g {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.app_g f a) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, hv, hsi, hcf⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 := handle_lt32 hok.wf hdf'
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsi64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = f := by
    simp only [BitVec.toNat_setWidth]; lia
  have hdecf : x.st.decodeE (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = some ef := by
    rw [hsi64]; exact hdf'
  have hcS : lbrCut x.st (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat
      s.regs.rbp.toBitVec.toNat = false := by rw [hsi64, hbpB]; exact hcf
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0' := hy0
  rw [← h14] at hy0'
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspB]; exact hal
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64 := by rw [e8, hspB]
  simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hspB]
  xrun hk
  have hr16 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xcallRe (ih (dd - 16) (by lia)) with (child x (Mid.of x) ef)
  case frame =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [goPC_pre, child, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat < 2 ^ 32
      rw [hsi64]; exact hf32
    · exact hdecf
    · exact hbpL'
    · exact hcS
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat →
        (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
      rw [hr16]; lia
    · show Fit x s.regs.rbp.toBitVec.toNat ef
      rw [hbpB]; exact Fit.kidS hfit hdec hv (Or.inl rfl) hdf'
    · show ClassRoom dm (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8).toNat x.img.us
        (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat
      rw [hr16]; exact (hcl.app_f hok hy0.grow hv (by lia) (by lia)).at hsi64
  case hacc => exact child_acc hy0' hsa' hwT hrA
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.down hstk' hdd (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' _
    rw [goPC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    rw [hsi64] at hφ
    have hcR : lbrCut x.st f s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcf
    obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := f) hdf' hbpL' hcR hφ
    rw [hbp] at hrun1
    xrun hk
    xnorm
    xcut (.app_fw f a ⟨st', img', vi', gen', ws', c'⟩)
    · exact ⟨⟨e8t, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hdi, hv,
        by rw [← h14]; exact hy1, hrun1, hr32'⟩
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
        callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, Mid.of] at hm
      try rw [← hbx]
      try rw [e8]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The head `app_gc` (`f` cut, `a` walked): `rbx` pushed, `rbx = f` (unchanged), the call on
`a`, then `app_a`. -/
theorem r_app_gc {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelowP V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goPC V dm dd).args x t.noMem) (hacc : (goPC V dm dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a : Nat) :
    (cuts V dm dd x R ra t).Region ((goPC V dm dd).Outcome dd x R ra t) (.app_gc f a) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hv, hsi, hcf, hdiA⟩ := hpre
  dsimp only [goPC, goMC] at hargs hacc
  have hxok := XOK.of_args (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩, hfit, hcl⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 := handle_lt32 hok.wf hdf'
  have ha32 := handle_lt32 hok.wf hda'
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsi64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = f := by
    simp only [BitVec.toNat_setWidth]; lia
  have hdeca : x.st.decodeE s.regs.rdi.toBitVec.toNat = some ea := by rw [hdiA]; exact hda'
  have hcE : lbrCut x.st a t.regs.rbp.toBitVec.toNat = false :=
    ConLecheX86.Hand.Prove.Walk.LbrApp.lbrCut_app_snd hok.wf hv hcut hcf
  have hcR : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
    rw [hdiA, hbpB]; exact hcE
  have hcS : lbrCut x.st a s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcE
  have hfr : Run x f (dep t) x.st x.st f := child_cut hcf
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0' := hy0
  rw [← h14] at hy0'
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspB]; exact hal
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64 := by rw [e8, hspB]
  simp only [EntryMem, goPC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  obtain ⟨hfd, hfs⟩ := hcl.floor hok hdec
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hspB]
  xrun hk
  have hr16 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xcallRe (ih (dd - 16) (by lia)) with (child x (Mid.of x) ea)
  case frame =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [goPC_pre, child, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdiA]; exact ha32
    · exact hdeca
    · exact hbpL'
    · exact hcR
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat →
        (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
      rw [hr16]; lia
    · show Fit x s.regs.rbp.toBitVec.toNat ea
      rw [hbpB]; exact Fit.kidS hfit hdec hv (Or.inr rfl) hda'
    · show ClassRoom dm (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8).toNat x.img.us s.regs.rdi.toBitVec.toNat
      rw [hr16]; exact (hcl.app_a hok hy0.grow hv (by lia) (by lia)).at hdiA
  case hacc => exact child_acc hy0' hsa' hwT hrA
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.down hstk' hdd (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' _
    rw [goPC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    rw [hdiA] at hφ
    obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy0' (c := a) hda' hbpL' hcS hφ
    rw [hbp] at hrun2
    xrun hk
    xcut (.app_a f a f ⟨st', img', vi', gen', ws', c'⟩)
    · exact ⟨⟨e8t, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hsi64, hv,
        by rw [← h14]; exact hy1, ⟨x.st, hfr, hrun2⟩, hf32, hr32', by rw [decodeE_ext hxy hdf']; rfl⟩
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, Mid.of, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      try rw [← hbx]
      try rw [e8]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
