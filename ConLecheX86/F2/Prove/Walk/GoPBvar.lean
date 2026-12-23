import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

/-- The cursor's address `top - 4 (j + 1)` (`movl -4(%r8,%r9,4)` with `r9 = -j`) is cell `n - 1 - j` of the
argument cells at `top - 4 n`. -/
theorem off_neg (top J : BitVec 64) {n j : Nat} (hJ : J.toNat = j) (hj : j < n) (ht : 4 * n ≤ top.toNat) :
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

/-- The zero flag of `negq` on `j`: `-j = 0` only for `j = 0`. -/
theorem ofNat_of_neg_zero {J : Nat} (hJ : J < 2 ^ 64) (h : -(BitVec.ofNat 64 J) = 0#64) : J = 0 := by
  have h' := BitVec.neg_eq_zero_iff.1 h
  have := congrArg BitVec.toNat h'
  simpa [Nat.mod_eq_of_lt hJ] using this

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, i, hv⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hv hcut hbpL
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hW : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by
    rw [hdiB]; exact hfl
  have hWn : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = i := by
    rw [hW, BitVec.toNat_ofNat]; omega
  have hw1 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by
    have hu : (Node.e (NodeE.bvar i)).units = 6 := rfl
    rw [hu] at hwd; rw [hdiB]
    exact Nat.lt_of_lt_of_le (by omega) hwd
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbpB]
  have hjN : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec).toNat =
      i - t.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, hWn, hbpN]; omega
  have hlen : x.vs.length < 2 ^ 62 := by have := x.top.isLt; omega
  have htopN : (x.top - BitVec.ofNat 64 (4 * x.vs.length)).toNat + 4 * x.vs.length = x.top.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  simp only [EntryMem, goMC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15]
  have hk64 : x.k < 2 ^ 64 := by omega
  xstep 5
  ·
    rename_i hjk
    have hJk : ¬ (i - t.regs.rbp.toBitVec.toNat < x.k) := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hjN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hjk
      exact hjk
    xrun hk
    xcut (.lower i)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi⟩, hv, hJk⟩
    · simp only [EntryMem, goMC_pre, StoreCells2, WalkCellsM, WalkCells, StateCells]
      rw [← h14, ← h15]
      xsep hm
  · rename_i hjk
    obtain ⟨J, hJdef⟩ : ∃ J, i - t.regs.rbp.toBitVec.toNat = J := ⟨_, rfl⟩
    rw [hJdef] at hjN
    have hiJ : i = t.regs.rbp.toBitVec.toNat + J := by omega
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
    have hargw' : x.args[x.vs.length - 1 - (i - t.regs.rbp.toBitVec.toNat)]? =
        some (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat := by
      rw [show x.vs.length - 1 - (i - t.regs.rbp.toBitVec.toNat) = P by omega, hrdiN]; exact hargw
    have hJB : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec = BitVec.ofNat 64 J := by
      apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
    clear hJdef hPdef hjk
    xstep 3
    rw [off_neg x.top _ hjN hJn htop, show x.vs.length - 1 - J = P by omega]
    clear hN
    xstep 1
    ·
      rename_i af h0
      have hJ0 : J = 0 := by
        have hJ64 : J < 2 ^ 64 := by omega
        rw [hJB] at h0
        first
        | exact ofNat_of_neg_zero hJ64 h0
        | exact ofNat_of_neg_zero hJ64 (beq_iff_eq.1 h0)
        | exact ofNat_of_neg_zero hJ64 (by simpa using h0)
        | exact ofNat_of_neg_zero hJ64 h0
      xrun hk
      xend
      refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ hy0 ?_
      · show instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
          { st := x.st } = some ((BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat, { st := x.st })
        exact go_bvar_arg hv (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw' (Or.inl (by omega))
      · show m ⊨ _
        simp only [MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
        rw [← hspB, ← h14, ← h15]
        xsep hm
    xstep 2
    ·
      rename_i h0 hlb
      have hc := cut_of_jbe hok hdw' hbpL hbpN hlb
      xrun hk
      xend
      refine ret_out hdd (Mid.of x) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ hy0 ?_
      · show instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
          { st := x.st } = some ((BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat, { st := x.st })
        exact go_bvar_arg hv (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw' (Or.inr hc)
      · show m ⊨ _
        simp only [MidCells, Mid.of, StoreCells2, WalkCellsM, WalkCells, StateCells]
        rw [← hspB, ← h14, ← h15]
        xsep hm
    rename_i h0 hlb
    have hc := nocut_of_jbe hok hdw' hbpL hbpN hlb
    have hJ0 : J ≠ 0 := by
      intro e; rw [e] at hJB; rw [hJB] at h0; simp at h0
    have hre : ReFacts x t i (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
      ⟨hv, by show i - t.regs.rbp.toBitVec.toNat < x.k; omega,
        by show i - t.regs.rbp.toBitVec.toNat ≠ 0; omega, hargw', hc⟩
    have hjj : i - t.regs.rbp.toBitVec.toNat = J := by omega
    xstep 2
    ·
      xend
      exact exh_out h14 h15 hdf hkept (by xdrop hm)
    rename_i hg
    have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    have hge : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspB]; exact hge'
    have hdd' := hrsp hge
    have hdd'' : s.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat := by rw [hspB]; exact hdd'
    have hbpB' : BitVec.ofNat 64 t.regs.rbp.toBitVec.toNat = s.regs.rbp.toBitVec := by
      rw [hbpB, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e8' : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have e16' : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have e24' : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
    have hkF : kF J = J := kF_of_lt (by omega)
    rw [region_top_split (n := 24) (by omega) hdd]
    xrun hk
    ·
      xcut (.re_p i)
      · exact ⟨⟨by rw [← hspB]; bv_omega, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hge, hre⟩
      · simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, kd48, k48]
        rw [hjj, hkF, ← hJB, hbpB', e8', e16', e24']
        try simp only [BitVec.neg_neg] at hm
        xsep hm
    ·
      xcut (.wrap i)
      · exact ⟨⟨by rw [← hspB]; bv_omega, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hge, hre⟩
      · simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, kd48, k48]
        rw [hjj, hkF, ← hJB, hbpB', e8', e16', e24']
        try simp only [BitVec.neg_neg] at hm
        xsep hm
    ·
      rename_i hnc
      have hnc' : x.gen.toNat + 1 < 2 ^ 32 := by
        simp only [decide_eq_false_iff_not] at hnc; omega
      obtain ⟨hmo, hsl', -⟩ := memo_bump hsl hnc'
      xcut (.re_m i (x.gen + 1#32) x.ws)
      · exact ⟨⟨by rw [← hspB]; bv_omega, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩, hge, hre, hwl, hmo _ 0 (by decide),
          hsl'⟩
      · simp only [ReMem, MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells, kd48, k48]
        rw [hjj, hkF, ← hJB, hbpB', e8', e16', e24']
        try simp only [BitVec.neg_neg] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lower {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (i : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.lower i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, hv, hjk⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hv hcut hbpL
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hW : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by
    rw [hdiB]; exact hfl
  have hWn : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = i := by
    rw [hW, BitVec.toNat_ofNat]; omega
  have hw1 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by
    have hu : (Node.e (NodeE.bvar i)).units = 6 := rfl
    rw [hu] at hwd; rw [hdiB]
    exact Nat.lt_of_lt_of_le (by omega) hwd
  have hlen : x.vs.length < 2 ^ 62 := by have := x.top.isLt; omega
  have hk64 : x.k < 2 ^ 64 := by omega
  have hik : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) - BitVec.ofNat 64 x.k).toNat = i - x.k := by
    rw [BitVec.toNat_sub, hWn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; omega
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hstk' : StackAt dd s.regs.rsp.toBitVec := by rw [hspB]; exact hstk
  have ⟨hsr, hsw⟩ := hstk'
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspB]; exact hal
  have hrd : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk' hdd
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
  rw [region_top_split (n := 8) (by omega) hdd]
  xrun hk
  xcallRe cal.bvar with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V)
  case frame =>
    exact memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen x.ws x.c48 ∗ R
  case room => exact dd - 8
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, StoreCells2, WalkCellsM, WalkCells, StateCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64, sepConj_emp]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hok, hvok, trivial⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsa', by rw [h14]; exact hva, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
    exact StackAt.mono (StackAt.down hstk' hdd (by omega)) (by omega) (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hik] at hmk
    obtain ⟨hwf', hxt, -⟩ := mkBVar2_spec hok.wf hmk
    xrun hk
    xend
    refine ret_out hdd ⟨st', img', vi', x.gen, x.ws, x.c48⟩ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hspB])
      rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) (go_bvar_lower hv hjk hmk)
      (by rw [← h14] at hy0 ⊢; exact hy0.step hok' hvok' hva' hgr hwf' hxt) ?_
    show m ⊨ _
    simp only [MidCells, StoreCells2, WalkCellsM, WalkCells, StateCells]
    rw [← hspB, ← h14, ← h15, region_top_split (n := 8) (by omega) hdd]
    simp only [StoreCells2, WalkCellsM, WalkCells, StateCells, sepConj_emp] at hm
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
