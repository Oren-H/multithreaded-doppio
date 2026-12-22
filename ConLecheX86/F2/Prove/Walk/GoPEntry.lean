import ConLecheX86.F2.Prove.Walk.GoPApp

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
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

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

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false) (hdd : dd < 2 ^ 64) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) .entry := by
  xenter hk
  subst hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hS := hsa.state
  have hB := hsa.arena
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk hdd
  simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  obtain ⟨v, hv, htag, hfl, hwd, h2, hh32⟩ := node_at hok hdec
  have hu := Node.units_pos (Node.e v)
  simp only [Handle] at hwd
  have hdw : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hvt := view_tag hv
  xrun hk
  ·
    rename_i h5
    obtain ⟨f, a, hva⟩ := hvt.2.1 (tag8_eq (n := 5) (by decide) htag
      (by first | exact h5 | exact (sw8 _).symm.trans h5))
    rw [hv] at hva
    cases hva
    obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
    simp only [Handle] at hf ha
    have hf32 := handle_lt32 hok.wf hdf'
    have ha32 := handle_lt32 hok.wf hda'
    have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
      kid_val hfl.1 hf32
    have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a :=
      kid_val hfl.2 ha32
    have hw3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := by
      have := hwd; simp only [Node.units, Node.small, ite_true] at this; omega
    have hw1 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by omega
    have hw2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
    have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
        x.img.us.length := by rw [hlo]; omega
    have hfw1 : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32).toNat < x.img.us.length := by
      simp only [BitVec.toNat_setWidth] at hfw
      have := (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32).isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hfw; exact hfw
    have hfw2 : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32).toNat % 2 ^ 64 < x.img.us.length := by
      simp only [BitVec.toNat_setWidth] at hfw; exact hfw
    have hdecf : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat =
        some ef := by rw [hlo]; exact hdf'
    obtain ⟨va, hvax, htaga, -, hwa, -, -⟩ := node_at hok hda'
    have hua := Node.units_pos (Node.e va)
    have haw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
        x.img.us.length := by rw [hhi]; omega
    have haw1 : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).toNat < x.img.us.length := by
      simp only [BitVec.toNat_setWidth] at haw
      have := (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).isLt
      rw [Nat.mod_eq_of_lt (by omega)] at haw; exact haw
    have haw2 : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).toNat % 2 ^ 64 < x.img.us.length := by
      simp only [BitVec.toNat_setWidth] at haw; exact haw
    xrun hk
    ·
      have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
          (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32
            >>> 16)) = true := by assumption
      have hc := nocut_of_jbe hok hdecf hbpL rfl hj
      rw [hlo] at hc
      xcut (.app_g f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, hv, hlo, hc⟩
      · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    ·
      have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
          (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32
            >>> 16)) = false := by assumption
      have hc := cut_of_jbe hok hdecf hbpL rfl hj
      rw [hlo] at hc
      xcut (.app_gc f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, hc, hhi⟩
      · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    ·
      have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
          (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32
            >>> 16)) = false := by assumption
      have hc := cut_of_jbe hok hdecf hbpL rfl hj
      rw [hlo] at hc
      xcut (.app_gc f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, hc, hhi⟩
      · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    rename_i hj ht1 hjk
    have hcf := cut_of_jbe hok hdecf hbpL rfl hj
    rw [hlo] at hcf
    rw [hhi] at ht1
    obtain ⟨jb, hvb⟩ := app_tag_bvar hvax htaga ht1
    have hcE : lbrCut x.st a s.regs.rbp.toBitVec.toNat = false :=
      ConLecheX86.Hand.Prove.Walk.LbrApp.lbrCut_app_snd hok.wf hv hcut hcf
    have hfr : Run x f (dep s) x.st x.st f := child_cut hcf
    obtain ⟨hjd, hj16⟩ := bvar_facts hok.wf hvb hcE hbpL
    obtain ⟨vb, hvb', -, hflb, hwdb, -, -⟩ := node_at hok hda'
    rw [hvb] at hvb'
    cases hvb'
    clear ht1 hj
    generalize hA : BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = A at *
    have hdiN : A.toNat = a := hhi
    have hW : u64At x.img.us (A.toNat + 2) = BitVec.ofNat 64 jb := by
      rw [hdiN]; exact hflb
    have hWn : (u64At x.img.us (A.toNat + 2)).toNat = jb := by
      rw [hW, BitVec.toNat_ofNat]; omega
    have hwb1 : A.toNat + 2 + 1 < x.img.us.length := by
      have hu : (Node.e (NodeE.bvar jb)).units = 6 := rfl
      rw [hu] at hwdb; rw [hdiN]
      exact Nat.lt_of_lt_of_le (by omega) hwdb
    have hjN : (u64At x.img.us (A.toNat + 2) - s.regs.rbp.toBitVec).toNat = jb - s.regs.rbp.toBitVec.toNat := by
      rw [BitVec.toNat_sub, hWn]; omega
    have hlen : x.vs.length < 2 ^ 62 := by have := x.top.isLt; omega
    have htopN : (x.top - BitVec.ofNat 64 (4 * x.vs.length)).toNat + 4 * x.vs.length = x.top.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
    have hk64 : x.k < 2 ^ 64 := by omega
    obtain ⟨J, hJdef⟩ : ∃ J, jb - s.regs.rbp.toBitVec.toNat = J := ⟨_, rfl⟩
    rw [hJdef] at hjN
    have hiJ : jb = s.regs.rbp.toBitVec.toNat + J := by omega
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
    have hN : (-(u64At x.img.us (A.toNat + 2) - s.regs.rbp.toBitVec)).toNat = (2 ^ 64 - J) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hjN]
    have hrdiN : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = (x.vs.getD P 0#32).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.vs.getD P 0#32).isLt; omega)]
    have hdw' : x.st.decodeE (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = some x.As[P]! := by
      rw [hrdiN, hdw]; simp only [getElem!_pos x.As P (by rw [← hAs, args_size]; exact hPn)]
    have hwlen' : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < x.img.us.length := by rw [hrdiN]; exact hwlen
    have hargw' : x.args[x.vs.length - 1 - (jb - s.regs.rbp.toBitVec.toNat)]? =
        some (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat := by
      rw [show x.vs.length - 1 - (jb - s.regs.rbp.toBitVec.toNat) = P by omega, hrdiN]; exact hargw
    have hJB : u64At x.img.us (A.toNat + 2) - s.regs.rbp.toBitVec = BitVec.ofNat 64 J := by
      apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
    have hw32 : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < 2 ^ 32 := by
      rw [hrdiN]; exact (x.vs.getD P 0#32).isLt
    clear hJdef hPdef hjk
    xstep 1
    rw [app_off_neg x.top _ hjN hJn htop, show x.vs.length - 1 - J = P by omega]
    clear hN
    xstep 1
    ·
      rename_i h0
      have hJ0 : J = 0 := by
        rw [hJB] at h0; exact app_neg_zero (by omega) h0
      have hrunW : Run x a (dep s) x.st x.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
        (enter_go (d := s.regs.rbp.toBitVec.toNat) hcE).trans (go_bvar_arg (d := s.regs.rbp.toBitVec.toNat) hvb
          (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
          (Or.inl (by omega)))
      xrun hk
      xcut (.app_e f a (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, rfl, hw32, hfr, hrunW⟩
      · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    xstep 2
    ·
      xrun hk
      xcut (.app_gc f a)
      · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, hcf, hdiN⟩
      · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    rename_i h0 hlb
    have hc := cut_of_jbe hok hdw' hbpL rfl hlb
    have hrunW : Run x a (dep s) x.st x.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
      (enter_go (d := s.regs.rbp.toBitVec.toNat) hcE).trans (go_bvar_arg (d := s.regs.rbp.toBitVec.toNat) hvb
        (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
        (Or.inr hc))
    xrun hk
    xcut (.app_e f a (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat)
    · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hv, hlo, rfl, hw32, hfr, hrunW⟩
    · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  all_goals try (
    first
    | (rename_i hn5 hj
       xcut .bvar
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.1 (tag8_eq (n := 1) (by decide) htag hj)⟩
       · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hj
       xcut (.bin true)
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.1 (tag8_eq (n := 6) (by decide) htag hj)⟩
       · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hj
       xcut (.bin false)
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.1 (tag8_eq (n := 7) (by decide) htag hj)⟩
       · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hn7 hj
       xcut .lett
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.2.1 (tag8_eq (n := 8) (by decide) htag hj)⟩
       · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm)
    | (rename_i hn5 hn1 hn6 hn7 hn8 hj
       xcut .proj
       · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩,
          hvt.2.2.2.2.2 (tag8_eq (n := 11) (by decide) htag hj)⟩
       · simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
         xsep hm))
  rename_i hn5 hn1 hn6 hn7 hn8 hn11
  xend
  refine ret_out hdd (Mid.of x) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ hy0 ?_
  · have h32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = s.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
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
/-- The guarded head `app_g` (`f` not cut): the guard, `rbx` pushed, the node kept in `rbx`, `f` walked by the call
(whatever its tag), whose return lands at `app_fw`. -/
theorem r_app_g {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_g f a) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi⟩, hv, hsi, hcf⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 := handle_lt32 hok.wf hdf'
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsi64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = f := by
    simp only [BitVec.toNat_setWidth]; omega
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
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by bv_omega
  have e8t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64 := by rw [e8, hspB]
  simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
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
  xrun hk
  have hr16 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 16 := by bv_omega
  xcallRe ((ih (dd - 16) (by omega)).2) with (child x (Mid.of x) ef)
  case frame =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [goMC_pre, child, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat < 2 ^ 32
      rw [hsi64]; exact hf32
    · exact hdecf
    · exact hbpL'
    · exact hcS
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat →
        (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
      rw [hr16]; omega
  case hacc => exact child_acc hy0' hsa' hwT hrA
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
    exact StackAt.down hstk' hdd (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' _
    rw [goMC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    rw [hsi64] at hφ
    have hcR : lbrCut x.st f s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcf
    obtain ⟨hy1, hrun1, hr32', -, -⟩ := child_post hkn hy0' (c := f) hdf' hbpL' hcR hφ
    rw [hbp] at hrun1
    xrun hk
    xnorm
    xcut (.app_fw f a ⟨st', img', vi', gen', ws', c'⟩)
    · exact ⟨⟨e8t, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hdi, hge, hv,
        by rw [← h14]; exact hy1, hrun1, hr32'⟩
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
        callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, Mid.of] at hm
      try rw [← hbx]
      try rw [e8]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The guarded head `app_gc` (`f` cut, `a` walked): the guard, `rbx` pushed, `rbx = f` (unchanged), the call on
`a`, then `app_a`. -/
theorem r_app_gc {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a : Nat) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_gc f a) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept⟩, hv, hsi, hcf, hdiA⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  have hy0 := MidOK.init (dm := dm) (dd := dd) hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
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
    simp only [BitVec.toNat_setWidth]; omega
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
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by bv_omega
  have e8t : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64 := by rw [e8, hspB]
  simp only [EntryMem, goMC_pre, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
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
  xrun hk
  have hr16 : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = s.regs.rsp.toBitVec.toNat - 16 := by bv_omega
  xcallRe ((ih (dd - 16) (by omega)).2) with (child x (Mid.of x) ea)
  case frame =>
    exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
  case room => exact dd - 8
  case hroom => omega
  case hD => omega
  case hmem =>
    simp only [goMC_pre, child, Mid.of, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine child_args hxok hy0' ?_ ?_ ?_ ?_ ?_
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdiA]; exact ha32
    · exact hdeca
    · exact hbpL'
    · exact hcR
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat →
        (s.regs.rsp.toBitVec - 8#64 - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
      rw [hr16]; omega
  case hacc => exact child_acc hy0' hsa' hwT hrA
  case hstk =>
    show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
    exact StackAt.down hstk' hdd (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
      (any_absorb (any_absorb hm'))))
  case hret =>
    intro s' _
    rw [goMC_post]
    refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hφ
    rw [hdiA] at hφ
    obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy0' (c := a) hda' hbpL' hcS hφ
    rw [hbp] at hrun2
    xrun hk
    xcut (.app_a f a f ⟨st', img', vi', gen', ws', c'⟩)
    · exact ⟨⟨e8t, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hsi64, hge, hv,
        by rw [← h14]; exact hy1, ⟨x.st, hfr, hrun2⟩, hf32, hr32', by rw [decodeE_ext hxy hdf']; rfl⟩
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, Mid.of, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      try rw [← hbx]
      try rw [e8]
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
