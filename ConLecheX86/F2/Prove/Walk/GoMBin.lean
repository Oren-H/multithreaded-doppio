import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MkApp2Kids

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-- The children of a binder node in the image: units h+1 (the type) and h+2 (the body), inside the image. -/
theorem rbin_units {us : List (BitVec 32)} {h : Nat} {lam : Bool} {ty b : Nat}
    (hf : FieldsOK2 us h (.e (binNode lam ty b))) (hu : h + (Node.e (binNode lam ty b)).units ≤ us.length) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧ h + 3 ≤ us.length := by
  cases lam
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩

/-- The tag byte of a unit through the zero-extension. -/
theorem rbin_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

/-- A decodable handle whose header's tag byte is 1 (`cmpb $1, 0(%r15,%c,4)` equal) is a bound variable. -/
theorem rbin_bv_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) (h : BitVec.setWidth 8 (img.us.getD c 0#32) = 1#8) :
    ∃ i, st.viewE? c = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  have h' : (BitVec.setWidth 64 (img.us.getD c 0#32)).setWidth 8 = BitVec.ofNat 8 1 := by
    rw [rbin_sw8]; exact h
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by omega) ht h')
  exact ⟨i, hv⟩

/-- The argument handle at a position of the argument words. -/
theorem rbin_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

/-- An argument handle decodes. -/
theorem rbin_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

variable [XHost]

/-- `kid_argsB` with the cell's word `cw` named: `cw` is `kd48 k` of the callee's depth. -/
theorem kid_argsBe {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false)
    (hcw : kd48 x.k t'.regs.rbp.toBitVec.toNat = cw)
    (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (kidArgsW x c E cw) t' := by
  subst hcw
  exact kid_argsB hx hc hlp hdi hdec hsi hcut hrsp h13

set_option maxHeartbeats 8000000 in
theorem r_bin {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.bin lam ty b) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, -, hg, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := kids_bin hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  obtain ⟨v, hv', -, hfl, hspan⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  obtain ⟨hu1, -, hu3⟩ := rbin_units hfl hspan
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := by rw [hdi]
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hw1 : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 ty := by rw [hdiB]; exact hu1
  have hw3 : s.regs.rdi.toBitVec.toNat + 1 < x.img.us.length := by rw [hdiB]; omega
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = ty :=
    GoP.kid_val hw1 ht32
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
      x.img.us.length := by
    rw [hlo]; omega
  have hdect : x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat =
      some et := by rw [hlo]; exact het
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have e8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]; bv_omega
  have e16 : s.regs.rsp.toBitVec - 16#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hsp]; bv_omega
  have e24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; bv_omega
  have hsw : WrOK (s.regs.rsp.toBitVec - 24#64) 24 := by
    refine hstk.2.within ?_
    rw [hsp]; bv_omega
  simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hct := cut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hct
    xcut (.binT lam ty b (St.init x) ty)
    · refine ⟨⟨by rw [hsp]; bv_omega, h13, h14, h15, hdf, hkept⟩, hg, hdi, hbp, hlo, hv, enter_cut hct, hc0⟩
    · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnt := nocut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo, hbpB] at hnt
    have h1 : (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
        0#32).setWidth 8 = 1#8 := by
      first
      | assumption
      | (simp only [beq_iff_eq] at *; assumption)
    rw [hlo] at h1
    have hbk : BvKid x.st ty t.regs.rbp.toBitVec.toNat := ⟨hnt, rbin_bv_of_tag hok het h1, by rw [het]; rfl⟩
    xcut (.binTv lam ty b)
    · exact ⟨⟨by rw [hsp]; bv_omega, h13, h14, h15, hdf, hkept⟩, hg, hdi, hbp, hlo, hv, hbk⟩
    · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by omega] at hm
      simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (s.regs.rbp.toBitVec.setWidth 16).ult ((x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hnt := nocut_of_jbe hok hdect hbpL' rfl hj
    rw [hlo] at hnt
    refine kid_call (x := x) (c := St.init x) (E := et)
      (F := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
        (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ slotAddr x t ∗
        (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by omega]
      xent
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc0 (hc0.noLP hargs hv (kid_binL lam ty b) het het) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ht32
      · exact hdect
      · exact hbpL'
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hnt
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
          (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty s.regs.rbp.toBitVec.toNat { st := x.st } =
          some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hlo]; exact hrun
      obtain ⟨hc1, hen, ⟨E', hE'⟩, -⟩ := hc0.kid hkn hbpL' hnt het hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.binT lam ty b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp]; bv_omega, h13, h14, h15, rfl, hkept⟩, hg, hdi, hbp, ?_, hv,
          by rw [← hbpB]; exact hen, hc1⟩
        simp only [BitVec.toNat_setWidth]; omega
      · rw [e8, e16, e24, hsp, hbx, hbp, h12, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binTv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binTv lam ty b) := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi, hv, hcutT, ⟨i, hvi⟩, hdecT⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := kids_bin hdec hv
  have ht32 : ty < 2 ^ 32 := handle_lt32 hok.wf het
  obtain ⟨vt, hvt, -, hflt, hspant⟩ := node_at hok het
  rw [hvi] at hvt
  cases hvt
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpB]; exact hbpL
  have hnt : lbrCut x.st ty s.regs.rbp.toBitVec.toNat = false := by rw [hbpB]; exact hcutT
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hvi hnt hbpL'
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hflt
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspant; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by omega
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hsa' := hsa
  rw [← h14, ← h15] at hsa'
  have hS := hsa'.state
  have hB := hsa'.arena
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
  simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hj
    rw [hfl'] at hj ⊢
    have hj' : i - s.regs.rbp.toBitVec.toNat < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
    have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat =
        (2 ^ 64 - (i - s.regs.rbp.toBitVec.toNat)) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hrc]
    have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
        (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 =
        x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) := by
      have := x.top.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
      omega
    have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by omega
    have hag := rbin_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, x.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := rbin_arg_dec hAD hag
    have hwk := MkApp.kid_facts2 hok (by rw [hEw]; rfl)
    xrun hk
    ·
      rename_i hne
      rw [hJ]
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < x.img.us.length := by omega
      have hK : BitVec.ofNat 64 i - s.regs.rbp.toBitVec = BitVec.ofNat 64 (i - s.regs.rbp.toBitVec.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [hrc, BitVec.toNat_ofNat]; omega)
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := by
        intro h; rw [hK, h] at hne; simp at hne
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut x.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hok hEw hbpL' rfl hjbe
        xcut (.binT lam ty b (St.init x) vw.toNat)
        · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, ?_, hv, ?_, hc0⟩
          · simp only [BitVec.toNat_setWidth]; omega
          · exact enter_bvar_arg hcutT hvi (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
              (by rw [← hbp]; exact hag) (Or.inr (by rw [← hbp]; exact hcut1)) (by rw [← hbp]; exact hdi')
        · rw [hsp, h14, h15] at hm
          simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
            StateCells]
          xsep hm
      ·
        refine kid_call (x := x) (c := St.init x) (E := et)
          (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
            (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
            (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
          ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; bv_omega
        · refine kid_args hargs hc0 (hc0.noLP hargs hv (kid_binL lam ty b) het het) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
          · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
            rw [hdi]; exact ht32
          · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some et
            rw [hdi]; exact het
          · exact hbpL'
          · show lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
            rw [hdi]; exact hnt
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            bv_omega
        · exact kid_acc hacc hc0 h14 h15
        · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
        · intro ra' a' s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty s.regs.rbp.toBitVec.toNat
              { st := x.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
            rw [← hdi]; exact hrun
          obtain ⟨hc1, hen, ⟨E', hE'⟩, -⟩ := hc0.kid hkn hbpL' hnt het hrun' hok' hvok'
            (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
          have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
          xrun hk
          xcut (.binT lam ty b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp, ?_, hv,
              by rw [← hbpB]; exact hen, hc1⟩
            simp only [BitVec.toNat_setWidth]; omega
          · rw [hsp, h14, h15] at hm
            simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              at hm ⊢
            xsep hm
    ·
      rename_i h0
      rw [hJ]
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := by
        have h00 : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = 0 := by rw [h0]; try rfl
        rw [hneg] at h00
        omega
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      xcut (.binT lam ty b (St.init x) vw.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, ?_, hv, ?_, hc0⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · exact enter_bvar_arg hcutT hvi (by rw [← hbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
            (by rw [← hbp]; exact hag) (Or.inl (by rw [← hbp]; exact h0')) (by rw [← hbp]; exact hdi')
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
          StateCells]
        xsep hm
  ·
    refine kid_call (x := x) (c := St.init x) (E := et)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc0 (hc0.noLP hargs hv (kid_binL lam ty b) het het) (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdi]; exact ht32
      · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some et
        rw [hdi]; exact het
      · exact hbpL'
      · show lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
        rw [hdi]; exact hnt
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k ty s.regs.rbp.toBitVec.toNat
          { st := x.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hdi]; exact hrun
      obtain ⟨hc1, hen, ⟨E', hE'⟩, -⟩ := hc0.kid hkn hbpL' hnt het hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      xrun hk
      xcut (.binT lam ty b ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hbp, ?_, hv,
          by rw [← hbpB]; exact hen, hc1⟩
        simp only [BitVec.toNat_setWidth]; omega
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd)
    (he : GoEBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (ty b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binT lam ty b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hbp, hdi, hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hth, hbh, ⟨et, het⟩, ⟨eb, heb⟩⟩ := kids_bin hdec hv
  obtain ⟨-, -, -, ⟨Et', hEt'⟩⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hbpL hok.wf hAD het hen
  have ht'32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf hEt'
  have heb' : c.st.decodeE b = some eb := decodeE_ext hc.ext heb
  have hb32 : b < 2 ^ 32 := handle_lt32 hok.wf heb
  have hdecc := decodeE_ext hc.ext hdec
  obtain ⟨v, hvc, -, hfl, hspan⟩ := node_at hc.ok hdecc
  rw [hc.ext.viewE? hv] at hvc
  cases hvc
  obtain ⟨-, hu2, hu3⟩ := rbin_units hfl hspan
  have hw2 : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by rw [hbx]; exact hu2
  have hhi : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = b :=
    GoP.kid_val hw2 hb32
  have hw3 : s.regs.rbx.toBitVec.toNat + 2 < c.img.us.length := by rw [hbx]; omega
  have hbw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      c.img.us.length := by
    rw [hhi]; omega
  have hdecb : c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat =
      some eb := by rw [hhi]; exact heb'
  have hsac := StoreAcc2.of_grow hsa hc.grow
  rw [← h14, ← h15] at hsac
  have hS := hsac.state
  have hB := hsac.arena
  have hbpB : s.regs.rbp.toBitVec = t.regs.rbp.toBitVec := by rw [hbp]
  have hrp1 : (s.regs.rbp.toBitVec + 1#64).toNat = t.regs.rbp.toBitVec.toNat + 1 := by
    have : t.regs.rbp.toBitVec.toNat < 2 ^ 64 - 1 := by unfold satLbr at hbpL; omega
    rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = false := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; omega
    have hcb := cut_of_jbe hc.ok hdecb (by rw [hrp1]; exact hd1) rfl hj
    rw [hhi, hrp1] at hcb
    xcut (.binB lam c ty' b)
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hhi, ⟨ty, b, hv⟩, ?_, by rw [hEt']; rfl,
        by rw [heb']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; omega
      · intro r st3 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen (enter_cut hcb) hmk
        · exact go_lam_runE hv hth hbh hbpL hen (enter_cut hcb) hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; omega
    have hd1' : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnb := nocut_of_jbe hc.ok hdecb hd1' rfl hj
    rw [hhi, hrp1] at hnb
    have h1 : (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
        0#32).setWidth 8 = 1#8 := by
      first
      | assumption
      | (simp only [beq_iff_eq] at *; assumption)
    rw [hhi] at h1
    have hbk : BvKid c.st b (t.regs.rbp.toBitVec.toNat + 1) :=
      ⟨hnb, rbin_bv_of_tag hc.ok heb' h1, by rw [heb']; rfl⟩
    xcut (.binBv lam b c ty')
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hrp1, hd1, ?_, hhi, ⟨ty, hv⟩, hbk, ?_,
        by rw [hEt']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; omega
      · intro b' st2 r st3 hen2 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
        · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : ((s.regs.rbp.toBitVec + 1#64).setWidth 16).ult ((c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16).setWidth 16) = true := by
      assumption
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = true := by assumption
    have hd1 : t.regs.rbp.toBitVec.toNat + 1 < satLbr := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hrp1] at hg1; unfold satLbr; omega
    have hd1' : (s.regs.rbp.toBitVec + 1#64).toNat < satLbr := by rw [hrp1]; exact hd1
    have hnb := nocut_of_jbe hc.ok hdecb hd1' rfl hj
    rw [hhi] at hnb
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; omega
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat := by
      rw [hrp1, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_argsBe hargs hc (hc.noLP hargs hv (kid_binR lam ty b) heb heb') (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hd1'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          (s.regs.rbp.toBitVec + 1#64).toNat = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b (s.regs.rbp.toBitVec + 1#64).toNat
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb' hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [hrp1] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k (s.regs.rbp.toBitVec + 1#64).toNat >>> 32) - 1#32) =
          x.c48 := by
        rw [hrp1, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, ?_, ⟨ty, b, hv⟩, ?_, ?_, by rw [hE']; rfl,
          hc1⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth]; omega
        · intro r st3 hmk
          cases lam
          · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
          · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 hEt']; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hbpL ⊢; omega
    have hcb : lbrCut c.st b satLbr = true := by
      refine cut_of_ne hc.ok heb' (fun h => ?_)
      rw [← hhi] at h
      exact absurd (eq_of_range h) (beq_eq_false_iff_ne.mp (by assumption))
    have hen2 : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b c.st := by rw [hsat]; exact enter_cut hcb
    xcut (.binB lam c ty' b)
    · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hhi, ⟨ty, b, hv⟩, ?_, by rw [hEt']; rfl,
        by rw [heb']; rfl, hc⟩
      · simp only [BitVec.toNat_setWidth]; omega
      · intro r st3 hmk
        cases lam
        · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
        · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hg1 : (s.regs.rbp.toBitVec + 1#64).ult 65535#64 = false := by assumption
    have hsat : t.regs.rbp.toBitVec.toNat + 1 = satLbr := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, hrp1] at hg1
      unfold satLbr at hbpL ⊢; omega
    have hsat' : (s.regs.rbp.toBitVec + 1#64).toNat = satLbr := by rw [hrp1]; exact hsat
    have hnb : lbrCut c.st b satLbr = false := by
      refine nocut_of_eq hc.ok heb' ?_
      rw [← hhi]
      exact range_of_eq (by assumption)
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by rw [hsat]; decide
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k satLbr := by
      rw [← hsat, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callE (x := x) (c := c) (E := eb) (cw := kd48 x.k satLbr)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      he (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_argsE hargs hc (hc.noLP hargs hv (kid_binR lam ty b) heb heb') ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact hb32
      · exact hdecb
      · exact hsat'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat satLbr = false
        rw [hhi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_accE hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b satLbr
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hhi, ← hsat']; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kidE hkn hnb heb' hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [← hsat] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k satLbr) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k satLbr >>> 32) - 1#32) = x.c48 := by
        rw [← hsat, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, ?_, ⟨ty, b, hv⟩, ?_, ?_, by rw [hE']; rfl,
          hc1⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · simp only [BitVec.toNat_setWidth]; omega
        · intro r st3 hmk
          cases lam
          · exact go_forallE_runE hv hth hbh hbpL hen hen2 hmk
          · exact go_lam_runE hv hth hbh hbpL hen hen2 hmk
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 hEt']; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binBv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (b : Nat) (c : St V)
    (ty' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binBv lam b c ty') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, hrbp, hd1, hr12, hdi, ⟨ty, hv⟩, ⟨hcutB, ⟨i, hvi⟩, hdecB⟩,
    hcont, hty', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hdecB
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  have hb32 : b < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  obtain ⟨vb, hvb, -, hflb, hspanb⟩ := node_at hc.ok heb
  rw [hvi] at hvb
  cases hvb
  have hd1' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hrbp]; exact hd1
  have hnb : lbrCut c.st b s.regs.rbp.toBitVec.toNat = false := by rw [hrbp]; exact hcutB
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvi hnb hd1'
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := by rw [hdi]; exact hflb
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspanb; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hsac := StoreAcc2.of_grow hsa hc.grow
  rw [← h14, ← h15] at hsac
  have hS := hsac.state
  have hB := hsac.arena
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hj
    rw [hfl'] at hj ⊢
    have hj' : i - s.regs.rbp.toBitVec.toNat < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hrc, hkN] at hj; exact hj
    have hneg : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat =
        (2 ^ 64 - (i - s.regs.rbp.toBitVec.toNat)) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hrc]
    have hJ : (x.top + -(BitVec.ofNat 64 i - s.regs.rbp.toBitVec) * 4#64 - 4#64 -
        (x.top - BitVec.ofNat 64 (4 * x.vs.length))).toNat / 4 =
        x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) := by
      have := x.top.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hneg]
      omega
    have hjn : x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat) < x.vs.length := by omega
    have hag := rbin_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := rbin_arg_dec hc.args hag
    have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
    xrun hk
    ·
      rename_i hne
      rw [hJ]
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
      have hK : BitVec.ofNat 64 i - s.regs.rbp.toBitVec = BitVec.ofNat 64 (i - s.regs.rbp.toBitVec.toNat) :=
        BitVec.eq_of_toNat_eq (by rw [hrc, BitVec.toNat_ofNat]; omega)
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := by
        intro h; rw [hK, h] at hne; simp at hne
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hd1' rfl hjbe
        have hen : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st vw.toNat c.st :=
          enter_bvar_arg hcutB hvi (by rw [← hrbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
            (by rw [← hrbp]; exact hag) (Or.inr (by rw [← hrbp]; exact hcut1)) (by rw [← hrbp]; exact hdi')
        xcut (.binB lam c ty' vw.toNat)
        · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
            fun r st3 hmk => hcont _ _ _ _ hen hmk, hty', by rw [hEw]; rfl, hc⟩
          simp only [BitVec.toNat_setWidth]; omega
        · rw [hsp, h14, h15] at hm
          simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xsep hm
      ·
        have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
        have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; omega
        have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k s.regs.rbp.toBitVec.toNat := by
          rw [hrbp, hc48v]; exact kd48_inc hd16
        rw [e1]
        refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k s.regs.rbp.toBitVec.toNat)
          (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
            (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
            (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
          ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; bv_omega
        · refine kid_argsBe hargs hc (fun _ => bvar_noLP heb hvi) (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
          · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
            rw [hdi]; exact hb32
          · show c.st.decodeE s.regs.rdi.toBitVec.toNat = some eb
            rw [hdi]; exact heb
          · exact hd1'
          · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
            rw [hdi]; exact hnb
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            bv_omega
        · exact kid_accW hacc hc h14 h15
        · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
        · intro ra' a' s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b s.regs.rbp.toBitVec.toNat
              { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
            rw [← hdi]; exact hrun
          obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb hrun' hok' hvok'
            (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
          rw [hrbp] at hen2
          have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
          simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xrun hk
          have e2 : putW (kd48 x.k s.regs.rbp.toBitVec.toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k s.regs.rbp.toBitVec.toNat >>> 32) - 1#32) =
              x.c48 := by
            rw [hrbp, hc48v]; exact kd48_dec hd16
          xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
              fun r st3 hmk => hcont _ _ _ _ hen2 hmk, ?_, by rw [hE']; rfl, hc1⟩
            · simp only [BitVec.toNat_setWidth]; omega
            · show (st'.decodeE ty').isSome
              rw [decodeE_ext hx2 het]; rfl
          rw [e2] at hm
          · rw [hsp, h14, h15] at hm
            simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              at hm ⊢
            xsep hm
    ·
      rename_i h0
      rw [hJ]
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := by
        have h00 : (-(BitVec.ofNat 64 i - s.regs.rbp.toBitVec)).toNat = 0 := by rw [h0]; try rfl
        rw [hneg] at h00
        omega
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hen : Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st vw.toNat c.st :=
        enter_bvar_arg hcutB hvi (by rw [← hrbp]; exact hj') hkn (args_size x ▸ Nat.le_refl _)
          (by rw [← hrbp]; exact hag) (Or.inl (by rw [← hrbp]; exact h0')) (by rw [← hrbp]; exact hdi')
      xcut (.binB lam c ty' vw.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, hdf, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
          fun r st3 hmk => hcont _ _ _ _ hen hmk, hty', by rw [hEw]; rfl, hc⟩
        simp only [BitVec.toNat_setWidth]; omega
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
  ·
    have hc48v : x.c48 = kd48 x.k t.regs.rbp.toBitVec.toNat := hc48 rfl
    have hd16 : t.regs.rbp.toBitVec.toNat + 1 < 2 ^ 16 := by have := hd1; unfold satLbr at this; omega
    have e1 : putW x.c48 4 Width.W32 (BitVec.setWidth 32 (x.c48 >>> 32) + 1#32) = kd48 x.k s.regs.rbp.toBitVec.toNat := by
      rw [hrbp, hc48v]; exact kd48_inc hd16
    rw [e1]
    refine kid_callB (x := x) (c := c) (E := eb) (cw := kd48 x.k s.regs.rbp.toBitVec.toNat)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_argsBe hargs hc (fun _ => bvar_noLP heb hvi) (by first | rfl | simp only [callEntry, MachineData.noMem]) ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdi]; exact hb32
      · show c.st.decodeE s.regs.rdi.toBitVec.toNat = some eb
        rw [hdi]; exact heb
      · exact hd1'
      · show lbrCut c.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false
        rw [hdi]; exact hnb
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_accW hacc hc h14 h15
    · exact stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.k b s.regs.rbp.toBitVec.toNat
          { st := c.st } = some (s2.regs.rax.toBitVec.toNat, { st := st' }) := by
        rw [← hdi]; exact hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hd1' hnb heb hrun' hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      rw [hrbp] at hen2
      have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
      simp only [cellsAtW, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xrun hk
      have e2 : putW (kd48 x.k s.regs.rbp.toBitVec.toNat) 4 Width.W32 (BitVec.setWidth 32 (kd48 x.k s.regs.rbp.toBitVec.toNat >>> 32) - 1#32) =
          x.c48 := by
        rw [hrbp, hc48v]; exact kd48_dec hd16
      xcut (.binB lam ⟨st', img', vi', gen', ws'⟩ ty' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, hbx, hr12, ?_, ⟨ty, b, hv⟩,
          fun r st3 hmk => hcont _ _ _ _ hen2 hmk, ?_, by rw [hE']; rfl, hc1⟩
        · simp only [BitVec.toNat_setWidth]; omega
        · show (st'.decodeE ty').isSome
          rw [decodeE_ext hx2 het]; rfl
      rw [e2] at hm
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_binB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (lam : Bool) (c : St V) (ty' b' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.binB lam c ty' b') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hbx, h12, hdi, ⟨ty, b, hv⟩, hcont, hty', hb', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [MachineData.noMem] at hdi32 hdec hbpL hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hty'
  obtain ⟨eb, heb⟩ := Option.isSome_iff_exists.mp hb'
  have ht32 : ty' < 2 ^ 32 := handle_lt32 hc.ok.wf het
  have hb32 : b' < 2 ^ 32 := handle_lt32 hc.ok.wf heb
  have htag : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 =
      BitVec.ofNat 8 (tagOf (.e (binNode lam ty b))) := by
    rw [hbx, ← rbin_sw8]; exact stage_tag hok hc.grow hdec hv
  have hspan := node_span hok hv
  have hglen := hc.grow.len
  have hrb : s.regs.rbx.toBitVec.toNat < c.img.us.length := by
    have := units_pos' (binNode lam ty b)
    rw [hbx]; omega
  have hsac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by
    rw [h14, h15]; exact hsa.of_grow hc.grow
  have hS := hsac.state
  have hB := hsac.arena
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) :=
    (stack_kid hstk (j := 48) (by omega) hdd (by rw [hsp]; bv_omega)).mono (by omega) (by omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; bv_omega
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; omega
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; omega
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  cases lam
  ·
    simp only [binNode, Bool.false_eq_true, ite_false] at htag
    xrun hk
    ·
      exfalso
      have h6 : (c.img.us.getD s.regs.rbx.toBitVec.toNat 0#32).setWidth 8 = 6#8 := by assumption
      rw [htag] at h6
      simp [tagOf] at h6
    refine hot_call (mk := Store.mkForallE2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.pi (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkForallE2_spec hc.ok.wf het heb hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.pi hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out3 ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm
  ·
    simp only [binNode, ite_true] at htag
    xrun hk
    refine hot_call (mk := Store.mkLam2) (st := c.st) (img := c.img) (f := ty') (a := b')
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ (t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.lam (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · exact hal0
    · exact ⟨hc.ok, hty', hb', hr12, hrdi⟩
    · exact hsac
    · exact hstk0
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb
          hm'))))))))))
    · intro s2 st' img' hrun hok' hgr
      obtain ⟨-, hxt, -⟩ := mkLam2_spec hc.ok.wf het heb hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.lam hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hxt
      xrun hk
      xcut (.out3 ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨by rw [hsp], h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
