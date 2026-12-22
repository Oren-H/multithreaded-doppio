import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM

/-- `shlq $32, %rax; leaq (%rax,%rbx), %r9` is the key `pack f a`: the shifted second result has zero low bits. -/
theorem key_lea {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-! ## Facts the three regions share -/

omit [XHost] in
/-- The low byte of a unit, zero-extended to 64 bits first or not. -/
theorem af_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

omit [XHost] in
/-- A node whose header unit has the low byte 1 (`cmpb $1, 0(%r15,%r,4); je` taken) is a bound variable. -/
theorem af_tag1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {E : Expr}
    (hd : st.decodeE h = some E) (h1 : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) :
    ∃ i, st.viewE? h = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by decide) ht ((af_sw8 _).trans h1))
  exact ⟨i, hv⟩

omit [XHost] in
/-- The argument handles read at an index below their count. -/
theorem af_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- An argument handle decodes. -/
theorem af_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

omit [XHost] in
/-- ZF of `negq q` (the result `-q` is 0) means `q` is 0. -/
theorem af_neg0 {q : BitVec 64} {n : Nat} (hq : q.toNat = n) (h : -q = 0#64) : n = 0 := by
  have e : q = 0#64 := by
    have := congrArg (fun z : BitVec 64 => -z) h
    simpa using this
  subst e
  simpa using hq.symm

/-- Closes `r.toNat = n` for a register that holds a zero-extended unit or result, from the facts in context. -/
macro "af_nat" : tactic =>
  `(tactic| first | rfl | assumption | omega | (simp only [BitVec.toNat_setWidth]; omega))

/-! ## `appFc`: the first child cut -/

set_option maxHeartbeats 8000000 in
theorem r_appFc {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (f a : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appFc f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, hv, hcf⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := kids_app hdec hv
  have ha32 : a < 2 ^ 32 := handle_lt32 hok.wf hea
  have hf32 : f < 2 ^ 32 := handle_lt32 hok.wf hef
  have hU : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbx]
    obtain ⟨v', hv', -, hfl, -⟩ := node_at hok hdec
    rw [hv] at hv'; cases hv'
    exact hfl.2
  have hUn : (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat = a := by
    rw [hU, BitVec.toNat_ofNat]; omega
  have hspan := node_span hok hv
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hrb : s.regs.rbx.toBitVec.toNat + 3 ≤ x.img.us.length := by
    rw [hbx]; simp only [Node.units, Node.small, ite_true] at hspan; omega
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    GoP.kid_val hU ha32
  have haw : a < x.img.us.length := (MkApp.kid_facts2 hok (by rw [hea]; rfl)).2.1 |> fun h => by omega
  have hfw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by rw [hlo]; omega
  have hfw1 : (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat < x.img.us.length := by
    rw [hUn]; exact haw
  have hfw2 : (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat % 2 ^ 64 < x.img.us.length := by
    simp only [BitVec.toNat_setWidth] at hfw; exact hfw
  have hsi' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hsi1
  have hdf' : (x.st.decodeE f).isSome := by rw [hef]; rfl
  have hda : (x.st.decodeE a).isSome := by rw [hea]; rfl
  simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    have ht1 : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 1#8 := by assumption
    rw [hlo] at ht1
    have hna : lbrCut x.st a t.regs.rbp.toBitVec.toNat = false :=
      ConLecheX86.Hand.Prove.Walk.LbrApp.lbrCut_app_snd hok.wf hv hcut hcf
    obtain ⟨i, hvi⟩ := af_tag1 hok hea ht1
    xcut (.appAv a (St.init x) f)
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, ?_, ?_, ⟨hna, ⟨i, hvi⟩, hda⟩, ?_, hdf', hc0⟩
      · af_nat
      · af_nat
      · intro a' st2 r st3 h2 hmk
        exact go_app_run hv hfh hah (enter_cut hcf) h2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hna : lbrCut x.st a s.regs.rbp.toBitVec.toNat = false := by
      rw [hbp]; exact ConLecheX86.Hand.Prove.Walk.LbrApp.lbrCut_app_snd hok.wf hv hcut hcf
    refine kid_call3 (x := x) (c := St.init x) (E := ea)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc0 (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ha32
      · show x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = some ea
        rw [hlo]; exact hea
      · exact hsi'
      · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hna
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      try simp only [] at hrun
      rw [hlo] at hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc0.kid hkn hsi' hna hea hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      xrun hk
      xcut (.appA ⟨st', img', vi', gen', ws'⟩ f s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, ?_, ?_, ?_, ?_, by rw [hE']; rfl, hc1⟩
        · af_nat
        · af_nat
        · intro r st3 hmk
          rw [hbp] at hen2
          exact go_app_run hv hfh hah (enter_cut hcf) hen2 hmk
        · show (st'.decodeE f).isSome
          rw [decodeE_ext hx2 hef]; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

/-! ## `appFv`: the first child a bound variable past the cutoff, read inline -/

set_option maxHeartbeats 8000000 in
theorem r_appFv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (f a : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appFv f a) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, hv, hcutf, ⟨i, hvf⟩, hdff⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hk16' : KOK x.vs.length x.k := hk16 rfl
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := kids_app hdec hv
  have hf32 : f < 2 ^ 32 := handle_lt32 hok.wf hef
  obtain ⟨v, hv1, -, hfl, hspan⟩ := node_at hok hef
  rw [hvf] at hv1; cases hv1
  obtain ⟨hdi', hi16⟩ := bvar_facts hok.wf hvf hcutf hsi1
  subst hdi
  rw [← hbp] at hsi1 hdi' hcutf
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.img.us.length := by omega
  have hfl' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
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
    have hag := af_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, x.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := af_arg_dec hAD hag
    have hwk := MkApp.kid_facts2 hok (by rw [hEw]; rfl)
    xrun hk
    ·
      rename_i h0
      rw [hJ]
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := af_neg0 hrc (by simpa using h0)
      xcut (.appFw (s.regs.rdi.toBitVec.toNat) a (St.init x)
        (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hv, ?_, hc0⟩
        · af_nat
        · rw [← hbp]
          exact enter_bvar_arg hcutf hvf hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inl h0')
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
          StateCells]
        xsep hm
    ·
      rw [hJ]
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hvwL : (BitVec.setWidth 64 vw).toNat < x.img.us.length := by omega
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (x.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut x.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hok hEw hsi1 rfl hjbe
        xcut (.appFw (s.regs.rdi.toBitVec.toNat) a (St.init x) vw.toNat)
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, ?_, hv, ?_, hc0⟩
          · af_nat
          · rw [← hbp]
            exact enter_bvar_arg hcutf hvf hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inr hcut1)
        · rw [hsp, h14, h15] at hm
          simp only [frame3, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells,
            StateCells]
          xsep hm
      ·
        refine kid_call3 (x := x) (c := St.init x) (E := ef)
          (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
            (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
          ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; bv_omega
        · refine kid_args hargs hc0 (by kd_rbp) ?_ ?_ ?_ ?_ ?_
          · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
            exact hf32
          · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some ef
            exact hef
          · exact hsi1
          · exact hcutf
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            bv_omega
        · exact kid_acc hacc hc0 h14 h15
        · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
        · intro ra' a' s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          try simp only [] at hrun
          obtain ⟨hc1, hen2, -, -⟩ := hc0.kid hkn hsi1 hcutf hef hrun hok' hvok' (by rw [← h14]; exact hva')
            hgr hwl' hm' hsl'
          xrun hk
          xcut (.appFw (s.regs.rdi.toBitVec.toNat) a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, hv, ?_, hc1⟩
            · af_nat
            · rw [← hbp]; exact hen2
          · rw [hsp, h14, h15] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
              at hm ⊢
            xsep hm
  ·
    refine kid_call3 (x := x) (c := St.init x) (E := ef)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc0 (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        exact hf32
      · show x.st.decodeE s.regs.rdi.toBitVec.toNat = some ef
        exact hef
      · exact hsi1
      · exact hcutf
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc0 h14 h15
    · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      try simp only [] at hrun
      obtain ⟨hc1, hen2, -, -⟩ := hc0.kid hkn hsi1 hcutf hef hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      xrun hk
      xcut (.appFw (s.regs.rdi.toBitVec.toNat) a ⟨st', img', vi', gen', ws'⟩ s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, ?_, hv, ?_, hc1⟩
        · af_nat
        · rw [← hbp]; exact hen2
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

/-! ## `appFw`: the join after the first child -/

set_option maxHeartbeats 8000000 in
theorem r_appFw {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem)
    (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (f a : Nat) (c : St V)
    (f' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appFw f a c f') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hv, hen, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfh, hah, ⟨ef, hef⟩, ⟨ea, hea⟩⟩ := kids_app hdec hv
  obtain ⟨-, -, -, ⟨Ef', hEf'⟩⟩ := enter_spec' (args_size x ▸ Nat.le_refl _) hkn hsi1 hok.wf hAD hef hen
  have hf'32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hEf'
  have hea' : c.st.decodeE a = some ea := decodeE_ext hc.ext hea
  have ha32 : a < 2 ^ 32 := handle_lt32 hok.wf hea
  have hU : c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
    rw [hbx, stage_word hok hc.grow hv (j := 2) (by simp [Node.units, Node.small])]
    obtain ⟨v', hv', -, hfl, -⟩ := node_at hok hdec
    rw [hv] at hv'; cases hv'
    exact hfl.2
  have hUn : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat = a := by
    rw [hU, BitVec.toNat_ofNat]; omega
  have hspan := node_span hok hv
  have hglen := hc.grow.len
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hrb : s.regs.rbx.toBitVec.toNat + 3 ≤ c.img.us.length := by
    rw [hbx, hglen]; simp only [Node.units, Node.small, ite_true] at hspan; omega
  have hlo : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a :=
    GoP.kid_val hU ha32
  have haw : a < c.img.us.length := (MkApp.kid_facts2 hc.ok (by rw [hea']; rfl)).2.1 |> fun h => by omega
  have hfw : (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat <
      c.img.us.length := by rw [hlo]; omega
  have hfw1 : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat < c.img.us.length := by
    rw [hUn]; exact haw
  have hfw2 : (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32).toNat % 2 ^ 64 < c.img.us.length := by
    simp only [BitVec.toNat_setWidth] at hfw; exact hfw
  have hsi' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbp]; exact hsi1
  have hdf' : (c.st.decodeE f').isSome := by rw [hEf']; rfl
  have hda : (c.st.decodeE a).isSome := by rw [hea']; rfl
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = true := by assumption
    have ht1 : BitVec.setWidth 8 (c.img.us.getD (BitVec.setWidth 64
        (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 1#8 := by assumption
    rw [hlo] at hj ht1
    have hna := nocut_of_jbe hc.ok hea' hsi' rfl hj
    rw [hbp] at hna
    obtain ⟨i, hvi⟩ := af_tag1 hc.ok hea' ht1
    xcut (.appAv a c f')
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, ?_, ?_, ⟨hna, ⟨i, hvi⟩, hda⟩, ?_, hdf', hc⟩
      · af_nat
      · af_nat
      · intro a' st2 r st3 h2 hmk
        exact go_app_run hv hfh hah hen h2 hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = true := by assumption
    rw [hlo] at hj
    have hna := nocut_of_jbe hc.ok hea' hsi' rfl hj
    refine kid_call3 (x := x) (c := c) (E := ea)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
      ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hlo]; exact ha32
      · show c.st.decodeE (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = some ea
        rw [hlo]; exact hea'
      · exact hsi'
      · show lbrCut c.st (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat
          s.regs.rbp.toBitVec.toNat = false
        rw [hlo]; exact hna
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a' s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      try simp only [] at hrun
      rw [hlo] at hrun
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi' hna hea' hrun hok' hvok' (by rw [← h14]; exact hva')
        hgr hwl' hm' hsl'
      xrun hk
      xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, ?_, ?_, ?_, ?_, by rw [hE']; rfl, hc1⟩
        · af_nat
        · af_nat
        · intro r st3 hmk
          rw [hbp] at hen2
          exact go_app_run hv hfh hah hen hen2 hmk
        · show (st'.decodeE f').isSome
          rw [decodeE_ext hx2 hEf']; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (c.img.us.getD (BitVec.setWidth 64 (c.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32
          >>> 16)) = false := by assumption
    rw [hlo] at hj
    have hca := cut_of_jbe hc.ok hea' hsi' rfl hj
    rw [hbp] at hca
    xcut (.appA c f' a)
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, ?_, ?_, ?_, hdf', hda, hc⟩
      · af_nat
      · af_nat
      · intro r st3 hmk
        exact go_app_run hv hfh hah hen (enter_cut hca) hmk
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm

/-! ## A call of `st_mk_app_swk` from the app arm's frame -/

/-- **A call of `st_mk_app_swk`** (`mkAppSwkC2`, reservation 0) from the app arm's three-word frame (the room
`dd - 24`): the probe state at the call (`SwkRegs` at probe count `d`) in, `mkAppC2`'s post for `app f a` out. -/
theorem swk_call3 {e : Int64} (hc : MkApp.mkAppSwkC2.Meets 0 e) {dd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a d : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : MkApp.SwkRegs { st := st, img := img, f := f, a := a, d := d } s)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (_ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2),
      st.mkApp2 f a = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, f := f, a := a, d := d } : MkApp.SwkArgs)) (D := dd - 24)
    (F := F) htgt hc (by omega) (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

/-! ## The argument cells -/

omit [XHost] in
/-- The argument cell `i` of the walk's arguments. -/
theorem app_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- An argument decodes in every store the arguments decode in. -/
theorem app_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

/-! ## The zero flag of `negq` and the one 64-bit compare of the probe -/

omit [XHost] in
/-- The zero flag of `negq` on `i - d` (taken): `i - d = 0`. -/
theorem app_neg_zero {i : Nat} {r : BitVec 64} (hrc : (BitVec.ofNat 64 i - r).toNat = i - r.toNat)
    (h : -(BitVec.ofNat 64 i - r) = 0#64) : i - r.toNat = 0 := by
  have hl := (BitVec.ofNat 64 i - r).isLt
  rw [hrc] at hl
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_neg, hrc, BitVec.toNat_ofNat] at e
  omega

omit [XHost] in
/-- The zero flag of `negq` on `i - d` (not taken): `i - d ≠ 0`. -/
theorem app_neg_ne_zero {i : Nat} {r : BitVec 64} (hrc : (BitVec.ofNat 64 i - r).toNat = i - r.toNat)
    (h : (-(BitVec.ofNat 64 i - r) == 0#64) = false) : i - r.toNat ≠ 0 := by
  intro h0
  have e : BitVec.ofNat 64 i - r = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrc, h0]; rfl)
  rw [e] at h
  simp at h

omit [XHost] in
/-- The 64-bit word at the units `h + 1`, `h + 2` equal to the key `pack f a`: the units are `f`, `a`. -/
theorem app_hit_units {us : List (BitVec 32)} {h f a : Nat} {K : BitVec 64} (hK : K = pack f a)
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hz : u64At us (h + 1) = K) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 a :=
  GoP.pack_units (hz.trans hK) hf ha

omit [XHost] in
/-- The 64-bit word at the units `h + 1`, `h + 2` not equal to the key `pack f a`: the node at `h` is not
`app f a` as the probe reads it. -/
theorem app_notApp {us : List (BitVec 32)} {h f a : Nat} {K : BitVec 64} (hK : K = pack f a) (hf : f < 2 ^ 32)
    (hne : (u64At us (h + 1) == K) = false) : MkApp.NotApp us h f a := by
  rintro ⟨h1, h2⟩
  have e : u64At us (h + 1) = pack f a := u64At_eq_packU h1 h2 hf
  rw [e, hK] at hne
  simp at hne

set_option maxHeartbeats 8000000 in
theorem r_appAv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (a : Nat) (c : St V) (f' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appAv a c f') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hdi, ⟨hcutA, ⟨i, hvA⟩, hdA⟩, hcont, hf', hc⟩ :=
    hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨Ea, hEa⟩ := Option.isSome_iff_exists.mp hdA
  obtain ⟨v, hv, -, hfl, hspan⟩ := node_at hc.ok hEa
  rw [hvA] at hv; cases hv
  obtain ⟨hdi', hi16⟩ := bvar_facts hc.ok.wf hvA hcutA hsi1
  subst hdi
  rw [← hbp] at hsi1 hdi' hcutA hcont
  obtain ⟨ef, hEf'⟩ := Option.isSome_iff_exists.mp hf'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hw2 : s.regs.rdi.toBitVec.toNat + 6 ≤ c.img.us.length := by
    have := hspan; simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ↓reduceIte] at this; omega
  have hw3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < c.img.us.length := by omega
  have hfl' : u64At c.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 i := hfl
  have hrA' : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) := hrA
  have hrc : (BitVec.ofNat 64 i - s.regs.rbp.toBitVec).toNat = i - s.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hkN : (BitVec.ofNat 64 x.k).toNat = x.k := by rw [BitVec.toNat_ofNat]; omega
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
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
    have hag := app_args_get x hjn
    obtain ⟨Ew, hEw⟩ : ∃ Ew, c.st.decodeE (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat =
        some Ew := app_arg_dec hc.args hag
    have hwk := MkApp.kid_facts2 hc.ok (by rw [hEw]; rfl)
    clear hfl hfl' hj
    xrun hk
    ·
      rename_i h0
      have h0' : i - s.regs.rbp.toBitVec.toNat = 0 := app_neg_zero hrc h0
      clear h0
      rw [hJ]
      xcut (.appA c f' (x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32).toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, MkApp.zext_toNat _, ?_, hf', by rw [hEw]; rfl,
          hc⟩
        intro r st3 hm
        exact hcont _ _ r st3 (enter_bvar_arg hcutA hvA hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inl h0')) hm
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    ·
      rename_i hne
      have h0 : i - s.regs.rbp.toBitVec.toNat ≠ 0 := app_neg_ne_zero hrc hne
      clear hne
      rw [hJ]
      obtain ⟨vw, hvw⟩ : ∃ vw, x.vs.getD (x.vs.length - 1 - (i - s.regs.rbp.toBitVec.toNat)) 0#32 = vw := ⟨_, rfl⟩
      rw [hvw] at hEw hwk hag ⊢
      have hsw : (BitVec.setWidth 64 vw).toNat = vw.toNat := MkApp.zext_toNat vw
      have hvwL : (BitVec.setWidth 64 vw).toNat < c.img.us.length := by omega
      xrun hk
      ·
        have hjbe : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 16 (c.img.us.getD (BitVec.setWidth 64 vw).toNat 0#32 >>> 16)) = false := by assumption
        rw [hsw] at hjbe
        have hcut1 : lbrCut c.st vw.toNat s.regs.rbp.toBitVec.toNat = true := cut_of_jbe hc.ok hEw hsi1 rfl hjbe
        xcut (.appA c f' vw.toNat)
        · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hsw, ?_, hf', by rw [hEw]; rfl, hc⟩
          intro r st3 hm
          exact hcont _ _ r st3 (enter_bvar_arg hcutA hvA hj' hkn (args_size x ▸ Nat.le_refl _) hag (Or.inr hcut1)) hm
        · rw [hsp, h14, h15] at hm
          simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xsep hm
      ·
        refine kid_call3 (x := x) (c := c) (E := Ea)
            (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
              (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
            ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
        · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
          xent
        · show s.regs.rsp.toBitVec.toNat % 16 = 0
          rw [hsp]; bv_omega
        · refine kid_args hargs hc (by kd_rbp) ?_ ?_ ?_ ?_ ?_
          · exact handle_lt32 hc.ok.wf hEa
          · exact hEa
          · exact hsi1
          · exact hcutA
          · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
              (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
            have := hrsp hg
            rw [hsp]
            bv_omega
        · exact kid_acc hacc hc h14 h15
        · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
        · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
          subst h1
          exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
          obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi1 hcutA hEa hrun hok' hvok'
            (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
          xrun hk
          xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
          · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, rfl, ?_, ?_, by rw [hE']; rfl, hc1⟩
            · intro r st3 hm
              exact hcont _ _ r st3 hen2 hm
            · show (st'.decodeE f').isSome
              rw [decodeE_ext hx2 hEf']; rfl
          · rw [hsp, h14, h15] at hm
            simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
            xsep hm
  ·
    refine kid_call3 (x := x) (c := c) (E := Ea)
        (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
          (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗ R)
        ih (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine kid_args hargs hc (by kd_rbp) ?_ ?_ ?_ ?_ ?_
      · exact handle_lt32 hc.ok.wf hEa
      · exact hEa
      · exact hsi1
      · exact hcutA
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
        have := hrsp hg
        rw [hsp]
        bv_omega
    · exact kid_acc hacc hc h14 h15
    · exact stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
      obtain ⟨hc1, hen2, ⟨E', hE'⟩, hx2⟩ := hc.kid hkn hsi1 hcutA hEa hrun hok' hvok'
        (by rw [← h14]; exact hva') hgr hwl' hm' hsl'
      xrun hk
      xcut (.appA ⟨st', img', vi', gen', ws'⟩ f' s2.regs.rax.toBitVec.toNat)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, hbx, rfl, ?_, ?_, by rw [hE']; rfl, hc1⟩
        · intro r st3 hm
          exact hcont _ _ r st3 hen2 hm
        · show (st'.decodeE f').isSome
          rw [decodeE_ext hx2 hEf']; rfl
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

set_option maxHeartbeats 8000000 in
theorem r_appA {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appA c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hbx, hax, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; omega
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
  have hf32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hef
  have ha32 : a' < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  obtain ⟨hf2, hfw, -⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, -⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : WrOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hT := hsa'.tapp
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa'
  have hsl3 := MkApp.slot_facts2 hc.ok (by omega)
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hlen : c.img.tapp.slots.length = c.img.tapp.n := hc.ok.tapp.len
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xstep
  xstep
  generalize hK : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K
  have hkey : K = pack f' a' := hK ▸ key_lea hbx hax hf32 ha32
  clear hK
  xrun hk
  have hhome : c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) < c.img.tapp.n :=
    HotImg.home_lt _ _ hc.ok.tapp.lg_pos hc.ok.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64)).toNat = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit c.img.tapp _ (Nat.le_of_lt hc.ok.tapp.limit_lt) hc.ok.tapp.lg_le
  generalize BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ c.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < c.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : c.img.tapp.slot (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) =
      (BitVec.setWidth 64 (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [MkApp.zext_toNat, hidx]; rfl
  generalize hv : c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  have hs0 : c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0 = c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a')) := by
    simp only [HotImg.walk, Nat.add_zero]; exact Nat.mod_eq_of_lt hhome
  xstep 1
  rw [hv]
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < c.img.us.length := by rw [MkApp.zext_toNat]; omega
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < c.img.us.length := by rw [MkApp.zext_toNat]; omega
  xstep 2
  ·
    rename_i hz
    obtain ⟨h1, h2⟩ := app_hit_units hkey hf32 ha32 hz
    clear hz
    rw [← hslot] at h1 h2
    have hmk := GoP.home_hit hc.ok hhome hf32 ha32 hf2 h1 h2
    rw [hslot] at hmk
    xcut (.out c (BitVec.setWidth 64 v).toNat)
    · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, rfl, hcont _ _ hmk, hc⟩
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    rename_i hne
    have hna : MkApp.NotApp c.img.us (c.img.tapp.slot (c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0)) f' a' := by
      rw [hs0, hslot]; exact app_notApp hkey hf32 hne
    clear hne
    xrun hk
    refine swk_call3 (st := c.st) (img := c.img) (f := f') (a := a') (d := 0)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs x.gen c.ws x.c48 ∗ R)
      cal.appSwk (by xtgt) (by omega) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; bv_omega
    · refine ⟨hc.ok, hf', ha', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e)⟩
      · show D.toNat = c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0
        rw [hdx, hs0]
      · show 0 < c.img.tapp.n
        omega
      · show (BitVec.setWidth 64 v).toNat = c.img.tapp.slot (c.img.tapp.walk (c.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey c.img.tapp (pack f' a'))) 0)
        rw [hs0, hslot]
    · exact hsa2
    · exact (stack_kid hstk (j := 32) (by omega) hdd (by rw [hsp]; bv_omega)).mono (by omega) (by omega)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' hrun hok' hgr
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoM
