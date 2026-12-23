import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import X86WP.Heap.Store
import X86WP.Heap.FieldBytes
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk
open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

theorem natRes_of_set {st : Store} {lr : BitVec 64} (hlr : LitResOK st lr)
    (h : (BitVec.setWidth 8 lr &&& 1#8 == 0#8) = false) : st.natRes = true := by
  have hne : BitVec.setWidth 8 lr &&& 1#8 ≠ 0#8 := fun h0 => by rw [h0] at h; exact absurd h (by decide)
  have hn : (BitVec.setWidth 8 lr &&& 1#8).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  rw [GenMk.lit_and1] at hn
  have := GenMk.fld1_lt lr 0
  exact hlr.1.mp (by omega)

theorem natRes_of_clear {st : Store} {lr : BitVec 64} (hlr : LitResOK st lr)
    (h : BitVec.setWidth 8 lr &&& 1#8 = 0#8) : st.natRes = false := by
  have hn := congrArg BitVec.toNat h
  rw [GenMk.lit_and1] at hn
  cases hr : st.natRes
  · rfl
  · have := hlr.1.mpr hr
    rw [this] at hn; exact absurd hn (by decide)

theorem top_limb {ls : List (BitVec 64)} {r : BitVec 64}
    (h : (ls.getD ((r * 8#64 - 8#64).toNat / 8) 0#64 == 0#64) = false) (hr : r.toNat = ls.length)
    (h1 : 1 ≤ r.toNat) (h2 : r.toNat < 2 ^ 32) : ls.getD (ls.length - 1) 0#64 ≠ 0#64 := by
  rw [idx_last h1 h2, hr] at h
  exact fun e => by rw [e] at h; exact absurd h (by decide)

namespace BigNat

/-- `st_mk_bignat:` (22 instructions). -/
def b0 : Program := ⸨prog|
st_mk_bignat:
  cmpq $2, %rsi
  jb cl_exhausted
  movq %rsi, %rax
  shrq $32, %rax
  jne cl_exhausted
  cmpq $0, -8(%rdi,%rsi,8)
  je cl_exhausted
  leaq 5(%rsi), %rdx
  movq 72(%r14), %rcx
  leaq 1(%rcx), %r8
  andq $-2, %r8
  leaq (%r8,%rdx,2), %r9
  cmpq 80(%r14), %r9
  ja cl_exhausted
  movl $0, (%r15,%rcx,4)
  movq %r8, 72(%r14)
  leaq 6(%r8), %r9
  leaq (%r15,%r8,4), %r8
  movl $6153, %eax
  testb $1, 704(%r14)
  jne st_mk_bignat__res
  orl $1024, %eax⸩

/-- `st_mk_bignat__res:` (6 instructions). -/
def b1 : Program := ⸨prog|
st_mk_bignat__res:
  movq %rax, 0(%r8)
  movq %r9, 8(%r8)
  movq $0, 16(%r8)
  movq $29, 24(%r8)
  movq %rsi, 32(%r8)
  xorl %eax, %eax⸩

/-- `st_mk_bignat__limbs:` (8 instructions). -/
def b2 : Program := ⸨prog|
st_mk_bignat__limbs:
  movq (%rdi,%rax,8), %r10
  movq %r10, 40(%r8,%rax,8)
  addq $1, %rax
  cmpq %rsi, %rax
  jb st_mk_bignat__limbs
  leaq 2(%rsi), %rdi
  movl $3, %esi
  jmp st_gen_var⸩

def code : Program := b0 ++ b1 ++ b2

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.st_mk_bignat := by rfl

open ConLecheX86.F2.Prove.Store.MkBigNat (Args mkBigNatC)

inductive Cut | entry | limbs (hd : BitVec 64) (i : Nat)

/-- The placement of the candidate: the first even unit at or above the top (`placeU`, a big literal is not a
12-byte node). -/
def pl (x : Args) : Nat := x.img.top + x.img.top % 2

/-- The facts of the ghost values that the entry checks establish. -/
def Ghost (x : Args) (hd : BitVec 64) : Prop :=
  GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ 2 ≤ x.ls.length ∧ x.ls.length < 2 ^ 32 ∧
    x.ls.getD (x.ls.length - 1) 0#64 ≠ 0#64 ∧ pl x + 2 * (x.ls.length + 5) ≤ x.img.limit ∧ BnHdr x.st hd

/-- The registers at the loop head after `i` limbs. -/
def LoopRegs (x : Args) (t : MachineData) (hd : BitVec 64) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackOK 0 s ∧ s.regs.rdi = t.regs.rdi ∧
  s.regs.rsi.toBitVec.toNat = x.ls.length ∧ s.regs.rax.toBitVec.toNat = i ∧ i < x.ls.length ∧
  s.regs.r8.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (pl x) * 4#64 ∧ Ghost x hd ∧
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧ RdOK s.regs.rdi.toBitVec (8 * x.ls.length)

/-- The memory at the loop head: the pad and the candidate with `i` limbs, the top word at the placement, the CALL
state's registers. -/
def LoopMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hd : BitVec 64) (i : Nat) :
    DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec
        { x.img with us := bnUs x.img.us x.img.top (pl x) hd x.ls i, top := pl x } ∗
          GenCells t.regs.r14.toBitVec x.g) ∗
      LitCell t.regs.r14.toBitVec x.lr) ∗ (t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)) ∗ R))

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_bignat" | .limbs _ _ => "st_mk_bignat__limbs"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ mkBigNatC.args x s ∧ mkBigNatC.acc x s ∧ StackOK 0 s ∧
        s.regs.rdi = t.regs.rdi
    | .limbs hd i => LoopRegs x t hd i
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkBigNatC.pre x t.noMem ∗ R))
    | .limbs hd i => fun _ => LoopMem x R ra t hd i
  meas
    | .entry => fun _ => 2 ^ 64
    | .limbs _ i => fun _ => x.ls.length - i

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mkBigNatC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hok, hg, hp⟩, hlr, hsi⟩, ⟨hacc, hgacc, hrd⟩, hstk, hdi⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [show mkBigNatC.pre x t.noMem = (((StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec x.img ∗
    GenCells t.noMem.regs.r14.toBitVec x.g) ∗ LitCell t.noMem.regs.r14.toBitVec x.lr) ∗
    (t.noMem.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)) from rfl]
  delta StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15, ← hdi]
  xrun hk
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  have h2 : 2 ≤ s.regs.rsi.toBitVec.toNat := by
    have h := ult_false (show s.regs.rsi.toBitVec.ult 2#64 = false by assumption)
    rw [show (2#64).toNat = 2 from rfl] at h; exact h
  have h32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := GenMk.lt32_of_shr (by assumption)
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hplace := place_code (top := x.img.top) (by omega)
  xrun hk
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  · xend
    exact GenMk.exh_out (fun _ _ h => h) hsp h14 h15 hdf hkept hm
  all_goals have hroom := room2 (by assumption) h32 htopc hcap
  all_goals have hl := top_limb (by assumption) hsi (by omega) h32
  all_goals have htl : x.img.top < x.img.us.length := by omega
  all_goals rw [hplace]
  all_goals xrun hk
  all_goals have hP : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := (by rw [BitVec.toNat_ofNat]; omega)
  all_goals have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  · xcut (.limbs 6153#64 0)
    · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, rfl, by omega, rfl,
        ⟨⟨hok, hg, hp⟩, hlr, by omega, by omega, hl, by (unfold pl; omega), Or.inl ⟨rfl, ?_⟩⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩
      exact natRes_of_set hlr (by assumption)
    · rw [hP, hT, ofNat_add_ofNat, ofNat_toNat_eq hsi, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell; rw [bnUs_zero]; delta bnBase set64 pl
      try dsimp only
      rw [lo_6153, hi_6153, lo_0, hi_0, lo_29, hi_29]
      xsep hm
    · show x.ls.length - 0 < 2 ^ 64
      omega
  · xcut (.limbs 7177#64 0)
    · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, rfl, by omega, rfl,
        ⟨⟨hok, hg, hp⟩, hlr, by omega, by omega, hl, by (unfold pl; omega), Or.inr ⟨rfl, ?_⟩⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩
      exact natRes_of_clear hlr (by assumption)
    · rw [hP, hT, ofNat_add_ofNat, ofNat_toNat_eq hsi, h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell; rw [bnUs_zero]; delta bnBase set64 pl
      try dsimp only
      rw [lo_7177, hi_7177, lo_0, hi_0, lo_29, hi_29]
      xsep hm
    · show x.ls.length - 0 < 2 ^ 64
      omega

omit [XHost] in
theorem freshW_big {n : Nat} (h : 2 ^ 64 ≤ n) : freshW (.e (.natLit n)) = [2] := by
  have hg : genFixed (.e (.natLit n)) = false := by
    show decide (n < 2 ^ 64) = false
    exact decide_eq_false (by omega)
  show (if genFixed (.e (.natLit n)) then
      (if (Node.e (.natLit n)).words = 4 ∧ genKey3 (.e (.natLit n)) = false then [2, 3] else [2]) else [2]) = [2]
  rw [hg]
  try rfl

omit [XHost] in
/-- The unit offset of the limb store `movq %r10, 40(%r8,%rax,8)` (`r8 = B + 4 c`): unit `c + 10 + 2 i`. -/
theorem off_r8_40 {B r8 r : BitVec 64} {c i : Nat} (h8 : r8 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = i)
    (h : c + 10 + 2 * i < 2 ^ 60) : (r8 + r * 8#64 + 40#64 - B).toNat = 4 * (c + 10 + 2 * i) := by
  have e : r8 + r * 8#64 + 40#64 - B = BitVec.ofNat 64 c * 4#64 + (r * 8#64 + 40#64) := by
    rw [h8, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm B, BitVec.add_sub_cancel]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

set_option maxHeartbeats 16000000 in
theorem r_limbs {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hd : BitVec 64) (i : Nat) :
    (cuts x R ra t).Region (mkBigNatC.Outcome 0 x R ra t) (.limbs hd i) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, hrax, hi, hr8,
    ⟨⟨hok, hg, hp⟩, hlr, hk2, hk32, hl, hroom, hhd⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
  rw [← h14, ← h15, ← hdi, ← hsp]
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hbl := bnUs_length x.img.us x.img.top (pl x) hd x.ls i
  have hpl : pl x = x.img.top + x.img.top % 2 := rfl
  have hoff : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 40#64 - s.regs.r15.toBitVec).toNat =
      4 * (pl x + 10 + 2 * i) := off_r8_40 hr8 hrax (by omega)
  have hidx : (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 40#64 - s.regs.r15.toBitVec).toNat / 4 =
      pl x + 10 + 2 * i := by rw [hoff]; omega
  have hne : x.ls ≠ [] := fun e => by rw [e] at hk2; simp at hk2
  have hbig := big_limbVal hk2 hl
  have hw8 : WrOK (s.regs.r8.toBitVec + s.regs.rax.toBitVec * 8#64 + 40#64) 8 :=
    WrOK.within hwB (by rw [hoff]; omega)
  xrun hk
  ·
    have hlt := ult_true (show (s.regs.rax.toBitVec + 1#64).ult s.regs.rsi.toBitVec = true by assumption)
    rw [BitVec.toNat_add, hrax, hsi, show (1#64).toNat = 1 from rfl] at hlt
    xcut (.limbs hd (i + 1))
    · refine ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi, hsi, ?_, by omega, hr8,
        ⟨⟨hok, hg, hp⟩, hlr, hk2, hk32, hl, hroom, hhd⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hgacc, hrd⟩
      show (s.regs.rax.toBitVec + 1#64).toNat = i + 1
      rw [BitVec.toNat_add, hrax, show (1#64).toNat = 1 from rfl]
      omega
    · rw [hidx, hrax, ← bnUs_succ', h14, h15, hdi, hsp] at hm
      delta LoopMem StoreCells2 HotCellsApp2 HotCells LitCell; try dsimp only
      xsep hm
    · show x.ls.length - (i + 1) < x.ls.length - i
      omega
  ·
    have hge := ult_false (show (s.regs.rax.toBitVec + 1#64).ult s.regs.rsi.toBitVec = false by assumption)
    rw [BitVec.toNat_add, hrax, hsi, show (1#64).toNat = 1 from rfl] at hge
    have hi1 : i + 1 = x.ls.length := by omega
    have htp : x.img.top ≤ pl x := by rw [hpl]; omega
    have htl : x.img.top < x.img.us.length := by omega
    have hlenL := bnUs_length x.img.us x.img.top (pl x) hd x.ls x.ls.length
    have hag : ∀ j, j < x.img.top →
        (bnUs x.img.us x.img.top (pl x) hd x.ls x.ls.length).getD j 0#32 = x.img.us.getD j 0#32 :=
      fun j hj => bnUs_old x.img.us hd x.ls htp x.ls.length j hj
    have hc : placeU x.st.top (.e (.natLit (limbVal x.ls))) ≤ x.st.cap := by
      rw [placeU_natLit, ← hok.top, ← hok.limit]; omega
    refine exit_runs (fun m hm' => ?_)
    rw [hidx, hrax, ← bnUs_succ', hi1] at hm'
    refine var_jump (C := mkBigNatC) (x := x)
      (xf := ⟨x.st.padTop2 (.e (.natLit (limbVal x.ls))),
        { x.img with us := bnUs x.img.us x.img.top (pl x) hd x.ls x.ls.length, top := pl x }, x.g,
        .e (.natLit (limbVal x.ls))⟩)
      (F := LitCell s.regs.r14.toBitVec x.lr ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls)) hgv
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => trivial) (fun _ _ h => h) (fun _ h => Or.inl h)
    · exact hsp
    · exact hsaved
    · exact hdf
    · exact hkept
    · exact hal
    · delta GenVar.genVarC StoreCells2 HotCellsApp2 HotCells LitCell MachineData.noMem; try dsimp only
      xsep hm'
    · refine ⟨StoreImgOK2.pad _ hok _ hlenL hag hc (fun hp => by
          have hp' : x.img.top < pl x := hp
          exact ⟨bnUs_pad x.img.us hd x.ls hp' htl x.ls.length, by omega⟩), GenOKx.padTop2 hg _,
        PayloadOK2.padTop2 (PayloadOK2.of_agree hok.wf2 hp (fun j hj => hag j (by rw [hok.top]; exact hj))) _,
        trivial, decide_eq_true hbig, ?_, ?_, ?_, cand_bn (by omega) hk2 hl hhd, ?_, rfl⟩
      · show decide (limbs (limbVal x.ls) < 2 ^ 32) = true
        rw [limbs_limbVal hne hl]; exact decide_eq_true hk32
      · show pl x + (Node.e (.natLit (limbVal x.ls))).units ≤ x.img.limit
        rw [units_natLit_big hbig, limbs_limbVal hne hl]; omega
      · show pl x % 2 = 0
        rw [hpl]; omega
      · show (s.regs.rsi.toBitVec + 2#64).toNat = (Node.e (.natLit (limbVal x.ls))).words - 3
        rw [bn_words hbig, limbs_limbVal hne hl, BitVec.toNat_add, hsi, show (2#64).toNat = 2 from rfl]
        omega
    · exact ⟨StoreAcc2.of_us ⟨hwS, hwB, hwA, hwL, hwP⟩ _ (pl x) hlenL, hgacc⟩
    · exact hstk
    · intro u
      have hg2 : (Node.e (.natLit (limbVal x.ls))).chunk2 = true := decide_eq_true hbig
      have hf2 : (Node.e (.natLit (limbVal x.ls))).fits = true := by
        show decide (limbs (limbVal x.ls) < 2 ^ 32) = true
        rw [limbs_limbVal hne hl]; exact decide_eq_true hk32
      have hr2 : placeU x.st.top (.e (.natLit (limbVal x.ls))) + (Node.e (.natLit (limbVal x.ls))).units ≤
          x.st.cap := by
        rw [placeU_natLit, units_natLit_big hbig, limbs_limbVal hne hl, ← hok.top, ← hok.limit]; omega
      have hC : x.st.mkNatLitC2 (limbVal x.ls) = x.st.internP2 (.e (.natLit (limbVal x.ls))) :=
        Store.internC2_chunk hg2 hf2 hr2
      delta GenVar.genVarC mkBigNatC MachineData.noMem LitCell; try dsimp only
      rw [hC, freshW_big hbig, ← sepConj_assoc]
      refine sepConj_mono (sepConj_mono (genMadePost2_cand hlenL hag htp
        (fun hlt => bnUs_pad x.img.us hd x.ls hlt htl x.ls.length) ?_ ?_ ?_) ?_) ?_
      · intro h st' hi
        rcases Store.internP2_handle hok.wf2 hi with h1 | h1
        · left; rw [hok.top]; exact h1
        · right; rw [h1, placeU_natLit, ← hok.top]; exact Nat.le_refl _
      · exact h14
      · exact h15
      · rw [h14]; exact entails_refl _
      · rw [hdi]; exact entails_refl _

/-- **`st_mk_bignat` meets its contract** at every placement `k`, given `st_gen_var`'s contract. -/
theorem bignat_meets_code {k : Nat} (hk : XInfixAt code k)
    (hgv : GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hgv x R ra t | .limbs hd i => r_limbs hk hgv x R ra t hd i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl⟩ hmem

end BigNat

theorem st_mk_bignat_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bignat k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") :=
  BigNat.bignat_meets_code (BigNat.code_eq_text ▸ hk) hgv

end ConLecheX86.F2.Prove.Store.GenChunkMk
