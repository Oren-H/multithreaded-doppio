import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrMarks
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.Kit

namespace ConLecheX86.F2.Prove.F9.Cr.Top
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr ConLecheX86.F2.Prove.F9.CrCode

variable [XHost]

/-- The answer `cr_go` is called at: the memo-free answer at the H-slot flags. -/
def ansT (x : CArgs) : Handle → Option Bool := crAns x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs)

/-- `cr_go`'s ghost values: the top's, with the generation and the area after the bump or the wrap. -/
def goX (x : CArgs) (g : BitVec 32) (m : List (BitVec 64)) : CArgs := { x with gen := g, aws := m }

/-- The area after the bump or the wrap: whole, (WG), every kind's invariant vacuous. -/
def Fresh (g : BitVec 32) (m : List (BitVec 64)) : Prop :=
  m.length = aWords ∧ StampsLe g m ∧ ∀ (P : BitVec 64 → BitVec 32 → Prop) k, k < 16 → MemoOK P k g m

/-- The registers at `consts_resolve__go`: two pushes and the pad done, `r12` the base word. -/
def GoRegs (x : CArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r12.toBitVec = baseW x.e ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The memory at `consts_resolve__go`: the return cell, the two saved words, the pad, the contract's cells at the
generation `g` and the area `m` with the stack area below the pad, the frame. -/
def GoMem (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (m : List (BitVec 64)) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ TopCells x g m x.f (t.regs.rsp.toBitVec - 24#64)))) ∗ R)

inductive TCut | entry | go (g : BitVec 32) (m : List (BitVec 64))

def topCuts (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab
    | .entry => "consts_resolve"
    | .go _ _ => "consts_resolve__go"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ crTopC.args x t ∧ crTopC.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .go g m => fun s => GoRegs x t s ∧ crTopC.args x t ∧ crTopC.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh g m
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (crTopC.pre x t.noMem ∗ R))
    | .go g m => fun _ => SepProp.Satisfies (GoMem x R ra t g m)
  meas
    | .entry => fun _ => 1
    | .go _ _ => fun _ => 0

theorem topCuts_pre_go (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (m : List (BitVec 64)) :
    (topCuts x R ra t).pre (.go g m) s = (GoRegs x t s ∧ crTopC.args x t ∧ crTopC.acc x t ∧
      t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh g m) := rfl

theorem topCuts_mem_go (x : CArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (m : List (BitVec 64)) (d : DataMem) :
    (topCuts x R ra t).mem (.go g m) s d = SepProp.Satisfies (GoMem x R ra t g m) d := rfl

/-! ## Frames -/

omit [XHost] in
/-- The top 24 bytes of the stack area below `r` (two pushed words and the pad). -/
theorem area_top3 (lo r : BitVec 64) (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have hr := r.isLt
  have e1 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split_ret (lo := lo) (r := r) (by lia), split_ret (lo := lo) (r := r - 8#64) (by lia), e3,
    split_ret (lo := lo) (r := r - 16#64) (by lia), e4]

omit [XHost] in
theorem area_close3 (lo r : BitVec 64) (h : lo.toNat + 24 ≤ r.toNat) (v1 v2 : BitVec 64) :
    ((r - 8#64) ↦₆₄ v1) ∗ (((r - 16#64) ↦₆₄ v2) ∗ (memRegion (r - 24#64) 8 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat))) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [area_top3 lo r h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))

omit [XHost] in
/-- `xorl %r12d, %r12d; cmpq $0, 536(%r14); sete %r12b` with `S_OVL_N` = `n`: the base word. -/
theorem r12_base {n : Nat} (hn : n < 2 ^ 64) :
    (0#64).replaceLow (BitVec.ofNat 8 (BitVec.ofNat 64 n == 0#64).toNat) = if n = 0 then 1#64 else 0#64 := by
  by_cases h : n = 0
  · subst h; decide
  · have hb : (BitVec.ofNat 64 n == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      apply h
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      lia
    rw [hb, ite_eq_right_iff.mpr (fun e => absurd e h)]
    decide

omit [XHost] in
/-- The contract's cells from the cells at `consts_resolve__go`'s return: the two saved words and the pad back in
the stack area. -/
theorem topCells_close {x : CArgs} {g : BitVec 32} {aws : List (BitVec 64)} {f : Nat} {r : BitVec 64}
    (hlo : x.lo.toNat + 24 ≤ r.toNat) (v1 v2 : BitVec 64) :
    (StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f ∗ LitCell x.S x.lr ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
      ((x.S + 532#64) ↦₃₂ g) ∗ ((x.S + 928#64) ↦₆₄ x.A) ∗ (x.A ↦₆₄* aws) ∗
      (((r - 8#64) ↦₆₄ v1) ∗ (((r - 16#64) ↦₆₄ v2) ∗ (memRegion (r - 24#64) 8 ∗
        memRegion x.lo ((r - 24#64).toNat - x.lo.toNat))))) ⊢ TopCells x g aws f r := by
  simp only [TopCells]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (area_close3 x.lo r hlo v1 v2)))))))))

/-- **A return of `consts_resolve`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (aws' : List (BitVec 64)) (f' : Nat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : aws'.length = aWords ∧ StampsLe gen' aws' ∧ f' ≤ x.f)
    (hres : ∃ b, constsResolveH x.st x.V (natLitH x.st x.V x.V.wk) (litFlagsH x.st x.V x.V.wk) x.h = some b ∧
      st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (TopCells x gen' aws' f' t.regs.rsp.toBitVec ∗ R)) :
    crTopX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (fun h hp => ⟨gen', aws', f', (pure_intro hφ) h hp⟩))) hm

omit [XHost] in
theorem top_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem top_end {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st ∧ a = Kraken.Labels.label! "cl_exhausted") (hm : st.dmem ⊨ anyHeap ∗ R) :
    crTopX.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

/-! ## The entry: the pushes, the base word, the bump or the wrap -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (topCuts x R ra t).Region (crTopX.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  obtain ⟨h14, h15, hdi, hok, hrep, hlive, hnames, hwk, hml, hst, hlim, hlo32, hA, hf, -⟩ := id hargsT
  obtain ⟨hsacc, heacc, hH, h56, h532, h928, hW, hSA⟩ := id haccT
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hrdi : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hbx : s.regs.rbx = t.regs.rbx := by rw [hregs]
  have hbp : s.regs.rbp = t.regs.rbp := by rw [hregs]
  have h12r : s.regs.r12 = t.regs.r12 := by rw [hregs]
  have h13 : s.regs.r13 = t.regs.r13 := by rw [hregs]
  have h14r : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15r : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hn64 : x.e.n < 2 ^ 64 := by have := hrep.n_le; unfold COVL at this; lia
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal16
  have hrlt := s.regs.rsp.toBitVec.isLt
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hsacc
  rw [← h14s] at hwS h532 h928 h56 hH
  rw [← hsp] at hSA hlo32
  simp only [crTopX, crTopC, TopCells, StoreCells2, HotCells, EnvCells, FuelCell]
  rw [← h14s, ← h15s, ← hsp, area_top3 x.lo s.regs.rsp.toBitVec (by lia)]
  have h536 : RdOK (s.regs.r14.toBitVec + 536#64) 8 := RdOK.of_wr (hwS.within (by
    rw [show s.regs.r14.toBitVec + 536#64 - s.regs.r14.toBitVec = 536#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide))
  have hWs : WrOK (s.regs.rsp.toBitVec - 24#64) 24 :=
    hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  xrun hk
  ·
    rename_i hc
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      simp only [decide_eq_false_iff_not, Nat.not_le] at hc; lia
    obtain ⟨hmo, hst', -⟩ := memo_bump hst hnc
    xcutm (TCut.go (x.gen + 1#32) x.aws)
    · rw [topCuts_pre_go]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hargsT, haccT, hal16, hretT, ⟨hml, hst', hmo⟩⟩
      · xnormt; rw [hsp]
      · xn hrdi
      · xn hbp
      · xnormt; rw [r12_base hn64]; rfl
      · xn h13
      · xn h14r
      · xn h15r
      · xn hdf
      · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    · rw [topCuts_mem_go]
      simp only [GoMem, TopCells, StoreCells2, HotCells, EnvCells, FuelCell]
      rw [← h14s, ← h15s, ← hsp, ← hbx, ← h12r]
      xsep hm
    · show 0 < 1
      decide
  ·
    rename_i hc
    have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [split_ret hlo8]
    xcallHe hwrap with ({ area := x.aws, A := x.A, gen := x.gen + 1#32 } : WrapArgs) (frame := F)
    case hd => lia
    case hmem =>
      simp only [wrapC]
      xnormt
      xent
    case hal =>
      xnormt
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs =>
      simp only [wrapC]
      exact ⟨hml, hA⟩
    case hacc =>
      simp only [wrapC]
      xnormt
      exact ⟨hW, h532, h928⟩
    case hstk =>
      xnormt
      exact (hSA.below (n := 32) (by lia)).guard (slack := 0) (by
        have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 32).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        rw [e]; lia)
    case hend =>
      intro ra' a' s' hends _
      exact False.elim hends
    case hret =>
      intro s' hres
      obtain ⟨hrax, hdi', -, -, -, -, -⟩ := hres
      simp only [wrapC]
      xnorm_at hdi'
      obtain ⟨hmo, hst', -⟩ := memo_wrap hml
      xrun hk
      xcutm (TCut.go 1#32 (clearStamps x.aws))
      · rw [topCuts_pre_go]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hargsT, haccT, hal16, hretT,
          ⟨by rw [length_clearStamps]; exact hml, hst', hmo⟩⟩
        · xnormt; rw [hsp]
        · xnormt; rw [hdi']; xexact hrdi
        · xn hbp
        · xnormt; rw [r12_base hn64]; rfl
        · xn h13
        · xn h14r
        · xn h15r
        · first | xn hdf | (xnormt; rfl) | xnormt
        · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
      · rw [topCuts_mem_go]
        simp only [GoMem, TopCells, StoreCells2, HotCells, EnvCells, FuelCell]
        rw [← h14s, ← h15s, ← hsp, ← hbx, ← h12r, split_ret (lo := x.lo) (r := s.regs.rsp.toBitVec - 24#64) hlo8,
          show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm
      · show 0 < 1
        decide

/-! ## `consts_resolve__go`: the walk table, the call of `cr_go`, the return -/

theorem r_go {k : Nat} (hk : XInfixAt code k) (x : CArgs)
    (hgo : (crGoX (ansT x)).Meets 0 (Kraken.Labels.label! "cr_go"))
    (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (aw : List (BitVec 64)) :
    (topCuts x R ra t).Region (crTopX.Outcome 0 x R ra t) (.go g aw) := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hargsT, haccT, hal16, hretT, ⟨hml, hstg, hmo⟩⟩ := hpre
  obtain ⟨h14t, h15t, hdi, hok, hrep, hlive, hnames, hwk, hml0, hst0, hlim, hlo32, hA, hf, hres⟩ := id hargsT
  obtain ⟨hsacc, heacc, hH, h56, h532, h928, hW, hSA⟩ := id haccT
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrlt := t.regs.rsp.toBitVec.isLt
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hsp.symm
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hSA.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hsb : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64 := hSA.2.1
  have hk1 : (s.regs.rsp.toBitVec + 8#64 - x.lo).toNat = s.regs.rsp.toBitVec.toNat + 8 - x.lo.toNat := by
    have hadd : (s.regs.rsp.toBitVec + 8#64).toNat = s.regs.rsp.toBitVec.toNat + 8 :=
      BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; lia)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hadd]; lia), hadd]
  have hRs : RdOK (s.regs.rsp.toBitVec + 8#64) 24 := RdOK.of_wr (hSA.2.2.within (by rw [hk1]; lia))
  have h32 : @LT.lt Nat _ x.h (2 ^ 32) := by
    obtain ⟨v, hv⟩ := hlive
    obtain ⟨ent, hent, -⟩ := node?_eq_some hv
    exact Nat.lt_of_lt_of_le (lt_top_of_nodes hok.wf hent) (Nat.le_trans hok.wf.top_le hok.wf.cap_le)
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    rw [hrdi, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]
    rw [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt (by lia)]
  have hc : (crGoBelowX (ansT x) (x.h + 1)).Meets 0 (Kraken.Labels.label! "cr_go") :=
    fun y R' ra' t' hcall hargs hacc hstk => hgo y R' ra' t' hcall hargs.1 hacc hstk
  have hmk : ∀ h v, x.st.node? h = some (.e v) → x.st.resBit h = true → crAns x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) h = some true := by
    intro h v _ hb
    have h1 := marks_of_rbase hok.wf hres hb
    rw [natLitH_eq_litN hwk, litFlagsH_eq_litS hwk] at h1
    exact h1
  rw [← h14s] at h928
  simp only [GoMem, TopCells]
  rw [e8, e16, e24, e0, ← h14s]
  xrun hk
  xatoms
  refine wpS_callCr (y := goX x g aw) (aws := aw) (fu := x.f)
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (memRegion s.regs.rsp.toBitVec 8 ∗
      (((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.A) ∗ R)))))
    (by xtgt) hc ?_ h14s h15s ?_ h12 ?_ hok hrep hlive hnames (crAns_spec hok.wf hmk) hml (hmo _ _ (by decide)) hstg
    hlim hA hf (Nat.lt_succ_self _) hsacc heacc hH h56 h532 hW hneed harea hal0 hdf ?_ ?_
  · simp only [CrCells, goX]
    rw [← h14s]
    xent
  · show xv1 = x.A + 5242880#64
    exact hxv1.symm
  · show xv2.toNat = x.h
    rw [← hxv2]
    exact hdi32
  · intro s2 b aws' f' hb hrax2 hl' hm' hs' hlive' hf'
    simp only [CrCells, goX]
    rw [← h14s]
    xrun hk
    xatoms
    xend
    refine top_ret g aws' f' ?_ ?_ ?_ ?_ ⟨hl', hs', hf'⟩ ⟨b, (constsResolveH_eq_lit hwk x.h).trans hb, ?_⟩ ?_
    · first
        | (show xv1 = _; rw [← hxv1, e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        | (xnormt; rw [← hxv1, e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    · first | rfl | xn hdf | (xnormt; rfl) | xnormt
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · first | rfl | xnormt
      · xn hbp
      · first | rfl | xnormt
      · xn h13
      · xn h14
      · xn h15
    · exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    · first | exact hrax2 | (xnormt; xnorm_at hrax2; exact hrax2)
    · show m ⊨ _
      apply Satisfies.mono (sepConj_mono_right (sepConj_mono_left
        (topCells_close (r := t.regs.rsp.toBitVec) (by lia) t.regs.rbx.toBitVec t.regs.r12.toBitVec)))
      rw [e8, e16, e24, e0, ← h14s]
      xsep hm
  · intro ra' a' s' hg hm'
    have hg' := GiveUpAt.trans (t := t) hg.1 (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    repeat (first | exact Runs.done (Or.inl (top_end ⟨hg', hg.2⟩ hm')) | replace hm' := top_absorb hm')

/-! ## `consts_resolve` from its two regions -/

/-- **`consts_resolve` meets `crTopX`**, given `walk_wrap` and `cr_go` (every answer table). -/
theorem crTop_meets_code {k : Nat} (hk : XInfixAt code k)
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hgo : ∀ ans, (crGoX ans).Meets 0 (Kraken.Labels.label! "cr_go")) :
    crTopX.Meets 0 (Kraken.Labels.label! "consts_resolve") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (topCuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk hwrap x R ra t
      | .go g m => r_go hk x (hgo _) R ra t g m)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F9.Cr.Top
