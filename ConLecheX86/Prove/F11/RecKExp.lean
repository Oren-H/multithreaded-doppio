import ConLecheX86.Prove.F11.RecK
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.Prove.F11.RecK

open ConLecheX86.Prove.F11 ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

/-! ## The callee `ib_flags_at`, over an abstract SHAPE view -/

/-- What `ib_flags_at` reads of a SHAPE at `a` standing for `p`. -/
structure ShapeV where
  /-- the memory it reads -/
  cells : Ind.BlockShape → BitVec 64 → SepProp
  /-- the facts it needs of it -/
  ok : Ind.BlockShape → BitVec 64 → Prop
  /-- its access facts -/
  acc : Ind.BlockShape → BitVec 64 → Prop
  /-- the stack bytes it needs below its entry `rsp` -/
  need : Nat

/-- `ib_flags_at`'s ghost values. -/
structure FlArgs where
  p : Ind.BlockShape
  a : BitVec 64
  i : Nat
  lo : BitVec 64

variable [XHost]

def flagsAtKC (V : ShapeV) : Contract FlArgs where
  pre x t := V.cells x.p x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.rdi.toBitVec = x.a ∧ (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = x.i ∧
    V.ok x.p x.a ∧ x.lo.toNat + V.need ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := V.cells x.p x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  res x _ s := s.regs.rax.toBitVec.getLsbD 10 = (x.p.flagsAt x.i).isK
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := V.acc x.p x.a ∧ StackArea x.lo t.regs.rsp.toBitVec

/-! ## The contract of `ib_rec_k_expected` -/

/-- The ghost values: the block, the major, the SHAPE's address, the TMAJ's address and words, its CS entries'
words, the input memory `Q` with its two rests, the stack area's bottom. -/
structure RkArgs where
  p : Ind.BlockShape
  M : TargetMajor
  a : BitVec 64
  m : BitVec 64
  tm : List (BitVec 64)
  cs : List (BitVec 64)
  Q : SepProp
  Q1 : SepProp
  Q2 : SepProp
  lo : BitVec 64

/-- What this function reads of `Q`: the TMAJ and its CS entries. -/
abbrev RkArgs.mine (x : RkArgs) : SepProp := (x.m ↦₆₄ᵣ* x.tm) ∗ ((tmCtors x.tm) ↦₆₄ᵣ* x.cs) ∗ x.Q1

/-- The two splits of the input memory, each both ways. -/
def RkArgs.Splits (V : ShapeV) (x : RkArgs) : Prop :=
  (x.Q ⊢ x.mine) ∧ (x.mine ⊢ x.Q) ∧ (x.Q ⊢ V.cells x.p x.a ∗ x.Q2) ∧ (V.cells x.p x.a ∗ x.Q2 ⊢ x.Q)

/-- **The contract of `ib_rec_k_expected`** (System V, reservation 0): `rdi` the SHAPE of `p`, `rsi` the TMAJ of
`M` (`TMAJ_MEMBER`, `TMAJ_NCTORS`, `TMAJ_CTORS` and the entries' `CS_NF`); the call returns
`rax = recKExpected p M` as 0/1 with the memory as it was (the stack area's contents any), or gives up where
`ib_flags_at` does. -/
def rkC (V : ShapeV) : Contract RkArgs where
  pre x t := x.Q ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.rdi.toBitVec = x.a ∧ t.regs.rsi.toBitVec = x.m ∧ x.tm.length = tmWords ∧
    TmMember x.M x.tm ∧ TmNCtors x.M x.tm ∧ CsNF x.M x.cs ∧ V.ok x.p x.a ∧ x.Splits V ∧
    x.lo.toNat + 16 + V.need ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := x.Q ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (recKExpected x.p x.M).toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := V.acc x.p x.a ∧ RdOK x.m (8 * x.tm.length) ∧ RdOK (tmCtors x.tm) (8 * x.cs.length) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## The value -/

omit [XHost] in
theorem rk_none {p : Ind.BlockShape} {M : TargetMajor} (h : M.member = none) : recKExpected p M = false := by
  simp [recKExpected, h]

omit [XHost] in
theorem rk_len {p : Ind.BlockShape} {M : TargetMajor} (h : M.ctors.length ≠ 1) : recKExpected p M = false := by
  unfold recKExpected
  split
  · rename_i hc; rw [hc] at h; exact absurd rfl h
  · rfl

omit [XHost] in
theorem rk_one {p : Ind.BlockShape} {M : TargetMajor} {i : Nat} {c : CValH × Nat} (hm : M.member = some i)
    (hc : M.ctors = [c]) : recKExpected p M = ((p.flagsAt 0).isK && c.2 == 0) := by
  simp [recKExpected, hm, hc]

omit [XHost] in
theorem and1024_eq_zero (X : BitVec 32) : (X &&& 1024#32 = 0#32) ↔ X.getLsbD 10 = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.getLsbD 10) h
    simpa [BitVec.getLsbD_and] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi10 : i = 10
    · subst hi10; rw [h]; rfl
    · have : (1024#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (1024:Nat) = 2^10 from rfl, Nat.testBit_two_pow]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      rw [this, Bool.and_false]

omit [XHost] in
theorem getLsbD_setWidth10 (y : BitVec 64) : (BitVec.setWidth 32 y).getLsbD 10 = y.getLsbD 10 := by
  simp

/-! ## The proof -/

omit [XHost] in
/-- An entailment through a piece of the memory: take `A` out (the rest `G`), replace it by `B`. -/
theorem sw {P A B C G : SepProp} (h1 : P ⊢ A ∗ G) (h2 : A ⊢ B) (h3 : B ∗ G ⊢ C) : P ⊢ C :=
  entails_trans h1 (entails_trans (sepConj_mono_left h2) h3)

inductive RkCut | entry

def rkCuts (V : ShapeV) (x : RkArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts RkCut where
  lab | .entry => "ib_rec_k_expected"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rkC V).args x s ∧ (rkC V).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((x.mine ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- The return (`retq` at the entry's `rsp`), from any memory that holds the return cell, `Q`'s pieces and the
stack area. -/
theorem rk_ret {V : ShapeV} {x : RkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (recKExpected x.p x.M).toNat)
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((x.Q ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    (hm : st.dmem ⊨ P) :
    (rkC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [rkC, MachineData.noMem]
  rw [memRegion_zero]
  have h2 := Satisfies.mono hP hm
  xsep h2

set_option maxHeartbeats 4000000 in
theorem rk_entry {k : Nat} (hk : XInfixAt rkCode k) (V : ShapeV)
    (hfl : (flagsAtKC V).Meets 0 (Kraken.Labels.label! "ib_flags_at")) (x : RkArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (rkCuts V x R ra t).Region ((rkC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hlen, hmem', hnc, hcs, hok, ⟨hs1, hs2, hs3, hs4⟩, hlo⟩,
    ⟨hva, hrm, hrc, hsa⟩, hstk⟩ := hpre
  simp only [RkArgs.mine, tmCtors]
  simp only [tmCtors] at hrc
  simp only [RkArgs.mine, tmCtors] at hs1 hs2
  rw [← hsi]
  rw [← hsi] at hrm hs1 hs2
  simp only [tmWords] at hlen
  rw [← hsp]
  have hT := s.regs.rsp.toBitVec.isLt
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hsa (by omega)
  have hsN : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [TmMember, TmNCtors, lo32] at hmem' hnc
  xrun hk
  ·
    have hne := ‹(BitVec.setWidth 32 (x.tm.getD 2 0#64 >>> 0) == 4294967295#32) = false›
    have h1 := ‹BitVec.setWidth 32 (x.tm.getD 7 0#64 >>> 0) = 1#32›
    simp only [BitVec.ushiftRight_zero, beq_eq_false_iff_ne, ne_eq] at hne h1
    have hl1 : x.M.ctors.length = 1 := by rw [← hnc, h1]; rfl
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hl1
    obtain ⟨i, hmi⟩ : ∃ i, x.M.member = some i := by
      revert hmem'; cases x.M.member with
      | none => intro h; exact absurd h hne
      | some i => intro _; exact ⟨i, rfl⟩
    have hv := rk_one (p := x.p) hmi hc
    obtain ⟨hcsl, hcsf⟩ := hcs
    have hcs3 : x.cs.length = 3 := by rw [hcsl, hl1]
    have hnf : (BitVec.setWidth 32 (x.cs.getD 1 0#64)).toNat = c.2 := by
      have := hcsf 0 (by omega)
      simp only [lo32] at this
      rw [this]; simp [hc]
    xrun hk
    ·
      rw [split8 (r := s.regs.rsp.toBitVec) (by omega),
        split8 (r := s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      have hrdi : s.regs.rdi.toBitVec = x.a := hdi
      xcallHe hfl with (⟨x.p, x.a, 0, x.lo⟩ : FlArgs) (frame := F)
      case hd => decide
      case hmem =>
        simp only [flagsAtKC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
        refine sw (G := ?G1) ?sw1a (entails_trans hs2 hs3) ?sw1b
        case sw1a => xent
        case sw1b => xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
      case hdf => exact hdf
      case hargs =>
        simp only [flagsAtKC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hrdi, rfl, hok, ?_⟩
        show x.lo.toNat + V.need ≤ (s.regs.rsp.toBitVec - 8#64 - 8).toNat
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, hsN]; omega
      case hacc =>
        simp only [flagsAtKC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hva, ?_⟩
        have h16 := StackArea.below (n := 16) hsa (by omega)
        rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8 by bv_omega] at h16
        exact h16
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
        exact ⟨hr16.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hw16.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 hkept, any_of (by xent) hm'⟩))
      case hret =>
        intro s' hres
        simp only [flagsAtKC, afterCall, MachineData.noMem] at hres
        simp only [flagsAtKC]
        have hc0 : c.2 = 0 := by
          have h0 := ‹BitVec.setWidth 32 (x.cs.getD 1 0#64 >>> 0) = 0#32›
          rw [BitVec.ushiftRight_zero] at h0
          rw [← hnf, h0]; rfl
        have hsw : ∀ {P : SepProp}, (P ⊢ (V.cells x.p x.a ∗ x.Q2) ∗
            ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
              memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
              memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗ R))) →
            (P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              ((x.Q ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) := by
          intro P hP
          rw [← hsp, split8 (r := s.regs.rsp.toBitVec) (by omega),
            split8 (r := s.regs.rsp.toBitVec - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
            show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
          refine sw hP hs4 ?_
          xent
        xrun hk
        ·
          xend
          have hK : (x.p.flagsAt 0).isK = true := by
            have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec &&& 1024#32 == 0#32) = false›
            simp only [beq_eq_false_iff_ne, ne_eq, and1024_eq_zero, getLsbD_setWidth10, hres,
              Bool.not_eq_false] at h1
            exact h1
          have hv1 : recKExpected x.p x.M = true := by rw [hv, hK, hc0]; rfl
          refine rk_ret (V := V) (by rw [← hsp]) rfl hsaved hkept (by rw [hv1]; rfl) (hsw (by xent)) hm
        ·
          xend
          have hK : (x.p.flagsAt 0).isK = false := by
            have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec &&& 1024#32 = 0#32›
            rw [and1024_eq_zero, getLsbD_setWidth10, hres] at h1
            exact h1
          have hv1 : recKExpected x.p x.M = false := by rw [hv, hK]; rfl
          refine rk_ret (V := V) (by rw [← hsp]) rfl hsaved hkept (by rw [hv1]; rfl) (hsw (by xent)) hm
    ·
      xend
      have hf := ‹(BitVec.setWidth 32 (x.cs.getD 1 0#64 >>> 0) == 0#32) = false›
      simp only [BitVec.ushiftRight_zero, beq_eq_false_iff_ne, ne_eq] at hf
      have hv0 : recKExpected x.p x.M = false := by
        rw [hv]; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; right
        intro h0; apply hf; apply BitVec.eq_of_toNat_eq; rw [hnf, h0]; rfl
      refine rk_ret (V := V) (by rw [← hsp]) hdf hsaved hkept (by rw [hv0]; rfl) ?_ hm
      rw [← hsp]
      refine sw (G := ?G2) ?sw2a hs2 ?sw2b
      case sw2a => xent
      case sw2b => xent
  ·
    xend
    have h1 := ‹BitVec.setWidth 32 (x.tm.getD 2 0#64 >>> 0) = 4294967295#32›
    rw [BitVec.ushiftRight_zero] at h1
    have hn : x.M.member = none := by
      revert hmem'; cases x.M.member with
      | none => intro _; rfl
      | some i => intro h; exact absurd h1 h.1
    have hv0 := rk_none (p := x.p) hn
    refine rk_ret (V := V) (by rw [← hsp]) hdf hsaved hkept (by rw [hv0]; rfl) ?_ hm
    rw [← hsp]
    refine sw (G := ?G4) ?sw4a hs2 ?sw4b
    case sw4a => xent
    case sw4b => xent
  ·
    xend
    have h1 := ‹(BitVec.setWidth 32 (x.tm.getD 7 0#64 >>> 0) == 1#32) = false›
    simp only [BitVec.ushiftRight_zero, beq_eq_false_iff_ne, ne_eq] at h1
    have hl : x.M.ctors.length ≠ 1 := by
      intro he; apply h1; apply BitVec.eq_of_toNat_eq; rw [hnc, he]; rfl
    have hv0 := rk_len (p := x.p) hl
    refine rk_ret (V := V) (by rw [← hsp]) hdf hsaved hkept (by rw [hv0]; rfl) ?_ hm
    rw [← hsp]
    refine sw (G := ?G5) ?sw5a hs2 ?sw5b
    case sw5a => xent
    case sw5b => xent

/-- **`ib_rec_k_expected` meets `rkC V`**, relative to `ib_flags_at`'s K bit (`flagsAtKC V`), for every SHAPE
view `V`, on every host that holds the file's code, at every placement `k`. -/
theorem rk_meets_code {k : Nat} (hk : XInfixAt rkCode k) (V : ShapeV)
    (hfl : (flagsAtKC V).Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hs1 := hargs.2.2.2.2.2.2.2.1.1
  have hmem2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((x.mine ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    rw [memRegion_zero] at hmem
    refine Satisfies.mono ?e hmem
    simp only [rkC, MachineData.noMem]
    refine sw (G := ?G0) ?m0a hs1 ?m0b
    case m0a => xent
    case m0b => xent
  exact (rkCuts V x R ra t).runs_label (fun | .entry => rk_entry hk V hfl x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem2

/-- **`ib_rec_k_expected` meets its contract** (`rkC V`), at its place in the reader's reading of the pinned file
(it is the file's first function), relative to `ib_flags_at`'s K bit. -/
theorem ib_rec_k_expected_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11G4_1.fn.ib_rec_k_expected k) (V : ShapeV)
    (hfl : (flagsAtKC V).Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected") :=
  rk_meets_code (XInfixAt.append_left (a := rkCode) (code_split ▸ code_eq_text ▸ hk)) V hfl
end ConLecheX86.Prove.F11.RecK
