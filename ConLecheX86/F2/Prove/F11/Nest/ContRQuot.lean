import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.Nest.LendDrop
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## Two helpers (no `XHost`, no tier) -/

/-- **A give-up's memory**: anything at all, plus the caller's frame picked out of what the block holds.  A local
copy of `end_any`, which this file's import closure does not reach. -/
theorem end_anyQ {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A 32-bit load of cell `j` of a list of 32-bit cells (the H area). -/
theorem rd_w32 {Q F : SepProp} {a : BitVec 64} {vs : List (BitVec 32)}
    (h : Q ⊢ (ConLecheX86.Prove.Store.pointsToWords32 a vs) ∗ F) (j : Nat)
    (hj : j < vs.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W32 (vs.getD j 0#32) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words32_cell a vs j hj, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- A 32-bit load of unit `j` of the arena's u32 list (`X86WP.Heap`'s `↦₃₂*`, as `StoreCells2` has it). -/
theorem rd_unitQ {Q F : SepProp} {a : BitVec 64} {us : List (BitVec 32)}
    (h : Q ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (j : Nat) (hj : j < us.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W32 (us.getD j 0#32) := by
  subst haddr
  rw [X86WP.Heap.WordList.words32_cell a us j hj, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- `a + idx * 4` is `a + 4 n` when `idx` holds `n`. -/
theorem ix_addr4q (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  lia

/-! ## The two facts about `Quot` the region stands on -/

def QuotSlotF2 (V : ConLecheX86.F2.Prove.F7.KView) : Prop :=
  ∀ fe st hs, V.hOK fe st hs → hs.length = 4096 ∧
    st.decodeN (ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.hslotN hs 11) = some ConLeche.quotName

def PinQuotHitF2 (T : ConLecheX86.F2.Prove.F11.TierI) : Prop :=
  ∀ (s : RState) (q : Handle), s.store.WF2 → s.store.decodeN q = some ConLeche.quotName →
    @pinQuotF2 RState T.I s = .ok (q, s)

/-! ## The region -/

variable (T : TierI)

variable [XHost]

/-- **The memory of a body cut, in the form the stepper leaves alone**: `BodyMem` with the zero-length region
and the empty `extra` gone, the slots spelled out, and the state base `S` and the frame base `F` left free so
that they can be written as the registers hold them.  A memory fact the proof states by hand (`rd_word_low`)
must carry EXACTLY the assertion the goal carries, because `xstep` matches it with `assumptionCore` after its
own normalisation; this is that assertion. -/
def QMem (_nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (S F : BitVec 64) (extra : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V S x.B g.xi ∗ KnotWords S x.lim g.φi false ∗ IbRoom S x.rb g.rti x.rl ∗ Lent T x g.A ∗
      ((F ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗ ((F + 8#64) ↦₆₄ x.a.P) ∗ ((F + 16#64) ↦₆₄ BitVec.ofNat 64 x.a.kb) ∗
        ((F + 24#64) ↦₆₄ BitVec.ofNat 64 x.a.hd) ∗ ((F + 32#64) ↦₆₄ g.A) ∗
        ((F + 40#64) ↦₆₄ BitVec.ofNat 64 x.a.args.length) ∗ ((F + 48#64) ↦₆₄ BitVec.ofNat 64 g.nPc) ∗
        ((F + 56#64) ↦₆₄ BitVec.ofNat 64 (hpOf T x))) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ extra ∗ Saved t ∗
        memRegion x.lo (F.toNat - x.lo.toNat)) ∗ R)

/-- the cut's `extra` factor - the spent room - travels through the quot cut as a
parameter in `BodyMem`'s own slot; nothing of the region reads it, and it may not be dropped because
`ncSig.out` is `nsOutR` and the return hands the span back. -/
theorem bodyMem_q (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (extra : SepProp) :
    BodyMem T nd x t ra R g extra = QMem T nd x t ra R g x.S (t.regs.rsp.toBitVec - 104#64) extra := by
  simp only [BodyMem, QMem, Slots, memRegion_zero, emp_sepConj]

set_option maxHeartbeats 2000000 in
/-- `ib_nest_cont__quot`: the head's name against the H slot `BI_N_QUOT` (`pinQuot`); equal rejects. -/
theorem r_quot {k : Nat} (hk : XInfixAt contCode k) (nd : Nat) (hnd : 112 ≤ nd)
    (hq : QuotSlotF2 T.V) (hpq : PinQuotHitF2 T)
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.quot g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, hmid, hany, hfix⟩ := hpre
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hregs : (ncSig nd).regs x.σ x.a t := hfix.regs
  have hrep : KRep T.V x.fe g.xi g.σi := hmid.rep
  have hwf : g.σi.store.WF := hrep.1.wf
  have hv : g.σi.store.viewE? x.a.hd = some (.const x.a.n x.a.us) :=
    hmid.ext.viewE? hregs.2.2.2.2.2.2.1
  have hlive : LiveE g.σi.store x.a.hd := by
    show (g.σi.store.viewE? x.a.hd).isSome = true
    rw [hv]; rfl
  have hspan : @LE.le Nat _ (x.a.hd + 3) g.xi.img.us.length :=
    ConLecheX86.F2.Prove.F7.viewE_span hrep.1 hv
  have hhd32 : @LT.lt Nat _ x.a.hd (2 ^ 32) := hlive.lt32 hwf
  have hhs : g.xi.hs.length = 4096 := (hq x.fe g.σi.store g.xi.hs hrep.2.2.2.1).1
  have hqn : g.σi.store.decodeN (G4T.IbTargetMajorOf.hslotN g.xi.hs 11) = some ConLeche.quotName :=
    (hq x.fe g.σi.store g.xi.hs hrep.2.2.2.1).2
  have hacc : KAcc T.V x.S x.B g.xi := hmid.acc
  have hBw : RdOK x.B (4 * g.xi.img.us.length) := hacc.1.2.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8236#64) 4 := by
    rw [h14']
    have h := hacc.2.2.2.1.sub 44 4 (by lia)
    rwa [show x.S + 8192#64 + BitVec.ofNat 64 44 = x.S + 8236#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have hroom : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by have := hfix.need; lia
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 112) hroom
  have hFr : RdOK s.regs.rbp.toBitVec 112 := by rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hslot : RdOK (s.regs.rbp.toBitVec + 24#64) 8 := hFr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have ad : s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 8#64 =
      x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2)) := by
    rw [h15', ix_addr4q x.B _ x.a.hd (by have := hhd32; simp only [BitVec.toNat_ofNat]; lia),
      BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := hhd32
    have := hspan
    lia
  have hAr : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 8#64) 4 := by
    rw [ad]; exact hBw.sub _ _ (by have := hspan; lia)
  have hQ : QMem T nd x t ra R g s.regs.r14.toBitVec s.regs.rbp.toBitVec (Spent T x x.rt g.rti) ⊢
      (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) ∗ ?F := by
    simp only [QMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xent
  have ad2 : s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 8#64) =
      x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2)) := by rw [← BitVec.add_assoc]; exact ad
  have hAr2 : RdOK (s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 8#64)) 4 := by
    rw [ad2]; exact hBw.sub _ _ (by lia)
  have r1 := rd_unitQ hQ (x.a.hd + 2) (by lia)
    (addr := s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 8#64) ad
  have r2 := rd_unitQ hQ (x.a.hd + 2) (by lia)
    (addr := s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 8#64)) ad2
  have adH : s.regs.r14.toBitVec + 8236#64 = (s.regs.r14.toBitVec + 8192#64) + BitVec.ofNat 64 (4 * 11) := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hH : QMem T nd x t ra R g s.regs.r14.toBitVec s.regs.rbp.toBitVec (Spent T x x.rt g.rti) ⊢
      (ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) g.xi.hs) ∗ ?FH := by
    simp only [QMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xent
  have r3 := rd_w32 hH 11 (by lia) (addr := s.regs.r14.toBitVec + 8236#64) adH
  rw [bodyMem_q T nd x t ra R g (Spent T x x.rt g.rti), ← h14', ← hbp]
  simp only [QMem] at r1 r2 r3 ⊢
  xnorm_at r1
  xnorm_at r2
  xnorm_at hAr
  xnorm_at hAr2
  xnorm_at r3
  xstep 2
  refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp r1 hAr)) X86WP.WrM.reg32 ?_
  xnorm
  refine X86WP.wpS_cmp X86WP.RdM.reg32
    (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_disp r3 hHr)) ?hrest
  xnorm
  xrun hk
  ·
    xend
    refine Or.inr ⟨⟨GiveUp.reject, h14, h15, ?_, hkept⟩, end_anyQ hm (by xent)⟩
    first
      | rfl
      | exact hdf
  ·
    have hpin : @pinQuotF2 RState T.I g.σi = .ok (G4T.IbTargetMajorOf.hslotN g.xi.hs 11, g.σi) :=
      hpq g.σi _ hrep.1.wf2 hqn
    obtain ⟨-, hfields, -, -, -⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 hv
    have hn32 : @LT.lt Nat _ x.a.n (2 ^ 32) := by
      have h1 : @LT.lt Nat _ x.a.n x.a.hd :=
        hwf.kids_lt (node_of_viewE hv) x.a.n (by simp [Node.kids])
      lia
    have hus32 : @LT.lt Nat _ x.a.us (2 ^ 32) := by
      have h1 : @LT.lt Nat _ x.a.us x.a.hd :=
        hwf.kids_lt (node_of_viewE hv) x.a.us (by simp [Node.kids])
      lia
    obtain ⟨hu2, -⟩ := ConLecheX86.Prove.Store.u64At_pack hfields hn32 hus32
    have hword : x.a.n = G4T.IbTargetMajorOf.hslotN g.xi.hs 11 →
        g.xi.img.us.getD (x.a.hd + 2) 0#32 = g.xi.hs.getD 11 0#32 := by
      intro hEq
      apply BitVec.eq_of_toNat_eq
      rw [show (0#32 : BitVec 32) = 0 from rfl, hu2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32]
      exact hEq
    have hne : (x.a.n == G4T.IbTargetMajorOf.hslotN g.xi.hs 11) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hbr : (g.xi.img.us.getD (x.a.hd + 2) 0#32 == g.xi.hs.getD 11 0#32) = false := by assumption
      rw [beq_eq_false_iff_ne] at hbr
      exact hbr (hword hEq)
    xcut (.pc g 0)
    · refine ⟨⟨hsp, hbp, hbx, h14, h15, (by first | rfl | exact hdf), hkept⟩, ?_, hmid,
        ⟨⟨Nat.zero_le _, ?_⟩, ⟨hany, ⟨_, hpin, hne⟩⟩⟩, hfix⟩
      · first
          | rfl
          | (show (0#64 : BitVec 64).toNat = 0; rfl)
          | simp
      · show ([] : List Handle).allM (pcStep T (hpOf T x)) g.σi = .ok (true, g.σi)
        rfl
    · rw [bodyMem_q T nd x t ra R g (Spent T x x.rt g.rti), ← h14', ← hbp]
      simp only [QMem]
      xsep hm
    · have := hmid.nPc32
      lia

end ConLecheX86.F2.Prove.F11.Nest.Cont
