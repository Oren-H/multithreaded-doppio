import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RMcCc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RMcCc

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open_if_ns ConLecheX86.Prove.F11.G4T.MinorSlot
open_if_ns ConLecheX86.F2.Prove.F11.G4T.MinorSlot

variable (T : TierI)

/-- The count word `CCTL_N` (offset 0, u64) of each CCTL at the addresses `as`: the length of its list. -/
def cctlNs : List (BitVec 64) → List (List ClassCtor) → SepProp
  | c :: cs, xs :: xss => (c ↦₆₄ BitVec.ofNat 64 xs.length) ∗ cctlNs cs xss
  | _, _ => emp

def gFc (a : IArgs T GA) (g : G T) : G T :=
  { g with j := 0, ftc := [], w := g.w.set 7 g.rt, rt := g.rt + BitVec.ofNat 64 (round8 (4 * nCls T a)) }

variable [XHost]

structure Laws (P : Ph T) (a : IArgs T GA) : Prop where
  /-- r_mc [74-76] (back to `mc`): a round of the minor count changes only the counter. -/
  made_mc_step : ∀ g : G T, P.made .mc a g ⊢ P.made .mc a { g with j := g.j + 1 }
  /-- r_mc [70] -> [77-79] (to `cc`, c = 0): nothing written. -/
  made_mc_cc : ∀ g : G T, P.made .mc a g ⊢ P.made .cc a { g with j := 0 }
  /-- r_cc [84-86] (back to `cc`): a round of the constructor count changes only the counter. -/
  made_cc_step : ∀ g : G T, P.made .cc a g ⊢ P.made .cc a { g with j := g.j + 1 }
  /-- r_cc [82] (`movq 0(%r12), %rdx`) and [83] (`addq 0(%rdx), %rcx`): the records made by `cc` hold the CTORS
  array at slot 6 (one CCTL address per class) and each CCTL's `CCTL_N`, with their access facts. -/
  made_cc : ∀ g : G T, Prog T a .cc g → ∃ Q : List (BitVec 64) → SepProp,
    P.made .cc a g = ∃∗ as : List (BitVec 64),
      ⌜as.length = g.ctors.length ∧ RdOK (g.w.getD 6 0#64) (8 * as.length) ∧ ∀ c ∈ as, RdOK c 8⌝ ∗
        ((g.w.getD 6 0#64) ↦₆₄* as) ∗ cctlNs as g.ctors ∗ Q as
  /-- r_cc [91-92]: `ib_alloc`'s `round8 (4 nCls)` bytes at the old top (contents any) become formerTysC; at the
  facts the region has there: the entry's (`EntOK`), the cut's (`Prog`, `CcGhost`, the counter at its bound, the
  counts equal [87]), the room before the call (`a.rt ≤ g.rt`, `IbRoomOK`), `ib_alloc`'s post (`4 nCls` bytes
  fit), the new top without wrap and the room after the call. -/
  made_cc_fc : ∀ g : G T, EntOK T P a → Prog T a .cc g → CcGhost T a g → g.w.length = 11 → g.j = nCls T a →
    (a.a.rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum →
    a.rt.toNat ≤ g.rt.toNat → IbRoomOK a.rb g.rt a.rl → 4 * nCls T a ≤ a.rl.toNat - g.rt.toNat →
    (gFc T a g).rt.toNat = g.rt.toNat + round8 (4 * nCls T a) → IbRoomOK a.rb (gFc T a g).rt a.rl →
    P.made .cc a g ∗ memRegion g.rt (round8 (4 * nCls T a)) ⊢ P.made .fc a (gFc T a g)
  /-- r_mc [71] (`cmpl $1, 0(%r12)`, `CSL_KIND` of slot j), [79], [89] (`RD_NCLS`): RD's view
  in the argument records, its access facts, the counts fit their u32 cells. -/
  xcells : EntOK T P a → ∃ (RC : BitVec 64) (Ps : List (BitVec 64)) (X : SepProp),
    P.sig.xcells a.a = RdRO a.a.rdA a.a.rd (nCls T a) a.a.slotsA RC Ps ∗ X ∧ RdFits a.a.rd Ps ∧
      nCls T a < 2 ^ 32 ∧ RdOK a.a.rdA 8 ∧ RdOK a.a.slotsA (24 * nSlots T a)
  /-- r_mc [78], r_cc [92] (the frame's slots), r_cc [91] (`ib_alloc`'s return cell at `rsp0 - 128`). -/
  need : 128 ≤ P.sig.need

/-! ## Picks -/

omit [XHost] in
theorem addr24 (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- The `CSL_KIND` cell of slot `j` of a SLOT array, and the rest. -/
theorem slotArrRO_kind : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)) (A : BitVec 64) (j : Nat)
    (_hj : j < sls.length) (_hP : Ps.length = sls.length),
    ∃ F : SepProp, slotArrRO A sls Ps = ((A + BitVec.ofNat 64 (24 * j)) ↦₃₂ᵣ slotKind sls[j]) ∗ F
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, hP => absurd hP (by simp)
  | sl :: sls, P :: Ps, A, 0, _, _ => by
    cases sl with
    | motive k =>
      exact ⟨_, by simp only [slotArrRO, slotCellsRO, SlotCellsRO, slotKind, List.getElem_cons_zero,
        Nat.mul_zero, BitVec.add_zero, sepConj_assoc]; rfl⟩
    | minor c cn ihs =>
      exact ⟨_, by simp only [slotArrRO, slotCellsRO, SlotCellsRO, slotKind, List.getElem_cons_zero,
        Nat.mul_zero, BitVec.add_zero, sepConj_assoc]; rfl⟩
  | sl :: sls, P :: Ps, A, j + 1, hj, hP => by
    obtain ⟨F, hF⟩ := slotArrRO_kind sls Ps (A + 24#64) j (by simp at hj; lia) (by simp at hP; lia)
    refine ⟨slotCellsRO A sl P ∗ F, ?_⟩
    simp only [slotArrRO, List.getElem_cons_succ]
    rw [hF, addr24, sepConj_left_comm]

omit [XHost] in
/-- The `CCTL_N` cell of CCTL `c`, and the rest. -/
theorem cctlNs_at : ∀ (as : List (BitVec 64)) (xss : List (List ClassCtor)) (c : Nat)
    (_hc : c < as.length) (_hl : as.length = xss.length),
    ∃ F : SepProp, cctlNs as xss = (as.getD c 0#64 ↦₆₄ BitVec.ofNat 64 (xss.getD c []).length) ∗ F
  | [], _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hl => absurd hl (by simp)
  | a :: as, xs :: xss, 0, _, _ => ⟨cctlNs as xss, rfl⟩
  | a :: as, xs :: xss, c + 1, hc, hl => by
    obtain ⟨F, hF⟩ := cctlNs_at as xss c (by simp at hc; lia) (by simp at hl; lia)
    refine ⟨(a ↦₆₄ BitVec.ofNat 64 xs.length) ∗ F, ?_⟩
    simp only [cctlNs, List.getD_cons_succ]
    rw [hF, sepConj_left_comm]

omit [XHost] in
/-- The minor count after slot `j`: one more exactly when its `CSL_KIND` is 1. -/
theorem minors_succ (sls : List ClassSlot) (j : Nat) (hj : j < sls.length) :
    ((sls.take (j + 1)).filter ClassSlot.isMinor).length =
      ((sls.take j).filter ClassSlot.isMinor).length + (if slotKind sls[j] = 1#32 then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filter_append, List.length_append]
  congr 1
  cases sls[j] <;> simp [List.filter, ClassSlot.isMinor, slotKind]

omit [XHost] in
/-- The constructor count after class `c`. -/
theorem ctors_succ (xss : List (List ClassCtor)) (c : Nat) (hc : c < xss.length) :
    ((xss.take (c + 1)).map List.length).sum = ((xss.take c).map List.length).sum + (xss.getD c []).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hc, List.map_append, List.sum_append,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  simp

omit [XHost] in
/-- **The memory of a cut, with the records made changed** (`Mem` reads `g` only through `w`, `x`, `φ`, `rt` and
`made`). -/
theorem Mem_mono {P : Ph T} {a : IArgs T GA} {R : SepProp} {ra : Int64} {t : MachineData} {k k' : K}
    {s : MachineData} {g g' : G T} (hw : g'.w = g.w) (hx : g'.x = g.x) (hφ : g'.φ = g.φ) (hrt : g'.rt = g.rt)
    (h : P.made k a g ⊢ P.made k' a g') : Mem T P a R ra t k s g ⊢ Mem T P a R ra t k' s g' := by
  unfold Mem
  rw [hw, hx, hφ, hrt]
  iterate 10 apply sepConj_mono_right
  exact sepConj_mono_left h

def MemW (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData) (w : List (BitVec 64))
    (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (M0 : SepProp) : SepProp :=
  ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* w) ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗ P.sig.xcells a.a ∗
    M0 ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

omit [XHost] in
theorem Mem_eq (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (k : K) (s : MachineData)
    (g : G T) : Mem T P a R ra t k s g = MemW T P a R ra t s g.w g.x g.φ g.rt (P.made k a g) := rfl

omit [XHost] in
theorem MemW_mono {P : Ph T} {a : IArgs T GA} {R : SepProp} {ra : Int64} {t s : MachineData}
    {w : List (BitVec 64)} {x : KImg T.V} {φ : Nat} {rt : BitVec 64} {M0 M1 : SepProp} (h : M0 ⊢ M1) :
    MemW T P a R ra t s w x φ rt M0 ⊢ MemW T P a R ra t s w x φ rt M1 := by
  unfold MemW
  iterate 10 apply sepConj_mono_right
  exact sepConj_mono_left h

omit [XHost] in
theorem MemW_exists {α : Type} (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData)
    (w : List (BitVec 64)) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (B : α → SepProp) :
    MemW T P a R ra t s w x φ rt (∃∗ y, B y) = ∃∗ y, MemW T P a R ra t s w x φ rt (B y) := by
  unfold MemW
  simp only [sepExists_sepConj, sepConj_sepExists]

omit [XHost] in
theorem MemW_pure (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData)
    (w : List (BitVec 64)) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (ψ : Prop) (B : SepProp) :
    MemW T P a R ra t s w x φ rt (⌜ψ⌝ ∗ B) = ⌜ψ⌝ ∗ MemW T P a R ra t s w x φ rt B := by
  unfold MemW
  rw [sepConj_assoc]
  simp only [sepConj_pure_left_comm]

theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {B : α → SepProp} (h : ∀ y, wpS p Q E s (Satisfies (B y))) :
    wpS p Q E s (Satisfies (∃∗ y, B y)) := by
  intro m ⟨hh, ⟨y, hy⟩, hk⟩
  exact h y m ⟨hh, hy, hk⟩

theorem wpS_pure_front' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {ψ : Prop} {B : SepProp} (h : ψ → wpS p Q E s (Satisfies B)) : wpS p Q E s (Satisfies (⌜ψ⌝ ∗ B)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hψ, hp⟩, hk⟩ := hm
  exact h hψ m ⟨hh, hp, hk⟩

omit [XHost] in
theorem sat_sepExists_intro {α : Type} {B : α → SepProp} {m : DataMem} (y : α) (h : m ⊨ B y) :
    m ⊨ ∃∗ z, B z :=
  Satisfies.mono (sepExists_intro y) h

omit [XHost] in
theorem sat_pure_intro {ψ : Prop} {B : SepProp} {m : DataMem} (hψ : ψ) (h : m ⊨ B) : m ⊨ ⌜ψ⌝ ∗ B := by
  rw [pure_sepConj]
  obtain ⟨hh, hp, hk⟩ := h
  exact ⟨hh, ⟨hψ, hp⟩, hk⟩

/-! ## The region `mc` -/

set_option maxHeartbeats 4000000 in
theorem r_mc {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (L : Laws T P a) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.mc g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hj, hr12, hr13, hrax, hgh⟩, hprog⟩ := hpre
  have hent : EntOK T P a := ⟨s0, hargs, hacc⟩
  obtain ⟨RC, Ps, X, hx, hfits, hncls, hrdok, hslok⟩ := L.xcells hent
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + P.sig.need ≤ s0.regs.rsp.toBitVec.toNat := hneed
  rw [hs0] at hneed' harea
  have hN := L.need
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 128) (by lia)
  have e8 : t.regs.rsp.toBitVec - 128#64 = s.regs.rsp.toBitVec - 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8] at hsr hsw
  have e8' : s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : RdOK s.regs.rsp.toBitVec 128 := by have := hsr.sub 8 128 (by lia); rwa [e8'] at this
  have hfw : WrOK s.regs.rsp.toBitVec 128 := by have := hsw.sub 8 128 (by lia); rwa [e8'] at this
  clear hmem
  have hrbp8 : RdOK s.regs.rbp.toBitVec 8 := by rw [hrbp]; exact hrdok
  rcases Nat.lt_or_ge g.j (nSlots T a) with hlt | hge
  ·
    obtain ⟨F, hF⟩ := slotArrRO_kind a.a.rd.slots Ps a.a.slotsA g.j hlt hfits.1
    have hkr : RdOK s.regs.r12.toBitVec 4 := by
      rw [hr12]; exact hslok.sub (24 * g.j) 4 (by unfold nSlots at hlt ⊢; lia)
    have hpos : s.regs.r13.toBitVec ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this
      unfold nSlots at hr13 hlt; lia
    delta Mem
    rw [hx]
    simp only [RdRO, RdCellsRO]
    rw [hF, ← hr12]
    xrun hk
    all_goals try (exfalso; exact hpos ‹s.regs.r13.toBitVec = 0#64›)
    all_goals
      have hlen : a.a.rd.slots.length < 2 ^ 32 := hfits.2.1
      have hfl : ((a.a.rd.slots.take g.j).filter ClassSlot.isMinor).length ≤ g.j :=
        Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; lia)
      have hr13v := s.regs.r13.toBitVec.isLt
      xcut (.mc { g with j := g.j + 1 })
      case pre =>
        refine ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
          hw3, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨?_, ?_, ?_, ?_, hgh⟩, Prog.mc_step T a g _ rfl rfl rfl hprog⟩
        · show g.j + 1 ≤ nSlots T a; lia
        · show s.regs.r12.toBitVec + 24#64 = a.a.slotsA + BitVec.ofNat 64 (24 * (g.j + 1))
          rw [hr12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show (s.regs.r13.toBitVec - 1#64).toNat = nSlots T a - (g.j + 1)
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; unfold nSlots at hr13 hlt ⊢; lia
        · first
          | (have h1 := ‹slotKind a.a.rd.slots[g.j] = 1#32›
             show (s.regs.rax.toBitVec + 1#64).toNat = ((a.a.rd.slots.take (g.j + 1)).filter ClassSlot.isMinor).length
             rw [minors_succ _ _ hlt]
             simp only [h1, ↓reduceIte]
             rw [BitVec.toNat_add, hrax]
             simp only [BitVec.toNat_ofNat]; unfold nSlots at hlt; lia)
          | (have hne := beq_eq_false_iff_ne.1 ‹(slotKind a.a.rd.slots[g.j] == 1#32) = false›
             show s.regs.rax.toBitVec.toNat = ((a.a.rd.slots.take (g.j + 1)).filter ClassSlot.isMinor).length
             rw [minors_succ _ _ hlt]
             simp only [hne, ↓reduceIte, Nat.add_zero]
             exact hrax)
      case mem =>
        refine Satisfies.mono (Mem_mono T (g := g) rfl rfl rfl rfl (L.made_mc_step g)) ?_
        delta Mem
        dsimp only
        rw [hx]
        simp only [RdRO, RdCellsRO]
        rw [hF, ← hr12]
        xsep hm
      case meas =>
        show rank K.mc * B + (nSlots T a - (g.j + 1)) < rank K.mc * B + (nSlots T a - g.j); lia
  ·
    have hjn : g.j = nSlots T a := by lia
    have hz : s.regs.r13.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hr13]; simp only [BitVec.toNat_ofNat]; lia
    delta Mem
    rw [hx]
    simp only [RdRO, RdCellsRO]
    rw [← hrbp]
    xrun hk
    all_goals try (exfalso; have h := ‹(s.regs.r13.toBitVec == 0#64) = false›; rw [hz] at h; simp at h)
    xcut (.cc { g with j := 0 })
    case pre =>
      refine ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
        hw3, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, hgh⟩,
        Prog.mc_cc T a g _ rfl rfl rfl hprog⟩
      · show g.w.getD 6 0#64 = g.w.getD 6 0#64 + BitVec.ofNat 64 (8 * 0); simp
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (nCls T a))).toNat = nCls T a - 0
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hncls, Nat.mod_eq_of_lt (by lia)]; rfl
      · show (0#64).toNat = ((g.ctors.take 0).map List.length).sum % 2 ^ 64; simp
      · show s.regs.rax.toBitVec.toNat = (a.a.rd.slots.filter ClassSlot.isMinor).length
        rw [hrax, hjn, nSlots, List.take_length]
    case mem =>
      refine Satisfies.mono (Mem_mono T (g := g) rfl rfl rfl rfl (L.made_mc_cc g)) ?_
      delta Mem
      dsimp only
      rw [hx]
      simp only [RdRO, RdCellsRO]
      rw [← hrbp]
      xsep hm
    case meas =>
      show rank K.cc * B + (nCls T a - 0) < rank K.mc * B + (nSlots T a - g.j)
      simp only [rank, B]; lia

/-! ## The region `cc` -/

set_option maxHeartbeats 4000000 in
theorem r_cc {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (L : Laws T P a) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.cc g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hj, hr12, hr13, hrcx, hrax, hgh⟩, hprog⟩ := hpre
  have hent : EntOK T P a := ⟨s0, hargs, hacc⟩
  obtain ⟨hcl, hsum, hms2, hlm, hlc, hpl⟩ := id hgh
  obtain ⟨Q, hQ⟩ := L.made_cc g hprog
  obtain ⟨RC, Ps, X, hx, hfits, hncls, hrdok, hslok⟩ := L.xcells hent
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, hracc, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + P.sig.need ≤ s0.regs.rsp.toBitVec.toNat := hneed
  rw [hs0] at hneed' harea
  have hN := L.need
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 128) (by lia)
  have e8 : t.regs.rsp.toBitVec - 128#64 = s.regs.rsp.toBitVec - 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e8] at hsr hsw
  have e8' : s.regs.rsp.toBitVec - 8#64 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : RdOK s.regs.rsp.toBitVec 128 := by have := hsr.sub 8 128 (by lia); rwa [e8'] at this
  have hfw : WrOK s.regs.rsp.toBitVec 128 := by have := hsw.sub 8 128 (by lia); rwa [e8'] at this
  have hrbp8 : RdOK s.regs.rbp.toBitVec 8 := by rw [hrbp]; exact hrdok
  clear hmem
  rw [Mem_eq, hQ, MemW_exists]
  apply wpS_sepExists
  intro as
  rw [MemW_pure]
  apply wpS_pure_front'
  intro ⟨hasl, hAok, hcok⟩
  rcases Nat.lt_or_ge g.j (nCls T a) with hlt | hge
  ·
    have hjas : g.j < as.length := by rw [hasl, hcl]; exact hlt
    obtain ⟨F, hF⟩ := cctlNs_at as g.ctors g.j hjas (by rw [hasl])
    have hpos : s.regs.r13.toBitVec ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; lia
    have hr12r : RdOK s.regs.r12.toBitVec 8 := by
      rw [hr12]; exact hAok.sub (8 * g.j) 8 (by lia)
    have hcr : RdOK (as.getD g.j 0#64) 8 := by
      apply hcok; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjas]; exact List.getElem_mem hjas
    unfold MemW
    rw [words_cell _ as g.j hjas, hF, ← hr12]
    xrun hk
    all_goals try (exfalso; exact hpos ‹s.regs.r13.toBitVec = 0#64›)
    have hr13v := s.regs.r13.toBitVec.isLt
    xcut (.cc { g with j := g.j + 1 })
    case pre =>
      refine ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
        hw3, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨?_, ?_, ?_, ?_, hrax, hgh⟩, Prog.cc_step T a g _ rfl rfl rfl hprog⟩
      · show g.j + 1 ≤ nCls T a; lia
      · show s.regs.r12.toBitVec + 8#64 = g.w.getD 6 0#64 + BitVec.ofNat 64 (8 * (g.j + 1))
        rw [hr12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show (s.regs.r13.toBitVec - 1#64).toNat = nCls T a - (g.j + 1)
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
      · show (BitVec.ofNat 64 (g.ctors.getD g.j []).length + s.regs.rcx.toBitVec).toNat =
          ((g.ctors.take (g.j + 1)).map List.length).sum % 2 ^ 64
        rw [ctors_succ _ _ (by lia), BitVec.toNat_add, BitVec.toNat_ofNat, hrcx]
        lia
    case mem =>
      refine Satisfies.mono (Mem_mono T (g := g) rfl rfl rfl rfl (L.made_cc_step g)) ?_
      rw [Mem_eq, hQ, MemW_exists]
      apply sat_sepExists_intro as
      rw [MemW_pure]
      apply sat_pure_intro ⟨hasl, hAok, hcok⟩
      unfold MemW
      dsimp only
      rw [words_cell _ as g.j hjas, hF, ← hr12]
      xsep hm
    case meas =>
      show rank K.cc * B + (nCls T a - (g.j + 1)) < rank K.cc * B + (nCls T a - g.j); lia
  ·
    have hjn : g.j = nCls T a := by lia
    have hz : s.regs.r13.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hr13]; simp only [BitVec.toNat_ofNat]; lia
    have htn : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 120 := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := s.regs.rsp.toBitVec.isLt
      lia
    have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    unfold MemW
    rw [hx]
    simp only [RdRO, RdCellsRO]
    rw [← hrbp, memRegion_split_below (n := 8) hlo8]
    xrun hk
    all_goals try (exfalso; have h := ‹(s.regs.r13.toBitVec == 0#64) = false›; rw [hz] at h; simp at h)
    case ht =>
      xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T (sig := P.sig) (m := model T) ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept ?_
      simp only [← sepConj_assoc] at hm
      exact any_frame hm
    have heqc : s.regs.rax.toBitVec = s.regs.rcx.toBitVec := ‹_›
    have hrdi4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (nCls T a)) <<< 2).toNat = 4 * nCls T a := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hncls,
        Nat.mod_eq_of_lt (by lia), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]
      lia
    xcallHe ha with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, h14, hS]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs => exact hroom
    case hacc =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, hS]
      obtain ⟨h1, h2, h3, h4⟩ := hracc
      refine ⟨h1, h2, h3, h4.within ?_⟩
      have := hroom.le2
      rw [BitVec.toNat_sub]
      have := a.rt.isLt; have := g.rt.isLt; lia
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> simp
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · simp only [callEntry, Reg64s.set64]; exact h14
      · simp only [callEntry, Reg64s.set64]; exact h15
      · simp only [← sepConj_assoc] at hm'
        exact any_frame hm'
    case hret =>
      intro s' hres
      simp only [ibAllocC, afterCall, MachineData.noMem] at hres
      obtain ⟨hrax', hrdi'⟩ := hres
      simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc,
        sepConj_pure_left_comm]
      apply wpS_pure_front'
      intro ⟨hle, _⟩
      rw [hrdi4] at hle ⊢
      rw [memRegion_zero, h14, hS]
      xrun hk
      have hal8 := hroom.al_top
      have hal8' := hroom.al_lim
      have hle2 := hroom.le2
      have hrtv := g.rt.isLt
      have hrlv := a.rl.isLt
      have hnew : (g.rt + BitVec.ofNat 64 (round8 (4 * nCls T a))).toNat = g.rt.toNat + round8 (4 * nCls T a) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold round8; lia
      have heq : (a.a.rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum := by
        have h1 := congrArg BitVec.toNat heqc
        rw [hrax, hrcx, hjn, ← hcl, List.take_length, Nat.mod_eq_of_lt hsum] at h1
        exact h1
      have hroom' : IbRoomOK a.rb (g.rt + BitVec.ofNat 64 (round8 (4 * nCls T a))) a.rl := by
        have := hroom.le1
        refine ⟨?_, ?_, ?_, hal8'⟩ <;> rw [hnew] <;> unfold round8 <;> lia
      xcut (.fc (gFc T a g))
      case pre =>
        refine ⟨⟨htsp, hrbx, hrbp, rfl, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, ?_, ?_, ?_, ?_, ?_,
          hrep, hgeo, hka, hext, hφ, hext_pk, ?_, hroom'⟩, ⟨Nat.zero_le _, rfl, rfl, hcl, hpl, ?_, hlm, hlc⟩,
          (⟨(show CtorsDone T a g.ms2 g.ctors g.σ from hprog) heq, hms2⟩ :
            FcDone T a g.ms2 g.ctors [] 0 g.σ ∧ g.ms2.length = a.a.ms.length)⟩
        · show (g.w.set 7 g.rt).length = 11; rw [List.length_set, hwl]
        · show ((g.w.set 7 g.rt).getD 0 0#64).toNat = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD]; exact hw0
        · show (g.w.set 7 g.rt).getD 1 0#64 = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD]; exact hw1
        · show (g.w.set 7 g.rt).getD 2 0#64 = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD]; exact hw2
        · show (g.w.set 7 g.rt).getD 3 0#64 = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD]; exact hw3
        · show a.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * nCls T a))).toNat
          rw [hnew]; lia
        · show ∀ h ∈ ([] : List Handle), LiveE g.σ.store h
          intro _ hh; cases hh
      case mem =>
        rw [Mem_eq]
        refine Satisfies.mono
          (MemW_mono T (L.made_cc_fc g hent hprog hgh hwl hjn heq hrt hroom hle hnew hroom')) ?_
        rw [hQ, sepExists_sepConj, MemW_exists]
        apply sat_sepExists_intro as
        rw [sepConj_assoc, MemW_pure]
        apply sat_pure_intro ⟨hasl, hAok, hcok⟩
        unfold MemW gFc
        dsimp only
        rw [hx]
        simp only [RdRO, RdCellsRO]
        rw [← hrbp, memRegion_split_below (n := 8) hlo8]
        rw [hrax'] at hm
        xsep hm
      case meas =>
        show rank K.fc * B + (nCls T a - 0) < rank K.cc * B + (nCls T a - g.j)
        simp only [rank, B]; lia

end ConLecheX86.F2.Prove.F11.Dgen.RMcCc
