import ConLecheX86.Prove.F11.NestC
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.NestN.Forms
import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.G2.Forms
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F0.Exits
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Nest.Pos

open ConLecheX86.Prove.F11.Nest

/-! ## The ghost values a cut carries -/

/-- **What the spine step left**: the head `hd`, the
arguments in `getAppArgs` order, the buffer's address `sp` on the stack and the bytes `bs` the text took for
it. -/
structure SpAt where
  hd : Handle
  args : List Handle
  /-- the buffer's address: `rsp` from `ib_nest_pos__app` on -/
  sp : BitVec 64
  /-- the bytes taken: `round16 (4 |args|)` -/
  bs : Nat

/-- `n` rounded up to a multiple of 16: the text's `leaq 15(,%rax,4), %rcx; andq $-16, %rcx` at `4 * n`. -/
def round16 (n : Nat) : Nat := (n + 15) / 16 * 16

theorem le_round16 (n : Nat) : n ≤ round16 n := by unfold round16; lia

theorem round16_mod (n : Nat) : round16 n % 16 = 0 := by unfold round16; lia

variable (T : TierI) [XHost]

/-! ## The register invariants -/

/-! ## The entry's facts, kept at every cut -/

/-! ## The model's facts at a cut -/

/-! ## What the frame's slot words hold -/

/-- **The two slots the spine step writes** (offsets 40 and 48): the argument count and the head. -/
structure SpSlotOK (q : SpAt) (fw : List (BitVec 64)) : Prop where
  nargs : (fw.getD 5 0#64).toNat = q.args.length
  hd : (fw.getD 6 0#64).toNat = q.hd

/-- **The slot the hole arm writes** (offset 56): the hole's index count. -/
def NIdxSlotOK (nIdx : Nat) (fw : List (BitVec 64)) : Prop := (fw.getD 7 0#64).toNat = nIdx

/-! ## The memory -/

/-- **The four words the prologue pushed**, at `[t.rsp - 32, t.rsp)`, holding the entry's own register values
(what the epilogue pops back). -/
def SavedW (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec)

/-- **The nine slot words at the frame base** (the table in the module doc), owned. -/
def SlotW (t : MachineData) (fw : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec - 104#64) ↦₆₄* fw

/-- **The spine buffer on the stack**: the `|args|` u32 handles `spine_fill` wrote, and the padding above them
up to the `bs` bytes the text took. -/
def SpineBuf (q : SpAt) : SepProp :=
  X86WP.Heap.pointsToWords32 q.sp (q.args.map (BitVec.ofNat 32)) ∗
    memRegion (q.sp + BitVec.ofNat 64 (4 * q.args.length)) (q.bs - 4 * q.args.length)

def NctxRest (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (np : BitVec 64) : SepProp :=
  ∃∗ cw : List (BitVec 64), ⌜cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧
      (hi32 cw 0).toNat = ctx.nP ∧ ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88 ∧
      cw.getD 1 0#64 = np⌝ ∗
    (C ↦₆₄ᵣ* cw) ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-- The names array and the rest are the NCTX (what `r_cont` and the callees get back). -/
theorem nctxRest_fix (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (np : BitVec 64) :
    HsRO np ctx.names ∗ NctxRest C ctx holes np ⊢ NctxFix C ctx holes := by
  rw [NctxRest, sepConj_comm, sepExists_sepConj_left]
  refine sepExists_elim fun cw => ?_
  rw [sepConj_assoc]
  refine pure_elim fun h => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hnp⟩ := h
  subst hnp
  rw [NctxFix]
  refine Entails.sepExists_right cw ?_
  refine Entails.pure_right ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ ?_
  xent

/-- The width of the measure's rank field. -/
def mW : Nat := 16

/-! ## The table -/

omit [XHost] in
/-- A word list owns its bytes. -/
theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    simp only [X86WP.Heap.pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons w ws ih =>
    rw [X86WP.Heap.pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia, memRegion_split _ 8 _ (by simp at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by simp at h; lia))

omit [XHost] in
/-- **The frame of `ib_nest_pos`, 104 bytes**: the 72 slot bytes, the four saved words, and the area below. -/
theorem frame104 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 72 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 104#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  have e104 : (r - 104#64).toNat = r.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s1 := memRegion_split (r - 104#64) 72 32 (by lia)
  have s2 := memRegion_split (r - 32#64) 8 24 (by lia)
  have s3 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s4 := memRegion_split (r - 16#64) 8 8 (by lia)
  have a1 : r - 104#64 + BitVec.ofNat 64 72 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4
  rw [memRegion_split_below (n := 104) h, e104]
  show memRegion (r - 104#64) 104 ∗ _ = _
  rw [s1, s2, s3, s4]
  simp only [sepConj_assoc]

omit [XHost] in
/-- **The spine buffer, split off the area below the frame base**: `[lo, fb)` is `[lo, fb - bs)` and the `bs`
bytes of the buffer. -/
theorem bufSplit {lo b : BitVec 64} {bs : Nat} (h : lo.toNat + bs ≤ b.toNat) (hb : bs < 2 ^ 64) :
    memRegion lo (b.toNat - lo.toNat) =
      memRegion (b - BitVec.ofNat 64 bs) bs ∗ memRegion lo ((b - BitVec.ofNat 64 bs).toNat - lo.toNat) := by
  have hbb := b.isLt
  have e : (b - BitVec.ofNat 64 bs).toNat = b.toNat - bs := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; lia
  rw [memRegion_split_below (n := bs) h, e]

/-! ## The precondition, written out -/

/-! ## Opening the precondition's existentials and pure facts (as `K53Erase`) -/

theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ y, wpS p Q E s (P y).Satisfies) :
    wpS p Q E s (∃∗ y, P y).Satisfies :=
  fun m ⟨hh, ⟨y, hy⟩, hk⟩ => h y m ⟨hh, hy, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end ConLecheX86.Prove.F11.Nest.Pos
