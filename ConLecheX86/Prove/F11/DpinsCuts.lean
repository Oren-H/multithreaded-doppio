import ConLecheX86.Prove.F11.DpinsOpen
import ConLecheX86.Prove.F11.DpinsModel
import ConLecheX86.Prove.F11.DpinsLemmas
import ConLecheX86.Prove.F11.DpinsDigits
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.Code.IbTargetPins
import ConLecheX86.Prove.F9.LpsEq
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

/-! ## The model's pieces -/

/-- The member recursors (`RS_TGT < SH_K`), as the model filters them. -/
abbrev ownR (p : BlockShape) : List RecShape := p.recs.filter fun rc => rc.tgt < p.k

/-- The auxiliary recursors (`RS_TGT ≥ SH_K`). -/
abbrev auxR (p : BlockShape) : List RecShape := p.recs.filter fun rc => !(rc.tgt < p.k)

/-- The level-parameter pin of one recursor (`blockRecLpsOk`'s test). -/
def LpsPin (p : BlockShape) (rc : RecShape) : Prop := rc.cvR.lps = (if p.large then p.elim :: p.lps else p.lps)

/-! ## The frame -/

/-- The u32 slot at `32(%rsp)`: unwritten, or `n0`. -/
def Slot32 : Option (BitVec 32) → BitVec 64 → SepProp
  | none, a => memRegion a 4
  | some v, a => a ↦₃₂ v

/-- The word slot at `24(%rsp)`: unwritten, or a list's address. -/
def Slot24 : Option (BitVec 64) → BitVec 64 → SepProp
  | none, a => memRegion a 8
  | some v, a => a ↦₆₄ v

/-- The 16-byte string buffer at `0(%rsp)`: contents any, or the bytes `bs`. -/
def SlotB : Option (List (BitVec 8)) → BitVec 64 → SepProp
  | none, a => memRegion a 16
  | some bs, a => a ↦ₛ bs

variable [XHost]

/-- **The 72 bytes of the frame** at `rsp = r` (the entry's `rsp` is `r + 72`): the return cell, the saved `rbx rbp
r12 r13`, 4 junk bytes, the n0 slot, the list slot, the entry's `S_IB_TOP` word, the string buffer. -/
def FrameM (t : MachineData) (ra : Int64) (rt0 : BitVec 64) (o24 : Option (BitVec 64)) (o32 : Option (BitVec 32))
    (ob : Option (List (BitVec 8))) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 36#64) 4 ∗
    Slot32 o32 (r + 32#64) ∗ Slot24 o24 (r + 24#64) ∗ ((r + 16#64) ↦₆₄ rt0) ∗ SlotB ob r

/-- **The stack area at the entry, cut into the frame's pieces** (`r` the entry's `rsp`): the four pushes, the
4 junk bytes, the two slots, the `S_IB_TOP` word, the buffer, and the area below the frame. -/
theorem frame72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 36#64) 4 ∗
      (memRegion (r - 40#64) 4 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
      (memRegion (r - 72#64) 16 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  have e0 : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e72 : r - BitVec.ofNat 64 72 = r - 72#64 := rfl
  rw [e0, e72]
  have a1 : r - 72#64 + BitVec.ofNat 64 16 = r - 56#64 := by bv_omega
  have a2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by bv_omega
  have a3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by bv_omega
  have a4 : r - 40#64 + BitVec.ofNat 64 4 = r - 36#64 := by bv_omega
  have a5 : r - 36#64 + BitVec.ofNat 64 4 = r - 32#64 := by bv_omega
  have a6 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have a7 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have a8 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have s1 : memRegion (r - 72#64) 72 = memRegion (r - 72#64) 16 ∗ memRegion (r - 56#64) 56 := by
    have := memRegion_split (r - 72#64) 16 56 (by decide); rw [a1] at this; exact this
  have s2 : memRegion (r - 56#64) 56 = memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 48 := by
    have := memRegion_split (r - 56#64) 8 48 (by decide); rw [a2] at this; exact this
  have s3 : memRegion (r - 48#64) 48 = memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 40 := by
    have := memRegion_split (r - 48#64) 8 40 (by decide); rw [a3] at this; exact this
  have s4 : memRegion (r - 40#64) 40 = memRegion (r - 40#64) 4 ∗ memRegion (r - 36#64) 36 := by
    have := memRegion_split (r - 40#64) 4 36 (by decide); rw [a4] at this; exact this
  have s5 : memRegion (r - 36#64) 36 = memRegion (r - 36#64) 4 ∗ memRegion (r - 32#64) 32 := by
    have := memRegion_split (r - 36#64) 4 32 (by decide); rw [a5] at this; exact this
  have s6 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 24 := by
    have := memRegion_split (r - 32#64) 8 24 (by decide); rw [a6] at this; exact this
  have s7 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 16 := by
    have := memRegion_split (r - 24#64) 8 16 (by decide); rw [a7] at this; exact this
  have s8 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    have := memRegion_split (r - 16#64) 8 8 (by decide); rw [a8] at this; exact this
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  ac_rfl

/-! ## The ghost -/

variable (T : TierI)

/-! ## The stages' model facts -/

/-- Check (3) passed. -/
def Chk3 (p : BlockShape) (want : List Handle) : Prop :=
  ((ownR p).map (·.cvR.name)).length = want.length ∧ (∀ n ∈ want, n ∈ (ownR p).map (·.cvR.name)) ∧
    (∀ n ∈ (ownR p).map (·.cvR.name), n ∈ want)

/-- Check (4) passed. -/
def Chk4 (p : BlockShape) (wantAux : List Handle) : Prop :=
  (∀ n ∈ wantAux, n ∈ (auxR p).map (·.cvR.name)) ∧ (∀ n ∈ (auxR p).map (·.cvR.name), n ∈ wantAux)

/-! ## The cuts -/

section Facts

variable (nd : Nat) (a : IArgs T PinsA) (t s : MachineData)

end Facts

/-- The live list holds `l` (u32 handles) in its first `n` words. -/
def ListHolds (lv : List (BitVec 32)) (l : List Handle) (n : Nat) : Prop :=
  ∀ j, j < n → (lv.getD j 0#32).toNat = l.getD j 0

/-- The stage weight of the measure. -/
abbrev stg (n : Nat) : Nat := n * 2 ^ 80

/-- **The hypotheses of the regions**: the stack bound of the callees, the view's reserved-name slots, the callees'
contracts. -/
structure Hyps (nd : Nat) : Prop where
  hnd : 16 ≤ nd
  hres : ResSlots T.V
  hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")
  hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")
  hnn : nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup")
  his : (internStrK T nd).Meets 0 (Kraken.Labels.label! "st_intern_str")
  hns : (mkNStrK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  hna : (mkNAnonK T nd).Meets 0 (Kraken.Labels.label! "st_mk_nanon")

end ConLecheX86.Prove.F11.Pins
