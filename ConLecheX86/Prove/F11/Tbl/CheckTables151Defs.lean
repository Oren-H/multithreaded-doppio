import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.Tbl.Code
import ConLecheX86.Prove.F11.Tbl.CtModel
import ConLecheX86.Prove.F11.Tbl.CheckTablesHdr
import ConLecheX86.Prove.F11.Tbl.CheckTablesAux
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2

namespace ConLecheX86.Prove.F11.Tbl.CheckTables151

open ConLecheX86.Prove.F11.Tbl
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr

/-! ## The record, with its list of entries named -/

/-- `TQAt` at a named list of entries `es`. -/
def TQes (pa : BitVec 64) (p : BlockShape) (ts : List ProjTableH) (q : BitVec 64) (ws : List (BitVec 64))
    (es : List (Option ProjTableH)) : Prop :=
  es.length = p.members.length ∧ ts = es.filterMap id ∧ p.members.length + 1 ≤ ws.length ∧
    q.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ws.getD 0 0#64 = pa ∧ ∀ i (hi : i < es.length), TQEntry p q ws i es[i]

theorem tqes_of {pa : BitVec 64} {p : BlockShape} {ts : List ProjTableH} {q : BitVec 64} {ws : List (BitVec 64)}
    (h : TQAt pa p ts q ws) : ∃ es, TQes pa p ts q ws es := h

/-! ## The model's runs -/

/-! ## The cuts -/

/-- The measure's base: above every table's field count. -/
abbrev W : Nat := 2 ^ 34

variable [XHost] (T : TierI)

/-- The saved registers, the return cell and the locals' slots, from the loop's `rsp` `b`. -/
def Frame (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 56#64) ↦₆₄ ra.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.r13.toBitVec)

/-! ## The stack frame -/

omit [XHost] in
/-- **The stack area at the frame of four pushed words and 24 bytes of locals** (`[r - 56, r)`). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-! ## The entry -/

/-! ## Access facts -/

theorem ro_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

omit [XHost] in
theorem frame_weak (ra : Int64) (t : MachineData) (b : BitVec 64) :
    Frame ra t b ⊢ memRegion (b + 56#64) 8 ∗ memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _))))

/-! ## The member loop -/

omit [XHost] in
theorem any_frame {A Rf : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ Rf) : m ⊨ anyHeap ∗ Rf :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A Rf : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ Rf)) : m ⊨ anyHeap ∗ Rf := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

end ConLecheX86.Prove.F11.Tbl.CheckTables151
