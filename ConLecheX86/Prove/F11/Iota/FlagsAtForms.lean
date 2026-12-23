import ConLecheX86.Prove.F11.Iota.LeavesC
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLeche (IndFlags)

namespace ConLecheX86.Prove.F11.Iota.FlagsAt.Forms

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Drv.BlockFlagsCheck (ro_take3 ro_give3 InRO.rd)

/-! ## Two general rules of the rule layer's shape -/

section Conseq

variable {α : Type} {d : Nat} {entry : Int64}

/-- **A contract whose `pre` carries an existential is met when it is met with every witness.** `Meets`
quantifies over the frame `R` and fixes the entry memory, so the witness of the existential is read off that
memory (`Contract.Meets.refine` cannot do this: its `hpre` asks for an entailment of the whole `pre`). -/
theorem meets_of_pre_sepExists [XHost] {γ : Type} {c : Contract α}
    (P : γ → α → MachineData → SepProp) (hpre : ∀ x t, c.pre x t = ∃∗ w, P w x t)
    (h : ∀ w : γ, ({ c with pre := P w } : Contract α).Meets d entry) : c.Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  obtain ⟨a, b, hu, hd, ha, b1, b2, hu2, hd2, hb1, hh, hsep, hk⟩ := hm
  rw [hpre, sepExists_sepConj] at hsep
  obtain ⟨w, hw⟩ := hsep
  exact h w x R ra t ⟨hal, hdf, ⟨a, b, hu, hd, ha, b1, b2, hu2, hd2, hb1, hh, hw, hk⟩⟩ hargs hacc hstk

/-- A pure fact taken out of the left end of a `∗`-tree (`(⌜φ⌝ ∗ A) ∗ B`, the shape of a `post` whose answer is
a pure fact and whose cells ride in the frame). -/
theorem pure_left2 {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B ⊢ Q)) : (⌜φ⌝ ∗ A) ∗ B ⊢ Q := by
  rw [sepConj_assoc]; exact Entails.pure_left h

/-- A pure fact of the entry memory `Contract.Meets.refine` hands over. -/
theorem pure_of_sat {φ : Prop} {A M R : SepProp} {m : Mem 64} (h : m ⊨ ((⌜φ⌝ ∗ A) ∗ M) ∗ R) : φ := by
  have e : ((⌜φ⌝ ∗ A) ∗ M) ∗ R ⊢ ⌜φ⌝ ∗ anyHeap := by
    rw [sepConj_assoc, sepConj_assoc]
    exact sepConj_mono_right (entails_anyHeap _)
  obtain ⟨hh, hq, -⟩ := Satisfies.mono e h
  rw [pure_sepConj] at hq
  exact hq.1

end Conseq

/-! ## The answer's bits -/

/-- Bit 10 (`CIF_K`) of the CIF bits is `isK`. -/
theorem cifBits_bit10 (f : IndFlags) : (BitVec.ofNat 64 (cifBits f)).getLsbD 10 = f.isK := by
  obtain ⟨a, b, c, e, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases e <;> cases g <;> decide

/-- Bit 11 (`CIF_PROJ`) of the CIF bits is `hasProjections`. -/
theorem cifBits_bit11 (f : IndFlags) : (BitVec.ofNat 64 (cifBits f)).getLsbD 11 = f.hasProjections := by
  obtain ⟨a, b, c, e, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases e <;> cases g <;> decide

/-- Bit 12 (`CIF_ETA`) of the CIF bits is `hasEta`. -/
theorem cifBits_bit12 (f : IndFlags) : (BitVec.ofNat 64 (cifBits f)).getLsbD 12 = f.hasEta := by
  obtain ⟨a, b, c, e, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases e <;> cases g <;> decide

/-- Bit 1 of `edx` is `boundedProp`. -/
theorem nrBits_bit1 (p : BlockShape) : (BitVec.ofNat 64 (nrBits p)).getLsbD 1 = p.boundedProp := by
  rcases hb : p.boundedProp <;> rcases hn : p.noRules <;> rw [nrBits, hb, hn] <;> decide

/-- **The member index the text answers for**: its first instruction is `movl %esi, %esi`, so the core contract
reads the LOW 32 BITS of `rsi`; a caller that names the index as a `Nat` below `2 ^ 32` gets the same number. -/
theorem setWidth32_toNat {v : BitVec 64} {i : Nat} (h : v.toNat = i) (hlt : i < 2 ^ 32) :
    (BitVec.setWidth 32 v).toNat = i := by
  rw [BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hlt]

variable [XHost]

/-! ## 1. `flagsAtC`: the plain form with the whole answer -/

/-- The SHAPE's three word lists as one ghost value. -/
abbrev FlW := List (BitVec 64) × List (BitVec 64) × List (BitVec 64)

/-- `flagsAtC`'s `pre` (and `post`) with the three word lists fixed to `w`. -/
def flPre (w : FlW) (x : RecK.FlArgs) (t : MachineData) : SepProp :=
  (⌜FlView x.p w.1 w.2.1 w.2.2 ∧ FlAcc x.a w.1 w.2.1 w.2.2 ∧ FlTight x.p w.2.1 w.2.2⌝ ∗
    flCells x.a w.1 w.2.1 w.2.2) ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

theorem flagsAtC_pre_eq (x : RecK.FlArgs) (t : MachineData) :
    flagsAtC.pre x t = ∃∗ w : FlW, flPre w x t := by
  show (∃∗ hdr : List (BitVec 64), ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
      ⌜FlView x.p hdr mw cw ∧ FlAcc x.a hdr mw cw ∧ FlTight x.p mw cw⌝ ∗ flCells x.a hdr mw cw) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) = _
  simp only [sepExists_sepConj_left, flPre]
  ext h
  constructor
  · rintro ⟨hdr, mw, cw, hq⟩; exact ⟨(hdr, mw, cw), hq⟩
  · rintro ⟨⟨hdr, mw, cw⟩, hq⟩; exact ⟨hdr, mw, cw, hq⟩

theorem flagsAtC_post_eq (x : RecK.FlArgs) (t s : MachineData) :
    flagsAtC.post x t s = ∃∗ w : FlW, flPre w x t :=
  flagsAtC_pre_eq x t

theorem flags_at_meets_of_core (hcore : flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    flagsAtC.Meets 0 (Kraken.Labels.label! "ib_flags_at") := by
  refine meets_of_pre_sepExists flPre flagsAtC_pre_eq fun w => ?_
  refine Contract.Meets.refine hcore ?_
  intro y t m R hargs hacc hsat
  obtain ⟨hdi, hsi, -, -⟩ := hargs
  have hfl : FlView y.p w.1 w.2.1 w.2.2 ∧ FlAcc y.a w.1 w.2.1 w.2.2 ∧ FlTight y.p w.2.1 w.2.2 :=
    pure_of_sat hsat
  refine ⟨⟨y.p, y.a, y.i, w.1, w.2.1, w.2.2⟩,
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ⟨hdi, hsi, hfl.1⟩, hfl.2.1, ?_,
    fun _ h => h, fun _ _ h => h.elim⟩
  · show (⌜_⌝ ∗ flCells y.a w.1 w.2.1 w.2.2) ∗ _ ⊢ _
    exact sepConj_mono_left (Entails.pure_left fun _ => Entails.refl _)
  · intro s
    rw [flagsAtC_post_eq]
    refine Entails.sepExists_right w ?_
    show _ ⊢ (⌜_⌝ ∗ flCells y.a w.1 w.2.1 w.2.2) ∗ _
    exact sepConj_mono_left (Entails.pure_left fun _ => Entails.pure_right hfl (Entails.refl _))

theorem flags_at_kc_meets_of_core (hcore : flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at")) :
    (RecK.flagsAtKC shapeV).Meets 0 (Kraken.Labels.label! "ib_flags_at") := by
  refine Contract.Meets.refine (flags_at_meets_of_core hcore) ?_
  intro y t m R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, fun s => ?_, fun s hr => ?_, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact Entails.refl _
  · rw [sepConj_emp]; exact Entails.refl _
  · show s.regs.rax.toBitVec.getLsbD 10 = _
    rw [hr.1]
    exact cifBits_bit10 _

/-- **What `ib_flags_at` reads of a SHAPE in the read-only chunks** (the `FA` of the two knot forms): the SHAPE's
header at `pa`, its member array at `SH_MEMBERS` and its CS array at `SH_CTORS` are records of the chunks `R`, and
together they stand for the block `p` (`FlView`). -/
def faView : RO → BitVec 64 → BlockShape → Prop := fun R pa p =>
  ∃ hdr mw cw, InRO R pa hdr ∧ InRO R (shMembers hdr) mw ∧ InRO R (shCtors hdr) cw ∧ FlView p hdr mw cw

omit [XHost] in
/-- A read-only copy of the SHAPE's three word lists out of the chunks, the chunks staying whole. -/
theorem fl_take {R : RO} {pa : BitVec 64} {hdr mw cw : List (BitVec 64)} (h1 : InRO R pa hdr)
    (h2 : InRO R (shMembers hdr) mw) (h3 : InRO R (shCtors hdr) cw) :
    ROCells R ⊢ ROCells R ∗ flCells pa hdr mw cw := ro_take3 h1 h2 h3

omit [XHost] in
/-- The copy given back. -/
theorem fl_give {R : RO} {pa : BitVec 64} {hdr mw cw : List (BitVec 64)} (h1 : InRO R pa hdr)
    (h2 : InRO R (shMembers hdr) mw) (h3 : InRO R (shCtors hdr) cw) :
    ROCells R ∗ flCells pa hdr mw cw ⊢ ROCells R := ro_give3 h1 h2 h3

omit [XHost] in
/-- A prefix of a record of the chunks is a record of the chunks. -/
theorem inRO_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {n : Nat} (h : InRO R a rec) :
    InRO R a (rec.take n) := by
  obtain ⟨c, hc, o, ha, hlen, hrec⟩ := h
  refine ⟨c, hc, o, ha, ?_, ?_⟩
  · rw [List.length_take]
    omega
  · rw [List.length_take]
    calc rec.take n = (List.take rec.length (List.drop o c.2)).take n := by rw [← hrec]
      _ = List.take (min n rec.length) (List.drop o c.2) := by rw [List.take_take]

/-- **`shapeV`'s cells out of the chunks** (the first entailment of `StreamKCheck.VIn`, and of
`RecK.RkArgs.Splits`, at this view): the SHAPE's three lists are records of the chunks with `FlView` and their
access facts; the copy taken has the CS array cut to the entries the members address. -/
theorem shapeV_take {R : RO} {pa : BitVec 64} {p : BlockShape} {hdr mw cw : List (BitVec 64)}
    (h1 : InRO R pa hdr) (h2 : InRO R (shMembers hdr) mw) (h3 : InRO R (shCtors hdr) cw)
    (hv : FlView p hdr mw cw) (ha : FlAcc pa hdr mw cw) :
    ROCells R ⊢ shapeV.cells p pa ∗ ROCells R := by
  have h3' : InRO R (shCtors hdr) (cw.take (3 * csEnd p mw)) := inRO_take h3
  have ha' : FlAcc pa hdr mw (cw.take (3 * csEnd p mw)) :=
    ⟨ha.1, ha.2.1, fun j hj => ha.2.2 j (by rw [List.length_take] at hj; omega)⟩
  refine Entails.trans (fl_take h1 h2 h3') ?_
  rw [sepConj_comm (ROCells R) (flCells pa hdr mw (cw.take (3 * csEnd p mw)))]
  refine sepConj_mono_left ?_
  show flCells pa hdr mw (cw.take (3 * csEnd p mw)) ⊢
    ∃∗ hdr' : List (BitVec 64), ∃∗ mw' : List (BitVec 64), ∃∗ cw' : List (BitVec 64),
      ⌜FlView p hdr' mw' cw' ∧ FlAcc pa hdr' mw' cw' ∧ FlTight p mw' cw'⌝ ∗ flCells pa hdr' mw' cw'
  exact Entails.sepExists_right hdr (Entails.sepExists_right mw
    (Entails.sepExists_right (cw.take (3 * csEnd p mw))
      (Entails.pure_right ⟨flView_take hv, ha', flTight_take hv⟩ (Entails.refl _))))

omit [XHost] in
/-- **The chunks' own CS words hold every addressed entry** (the containment step of giving `shapeV`'s cells
back): the drivers' `MsEntry.cbound`, which `Drv.ShapeIn` states for every member. -/
theorem three_csEnd_le_of_shapeIn {R : RO} {a : BitVec 64} {p : BlockShape} {hdr mw cw : List (BitVec 64)}
    (h : Drv.ShapeIn R a p hdr mw cw) : 3 * csEnd p mw ≤ cw.length :=
  three_csEnd_le fun t ht _ => (h.mem t ht).cbound

end ConLecheX86.Prove.F11.Iota.FlagsAt.Forms
