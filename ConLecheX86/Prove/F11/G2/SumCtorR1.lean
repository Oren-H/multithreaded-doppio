import ConLecheX86.Prove.F11.G2.SumCtorSeg
import ConLecheX86.Prove.F11.G2.SumCtorS1
import ConLecheX86.Prove.F11.G2.SumCtorS2
import ConLecheX86.Prove.F11.G2.SumCtorS3
import ConLecheX86.Prove.F11.Nest.PiChainRun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

local syntax "xcallIEk " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEk $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The strip only reads -/

section StripRO

variable {σ : Type} [I : IndCtx σ]

theorem viewBind_fa {s : σ} {e ty b : Handle} (hv : (I.store s).viewE? e = some (.forallE ty b)) :
    Ind.viewBind e s = .ok (some (ty, b), s) := by
  unfold Ind.viewBind getStore
  simp only [bind_assoc, pure_bind]
  rw [am_get_bind, hv]; rfl

/-- **`stripPis` only reads.** -/
theorem stripPis_ro : ∀ (n : Nat) (e : Handle) (s s' : σ) (r : Option (List Handle × Handle)),
    stripPis n e s = .ok (r, s') → s' = s
  | 0, e, s, s', r, h => (am_pure_inv h).2
  | n + 1, e, s, s', r, h => by
    unfold stripPis at h
    cases hv : (I.store s).viewE? e with
    | none => exact absurd h (tagOf_none hv)
    | some v =>
      rw [am_bind_ok (tagOf_eq hv)] at h
      cases v with
      | forallE ty b =>
        have hc : (etag (NodeE.forallE ty b) == ETag.forallE) = true := rfl
        simp only [hc, ↓reduceIte] at h
        rw [am_bind_ok (viewBind_fa hv)] at h
        obtain ⟨o, s1, h1, h2⟩ := am_bind_inv h
        have hs1 := stripPis_ro n b s s1 o h1
        rw [← hs1]
        cases o <;> exact (am_pure_inv h2).2
      | _ => simp only [etag, reduceCtorEq, beq_iff_eq, ↓reduceIte] at h; exact (am_pure_inv h).2

/-- A run of `ib_strip_pis_body`'s model: `stripPis` (state unchanged), its body. -/
theorem stripBody_run {n : Nat} {e : Handle} {s1 s2 : σ} {v : Option Handle}
    (h : (do let r ← stripPis n e; Pure.pure (r.map (·.2)) : AM σ (Option Handle)) s1 = .ok (v, s2)) :
    s2 = s1 ∧ ∃ r, stripPis n e s1 = .ok (r, s1) ∧ v = r.map (·.2) := by
  obtain ⟨r, s', h1, h2⟩ := am_bind_inv h
  have hs := stripPis_ro n e s1 s' r h1
  rw [hs] at h1 h2
  obtain ⟨rfl, rfl⟩ := am_pure_inv h2
  exact ⟨rfl, r, h1, rfl⟩

end StripRO

section R1

variable [XHost] (T : TierI)

omit [XHost] in
theorem cell_top {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega
  rw [memRegion_split_below (n := 8) h, hsub]

omit [XHost] in
theorem cell_next {lo r : BitVec 64} (K : Nat) (h : lo.toNat + K + 8 ≤ r.toNat) (hK : K + 8 < 2 ^ 64) :
    memRegion lo ((r - BitVec.ofNat 64 K).toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (K + 8)) 8 ∗ memRegion lo ((r - BitVec.ofNat 64 (K + 8)).toNat - lo.toNat) := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 K).toNat = r.toNat - K := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [cell_top (r := r - BitVec.ofNat 64 K) (by rw [e1]; omega)]
  have e2 : r - BitVec.ofNat 64 K - 8#64 = r - BitVec.ofNat 64 (K + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e2]

omit [XHost] in
/-- **The stack area at the frame of four pushed words and 56 bytes of locals** (`[r - 88, r)`), cell by cell. -/
theorem frame88 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 16) 8 ∗ (memRegion (r - BitVec.ofNat 64 24) 8 ∗ (memRegion (r - BitVec.ofNat 64 32) 8 ∗ (memRegion (r - BitVec.ofNat 64 40) 8 ∗ (memRegion (r - BitVec.ofNat 64 48) 8 ∗ (memRegion (r - BitVec.ofNat 64 56) 8 ∗ (memRegion (r - BitVec.ofNat 64 64) 8 ∗ (memRegion (r - BitVec.ofNat 64 72) 8 ∗ (memRegion (r - BitVec.ofNat 64 80) 8 ∗ (memRegion (r - BitVec.ofNat 64 88) 8 ∗ memRegion lo ((r - BitVec.ofNat 64 88).toNat - lo.toNat))))))))))) := by
  have e0 : memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - BitVec.ofNat 64 0).toNat - lo.toNat) := by
    rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r]
  rw [e0, cell_next 0 (by omega) (by omega), cell_next 8 (by omega) (by omega), cell_next 16 (by omega) (by omega), cell_next 24 (by omega) (by omega), cell_next 32 (by omega) (by omega), cell_next 40 (by omega) (by omega), cell_next 48 (by omega) (by omega), cell_next 56 (by omega) (by omega), cell_next 64 (by omega) (by omega), cell_next 72 (by omega) (by omega), cell_next 80 (by omega) (by omega)]

omit [XHost] in
/-- A copy of a record of the chunks taken into the memory assertion of a WP goal. -/
theorem wpS_take' [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono (SepProp.entails_trans he
    (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm) hw

omit [XHost] in
/-- Facts kept out of the step tactics' sight (their `omega` reads every hypothesis of the context). -/
def Hid (p : Prop) : Prop := p

omit [XHost] in
theorem Hid.mk {p : Prop} (h : p) : Hid p := h

omit [XHost] in
theorem Hid.get {p : Prop} (h : Hid p) : p := h

theorem wpS_front {X Q P : SepProp} {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (he : P ⊢ X ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies (X ∗ Q))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) hw

omit [XHost] in
theorem cells3 (a w0 w1 w2 : BitVec 64) :
    ((a ↦₆₄ᵣ w0) ∗ (((a + 8#64) ↦₆₄ᵣ w1) ∗ ((a + 16#64) ↦₆₄ᵣ w2))) = (a ↦₆₄ᵣ* [w0, w1, w2]) := by
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in
theorem cells5 (a v0 v1 v2 v3 v4 : BitVec 64) :
    ((a ↦₆₄ᵣ v0) ∗ (((a + 8#64) ↦₆₄ᵣ v1) ∗ (((a + 16#64) ↦₆₄ᵣ v2) ∗ (((a + 24#64) ↦₆₄ᵣ v3) ∗
      ((a + 32#64) ↦₆₄ᵣ v4))))) = (a ↦₆₄ᵣ* [v0, v1, v2, v3, v4]) := by
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

omit [XHost] in theorem fr88 (r : BitVec 64) : r - 88#64 + 88#64 = r := by bv_omega
omit [XHost] in theorem fr80 (r : BitVec 64) : r - 88#64 + 80#64 = r - 8#64 := by bv_omega
omit [XHost] in theorem fr72 (r : BitVec 64) : r - 88#64 + 72#64 = r - 16#64 := by bv_omega
omit [XHost] in theorem fr64 (r : BitVec 64) : r - 88#64 + 64#64 = r - 24#64 := by bv_omega
omit [XHost] in theorem fr56 (r : BitVec 64) : r - 88#64 + 56#64 = r - 32#64 := by bv_omega
omit [XHost] in theorem fr48 (r : BitVec 64) : r - 88#64 + 48#64 = r - 40#64 := by bv_omega
omit [XHost] in theorem fr40 (r : BitVec 64) : r - 88#64 + 40#64 = r - 48#64 := by bv_omega
omit [XHost] in theorem fr32 (r : BitVec 64) : r - 88#64 + 32#64 = r - 56#64 := by bv_omega
omit [XHost] in theorem fr24 (r : BitVec 64) : r - 88#64 + 24#64 = r - 64#64 := by bv_omega
omit [XHost] in theorem fr16 (r : BitVec 64) : r - 88#64 + 16#64 = r - 72#64 := by bv_omega
omit [XHost] in theorem fr8 (r : BitVec 64) : r - 88#64 + 8#64 = r - 80#64 := by bv_omega

end R1

end ConLecheX86.Prove.F11.G2.SumCtor
