import ConLecheX86.Prove.F11.ReplaceK
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area freshT wTg dwT FreshFrom)

namespace ConLecheX86.Compose.Bridge.RfvK

/-- **A read-only assertion lends itself** (its heap is all read-only cells: the read-only image is the heap). -/
theorem Lends.ro {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hro, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, Lend.Plain.of_mapped hm, h, hh,
    ⟨fun a c hc => ?_, hm⟩⟩
  obtain ⟨b, rfl⟩ := hro a c hc
  exact Lend.roImage_of_ro hc

variable [XHost]

theorem roPlain_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roPlain_nctx (C : BitVec 64) (ctx : NestCtx) : ROPlain (Rfv.NctxRO C ctx) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj ((roPlain_hs _ _).sepConj (roPlain_hs _ _)))

theorem roPlain_holes : ∀ (H : BitVec 64) (prog : List NestHole), ROPlain (Rfv.HolesRO H prog)
  | _, [] => ROPlain.emp
  | H, _ :: hs =>
    (ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      (roPlain_hs _ _))).sepConj (roPlain_holes (H + 32#64) hs)

theorem lends_fvOwn (M : BitVec 64) (F : FvMap) : Lends (Rfv.FvOwn M F) (Rfv.FvRO M F) := by
  cases F with
  | holeImg ctx prog n =>
    exact Lends.sepExists fun _ => (Lends.pure _).sepConj ((Lends.pointsToWords64 _ _).sepConj
      ((Lends.ro (roPlain_nctx _ _)).sepConj (Lends.ro (roPlain_holes _ _))))
  | keyMap ds holes =>
    exact Lends.sepExists fun _ => (Lends.pure _).sepConj ((Lends.pointsToWords64 _ _).sepConj
      ((Lends.ro (roPlain_hs _ _)).sepConj (Lends.ro (roPlain_hs _ _))))
  | erase =>
    exact Lends.sepExists fun _ => (Lends.pure _).sepConj (Lends.pointsToWords64 _ _)
  | canon pfvs =>
    exact Lends.sepExists fun _ => (Lends.pure _).sepConj ((Lends.pointsToWords64 _ _).sepConj
      (Lends.ro (roPlain_hs _ _)))

/-! ## The view the native is taken at -/

/-! ## Step 1: the lend -/

omit [XHost] in
theorem words32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem walkCells_noRO (S lim : BitVec 64) (gen : BitVec 32) (wb : BitVec 64) (ws : List (BitVec 64)) :
    SepProp.NoRO (ConLecheX86.Prove.F11.WalkCells S lim gen wb ws) :=
  SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.pointsToWords64 _ _)))

omit [XHost] in
theorem post_keep3 {φ : Prop} {A B C D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [show (A ∗ B ∗ C ∗ D) = ((A ∗ B ∗ C) ∗ D) by simp only [sepConj_assoc]]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-! ## Step 3: the union over the entry's view and reservation -/

/-- **The union of a family of contracts** over an index chosen at the entry. -/
def uC {ι : Type} {β : ι → Type} (cs : (i : ι) → Contract (β i)) : Contract (Σ i, β i) where
  pre p t := (cs p.1).pre p.2 t
  args p t := (cs p.1).args p.2 t
  post p t s := (cs p.1).post p.2 t s
  res p t s := (cs p.1).res p.2 t s
  ends p t a s := (cs p.1).ends p.2 t a s
  acc p t := (cs p.1).acc p.2 t

theorem uC_meets {ι : Type} {β : ι → Type} {cs : (i : ι) → Contract (β i)} {d : Nat} {e : Int64}
    (h : ∀ i, (cs i).Meets d e) : (uC cs).Meets d e := by
  rintro ⟨i, x⟩ R ra t hcall hargs hacc hstk
  exact h i x R ra t hcall hargs hacc hstk

/-- The index: the entry's other-tables image, its store, the reservation. -/
abbrev Ix : Type := StoreTImg × Store × Nat

/-! ## Step 4: the knot form -/

/-- The reservation chosen at the entry. -/
def ddOf (dm : Nat) (lim rsp : BitVec 64) : Nat :=
  if lim.toNat ≤ rsp.toNat then rsp.toNat + 48 + dm - lim.toNat else 0

/-- The new kept image: the walk's generation and area replaced. -/
def keptOf (k : KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : KeptW := { k with gen := gen', walk := ws' }

omit [XHost] in
theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  show (st.viewE? h).isSome = true
  rw [hv]; rfl

omit [XHost] in
@[simp] theorem keptOf_wb (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).wb = k.wb := rfl
omit [XHost] in
@[simp] theorem keptOf_gen (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).gen = g := rfl
omit [XHost] in
@[simp] theorem keptOf_walk (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).walk = ws := rfl

omit [XHost] in
theorem perm_pre (A B C D E W1 W2 W3 Lm Fu To O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) =
      (((O ∗ A ∗ B ∗ Lm ∗ W2 ∗ W1 ∗ W3) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To) := by
  ac_nf

omit [XHost] in
/-- The return's memory, reordered. -/
theorem perm_post (A B C D E W1 W2 W3 Lm Fu To O M : SepProp) :
    (O ∗ A ∗ B ∗ (Lm ∗ W2 ∗ W1 ∗ W3) ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To) =
      ((A ∗ B ∗ C ∗ D ∗ E ∗ W1 ∗ W2 ∗ W3) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) := by
  ac_nf

section Knot

variable (L : WholeLaws) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)

end Knot

end ConLecheX86.Compose.Bridge.RfvK
