import ConLecheX86.F2.Prove.F11.StreamNestedDefs
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11

set_option linter.unusedSectionVars false

variable [XHost]

theorem frame2 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 16) h, show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + 8) = r - 16#64 := rfl
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r.toNat - (8 + 8) - lo.toNat = (r - 16#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e4, sepConj_assoc]

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  rw [frame3 (by lia : lo.toNat + 24 ≤ r.toNat)]
  have h24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [frame2 (r := r - 24#64) (by lia)]
  have e1 : r - 24#64 - 16#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

theorem take2 {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} (h1 : InRO R a1 r1)
    (h2 : InRO R a2 r2) {P F : SepProp} (hP : P ⊢ ROCells R ∗ F) :
    P ⊢ (a1 ↦₆₄ᵣ* r1) ∗ (a2 ↦₆₄ᵣ* r2) ∗ ROCells R ∗ F := by
  refine SepProp.entails_trans hP ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  xent

theorem ro_acc {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub _ _ (by lia)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

open ConLecheX86.Prove.Store in
def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

open ConLecheX86.Prove.Store in
theorem kcells_at {V : ConLecheX86.F2.Prove.F7.KView} {S B B' : BitVec 64} {x : ConLecheX86.F2.Prove.F7.KImg V}
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ KRest V S B x := by
  subst h; unfold ConLecheX86.F2.Prove.F7.KCells StoreCells2 KRest; simp only [sepConj_assoc]

theorem sat_pure {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

theorem wpS_sat_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := fun m ⟨hh, ⟨x, hp⟩, hk⟩ => h x m ⟨hh, hp, hk⟩

theorem wpS_sat_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := fun m hm => (sat_pure hm).elim fun hφ hm' => h hφ m hm'

theorem give2 {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} (h1 : InRO R a1 r1)
    (h2 : InRO R a2 r2) (F : SepProp) :
    (a1 ↦₆₄ᵣ* r1) ∗ (a2 ↦₆₄ᵣ* r2) ∗ ROCells R ∗ F ⊢ ROCells R ∗ F := by
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact any_frame h1

/-- The FIRE record of an `ib_aux_rule_fire` return opened: its words and its facts. -/
theorem wpS_open_fire {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {K W I O M1 M2 L F : SepProp} {φ : Prop} {ψ : α → Prop} {Cf : α → SepProp}
    (h : ∀ fw, φ → ψ fw → wpS p Q E s (SepProp.Satisfies (K ∗ W ∗ I ∗ (O ∗ M1 ∗ Cf fw ∗ M2) ∗ L ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (K ∗ W ∗ I ∗ (O ∗ ⌜φ⌝ ∗ M1 ∗ (∃∗ fw, ⌜ψ fw⌝ ∗ Cf fw) ∗ M2) ∗ L ∗ F)) := by
  have e : (K ∗ W ∗ I ∗ (O ∗ ⌜φ⌝ ∗ M1 ∗ (∃∗ fw, ⌜ψ fw⌝ ∗ Cf fw) ∗ M2) ∗ L ∗ F) =
      ∃∗ fw, ⌜φ ∧ ψ fw⌝ ∗ (K ∗ W ∗ I ∗ (O ∗ M1 ∗ Cf fw ∗ M2) ∗ L ∗ F) := by
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    congr 1; funext fw
    rw [sepConj_assoc (⌜ψ fw⌝) (Cf fw) M2, sepConj_pure_left_comm M1 (ψ fw), pure_sepConj_pure_assoc,
      sepConj_pure_left_comm O, sepConj_assoc (⌜φ ∧ ψ fw⌝), sepConj_pure_left_comm I, sepConj_pure_left_comm W,
      sepConj_pure_left_comm K]
  rw [e]
  exact wpS_sat_ex (fun fw => wpS_sat_pure (fun hp => h fw hp.1 hp.2))

/-! ## The arena as the text reads it -/

theorem entry_of_viewLs {st : Store} {h : Handle} {l : List Handle} (hv : st.viewLs? h = some l) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .ls l := by
  unfold Store.viewLs? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

theorem viewLs_span {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ConLecheX86.Prove.Store.ArenaOK2 st us)
    {h : Handle} {l : List Handle} (hv : st.viewLs? h = some l) :
    1 ≤ h ∧ h + 4 + l.length ≤ us.length := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewLs hv
  obtain ⟨h1, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  rw [har.len]
  have hu : (Node.ls l).units = 2 * (2 + (l.length + 1) / 2) := rfl
  rw [hu] at h2
  have h2' : (h : Nat) + 2 * (2 + (l.length + 1) / 2) ≤ st.top := h2
  have h3 := hwf.top_le
  refine ⟨Nat.le_trans (by decide) h1, ?_⟩
  simp only [Handle] at h2' ⊢
  lia

/-- The fields of a level list node: the count at units 2, 3, the handles as u32 units from unit 4. -/
theorem viewLs_fields {st : Store} {us : List (BitVec 32)} (har : ConLecheX86.Prove.Store.ArenaOK2 st us) {h : Handle}
    {l : List Handle} (hv : st.viewLs? h = some l) :
    ConLecheX86.Prove.Store.u64At us (h + 2) = BitVec.ofNat 64 l.length ∧
      ∀ i (hi : i < l.length), (us.getD (h + 4 + i) 0).toNat = l[i] := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewLs hv
  have := (har.node h ent he).2
  rw [hn] at this
  exact this

/-- The level list of a live constant node is a level list node. -/
theorem const_ls {st : Store} (hwf : st.WF2) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    ∃ l, st.viewLs? us = some l := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hs
  have := ((opt2_isSome_iff _ _ _).1 hs).2
  unfold Store.decodeLs at this
  cases hl : st.viewLs? us with
  | none => rw [hl] at this; simp at this
  | some l => exact ⟨l, rfl⟩

theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  unfold Node.units; split
  · exact Nat.le_refl 3
  · have := ConLecheX86.Prove.F11.words_e_ge v; lia

theorem units_const_ge (n u : Nat) : 4 ≤ (Node.e (.const n u)).units := by
  have := ConLecheX86.Prove.F11.words_e_ge (.const n u)
  unfold Node.units; simp only [Node.small, Bool.false_eq_true, ↓reduceIte]; lia

theorem const_lvls_unit {us : List (BitVec 32)} {h n u : Nat} (hf : ConLecheX86.Prove.Store.FieldsOK2 us h (.e (.const n u)))
    (hn : n < 2 ^ 32) : us.getD (h + 3) 0#32 = BitVec.ofNat 32 u := by
  have hf' : ConLecheX86.Prove.Store.u64At us (h + 2) = ConLecheX86.Prove.Store.pack n u := hf
  have := ConLecheX86.Prove.Store.WordsU.u64At_hi us (h + 2)
  rw [hf', ConLecheX86.Prove.Store.pack_hiU hn] at this
  exact this.symm

theorem etag_forall {v : NodeE} : etag v = .forallE ↔ ConLecheX86.Prove.Store.tagOf (.e v) = 7 := by
  cases v <;> simp [etag, ConLecheX86.Prove.Store.tagOf]

theorem etag_const {v : NodeE} : etag v = .const ↔ ConLecheX86.Prove.Store.tagOf (.e v) = 4 := by
  cases v <;> simp [etag, ConLecheX86.Prove.Store.tagOf]

theorem tag8U {x : BitVec 32} {n : Nat} (h : x.toNat % 256 = n) : (BitVec.setWidth 8 x).toNat = n := by
  rw [BitVec.toNat_setWidth]; exact h

/-- `cmpb $t` against the tag byte of a live node, equal. -/
theorem tag_eq_of {us : List (BitVec 32)} {h t : Nat} {v : NodeE}
    (htag : (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (ht : t < 256)
    (hc : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 t) : ConLecheX86.Prove.Store.tagOf (.e v) = t := by
  have := congrArg BitVec.toNat hc
  rw [show (0#32 : BitVec 32) = 0 from rfl, tag8U htag, BitVec.toNat_ofNat] at this; lia

/-- `cmpb $t` against the tag byte of a live node, not equal. -/
theorem tag_ne_of {us : List (BitVec 32)} {h t : Nat} {v : NodeE}
    (htag : (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v)) (ht : t < 256)
    (hc : (BitVec.setWidth 8 (us.getD h 0#32) == BitVec.ofNat 8 t) = false) :
    ConLecheX86.Prove.Store.tagOf (.e v) ≠ t := by
  intro he
  have e : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 t := by
    apply BitVec.eq_of_toNat_eq; rw [show (0#32 : BitVec 32) = 0 from rfl, tag8U htag, he, BitVec.toNat_ofNat]; lia
  rw [e] at hc; simp at hc

/-- A 32-bit value read and zero-extended. -/
theorem zx64 {v : BitVec 32} {n : Nat} (h : v.toNat = n) : (BitVec.setWidth 64 v).toNat = n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]; exact h

/-- A live handle is no zero word. -/
theorem live_ne0 {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (h1 : 1 ≤ h) (h32 : h < 2 ^ 32)
    (hz : BitVec.setWidth 32 r = 0#32) : False := by
  have := congrArg BitVec.toNat hz
  rw [BitVec.toNat_setWidth, hr] at this; simp at this; lia

/-! ## The room's junk -/

theorem junk_join' {a b c : BitVec 64} {n : Nat} (h1 : a.toNat + n ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion (a + BitVec.ofNat 64 n) (b.toNat - (a.toNat + n)) ∗ memRegion b (c.toNat - b.toNat) =
      memRegion (a + BitVec.ofNat 64 n) (c.toNat - (a.toNat + n)) := by
  have hb := b.isLt
  have e : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have := junk_join (a := a + BitVec.ofNat 64 n) (b := b) (c := c) (by lia) h2
  rw [e] at this; exact this

/-! ## The ghost of a cut from the state facts -/

variable (T : TierI)

/-- The ghost with the state facts and the FIRE record; the rest at its default. -/
def gB (e tw : List (BitVec 64)) (σ : RState) (x : KImg T.V) (φ : Nat) (rt fire : BitVec 64)
    (fw : List (BitVec 64)) (lvls pins : List Handle) : G T :=
  ⟨e, tw, σ, x, φ, rt, fire, fw, lvls, pins, σ, 0, [], 0, [], 0, [], σ, [], 0, false⟩

end ConLecheX86.F2.Prove.F11.StreamNested
