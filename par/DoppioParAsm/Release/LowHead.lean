import DoppioParAsm.WordSwap
import ConLecheX86.F2.Again.Twice

/-!
# The restart with a smaller count

`cl_again` and `cap_restart` (`again_runs`) take what a give-up has left (`HeadArgs`): the words of the state block and of its copy,
among them the number of records at 1200. They do not look at that number, but the contract names all words. `head_low` turns the
arguments with the release's number `h` into arguments with other numbers, so that the release's theorem speaks of a worker's
restart as well.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Again
open ConLecheX86.F2.Flush.Rehash (SameHot SameGen)
open ConLecheX86.Isa

namespace Doppio.Par.Second

open Doppio.Par.EntryR

/-- `Z` without the word `a`, which held `h`. -/
def Less (a h : BitVec 64) (Z : SepProp) : SepProp := ∃∗ g : Heap, ⌜(a ↦₆₄ h) ∗ exactly g ⊢ Z⌝ ∗ exactly g

theorem less_back (a h : BitVec 64) (Z : SepProp) : (a ↦₆₄ h) ∗ Less a h Z ⊢ Z := by
  rintro _ ⟨c, r, hd, rfl, hc, g, hg⟩
  dsimp only at hg
  rw [pure_sepConj] at hg
  exact hg.1 _ ⟨c, r, hd, rfl, hc, hg.2⟩

/-- Another number in a word that the second part holds. -/
theorem less_take {a h : BitVec 64} {A Z K : SepProp} (hA : Off a A) (he : (a ↦₆₄ h) ∗ K ⊢ A ∗ Z) (l : BitVec 64) : (a ↦₆₄ l) ∗ K ⊢ A ∗ ((a ↦₆₄ l) ∗ Less a h Z) := by
  rintro _ ⟨c, k, hd, rfl, hc, hk⟩
  obtain ⟨c', hc'⟩ : ∃ c : Heap, (a ↦₆₄ h).holds c :=
    ⟨_, by rw [pointsTo64_eq_pointsToBytes]; exact pointsToBytes_holds.mpr ⟨by show 8 ≤ 2 ^ 64; decide, rfl⟩⟩
  have hd' := disj_swap (Loose.owns_word64 a l) (Loose.owns_word64 a h) hd hc hc'
  obtain ⟨g, h1, h2⟩ := word_right hA ⟨c', k, hd', rfl, hc', rfl⟩ (he _ ⟨c', k, hd', rfl, hc', hk⟩)
  have h3 : (a ↦₆₄ l) ∗ exactly k ⊢ A ∗ ((a ↦₆₄ l) ∗ Less a h Z) := by
    refine entails_trans (sepConj_mono_right h1) (entails_trans (Entails.of_eq (sepConj_left_comm _ _ _)) (sepConj_mono_right (sepConj_mono_right ?_)))
    intro x hx
    refine ⟨g, ?_⟩
    dsimp only
    rw [pure_sepConj]
    exact ⟨h2, hx⟩
  exact h3 _ ⟨c, k, hd, rfl, hc, rfl⟩

theorem off_word {S v : BitVec 64} {o : Nat} (h : (o + 8 ≤ 1200 ∨ 1208 ≤ o) ∧ o ≤ 4096) : Off (S + 1200#64) ((S + BitVec.ofNat 64 o) ↦₆₄ v) := by
  refine Off.of (Loose.owns_word64 _ _) fun y hy hn => ?_
  obtain ⟨h1, h2⟩ := h
  unfold InRegion at hy hn
  have e : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have a1 : y - S = (y - (S + 1200#64)) + 1200#64 := by rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  have a2 : y - S = (y - (S + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  have b1 := congrArg BitVec.toNat a1
  have b2 := congrArg BitVec.toNat a2
  rw [BitVec.toNat_add, show (1200#64 : BitVec 64).toNat = 1200 from rfl, Nat.mod_eq_of_lt (by lia)] at b1
  rw [BitVec.toNat_add, e, Nat.mod_eq_of_lt (by lia)] at b2
  lia

theorem off_half {S : BitVec 64} {v : BitVec 32} {o : Nat} (h : (o + 8 ≤ 1200 ∨ 1208 ≤ o) ∧ o ≤ 4096) : Off (S + 1200#64) ((S + BitVec.ofNat 64 o) ↦₃₂ v) := by
  refine Off.of (D := InRegion (S + BitVec.ofNat 64 o) 4) (Loose.owns_word32 _ _) fun y hy hn => ?_
  have h1 := off_word (S := S) (v := 0#64) h
  have h2 : ∃ p, ((S + BitVec.ofNat 64 o) ↦₆₄ 0#64).holds p := ⟨_, by rw [pointsTo64_eq_pointsToBytes]; exact pointsToBytes_holds.mpr ⟨by show 8 ≤ 2 ^ 64; decide, rfl⟩⟩
  obtain ⟨p, hp⟩ := h2
  exact ((Loose.owns_word64 _ _ p hp).1 y).mp (by unfold InRegion at hn ⊢; lia) (h1 p hp y hy)

/-- The words of the state block that the restart reads do not include the number of records. -/
theorem off_state (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (tb p0 s0 ib im : BitVec 64) : Off (S + 1200#64) (StateW S B img g tb p0 s0 ib im) := by
  unfold StateW StoreWords GenWords
  repeat' with_reducible apply Off.sep
  all_goals first | exact off_word (by decide) | exact off_half (by decide)

theorem ex_mono {α : Type _} {P P' : α → SepProp} (h : ∀ a, P a ⊢ P' a) : (∃∗ a, P a) ⊢ ∃∗ a, P' a := fun _ ⟨a, ha⟩ => ⟨a, h a _ ha⟩

theorem ex_pair {α β γ : Type _} (φ : α → β → γ → Prop) (W : α → β → SepProp) (Z : α → β → γ → SepProp) (A B L C : SepProp) :
    (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ (W a b ∗ (A ∗ L)) ∗ (B ∗ C) ∗ Z a b c) = (A ∗ B) ∗ (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ (W a b ∗ L) ∗ C ∗ Z a b c) := by
  rw [sepConj_comm (A ∗ B), sepExists_sepConj]
  refine congrArg SepProp.sepExists (funext fun a => ?_)
  rw [sepExists_sepConj]
  refine congrArg SepProp.sepExists (funext fun b => ?_)
  rw [sepExists_sepConj]
  refine congrArg SepProp.sepExists (funext fun c => ?_)
  ac_rfl

theorem getD_other {ws : List (BitVec 64)} {i : Nat} (h : i ≠ 150) (u : BitVec 64) : (ws.set 150 u).getD i 0#64 = ws.getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

variable [XHost]

/-- The arguments with `u` in the state block and `l` in its copy. -/
def lowHead (h : HeadArgs) (u l : BitVec 64) : HeadArgs :=
  { h with ws := h.ws.set 150 l, vs := h.vs.set 150 u, Rst := ((h.S + 1200#64) ↦₆₄ l) ∗ Less (h.S + 1200#64) (h.ws.getD 150 0#64) h.Rst }

theorem lowHead_ok {h : HeadArgs} {t : MachineData} (H : h.OK t) (u l : BitVec 64) : (lowHead h u l).OK t := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, acc, len, s0, s1, s2, s3, s4, s5, s6, top, al, lo, stk, flag, back, df⟩ := H
  refine ⟨⟨a1, a2, by show (h.ws.set 150 l).length = 512; rw [List.length_set]; exact a3, (getD_other (by decide) l).trans a4, (getD_other (by decide) l).trans a5, ?_, a7⟩, acc,
    by show (h.vs.set 150 u).length = 512; rw [List.length_set]; exact len, (getD_other (by decide) u).trans s0, (getD_other (by decide) u).trans s1, (getD_other (by decide) u).trans s2,
    (getD_other (by decide) u).trans s3, (getD_other (by decide) u).trans s4, (getD_other (by decide) u).trans s5, (getD_other (by decide) u).trans s6, (getD_other (by decide) l).trans top,
    al, lo, stk, flag, back, df⟩
  obtain ⟨K, hK⟩ := word_at 150 h.S h.ws (by rw [a3]; decide)
  show (h.S ↦₆₄* h.ws.set 150 l) ⊢ StateW h.S h.B h.img0 h.g0 h.tb h.p0 h.s0 h.ib h.im ∗ (((h.S + 1200#64) ↦₆₄ l) ∗ Less (h.S + 1200#64) (h.ws.getD 150 0#64) h.Rst)
  rw [hK]
  refine less_take (off_state _ _ _ _ _ _ _ _ _) ?_ l
  have e := hK (h.ws.getD 150 0#64)
  rw [set_same _ (by rw [a3]; decide)] at e
  exact entails_trans (Entails.of_eq e.symm) a6

/-- The memory at `cl_again`, with the two words taken out. -/
theorem lowHead_mem {h : HeadArgs} (h1 : h.ws.length = 512) (h2 : h.vs.length = 512) (u l : BitVec 64) :
    ∃ K : SepProp, h.mem = Pair h.S (h.vs.getD 150 0#64) (h.ws.getD 150 0#64) ∗ K ∧ (lowHead h u l).mem = Pair h.S u l ∗ K := by
  obtain ⟨K1, e1⟩ := word_at 150 h.S h.vs (by rw [h2]; decide)
  obtain ⟨K2, e2⟩ := word_at 150 (h.S + 57737216#64) h.ws (by rw [h1]; decide)
  refine ⟨K1 ∗ (K2 ∗ (Flag h.S h.v ∗ memRegion (h.top - 40#64) 40 ∗ (anyAreas h.S restartAreas ∗ memRegion h.ib h.n ∗ StoreArrays h.B h.img ∗ (h.g.base ↦₆₄* h.g.slots)))), ?_, ?_⟩
  · have a1 := e1 (h.vs.getD 150 0#64)
    have a2 := e2 (h.ws.getD 150 0#64)
    rw [set_same _ (by rw [h2]; decide)] at a1
    rw [set_same _ (by rw [h1]; decide)] at a2
    unfold HeadArgs.mem Pair
    rw [a1, a2]
    generalize Flag h.S h.v = F
    generalize anyAreas h.S restartAreas = F2
    show (((h.S + 1200#64) ↦₆₄ _) ∗ K1) ∗ ((((h.S + 57737216#64) + 1200#64) ↦₆₄ _) ∗ K2) ∗ _ = _
    ac_rfl
  · show (h.S ↦₆₄* h.vs.set 150 u) ∗ ((h.S + 57737216#64) ↦₆₄* h.ws.set 150 l) ∗ Flag h.S h.v ∗ memRegion (h.top - 40#64) 40 ∗ (anyAreas h.S restartAreas ∗ memRegion h.ib h.n ∗
      StoreArrays h.B h.img ∗ (h.g.base ↦₆₄* h.g.slots)) = _
    unfold Pair
    rw [e1, e2]
    generalize Flag h.S h.v = F
    generalize anyAreas h.S restartAreas = F2
    show (((h.S + 1200#64) ↦₆₄ _) ∗ K1) ∗ ((((h.S + 57737216#64) + 1200#64) ↦₆₄ _) ∗ K2) ∗ _ = _
    ac_rfl

/-- What the restart leaves, as a function of the copy's words and of the rest of the block. -/
theorem post_form (h : HeadArgs) (s : MachineData) : ∃ (φ : StoreImg2 → GenImg → List (BitVec 32) → Prop) (W : StoreImg2 → GenImg → SepProp) (Z : StoreImg2 → GenImg → List (BitVec 32) → SepProp),
    ∀ (ws : List (BitVec 64)) (vs : List (BitVec 64)) (A : SepProp), capRestartC.post { h with ws := ws, vs := vs, Rst := A }.toRsArgs s s =
      ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ (W a b ∗ A) ∗ ((h.S + 57737216#64) ↦₆₄* ws) ∗ Z a b c := by
  exact ⟨fun img' g' bv => GenImgsOK2 h.st img' g' ∧ Grow2 h.img0 img' ∧ (∀ j, h.st.top ≤ j → img'.us.getD j 0 = h.img.us.getD j 0) ∧ SameHot h.img0.tapp img'.tapp ∧ SameHot h.img0.tlam img'.tlam ∧
      SameHot h.img0.tpi img'.tpi ∧ SameGen h.g0 g' ∧ img'.top = h.img0.top ∧ img'.limit = h.img0.limit ∧ BvarOK h.st ⟨h.tb, bv⟩,
    fun img' g' => StateW h.S h.B img' g' h.tb h.p0 h.s0 h.ib h.im,
    fun img' g' bv => zeroWords h.S (restartAreas.filter fun p => p.1 ≠ bvarOff) ∗ (ConLecheX86.Prove.Store.pointsToWords32 h.tb bv) ∗ (h.ib ↦₆₄* List.replicate (h.n / 8) 0#64) ∗
      StoreArrays h.B img' ∗ (g'.base ↦₆₄* g'.slots), fun ws vs A => by unfold capRestartC; dsimp only⟩

/-- **The memory behind the restart**, with the two words taken out: with the release's number in them it is what the release says. -/
theorem lowHead_post {h : HeadArgs} (h1 : h.ws.length = 512) (u l : BitVec 64) (s : MachineData) :
    ∃ K : SepProp, (capRestartC.post (lowHead h u l).toRsArgs s s ⊢ Pair h.S l l ∗ K) ∧ (Pair h.S (h.ws.getD 150 0#64) (h.ws.getD 150 0#64) ∗ K ⊢ capRestartC.post h.toRsArgs s s) := by
  obtain ⟨K2, e2⟩ := word_at 150 (h.S + 57737216#64) h.ws (by rw [h1]; decide)
  have a2 := e2 (h.ws.getD 150 0#64)
  rw [set_same _ (by rw [h1]; decide)] at a2
  obtain ⟨φ, W, Z, hp⟩ := post_form h s
  have e3 := hp (h.ws.set 150 l) (h.vs.set 150 u) (((h.S + 1200#64) ↦₆₄ l) ∗ Less (h.S + 1200#64) (h.ws.getD 150 0#64) h.Rst)
  have e4 := hp h.ws h.vs h.Rst
  rw [e2] at e3
  rw [a2] at e4
  refine ⟨∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ (W a b ∗ Less (h.S + 1200#64) (h.ws.getD 150 0#64) h.Rst) ∗ K2 ∗ Z a b c, Entails.of_eq (e3.trans (ex_pair φ W Z _ _ _ K2)),
    entails_trans (Entails.of_eq (ex_pair φ W Z _ _ _ K2).symm) (entails_trans ?_ (Entails.of_eq e4.symm))⟩
  exact ex_mono fun a => ex_mono fun b => ex_mono fun c => sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (less_back _ _ _)))

end Doppio.Par.Second

#print axioms Doppio.Par.Second.lowHead_ok
#print axioms Doppio.Par.Second.lowHead_mem
#print axioms Doppio.Par.Second.lowHead_post
