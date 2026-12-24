import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.F5.HasLooseBVarModel2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FreshWords)

namespace ConLecheX86.F2.Prove.Kept.WcorePut
open_if_ns ConLecheX86.Prove.Kept.WcorePut ConLecheX86.Prove.Kept ConLecheX86.Prove

/-- The text's 12-byte test (`movzbl`, `subl $5`, `cmpl $2`, `jbe`): the jump is NOT taken exactly when the tag is
not 5, 6 or 7. -/
theorem tag_ult (us : List (BitVec 32)) (j : Nat) :
    (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) - 5#32) = !smallU us j := by
  unfold smallU
  generalize us.getD j 0#32 = u
  have hb : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [BitVec.ult, BitVec.toNat_sub, hb]
  have := Nat.mod_lt u.toNat (show 0 < 256 by decide)
  by_cases h1 : 5 ≤ u.toNat % 256 <;> by_cases h2 : u.toNat % 256 ≤ 7 <;> simp [h1, h2] <;> omega

/-- Clearing bit 10 leaves the tag byte. -/
theorem and_nres_low (u : BitVec 32) : (u &&& ~~~1024#32).toNat % 256 = u.toNat % 256 := by
  rw [BitVec.toNat_and]
  have e : (~~~1024#32 : BitVec 32).toNat = 4294966271 := by decide
  rw [e, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_assoc]
  congr 1

/-- `kr_fresh` keeps every tag byte (it clears bit 10 of header units only). -/
theorem freshW_small {st : Store} {us us1 : List (BitVec 32)} (hf : ConLecheX86.F2.Prove.Kept.Fresh.FreshW st us us1)
    (h : Nat) : smallU us1 h = smallU us h := by
  unfold smallU
  rcases hf.2 h with e | ⟨_, e⟩
  · rw [e]
  · rw [e, and_nres_low]

/-- The write's unit `h + 5` lies in the arena when the live expression node `h` is not 12 bytes: such a node takes
`2 * words ≥ 6` units (`live_facts2`, the first pilot's view fact). -/
theorem bound5 {st : Store} {img : StoreImg2} {h : Nat} (hok : StoreImgOK2 st img) (hd : (st.decodeE h).isSome)
    (hs : smallU img.us h = false) : h + 5 < img.us.length := by
  obtain ⟨v, hv⟩ := ConLecheX86.F2.Prove.F5.HLB.view_of_decodeE hd
  obtain ⟨htag, -, -, h2, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [fld_hdrAt_tag] at htag
  simp only [smallU] at hs
  cases v <;> simp_all [tagOf, Node.units, Node.small, Node.words] <;> (try split at h2) <;> omega

/-- The text's 12-byte test is the model's: on a live expression node the tag byte's test `smallU` is
`Node.small` (application, lambda, pi), by the header view (`ArenaOK2`; regress' open fact U4 for this routine). -/
theorem smallU_of_view {st : Store} {img : StoreImg2} {h : Nat} {v : NodeE} (hok : StoreImgOK2 st img)
    (hv : st.viewE? h = some v) : smallU img.us h = (Node.e v).small := by
  obtain ⟨htag, -, -, -, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  rw [fld_hdrAt_tag] at htag
  have htag' : (img.us.getD h 0#32).toNat % 256 = tagOf (.e v) := htag
  simp only [smallU, htag']
  cases v <;> rfl

/-- **The kept half of a node that the test calls long may be written**: words 16 and 20 of the live expression `h`. -/
theorem half_wr [X86WP.XHost] {B S i : BitVec 64} {st : Store} {img : StoreImg2} {h : Nat} (hacc : StoreAcc2 B S img) (hok : StoreImgOK2 st img) (hE : (st.decodeE h).isSome)
    (hs : smallU img.us h = false) (hi : i.toNat = h) : X86WP.WrOK (B + i * 4#64 + 16#64) 4 ∧ X86WP.WrOK (B + i * 4#64 + 20#64) 4 := by
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hE
  rw [smallU_of_view hok hv] at hs
  have hk := hacc.nodes hok
  have hn := viewE?_some.mp hv
  exact ⟨hk.t1 hn hs hi, hk.t2 hn hs hi⟩

theorem post_lift {P P' : Store → StoreImg2 → Prop} {Q Q' : Store → StoreImg2 → SepProp} {F : SepProp}
    (h : ∀ a b, P a b → P' a b ∧ ((Q a b ∗ F) ⊢ Q' a b)) :
    ((∃∗ a, ∃∗ b, ⌜P a b⌝ ∗ Q a b) ∗ F) ⊢ ∃∗ a, ∃∗ b, ⌜P' a b⌝ ∗ Q' a b := by
  rw [SepProp.sepExists_sepConj]
  refine SepProp.sepExists_elim (fun a => ?_)
  rw [SepProp.sepExists_sepConj]
  refine SepProp.sepExists_elim (fun b => ?_)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro a)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro b)
  rw [SepProp.sepConj_assoc]
  refine SepProp.pure_elim (fun hP => ?_)
  obtain ⟨hP', hQ⟩ := h a b hP
  exact SepProp.entails_trans hQ (SepProp.pure_intro hP')

end ConLecheX86.F2.Prove.Kept.WcorePut
