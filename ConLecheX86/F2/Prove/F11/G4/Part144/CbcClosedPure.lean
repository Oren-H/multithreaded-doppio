import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.F2.Prove.F11.StreamClosed (bvP bvAns bvP_eq bvP_of_dec dec_of_view live_ent hdrD_of_ent)

/-! ## The header's range field against the exact bound -/

/-- **The range field is the exact bound below saturation.** In a well-formed store the header word of a live
expression node is the function of its children's headers (`Store.WF.hdr`, `hdrOf`), and that function is the
saturating form of `Expr.bvarBound`: so the field is either `satLbr` or the exact bound, which is then below
`satLbr`. -/
theorem lbr_sat_or_bvP {st : Store} (hwf : st.WF) :
    ∀ h : Handle, (st.viewE? h).isSome = true →
      st.lbr h = satLbr ∨ (st.lbr h = bvP st h ∧ bvP st h < satLbr) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨ent, he, hen⟩ := live_ent hw
    have hlbr : st.lbr h = (hdrOf st (.e w)).lbr := by
      rw [Store.lbr, hdrD_of_ent he, hwf.hdr h ent he, hen]
    have hbv := bvP_eq hwf hw
    have hk := WalkPureAux.kids hwf hw
    have hsat : (0 : Nat) < satLbr := by decide
    have hps : lbrPred satLbr = satLbr := by unfold lbrPred; simp
    cases w with
    | bvar i =>
      have h1 : st.lbr h = min (i + 1) satLbr := by rw [hlbr]; rfl
      have h2 : bvP st h = i + 1 := hbv
      rcases Nat.lt_or_ge (i + 1) satLbr with hlt | hge
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
    | fvar nm ty =>
      have h1 : st.lbr h = 0 := by rw [hlbr]; rfl
      have h2 : bvP st h = 0 := hbv
      exact Or.inr ⟨by omega, by omega⟩
    | sort u =>
      have h1 : st.lbr h = 0 := by rw [hlbr]; rfl
      have h2 : bvP st h = 0 := hbv
      exact Or.inr ⟨by omega, by omega⟩
    | const nm us =>
      have h1 : st.lbr h = 0 := by rw [hlbr]; rfl
      have h2 : bvP st h = 0 := hbv
      exact Or.inr ⟨by omega, by omega⟩
    | natLit v =>
      have h1 : st.lbr h = 0 := by rw [hlbr]; rfl
      have h2 : bvP st h = 0 := hbv
      exact Or.inr ⟨by omega, by omega⟩
    | strLit x =>
      have h1 : st.lbr h = 0 := by rw [hlbr]; rfl
      have h2 : bvP st h = 0 := hbv
      exact Or.inr ⟨by omega, by omega⟩
    | app f c =>
      obtain ⟨⟨hf, hf3⟩, ⟨hc, hc3⟩⟩ := hk
      have h1 : st.lbr h = max (st.lbr f) (st.lbr c) := by rw [hlbr]; rfl
      have h2 : bvP st h = max (bvP st f) (bvP st c) := hbv
      have ihf := ih f (WalkPureAux.lt3 hf3) hf
      have ihc := ih c (WalkPureAux.lt3 hc3) hc
      rcases ihf with hf' | ⟨hf', hf''⟩ <;> rcases ihc with hc' | ⟨hc', hc''⟩ <;>
        first
          | exact Or.inl (by omega)
          | exact Or.inr ⟨by omega, by omega⟩
    | lam ty b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hb, hb3⟩⟩ := hk
      have h1 : st.lbr h = max (st.lbr ty) (lbrPred (st.lbr b)) := by rw [hlbr]; rfl
      have h2 : bvP st h = max (bvP st ty) (bvP st b - 1) := hbv
      have iht := ih ty (WalkPureAux.lt3 ht3) ht
      have ihb := ih b (WalkPureAux.lt3 hb3) hb
      rcases ihb with hb' | ⟨hb', hb''⟩
      · rw [hb', hps] at h1
        rcases iht with ht' | ⟨ht', ht''⟩ <;> exact Or.inl (by omega)
      · rw [hb'] at h1
        simp only [lbrPred] at h1
        rw [if_neg (show bvP st b ≠ satLbr by omega)] at h1
        rcases iht with ht' | ⟨ht', ht''⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
    | forallE ty b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hb, hb3⟩⟩ := hk
      have h1 : st.lbr h = max (st.lbr ty) (lbrPred (st.lbr b)) := by rw [hlbr]; rfl
      have h2 : bvP st h = max (bvP st ty) (bvP st b - 1) := hbv
      have iht := ih ty (WalkPureAux.lt3 ht3) ht
      have ihb := ih b (WalkPureAux.lt3 hb3) hb
      rcases ihb with hb' | ⟨hb', hb''⟩
      · rw [hb', hps] at h1
        rcases iht with ht' | ⟨ht', ht''⟩ <;> exact Or.inl (by omega)
      · rw [hb'] at h1
        simp only [lbrPred] at h1
        rw [if_neg (show bvP st b ≠ satLbr by omega)] at h1
        rcases iht with ht' | ⟨ht', ht''⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
    | letE ty vl b =>
      obtain ⟨⟨ht, ht3⟩, ⟨hvl, hvl3⟩, ⟨hb, hb3⟩⟩ := hk
      have h1 : st.lbr h = max (max (st.lbr ty) (st.lbr vl)) (lbrPred (st.lbr b)) := by rw [hlbr]; rfl
      have h2 : bvP st h = max (max (bvP st ty) (bvP st vl)) (bvP st b - 1) := hbv
      have iht := ih ty (WalkPureAux.lt3 ht3) ht
      have ihv := ih vl (WalkPureAux.lt3 hvl3) hvl
      have ihb := ih b (WalkPureAux.lt3 hb3) hb
      rcases ihb with hb' | ⟨hb', hb''⟩
      · rw [hb', hps] at h1
        rcases iht with ht' | ⟨ht', ht''⟩ <;> rcases ihv with hv' | ⟨hv', hv''⟩ <;>
          exact Or.inl (by omega)
      · rw [hb'] at h1
        simp only [lbrPred] at h1
        rw [if_neg (show bvP st b ≠ satLbr by omega)] at h1
        rcases iht with ht' | ⟨ht', ht''⟩ <;> rcases ihv with hv' | ⟨hv', hv''⟩ <;>
          first
            | exact Or.inl (by omega)
            | exact Or.inr ⟨by omega, by omega⟩
    | proj sn i x =>
      obtain ⟨hx, hx3⟩ := hk
      have h1 : st.lbr h = st.lbr x := by rw [hlbr]; rfl
      have h2 : bvP st h = bvP st x := hbv
      have ihx := ih x (WalkPureAux.lt3 hx3) hx
      rcases ihx with hx' | ⟨hx', hx''⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩

theorem bvAns_eq_zero {st : Store} (hwf : st.WF) {h : Handle} (hv : (st.viewE? h).isSome = true)
    (hz : bvP st h = 0) : bvAns st h = 0 := by
  unfold bvAns
  rcases lbr_sat_or_bvP hwf h hv with hs | ⟨he, -⟩
  · rw [if_pos hs]; exact hz
  · rw [if_neg (by rw [he, hz]; decide)]; rw [he, hz]

/-! ## One more key's ds list in the room -/

/-- One key's segment peeled off the front of `keySegs` (the definition's second equation, by `rfl`). -/
theorem keySegs_cons [XHost] (w1 a1 n1 : BitVec 64) (kw : List (BitVec 64)) (k1 : ClassKey)
    (ks : List ClassKey) (q q' : BitVec 64) :
    keySegs (w1 :: a1 :: n1 :: kw) (k1 :: ks) q q' = ∃∗ q2 : BitVec 64,
      ⌜q.toNat ≤ a1.toNat ∧ a1.toNat + round8 (4 * k1.ds.length) ≤ q2.toNat ∧
          ∀ d ∈ k1.ds, d < 2 ^ 32⌝ ∗
        (memRegion q (a1.toNat - q.toNat) ∗ IbList a1 (k1.ds.map (BitVec.ofNat 32)) ∗
          memRegion (a1 + BitVec.ofNat 64 (4 * k1.ds.length)) (q2.toNat - a1.toNat - 4 * k1.ds.length) ∗
          keySegs kw ks q2 q') := rfl

/-- **A key's segment at the end of the classes' ds lists**: the earlier keys' segments up to `q2`, then the
junk before this key's list, the list itself and the bytes `ib_replace_fvars` left, make the segments of one
key more. -/
theorem keySegs_snoc [XHost] (w0 a n : BitVec 64) (k : ClassKey) :
    ∀ (kw : List (BitVec 64)) (out : List ClassKey) (q q2 q' : BitVec 64), kw.length = 3 * out.length →
      (keySegs kw out q q2 ∗ keySegs [w0, a, n] [k] q2 q') ⊢ keySegs (kw ++ [w0, a, n]) (out ++ [k]) q q'
  | [], [], q, q2, q', _ => by
      simp only [keySegs, List.nil_append]
      exact pure_elim fun h => by subst h; exact entails_refl _
  | [], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _, [], _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], _ :: _, _, _, _, h => by simp only [List.length_cons, List.length_nil] at h; omega
  | w1 :: a1 :: n1 :: kw, k1 :: out, q, q2, q', h => by
      have ih := keySegs_snoc w0 a n k kw out
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at h
      have h' : kw.length = 3 * out.length := by omega
      simp only [List.cons_append]
      rw [keySegs_cons, keySegs_cons, sepExists_sepConj]
      refine sepExists_elim fun q1 => ?_
      refine entails_trans ?_ (sepExists_intro q1)
      rw [sepConj_assoc]
      refine pure_elim fun hp => entails_trans ?_ (pure_intro hp)
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
      refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
      exact ih q1 q2 q' h'

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
