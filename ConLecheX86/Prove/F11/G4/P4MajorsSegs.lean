import ConLecheX86.Prove.F11.G4.P4Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

theorem majSegs_snoc (x : MjA) (v : TargetMajor) (tm : List (BitVec 64)) :
    ∀ (vs : List TargetMajor) (tms : List (List (BitVec 64))) (r q r' : BitVec 64), vs.length = tms.length →
      (majSegs x vs tms r q ∗ majSegs x [v] [tm] q r') ⊢ majSegs x (vs ++ [v]) (tms ++ [tm]) r r'
  | [], [], r, q, r', _ => by
    simp only [majSegs, List.nil_append]
    exact pure_elim fun h => by subst h; exact entails_refl _
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | v1 :: vs, tm1 :: tms, r, q, r', h => by
    have ih := majSegs_snoc x v tm vs tms
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append]
    rw [majSegs, majSegs]
    rw [sepExists_sepConj]
    refine sepExists_elim fun q1 => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun q2 => ?_
    refine entails_trans ?_ (sepExists_intro q1)
    refine entails_trans ?_ (sepExists_intro q2)
    rw [sepConj_assoc]
    refine pure_elim fun hp => entails_trans ?_ (pure_intro hp)
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
    refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
    exact ih q2 q r' h

/-- **The keys' ds lists, split at key `i`**: those of the first `i` keys, then the rest. -/
theorem keyDsRO_split [XHost] : ∀ (i : Nat) (keys : List ClassKey) (kw : List (BitVec 64)),
    kw.length = 3 * keys.length → i ≤ keys.length →
      keyDsRO kw keys = keyDsRO (kw.take (3 * i)) (keys.take i) ∗ keyDsRO (kw.drop (3 * i)) (keys.drop i)
  | 0, keys, kw, _, _ => by
    simp only [Nat.mul_zero, List.take_zero, List.drop_zero]
    rw [show keyDsRO [] [] = emp from rfl, emp_sepConj]
  | _ + 1, [], _, _, h => by simp at h
  | i + 1, k :: ks, kw, hl, hi => by
    match kw, hl with
    | w0 :: w1 :: w2 :: kw', hl =>
      simp only [List.length_cons] at hl hi
      have ih := keyDsRO_split i ks kw' (by omega) (by omega)
      have e1 : 3 * (i + 1) = 3 * i + 1 + 1 + 1 := by omega
      rw [e1]
      simp only [List.take_succ_cons, List.drop_succ_cons]
      show HsRO w1 k.ds ∗ keyDsRO kw' ks =
        (HsRO w1 k.ds ∗ keyDsRO (kw'.take (3 * i)) (ks.take i)) ∗ keyDsRO (kw'.drop (3 * i)) (ks.drop i)
      rw [sepConj_assoc, ← ih]

/-- **Key `i`'s ds list** at its `KEY_DS` word, out of the keys from `i` on. -/
theorem keyDsRO_cons [XHost] (i : Nat) (keys : List ClassKey) (kw : List (BitVec 64)) (hl : kw.length = 3 * keys.length)
    (hi : i < keys.length) :
    keyDsRO (kw.drop (3 * i)) (keys.drop i) =
      HsRO (kw[3 * i + 1]'(by omega)) (keys[i]).ds ∗ keyDsRO (kw.drop (3 * (i + 1))) (keys.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons (show 3 * i < kw.length by omega),
    List.drop_eq_getElem_cons (show 3 * i + 1 < kw.length by omega),
    List.drop_eq_getElem_cons (show 3 * i + 1 + 1 < kw.length by omega)]
  rw [show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by omega]
  rfl

theorem pointsToWords64RO_append [XHost] : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)),
    (a ↦₆₄ᵣ* (xs ++ ys)) = ((a ↦₆₄ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄ᵣ* ys))
  | a, [], ys => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    rw [pointsToWords64RO_nil, emp_sepConj]
  | a, x :: xs, ys => by
    rw [List.cons_append, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_append (a + 8#64) xs ys,
      sepConj_assoc]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
    omega

/-- **The KEY words of the keys done, one key more.** -/
theorem kpart_succ [XHost] (K : BitVec 64) (kw : List (BitVec 64)) (i : Nat) (h : 3 * i + 2 < kw.length) :
    (K ↦₆₄ᵣ* kw.take (3 * (i + 1))) =
      ((K ↦₆₄ᵣ* kw.take (3 * i)) ∗ ((K + BitVec.ofNat 64 (24 * i)) ↦₆₄ᵣ kw[3 * i]) ∗
        ((K + BitVec.ofNat 64 (24 * i) + 8#64) ↦₆₄ᵣ kw[3 * i + 1]) ∗
        ((K + BitVec.ofNat 64 (24 * i) + 16#64) ↦₆₄ᵣ kw[3 * i + 2])) := by
  have e : kw.take (3 * (i + 1)) = kw.take (3 * i) ++ [kw[3 * i], kw[3 * i + 1], kw[3 * i + 2]] := by
    rw [show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by omega, List.take_add_one, List.take_add_one, List.take_add_one,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.append_assoc, List.singleton_append]
    rfl
  have hl : (kw.take (3 * i)).length = 3 * i := by rw [List.length_take]; omega
  rw [e, pointsToWords64RO_append, hl, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_nil, sepConj_emp, show 8 * (3 * i) = 24 * i by omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- **One key's segment** after the segments of the keys done. -/
theorem majSegs_one [XHost] (x : MjA) (vs : List TargetMajor) (tms : List (List (BitVec 64))) (v : TargetMajor)
    (tm : List (BitVec 64)) (r q q' : BitVec 64) (hl : vs.length = tms.length)
    (hp : TmOK v tm ∧ tmPfvs tm = x.L ∧ tmNfs tm = 0#64 ∧ v.pfvs = x.params ∧ v.nfs = [] ∧
      q.toNat + 64 ≤ q'.toNat) :
    (majSegs x vs tms r q ∗ ((q ↦₆₄* tm) ∗ G4T.IbTargetMajorOf.MajRest (x.ma 0) v tm (q + 64#64) q')) ⊢
      majSegs x (vs ++ [v]) (tms ++ [tm]) r q' := by
  refine entails_trans (sepConj_mono_right ?_) (majSegs_snoc x v tm vs tms r q q' hl)
  simp only [majSegs]
  refine entails_trans ?_ (sepExists_intro q')
  refine entails_trans ?_ (sepExists_intro q')
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine entails_trans ?_ (pure_intro ⟨h1, h2, h3, h4, h5, h6, Nat.le_refl _⟩)
  rw [Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_comm (G4T.IbTargetMajorOf.MajRest _ _ _ _ _) (⌜_⌝),
    pure_sepConj_of_true rfl]
  exact entails_refl _

end ConLecheX86.Prove.F11.G4.P4
