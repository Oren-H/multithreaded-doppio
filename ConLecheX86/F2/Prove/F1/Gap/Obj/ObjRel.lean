import ConLecheX86.F2.Prove.F1.Gap.Obj.DescId
import ConLecheX86.F2.Prove.F1.Gap.IdListC

open Kraken.X64

open ConLeche ConLeche.Frontend
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLecheX86.F2.Prove.F1.Gap (Rd Rd.stands Pairs)
open ConLecheX86.Prove.F1.NatList (numJ)

namespace ConLecheX86.Prove.F1.PlacedObj

/-! ## Two objects, equal once looked up -/

/-- The two objects are equal once their numbers are looked up. -/
def ObjR (q : Rd) : ObjRec → ObjRec → Prop
  | .ty a, .ty b => typeIds q.m.names.word q.m.exprs.word a = typeIds q.r.names.word q.r.exprs.word b
  | .ct a, .ct b => ctorIds q.m.names.word q.m.exprs.word a = ctorIds q.r.names.word q.r.exprs.word b
  | .rc a, .rc b => recIds q.m.names.word q.m.exprs.word a = recIds q.r.names.word q.r.exprs.word b
  | .ru a, .ru b => ruleIds q.m.names.word q.m.exprs.word a = ruleIds q.r.names.word q.r.exprs.word b
  | .ind ts cs rs, .ind ts' cs' rs' =>
    declIds q.m.names.word q.m.exprs.word (.ind ts cs rs) = declIds q.r.names.word q.r.exprs.word (.ind ts' cs' rs')
  | _, _ => False

/-- **The value `v` of the text and the same by places, `w`**, as objects of the kind `s`. -/
def ObjV (q : Rd) (s : Nat) (v w : Json) : Prop := ∀ o', decodeK s w = .ok o' → ∃ o, decodeK s v = .ok o ∧ ObjR q o o'

def VR (q : Rd) (k j : Nat) (v w : Json) : Prop :=
  if (rowOf k j).vk = 4 then ∃ vs ws, v = .arr vs ∧ w = .arr ws ∧ Pairs (ObjV q (rowOf k j).sub) vs ws
  else if (rowOf k j).vk = 3 then ∃ us ps : List Nat, v = .arr (us.map numJ) ∧ w = .arr (ps.map numJ) ∧ Pairs (q.stands (idk k j)) us ps
  else if idk k j = 0 then v = w
  else ∃ u p : Nat, v = .num (u : Int) ∧ w = .num (p : Int) ∧ q.stands (idk k j) u p

/-- **The members of an object, one by one.** -/
def KR (q : Rd) (k : Nat) (kvs kws : List (String × Json)) : Prop :=
  Pairs (fun a b => a.1 = b.1 ∧ ∃ j, j < (tabOf k).m ∧ Key.ofString a.1 = keyOf k j ∧ VR q k j a.2 b.2) kvs kws

theorem KR.snoc {q : Rd} {k j : Nat} {kvs kws : List (String × Json)} {key : String} {v w : Json} (h : KR q k kvs kws) (hj : j < (tabOf k).m)
    (hk : Key.ofString key = keyOf k j) (hv : VR q k j v w) : KR q k (kvs ++ [(key, v)]) (kws ++ [(key, w)]) :=
  Pairs.snoc h ⟨rfl, j, hj, hk, hv⟩

/-! ## Looking up -/

section Words
variable {q : Rd}

theorem word1 {u p : Nat} (h : q.stands 1 u p) : q.m.names.word u = q.r.names.word p := (Stands.word h).symm

theorem word3 {u p : Nat} (h : q.stands 3 u p) : q.m.exprs.word u = q.r.exprs.word p := (Stands.word h).symm

theorem words1 {us ps : List Nat} (h : Pairs (q.stands 1) us ps) : us.map q.m.names.word = ps.map q.r.names.word := (h.mono fun _ _ => word1).map_eq

end Words

/-! ## Lists of objects -/

/-- The list of the text decodes when the list by places does, and to objects that are the same once looked up. -/
theorem list_rel {q : Rd} {β β' : Type} {d : Json → Except DecodeErr β} {g : β → ObjRec} {s : Nat} (hd : ∀ v, decodeK s v = g <$> d v) {F F' : β → β'}
    (hR : ∀ o b', ObjR q o (g b') → ∀ b, o = g b → F b = F' b') {vs ws : List Json} (h : Pairs (ObjV q s) vs ws) :
    ∀ {bs' : List β}, ws.mapM d = .ok bs' → ∃ bs, vs.mapM d = .ok bs ∧ bs.map F = bs'.map F' := by
  induction h with
  | nil => intro bs' hb; rw [List.mapM_nil] at hb; cases hb; exact ⟨[], rfl, rfl⟩
  | @cons v w vs ws hv _ ih =>
    intro bs' hb
    rw [List.mapM_cons] at hb
    cases hw : d w with
    | error e => rw [hw] at hb; cases hb
    | ok b' =>
      cases hr : ws.mapM d with
      | error e => rw [hw, hr] at hb; cases hb
      | ok bs1' =>
        rw [hw, hr] at hb; cases hb
        obtain ⟨o, ho, hor⟩ := hv (g b') (by rw [hd, hw]; rfl)
        rw [hd] at ho
        cases hv' : d v with
        | error e => rw [hv'] at ho; cases ho
        | ok b =>
          rw [hv'] at ho; cases ho
          obtain ⟨bs, h1, h2⟩ := ih hr
          exact ⟨b :: bs, by rw [List.mapM_cons, hv', h1]; rfl, by rw [List.map_cons, List.map_cons, h2, hR _ _ hor _ rfl]⟩

theorem decodeList_arr {β : Type} {d : Json → Except DecodeErr β} {ws : List Json} {bs : List β} (h : decodeList d (.arr ws) = some bs) : ws.mapM d = .ok bs := by
  unfold decodeList at h
  cases hw : ws.mapM d with
  | error e => rw [hw] at h; cases h
  | ok b => rw [hw] at h; cases h; rfl

theorem decodeList_ok {β : Type} {d : Json → Except DecodeErr β} {ws : List Json} {bs : List β} (h : ws.mapM d = .ok bs) : decodeList d (.arr ws) = some bs := by
  unfold decodeList; rw [h]; rfl

/-! ## One field -/

section Rows
variable {q : Rd} {k j : Nat} {v w : Json}

theorem vr_same (h : VR q k j v w) (h4 : (rowOf k j).vk ≠ 4 := by decide) (h3 : (rowOf k j).vk ≠ 3 := by decide) (h0 : idk k j = 0 := by decide) : v = w := by
  unfold VR at h
  rwa [ite_eq_right h4, ite_eq_right h3, ite_eq_left h0] at h

theorem vr_num (κ : Nat) (h : VR q k j v w) (h4 : (rowOf k j).vk ≠ 4 := by decide) (h3 : (rowOf k j).vk ≠ 3 := by decide) (h0 : idk k j ≠ 0 := by decide)
    (hκ : idk k j = κ := by decide) : ∃ u p : Nat, v = .num (u : Int) ∧ w = .num (p : Int) ∧ q.stands κ u p := by
  unfold VR at h
  rwa [ite_eq_right h4, ite_eq_right h3, ite_eq_right h0, hκ] at h

theorem vr_nums (h : VR q k j v w) (h3 : (rowOf k j).vk = 3 := by decide) (hκ : idk k j = 1 := by decide) :
    ∃ us ps : List Nat, v = .arr (us.map numJ) ∧ w = .arr (ps.map numJ) ∧ Pairs (q.stands 1) us ps := by
  unfold VR at h
  rwa [ite_eq_right (by omega), ite_eq_left h3, hκ] at h

theorem vr_objs (s : Nat) (h : VR q k j v w) (h4 : (rowOf k j).vk = 4 := by decide) (hs : (rowOf k j).sub = s := by decide) :
    ∃ vs ws, v = .arr vs ∧ w = .arr ws ∧ Pairs (ObjV q s) vs ws := by
  unfold VR at h
  rwa [ite_eq_left h4, hs] at h

end Rows

theorem cong2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (ha : a = a') (hb : b = b') : f a b = f a' b' := by rw [ha, hb]

/-- A type's record without its name and its type. -/
def bareTy (t : IndTypeRec) : IndTypeRec := { t with cv := ⟨0, t.cv.levelParams, 0⟩ }

/-- A constructor's record without its name and its type. -/
def bareCt (t : IndCtorRec) : IndCtorRec := { t with cv := ⟨0, t.cv.levelParams, 0⟩ }

/-- A recursor's record without its name and its type. -/
def bareRc (t : IndRecRec) : IndRecRec := { t with cv := ⟨0, t.cv.levelParams, 0⟩ }

/-- **The states of the two decodings are the same once looked up**, as far as the rows `D` go. -/
def StO (q : Rd) (D : Nat → Prop) : ObjRec → ObjRec → Prop
  | .ty a, .ty b => bareTy (typeIds q.m.names.word q.m.exprs.word a) = bareTy (typeIds q.r.names.word q.r.exprs.word b) ∧
    (D 6 → q.m.names.word a.cv.name = q.r.names.word b.cv.name) ∧ (D 10 → q.m.exprs.word a.cv.type = q.r.exprs.word b.cv.type)
  | .ct a, .ct b => bareCt (ctorIds q.m.names.word q.m.exprs.word a) = bareCt (ctorIds q.r.names.word q.r.exprs.word b) ∧
    (D 4 → q.m.names.word a.cv.name = q.r.names.word b.cv.name) ∧ (D 7 → q.m.exprs.word a.cv.type = q.r.exprs.word b.cv.type)
  | .rc a, .rc b => bareRc (recIds q.m.names.word q.m.exprs.word a) = bareRc (recIds q.r.names.word q.r.exprs.word b) ∧
    (D 4 → q.m.names.word a.cv.name = q.r.names.word b.cv.name) ∧ (D 10 → q.m.exprs.word a.cv.type = q.r.exprs.word b.cv.type)
  | .ru a, .ru b => a.nfields = b.nfields ∧ (D 0 → q.m.names.word a.ctor = q.r.names.word b.ctor) ∧ (D 2 → q.m.exprs.word a.rhs = q.r.exprs.word b.rhs)
  | .ind ts cs rs, .ind ts' cs' rs' => ts.map (typeIds q.m.names.word q.m.exprs.word) = ts'.map (typeIds q.r.names.word q.r.exprs.word) ∧
    cs.map (ctorIds q.m.names.word q.m.exprs.word) = cs'.map (ctorIds q.r.names.word q.r.exprs.word) ∧ rs.map (recIds q.m.names.word q.m.exprs.word) = rs'.map (recIds q.r.names.word q.r.exprs.word)
  | _, _ => False

/-- The states of kind `k`. -/
def StR (q : Rd) (k : Nat) (D : Nat → Prop) (st st' : (kindOf k).σ) : Prop := StO q D ((kindOf k).fin st) ((kindOf k).fin st')

theorem stR_init (q : Rd) {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : StR q k (fun _ => False) (kindOf k).init (kindOf k).init := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨rfl, by first | exact rfl | exact False.elim, by first | exact rfl | exact False.elim⟩

/-- **A field reads the text's value as it reads the same by places**, and the states stay the same once looked up. -/
def FieldR (q : Rd) (k j : Nat) (f : Field (kindOf k).σ) : Prop :=
  f.mask.toNat = 2 ^ j ∧ ∀ v w (D : Nat → Prop) st st' s2', VR q k j v w → StR q k D st st' → f.read w st' = some s2' →
    ∃ s2, f.read v st = some s2 ∧ StR q k (fun i => i = j ∨ D i) s2 s2'

theorem fieldR_of {q : Rd} {k j : Nat} {α : Type} {mask : UInt32} {get : Json → Option α} {set : α → (kindOf k).σ → (kindOf k).σ} (hm : mask.toNat = 2 ^ j)
    (h : ∀ v w, VR q k j v w → ∀ x', get w = some x' → ∃ x, get v = some x ∧
      ∀ (D : Nat → Prop) st st', StR q k D st st' → StR q k (fun i => i = j ∨ D i) (set x st) (set x' st')) :
    FieldR q k j (Field.of mask get set) := by
  refine ⟨hm, fun v w D st st' s2' hv hst hr => ?_⟩
  simp only [Field.of] at hr ⊢
  cases hg : get w with
  | none => rw [hg] at hr; cases hr
  | some x' =>
    rw [hg] at hr; cases hr
    obtain ⟨x, hx, hs⟩ := h v w hv x' hg
    exact ⟨set x st, by rw [hx]; rfl, hs D st st' hst⟩

/-- Another row's fact, behind one more row. -/
theorem skip {D : Nat → Prop} {i j : Nat} {P : Prop} (h : D i → P) (hij : i ≠ j) : (fun i => i = j ∨ D i) i → P := fun h' => h (h'.resolve_left hij)

/-- The fields of kind 1. -/
theorem field_type (q : Rd) : ∀ j, j < (tabOf 1).m → ∃ f, (kindOf 1).fields (keyOf 1 j) = some f ∧ FieldR q 1 j f
  | 0, _ => by
    rw [show keyOf 1 0 = .kAll by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndTypeRec) x => { t with all := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 1, _ => by
    rw [show keyOf 1 1 = .kCtors by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndTypeRec) x => { t with ctors := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 2, _ => by
    rw [show keyOf 1 2 = .kIsRec by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with isRec := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 3, _ => by
    rw [show keyOf 1 3 = .kIsReflexive by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 4, _ => by
    rw [show keyOf 1 4 = .kIsUnsafe by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with isUnsafe := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 5, _ => by
    rw [show keyOf 1 5 = .kLevelParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndTypeRec) x => { t with cv.levelParams := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 6, _ => by
    rw [show keyOf 1 6 = .kName by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 1 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, fun _ => word1 hs, skip h3 (by decide)⟩⟩
  | 7, _ => by
    rw [show keyOf 1 7 = .kNumIndices by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with numIndices := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 8, _ => by
    rw [show keyOf 1 8 = .kNumNested by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with numNested := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 9, _ => by
    rw [show keyOf 1 9 = .kNumParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with numParams := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 10, _ => by
    rw [show keyOf 1 10 = .kType by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 3 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, skip h2 (by decide), fun _ => word3 hs⟩⟩
  | 11, _ => by
    rw [show keyOf 1 11 = .kIsImpredicative by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with isImpredicative := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 12, _ => by
    rw [show keyOf 1 12 = .kIsK by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with isK := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 13, _ => by
    rw [show keyOf 1 13 = .kHasProjections by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with hasProjections := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 14, _ => by
    rw [show keyOf 1 14 = .kHasEta by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with hasEta := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 15, _ => by
    rw [show keyOf 1 15 = .kHasLargeElim by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndTypeRec => { t with hasLargeElim := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | n + 16, h => absurd h (by show ¬ n + 16 < 16; omega)

/-- The fields of kind 2. -/
theorem field_ctor (q : Rd) : ∀ j, j < (tabOf 2).m → ∃ f, (kindOf 2).fields (keyOf 2 j) = some f ∧ FieldR q 2 j f
  | 0, _ => by
    rw [show keyOf 2 0 = .kCidx by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndCtorRec => { t with cidx := some x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 1, _ => by
    rw [show keyOf 2 1 = .kInduct by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 1 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndCtorRec) x => { t with induct := x }) h1 (congrArg some (word1 hs)), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 2, _ => by
    rw [show keyOf 2 2 = .kIsUnsafe by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndCtorRec => { t with isUnsafe := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 3, _ => by
    rw [show keyOf 2 3 = .kLevelParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndCtorRec) x => { t with cv.levelParams := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 4, _ => by
    rw [show keyOf 2 4 = .kName by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 1 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, fun _ => word1 hs, skip h3 (by decide)⟩⟩
  | 5, _ => by
    rw [show keyOf 2 5 = .kNumFields by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndCtorRec => { t with numFields := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 6, _ => by
    rw [show keyOf 2 6 = .kNumParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndCtorRec => { t with numParams := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 7, _ => by
    rw [show keyOf 2 7 = .kType by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 3 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, skip h2 (by decide), fun _ => word3 hs⟩⟩
  | n + 8, h => absurd h (by show ¬ n + 8 < 8; omega)

/-- The fields of kind 3. -/
theorem field_rec (q : Rd) : ∀ j, j < (tabOf 3).m → ∃ f, (kindOf 3).fields (keyOf 3 j) = some f ∧ FieldR q 3 j f
  | 0, _ => by
    rw [show keyOf 3 0 = .kAll by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndRecRec) x => { t with all := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 1, _ => by
    rw [show keyOf 3 1 = .kIsUnsafe by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with isUnsafe := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 2, _ => by
    rw [show keyOf 3 2 = .kK by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with k := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 3, _ => by
    rw [show keyOf 3 3 = .kLevelParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    rw [natList?_numJ] at hx; cases hx
    exact ⟨us, natList?_numJ us, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndRecRec) x => { t with cv.levelParams := x }) h1 (words1 hs), skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 4, _ => by
    rw [show keyOf 3 4 = .kName by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 1 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, fun _ => word1 hs, skip h3 (by decide)⟩⟩
  | 5, _ => by
    rw [show keyOf 3 5 = .kNumIndices by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with numIndices := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 6, _ => by
    rw [show keyOf 3 6 = .kNumMinors by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with numMinors := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 7, _ => by
    rw [show keyOf 3 7 = .kNumMotives by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with numMotives := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 8, _ => by
    rw [show keyOf 3 8 = .kNumParams by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨congrArg (fun t : IndRecRec => { t with numParams := x' }) h1, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 9, _ => by
    rw [show keyOf 3 9 = .kRules by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨vs, ws, rfl, rfl, hs⟩ := vr_objs 4 h
    obtain ⟨bs, e1, e2⟩ := list_rel (F := ruleIds q.m.names.word q.m.exprs.word) (F' := ruleIds q.r.names.word q.r.exprs.word) decodeK_ru (fun o b' hr b e => by subst e; exact hr) hs (decodeList_arr hx)
    exact ⟨bs, decodeList_ok e1, fun D a b ⟨h1, h2, h3⟩ => ⟨cong2 (fun (t : IndRecRec) x => { t with rules := x }) h1 e2, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 10, _ => by
    rw [show keyOf 3 10 = .kType by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 3 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, skip h2 (by decide), fun _ => word3 hs⟩⟩
  | n + 11, h => absurd h (by show ¬ n + 11 < 11; omega)

/-- The fields of kind 4. -/
theorem field_rule (q : Rd) : ∀ j, j < (tabOf 4).m → ∃ f, (kindOf 4).fields (keyOf 4 j) = some f ∧ FieldR q 4 j f
  | 0, _ => by
    rw [show keyOf 4 0 = .kCtor by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 1 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, fun _ => word1 hs, skip h3 (by decide)⟩⟩
  | 1, _ => by
    rw [show keyOf 4 1 = .kNfields by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b ⟨h1, h2, h3⟩ => ⟨rfl, skip h2 (by decide), skip h3 (by decide)⟩⟩
  | 2, _ => by
    rw [show keyOf 4 2 = .kRhs by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨u, p, rfl, rfl, hs⟩ := vr_num 3 h
    rw [nat?_num] at hx; cases hx
    exact ⟨u, nat?_num u, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, skip h2 (by decide), fun _ => word3 hs⟩⟩
  | n + 3, h => absurd h (by show ¬ n + 3 < 3; omega)

/-- The fields of kind 5. -/
theorem field_ind (q : Rd) : ∀ j, j < (tabOf 5).m → ∃ f, (kindOf 5).fields (keyOf 5 j) = some f ∧ FieldR q 5 j f
  | 0, _ => by
    rw [show keyOf 5 0 = .kAll by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨us, ps, rfl, rfl, hs⟩ := vr_nums h
    exact ⟨us, natList?_numJ us, fun D a b h => h⟩
  | 1, _ => by
    rw [show keyOf 5 1 = .kCtors by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨vs, ws, rfl, rfl, hs⟩ := vr_objs 2 h
    obtain ⟨bs, e1, e2⟩ := list_rel (F := ctorIds q.m.names.word q.m.exprs.word) (F' := ctorIds q.r.names.word q.r.exprs.word) decodeK_ct (fun o b' hr b e => by subst e; exact hr) hs (decodeList_arr hx)
    exact ⟨bs, decodeList_ok e1, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, e2, h3⟩⟩
  | 2, _ => by
    rw [show keyOf 5 2 = .kIsUnsafe by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    exact ⟨x', by rw [vr_same h]; exact hx, fun D a b h => h⟩
  | 3, _ => by
    rw [show keyOf 5 3 = .kRecs by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨vs, ws, rfl, rfl, hs⟩ := vr_objs 3 h
    obtain ⟨bs, e1, e2⟩ := list_rel (F := recIds q.m.names.word q.m.exprs.word) (F' := recIds q.r.names.word q.r.exprs.word) decodeK_rc (fun o b' hr b e => by subst e; exact hr) hs (decodeList_arr hx)
    exact ⟨bs, decodeList_ok e1, fun D a b ⟨h1, h2, h3⟩ => ⟨h1, h2, e2⟩⟩
  | 4, _ => by
    rw [show keyOf 5 4 = .kTypes by decide]
    refine ⟨_, rfl, fieldR_of rfl fun v w h x' hx => ?_⟩
    obtain ⟨vs, ws, rfl, rfl, hs⟩ := vr_objs 1 h
    obtain ⟨bs, e1, e2⟩ := list_rel (F := typeIds q.m.names.word q.m.exprs.word) (F' := typeIds q.r.names.word q.r.exprs.word) decodeK_ty (fun o b' hr b e => by subst e; exact hr) hs (decodeList_arr hx)
    exact ⟨bs, decodeList_ok e1, fun D a b ⟨h1, h2, h3⟩ => ⟨e2, h2, h3⟩⟩
  | n + 5, h => absurd h (by show ¬ n + 5 < 5; omega)

/-- **Every row's field** reads the text's value as it reads the same by places. -/
theorem field_rel (q : Rd) {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (tabOf k).m) : ∃ f, (kindOf k).fields (keyOf k j) = some f ∧ FieldR q k j f := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact field_type q j hj
  · exact field_ctor q j hj
  · exact field_rec q j hj
  · exact field_rule q j hj
  · exact field_ind q j hj

/-! ## All members, and the object -/

theorem members_rel {q : Rd} {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {kvs kws : List (String × Json)} (h : KR q k kvs kws) :
    ∀ {seen s2 : UInt32} {D : Nat → Prop} {st st' st2' : (kindOf k).σ}, (∀ i, seen.toNat.testBit i = true → D i) → StR q k D st st' →
      decodeMembers (kindOf k).fields kws seen st' = .ok (s2, st2') →
      ∃ st2 D', decodeMembers (kindOf k).fields kvs seen st = .ok (s2, st2) ∧ (∀ i, s2.toNat.testBit i = true → D' i) ∧ StR q k D' st2 st2' := by
  induction h with
  | nil => intro seen s2 D st st' st2' hD hst hd; rw [decodeMembers] at hd; cases hd; exact ⟨st, D, rfl, hD, hst⟩
  | @cons a b as bs hab _ ih =>
    intro seen s2 D st st' st2' hD hst hd
    obtain ⟨ka, v⟩ := a
    obtain ⟨kb, w⟩ := b
    obtain ⟨hk, j, hj, hkey, hv⟩ := hab
    dsimp only at hk hkey hv
    subst hk
    obtain ⟨f, hf, hm, hfr⟩ := field_rel q h1 h5 hj
    rw [decodeMembers, hkey, hf] at hd ⊢
    dsimp only at hd ⊢
    split at hd
    · cases hd
    · rename_i hs
      rw [ite_eq_right hs]
      cases hr : f.read w st' with
      | none => rw [hr] at hd; cases hd
      | some s1' =>
        rw [hr] at hd
        obtain ⟨s1, e1, h1'⟩ := hfr v w D st st' s1' hv hst hr
        rw [e1]
        refine ih (fun i hi => ?_) h1' hd
        rw [UInt32.toNat_or, hm, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
        rcases hi with hi | hi
        · exact .inr (hD i hi)
        · exact .inl (of_decide_eq_true hi).symm

theorem stO_done {q : Rd} {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {D : Nat → Prop} {s2 : UInt32} {st st' : (kindOf k).σ} (hD : ∀ i, s2.toNat.testBit i = true → D i)
    (hreq : s2 &&& (kindOf k).req = (kindOf k).req) (h : StR q k D st st') : ObjR q ((kindOf k).fin st) ((kindOf k).fin st') := by
  have hb : ∀ i, (kindOf k).req.toNat.testBit i = true → D i := fun i hi => hD i (by
    have e := congrArg (fun r : UInt32 => r.toNat.testBit i) hreq
    simp only [UInt32.toNat_and, Nat.testBit_and, hi, Bool.and_true] at e
    exact e)
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e1, e2, e3⟩ := h
    exact cong2 (fun (t : IndTypeRec) (x : Nat × Nat) => { t with cv := ⟨x.1, t.cv.levelParams, x.2⟩ }) e1 (cong2 Prod.mk (e2 (hb 6 (by decide))) (e3 (hb 10 (by decide))))
  · obtain ⟨e1, e2, e3⟩ := h
    exact cong2 (fun (t : IndCtorRec) (x : Nat × Nat) => { t with cv := ⟨x.1, t.cv.levelParams, x.2⟩ }) e1 (cong2 Prod.mk (e2 (hb 4 (by decide))) (e3 (hb 7 (by decide))))
  · obtain ⟨e1, e2, e3⟩ := h
    exact cong2 (fun (t : IndRecRec) (x : Nat × Nat) => { t with cv := ⟨x.1, t.cv.levelParams, x.2⟩ }) e1 (cong2 Prod.mk (e2 (hb 4 (by decide))) (e3 (hb 10 (by decide))))
  · obtain ⟨e1, e2, e3⟩ := h
    exact cong2 (fun (n : Nat) (x : Nat × Nat) => (⟨x.1, n, x.2⟩ : RuleRec)) e1 (cong2 Prod.mk (e2 (hb 0 (by decide))) (e3 (hb 2 (by decide))))
  · obtain ⟨e1, e2, e3⟩ := h
    show DeclRec.ind _ _ _ = DeclRec.ind _ _ _
    rw [e1, e2, e3]

/-- **The object of the text decodes when the object by places does**, and the two are the same once looked up. -/
theorem objV_obj {q : Rd} {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {kvs kws : List (String × Json)} (h : KR q k kvs kws) : ObjV q k (.obj kvs) (.obj kws) := by
  intro o' ho
  rw [dec_kind] at ho ⊢
  simp only [decodeObject] at ho ⊢
  cases hd : decodeMembers (kindOf k).fields kws 0 (kindOf k).init with
  | error e => rw [hd] at ho; cases ho
  | ok p =>
    obtain ⟨s2, st2'⟩ := p
    rw [hd] at ho
    obtain ⟨st2, D', e1, e2, e3⟩ := members_rel h1 h5 h (D := fun _ => False) (fun i hi => by simp at hi) (stR_init q h1 h5) hd
    rw [e1]
    change (if (s2 &&& (kindOf k).req) != (kindOf k).req then Except.error DecodeErr.missingKey else Except.ok ((kindOf k).fin st2')) = Except.ok o' at ho
    change ∃ o, (if (s2 &&& (kindOf k).req) != (kindOf k).req then Except.error DecodeErr.missingKey else Except.ok ((kindOf k).fin st2)) = Except.ok o ∧ ObjR q o o'
    split at ho
    · cases ho
    · rename_i hq
      cases ho
      rw [ite_eq_right hq]
      exact ⟨_, rfl, stO_done h1 h5 e2 (by simpa using hq) e3⟩

end ConLecheX86.Prove.F1.PlacedObj
