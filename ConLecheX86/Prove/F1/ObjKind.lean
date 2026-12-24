import ConLecheX86.Prove.F1.ObjFrame
import ConLecheX86.Prove.F1.NatListLemmas
import ConLecheX86.Prove.F1.PiKey

open Kraken.X64

open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Key

/-! ## Rows and keys -/

/-- The default row (outside a table). -/
def row0 : Desc.Row := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Row `j` of kind `k`'s descriptor. -/
def rowOf (k j : Nat) : Desc.Row := (Desc.tabOf k).rows.getD j row0

/-- The words a row's value takes in the block: one for a NAT or a BOOL, two (pointer, count) for a list. -/
def width (ρ : Desc.Row) : Nat := if ρ.vk ≤ 2 then 1 else 2

/-- The spellings of kind `k`'s keys, in row order (pi_desc.s). -/
def spells (k : Nat) : List String :=
  if k = 1 then ["all", "ctors", "isRec", "isReflexive", "isUnsafe", "levelParams", "name", "numIndices",
    "numNested", "numParams", "type", "isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]
  else if k = 2 then ["cidx", "induct", "isUnsafe", "levelParams", "name", "numFields", "numParams", "type"]
  else if k = 3 then ["all", "isUnsafe", "k", "levelParams", "name", "numIndices", "numMinors", "numMotives",
    "numParams", "rules", "type"]
  else if k = 4 then ["ctor", "nfields", "rhs"]
  else ["all", "ctors", "isUnsafe", "recs", "types"]

def spell (k j : Nat) : String := (spells k).getD j ""

def keyOf (k j : Nat) : Key := Key.ofString (spell k j)

/-- The rows' words as `pi_key` reads them (from word 4 of the descriptor). -/
def rowsW (k : Nat) : List (BitVec 64) := (Desc.descWords k).drop 4

/-- Every row's spelling is letters, at most 15, with the row's PACK. -/
instance : DecidablePred IsLetter := fun c => by unfold IsLetter; infer_instance

theorem spell_pack_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (Desc.tabOf k).m,
    PACK (spell k j).toList = rowPack (rowsW k) j ∧ (∀ c ∈ (spell k j).toList, IsLetter c) ∧
    (spell k j).toList.length ≤ 15 := by
  decide +kernel

theorem mem15 {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) : k ∈ [1, 2, 3, 4, 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem spell_pack (k : Nat) (h1 : 1 ≤ k) (h5 : k ≤ 5) (j : Nat) (hj : j < (Desc.tabOf k).m) :
    PACK (spell k j).toList = rowPack (rowsW k) j ∧ (∀ c ∈ (spell k j).toList, IsLetter c) ∧
    (spell k j).toList.length ≤ 15 :=
  spell_pack_l k (mem15 h1 h5) j (List.mem_range.mpr hj)

theorem rows_ok_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (Desc.tabOf k).m,
    (rowOf k j).bit = 2 ^ j ∧ 1 ≤ (rowOf k j).vk ∧ (rowOf k j).vk ≤ 4 ∧ 1 ≤ (rowOf k j).off ∧
    (rowOf k j).off + width (rowOf k j) ≤ blockWords k ∧ (rowOf k j).off < 256 ∧ (rowOf k j).sub < 256 ∧
    ((rowOf k j).vk = 4 → (k = 3 ∧ (rowOf k j).sub = 4) ∨ (k = 5 ∧ 1 ≤ (rowOf k j).sub ∧ (rowOf k j).sub ≤ 3)) ∧
    (k = 4 → (rowOf k j).vk = 1) := by
  decide +kernel

theorem rows_ok (k : Nat) (h1 : 1 ≤ k) (h5 : k ≤ 5) (j : Nat) (hj : j < (Desc.tabOf k).m) :
    (rowOf k j).bit = 2 ^ j ∧ 1 ≤ (rowOf k j).vk ∧ (rowOf k j).vk ≤ 4 ∧ 1 ≤ (rowOf k j).off ∧
    (rowOf k j).off + width (rowOf k j) ≤ blockWords k ∧ (rowOf k j).off < 256 ∧ (rowOf k j).sub < 256 ∧
    ((rowOf k j).vk = 4 → (k = 3 ∧ (rowOf k j).sub = 4) ∨ (k = 5 ∧ 1 ≤ (rowOf k j).sub ∧ (rowOf k j).sub ≤ 3)) ∧
    (k = 4 → (rowOf k j).vk = 1) :=
  rows_ok_l k (mem15 h1 h5) j (List.mem_range.mpr hj)

/-- **The rows' words are disjoint.** -/
theorem rows_disj_l : ∀ k ∈ [1, 2, 3, 4, 5], ∀ j ∈ List.range (Desc.tabOf k).m,
    ∀ j' ∈ List.range (Desc.tabOf k).m, j ≠ j' →
    (rowOf k j).off + width (rowOf k j) ≤ (rowOf k j').off ∨
      (rowOf k j').off + width (rowOf k j') ≤ (rowOf k j).off := by
  decide +kernel

theorem rows_disj (k : Nat) (h1 : 1 ≤ k) (h5 : k ≤ 5) {j j' : Nat} (hj : j < (Desc.tabOf k).m)
    (hj' : j' < (Desc.tabOf k).m) (hne : j ≠ j') :
    (rowOf k j).off + width (rowOf k j) ≤ (rowOf k j').off ∨
      (rowOf k j').off + width (rowOf k j') ≤ (rowOf k j).off :=
  rows_disj_l k (mem15 h1 h5) j (List.mem_range.mpr hj) j' (List.mem_range.mpr hj') hne

/-- At most 16 rows. -/
theorem tab_m_l : ∀ k ∈ [1, 2, 3, 4, 5], (Desc.tabOf k).m ≤ 16 := by decide +kernel

theorem tab_m (k : Nat) (h1 : 1 ≤ k) (h5 : k ≤ 5) : (Desc.tabOf k).m ≤ 16 := tab_m_l k (mem15 h1 h5)

/-- The required mask fits in 16 bits. -/
theorem tab_req_l : ∀ k ∈ [1, 2, 3, 4, 5], (Desc.tabOf k).req < 2 ^ 16 := by decide +kernel

theorem tab_req (k : Nat) (h1 : 1 ≤ k) (h5 : k ≤ 5) : (Desc.tabOf k).req < 2 ^ 16 := tab_req_l k (mem15 h1 h5)

/-! ### PACK is one to one on short letter strings -/

theorem char_lt {c : Char} (h : IsLetter c) : c.toNat < 256 := by
  unfold IsLetter at h; omega

theorem packNat_inj : ∀ (n : Nat) (cs ds : List Char), cs.length = n → ds.length = n →
    (∀ c ∈ cs, c.toNat < 256) → (∀ d ∈ ds, d.toNat < 256) → packNat cs = packNat ds → cs = ds := by
  intro n
  induction n with
  | zero =>
    intro cs ds h1 h2 _ _ _
    rw [List.length_eq_zero_iff] at h1 h2
    rw [h1, h2]
  | succ n ih =>
    intro cs ds h1 h2 hc hd hp
    rcases List.eq_nil_or_concat cs with h | ⟨cs', c, rfl⟩
    · rw [h] at h1; exact absurd h1 (by simp)
    rcases List.eq_nil_or_concat ds with h | ⟨ds', d, rfl⟩
    · rw [h] at h2; exact absurd h2 (by simp)
    simp only [List.concat_eq_append] at h1 h2 hc hd hp ⊢
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1 h2
    have hc' : c.toNat < 256 := hc c (by simp)
    have hd' : d.toNat < 256 := hd d (by simp)
    rw [packNat_snoc, packNat_snoc] at hp
    have e1 : c.toNat = d.toNat := by omega
    have e2 : packNat cs' = packNat ds' := by omega
    have := ih cs' ds' h1 h2 (fun x hx => hc x (by simp [hx])) (fun x hx => hd x (by simp [hx])) e2
    rw [this, show c = d from Char.ext (UInt32.toNat_inj.mp e1)]

theorem pack_inj {cs ds : List Char} (hc : ∀ c ∈ cs, c.toNat < 256) (hd : ∀ d ∈ ds, d.toNat < 256)
    (hlc : cs.length ≤ 15) (hld : ds.length ≤ 15) (h : PACK cs = PACK ds) : cs = ds := by
  have pc := packNat_lt cs hc
  have pd := packNat_lt ds hd
  have e1 : (256 : Nat) ^ cs.length ≤ 2 ^ 120 := by
    calc (256 : Nat) ^ cs.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) hlc
      _ = 2 ^ 120 := by decide
  have e2 : (256 : Nat) ^ ds.length ≤ 2 ^ 120 := by
    calc (256 : Nat) ^ ds.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) hld
      _ = 2 ^ 120 := by decide
  unfold PACK at h
  have hl : cs.length = ds.length := by
    have h1 : (cs.length * 2 ^ 120 + packNat cs) / 2 ^ 120 = cs.length := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; rfl
    have h2 : (ds.length * 2 ^ 120 + packNat ds) / 2 ^ 120 = ds.length := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; rfl
    rw [← h1, ← h2, h]
  exact packNat_inj _ cs ds rfl hl.symm hc hd (by rw [hl] at h; omega)

theorem key_of_pack {k j : Nat} {cs : List Char} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hj : j < (Desc.tabOf k).m)
    (hlet : ∀ c ∈ cs, IsLetter c) (hlen : cs.length ≤ 15) (hp : PACK cs = rowPack (rowsW k) j) :
    Key.ofString (String.ofList cs) = keyOf k j := by
  obtain ⟨hs, hsl, hsn⟩ := spell_pack k hk1 hk5 j hj
  have : cs = (spell k j).toList :=
    pack_inj (fun c hc => char_lt (hlet c hc)) (fun c hc => char_lt (hsl c hc)) hlen hsn (hp.trans hs.symm)
  rw [this, String.ofList_toList]
  rfl

/-! ## The kinds' decoders -/

/-- A kind's decoder (con-leche's `decodeObject` arguments): the state, the field table, the required mask, the
initial state and the object built from the final state. -/
structure KindI where
  σ : Type
  fields : Key → Option (Field σ)
  req : UInt32
  init : σ
  fin : σ → ObjRec

def tyK : KindI := ⟨IndTypeRec, indTypeFields, 2039,
  ⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], none, none, none, none, none⟩, ObjRec.ty⟩
def ctK : KindI := ⟨IndCtorRec, indCtorFields, 252, ⟨⟨0, [], 0⟩, false, 0, 0, none, none⟩, ObjRec.ct⟩
def rcK : KindI := ⟨IndRecRec, indRecFields, 2047, ⟨⟨0, [], 0⟩, false, false, 0, 0, 0, 0, [], []⟩, ObjRec.rc⟩
def ruK : KindI := ⟨RuleRec, ruleFields, 7, ⟨0, 0, 0⟩, ObjRec.ru⟩
def indK : KindI := ⟨List IndCtorRec × List IndRecRec × List IndTypeRec, indFields, 26, ([], [], []),
  fun x => ObjRec.ind x.2.2 x.1 x.2.1⟩

/-- The decoder of kind `k` (as `decodeK`: 1 TYPE, 2 CTOR, 3 REC, 4 RULE, else IND). -/
def kindOf (k : Nat) : KindI :=
  if k = 1 then tyK else if k = 2 then ctK else if k = 3 then rcK else if k = 4 then ruK else indK

theorem map_decodeObject {σ α β : Type} (g : α → β) (fields : Key → Option (Field σ)) (req : UInt32) (init : σ)
    (fin : σ → α) (v : Json) :
    g <$> decodeObject fields req init fin v = decodeObject fields req init (g ∘ fin) v := by
  cases v with
  | obj kvs =>
    simp only [decodeObject]
    cases h : decodeMembers fields kvs 0 init with
    | error e => rfl
    | ok p =>
      obtain ⟨seen, st⟩ := p
      show g <$> (if (seen &&& req) != req then Except.error DecodeErr.missingKey else Except.ok (fin st)) =
        (if (seen &&& req) != req then Except.error DecodeErr.missingKey else Except.ok (g (fin st)))
      split <;> rfl
  | _ => rfl

/-- **`decodeK k` is `decodeObject` of `kindOf k`.** -/
theorem dec_kind (k : Nat) (v : Json) :
    decodeK k v = decodeObject (kindOf k).fields (kindOf k).req (kindOf k).init (kindOf k).fin v := by
  by_cases h1 : k = 1
  · subst h1
    show ObjRec.ty <$> decodeIndType v = decodeObject tyK.fields tyK.req tyK.init tyK.fin v
    rw [decodeIndType, map_decodeObject]; rfl
  by_cases h2 : k = 2
  · subst h2
    show ObjRec.ct <$> decodeIndCtor v = decodeObject ctK.fields ctK.req ctK.init ctK.fin v
    rw [decodeIndCtor, map_decodeObject]; rfl
  by_cases h3 : k = 3
  · subst h3
    show ObjRec.rc <$> decodeIndRec v = decodeObject rcK.fields rcK.req rcK.init rcK.fin v
    rw [decodeIndRec, map_decodeObject]; rfl
  by_cases h4 : k = 4
  · subst h4
    show ObjRec.ru <$> decodeRule v = decodeObject ruK.fields ruK.req ruK.init ruK.fin v
    rw [decodeRule, map_decodeObject]; rfl
  have e : kindOf k = indK := by simp [kindOf, h1, h2, h3, h4]
  rw [e]
  have e2 : decodeK k v = ofDecl <$> decodeInductive v := by simp [decodeK, h1, h2, h3, h4]
  rw [e2, decodeInductive, map_decodeObject]
  congr 1

theorem decodeK_ty (v : Json) : decodeK 1 v = ObjRec.ty <$> decodeIndType v := by simp [decodeK]
theorem decodeK_ct (v : Json) : decodeK 2 v = ObjRec.ct <$> decodeIndCtor v := by simp [decodeK]
theorem decodeK_rc (v : Json) : decodeK 3 v = ObjRec.rc <$> decodeIndRec v := by simp [decodeK]
theorem decodeK_ru (v : Json) : decodeK 4 v = ObjRec.ru <$> decodeRule v := by simp [decodeK]

/-- A list decoded by `g <$> d` is the list decoded by `d`, mapped. -/
theorem mapM_map_ok {α β γ ε : Type} {d : α → Except ε β} {g : β → γ} :
    ∀ {vs : List α} {os : List γ}, vs.mapM (fun v => g <$> d v) = .ok os →
      ∃ ys, vs.mapM d = .ok ys ∧ os = ys.map g
  | [], os, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | v :: vs, os, h => by
    simp only [List.mapM_cons] at h
    cases hd : d v with
    | error e => simp [hd] at h; cases h
    | ok y =>
      cases hr : vs.mapM (fun v => g <$> d v) with
      | error e => simp [hd, hr] at h; cases h
      | ok os' =>
        simp [hd, hr] at h
        obtain ⟨ys, h1, h2⟩ := mapM_map_ok hr
        refine ⟨y :: ys, ?_, ?_⟩
        · simp [List.mapM_cons, hd, h1]; rfl
        · cases h; simp [h2]

def Shape (ρ : Desc.Row) (v : Json) : Prop :=
  if ρ.vk = 1 then ∃ n : Nat, v = .num (n : Int)
  else if ρ.vk = 2 then ∃ b : Bool, v = .bool b
  else if ρ.vk = 3 then ∃ xs : List Nat, v = .arr (xs.map NatList.numJ)
  else ∃ vs os, v = .arr vs ∧ vs.mapM (decodeK ρ.sub) = .ok os

theorem shape1 {ρ : Desc.Row} {v : Json} (h : ρ.vk = 1) (hv : Shape ρ v) : ∃ n : Nat, v = .num (n : Int) := by
  simpa [Shape, h] using hv
theorem shape2 {ρ : Desc.Row} {v : Json} (h : ρ.vk = 2) (hv : Shape ρ v) : ∃ b : Bool, v = .bool b := by
  simpa [Shape, h] using hv
theorem shape3 {ρ : Desc.Row} {v : Json} (h : ρ.vk = 3) (hv : Shape ρ v) :
    ∃ xs : List Nat, v = .arr (xs.map NatList.numJ) := by
  simpa [Shape, h] using hv
theorem shape4 {ρ : Desc.Row} {v : Json} (h : ρ.vk = 4) (hv : Shape ρ v) :
    ∃ vs os, v = .arr vs ∧ vs.mapM (decodeK ρ.sub) = .ok os := by
  simpa [Shape, h] using hv

theorem natList?_numJ (xs : List Nat) : Json.natList? (.arr (xs.map NatList.numJ)) = some xs := by
  simp only [Json.natList?]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, ih]
    simp [NatList.numJ, Json.nat?]

theorem nat?_num (n : Nat) : Json.nat? (.num (n : Int)) = some n := by simp [Json.nat?]

theorem decodeList_of {β : Type} {d : Json → Except DecodeErr β} {g : β → ObjRec} {s : Nat}
    (hd : ∀ v, decodeK s v = g <$> d v) {vs : List Json} {os : List ObjRec}
    (h : vs.mapM (decodeK s) = .ok os) : ∃ ys, decodeList d (.arr vs) = some ys ∧ os = ys.map g := by
  have h' : vs.mapM (fun v => g <$> d v) = .ok os := by
    rw [← h]; congr 1; funext v; rw [hd]
  obtain ⟨ys, h1, h2⟩ := mapM_map_ok h'
  exact ⟨ys, by simp [decodeList, h1]; rfl, h2⟩

theorem field_row {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {j : Nat} (hj : j < (Desc.tabOf k).m) :
    ∃ f, (kindOf k).fields (keyOf k j) = some f ∧ f.mask.toNat = 2 ^ j ∧
      ∀ v st, Shape (rowOf k j) v → (f.read v st).isSome := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  ·
    have hj' : j < 16 := hj
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    · rw [show keyOf 1 0 = .kAll by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 1 1 = .kCtors by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 1 2 = .kIsRec by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 3 = .kIsReflexive by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Field.check, Json.bool?] <;> rfl
    · rw [show keyOf 1 4 = .kIsUnsafe by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 5 = .kLevelParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 1 6 = .kName by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 1 7 = .kNumIndices by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 1 8 = .kNumNested by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 1 9 = .kNumParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 1 10 = .kType by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 1 11 = .kIsImpredicative by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 12 = .kIsK by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 13 = .kHasProjections by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 14 = .kHasEta by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 1 15 = .kHasLargeElim by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
  ·
    have hj' : j < 8 := hj
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [show keyOf 2 0 = .kCidx by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 2 1 = .kInduct by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 2 2 = .kIsUnsafe by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 2 3 = .kLevelParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 2 4 = .kName by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 2 5 = .kNumFields by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 2 6 = .kNumParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 2 7 = .kType by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
  ·
    have hj' : j < 11 := hj
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    · rw [show keyOf 3 0 = .kAll by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 3 1 = .kIsUnsafe by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 3 2 = .kK by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Json.bool?] <;> rfl
    · rw [show keyOf 3 3 = .kLevelParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, natList?_numJ] <;> rfl
    · rw [show keyOf 3 4 = .kName by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 3 5 = .kNumIndices by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 3 6 = .kNumMinors by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 3 7 = .kNumMotives by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 3 8 = .kNumParams by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 3 9 = .kRules by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨vs, os, rfl, h⟩ := shape4 rfl hv
      obtain ⟨ys, hy, -⟩ := decodeList_of (s := 4) decodeK_ru h
      simp only [Field.of, hy] <;> rfl
    · rw [show keyOf 3 10 = .kType by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
  ·
    have hj' : j < 3 := hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [show keyOf 4 0 = .kCtor by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 4 1 = .kNfields by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
    · rw [show keyOf 4 2 = .kRhs by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨n, rfl⟩ := shape1 rfl hv
      simp only [Field.of, nat?_num] <;> rfl
  ·
    have hj' : j < 5 := hj
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    · rw [show keyOf 5 0 = .kAll by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨xs, rfl⟩ := shape3 rfl hv
      simp only [Field.of, Field.check, natList?_numJ] <;> rfl
    · rw [show keyOf 5 1 = .kCtors by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨vs, os, rfl, h⟩ := shape4 rfl hv
      obtain ⟨ys, hy, -⟩ := decodeList_of (s := 2) decodeK_ct h
      simp only [Field.of, hy] <;> rfl
    · rw [show keyOf 5 2 = .kIsUnsafe by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨b, rfl⟩ := shape2 rfl hv
      simp only [Field.of, Field.check, Json.bool?] <;> rfl
    · rw [show keyOf 5 3 = .kRecs by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨vs, os, rfl, h⟩ := shape4 rfl hv
      obtain ⟨ys, hy, -⟩ := decodeList_of (s := 3) decodeK_rc h
      simp only [Field.of, hy] <;> rfl
    · rw [show keyOf 5 4 = .kTypes by decide]
      refine ⟨_, rfl, by decide, fun v st hv => ?_⟩
      obtain ⟨vs, os, rfl, h⟩ := shape4 rfl hv
      obtain ⟨ys, hy, -⟩ := decodeList_of (s := 1) decodeK_ty h
      simp only [Field.of, hy] <;> rfl

/-! ## con-leche's fold over the members -/

theorem decodeMembers_append {σ : Type} (fields : Key → Option (Field σ)) :
    ∀ (kvs ms : List (String × Json)) (seen : UInt32) (st : σ) (s1 : UInt32) (st1 : σ),
      decodeMembers fields kvs seen st = .ok (s1, st1) →
      decodeMembers fields (kvs ++ ms) seen st = decodeMembers fields ms s1 st1
  | [], ms, seen, st, s1, st1, h => by
    simp only [decodeMembers] at h
    cases h
    rfl
  | (key, v) :: kvs, ms, seen, st, s1, st1, h => by
    simp only [List.cons_append, decodeMembers] at h ⊢
    cases hf : fields (Key.ofString key) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h ⊢
      by_cases hd : (seen &&& f.mask) != 0
      · simp [hd] at h
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hr : f.read v st with
        | none => simp [hr] at h
        | some st' =>
          simp only [hr] at h ⊢
          exact decodeMembers_append fields kvs ms _ _ s1 st1 h

theorem decodeMembers_one {σ : Type} {fields : Key → Option (Field σ)} {key : String} {v : Json} {seen : UInt32}
    {st st' : σ} {f : Field σ} (hf : fields (Key.ofString key) = some f) (hd : seen &&& f.mask = 0)
    (hr : f.read v st = some st') :
    decodeMembers fields [(key, v)] seen st = .ok (seen ||| f.mask, st') := by
  simp [decodeMembers, hf, hd, hr]

theorem and_two_pow_eq_zero (n j : Nat) : n &&& 2 ^ j = 0 ↔ n.testBit j = false := by
  constructor
  · intro h
    have := congrArg (fun x => x.testBit j) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : j = i
    · subst hij; simp [h]
    · simp [hij]

theorem u32_and_eq_zero {a b : UInt32} : a &&& b = 0 ↔ a.toNat &&& b.toNat = 0 := by
  rw [← UInt32.toNat_and]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UInt32.toNat_inj.mp (by rw [h]; rfl)

theorem dec_step {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {kvs : List (String × Json)} {seen : UInt32}
    {st : (kindOf k).σ} (h : decodeMembers (kindOf k).fields kvs 0 (kindOf k).init = .ok (seen, st)) {j : Nat}
    (hj : j < (Desc.tabOf k).m) {key : String} {v : Json} (hkey : Key.ofString key = keyOf k j)
    (hfree : seen.toNat.testBit j = false) (hv : Shape (rowOf k j) v) :
    ∃ (seen' : UInt32) (st' : (kindOf k).σ),
      decodeMembers (kindOf k).fields (kvs ++ [(key, v)]) 0 (kindOf k).init = .ok (seen', st') ∧
      seen'.toNat = seen.toNat ||| 2 ^ j := by
  obtain ⟨f, hf, hm, hrd⟩ := field_row h1 h5 hj
  have hs := hrd v st hv
  obtain ⟨st', hst'⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨seen ||| f.mask, st', ?_, by rw [UInt32.toNat_or, hm]⟩
  rw [decodeMembers_append _ kvs _ _ _ _ _ h]
  exact decodeMembers_one (by rw [hkey]; exact hf)
    (u32_and_eq_zero.mpr (by rw [hm]; exact (and_two_pow_eq_zero _ _).mpr hfree)) hst'

/-! ## What a member's value leaves in the cells -/

def ValAt (k : Nat) (c : Cells) (ρ : Desc.Row) (o : Nat) (v : Json) : Prop :=
  if ρ.vk = 1 then ∃ n : Nat, v = .num (n : Int) ∧ wn (areaOf k c).W (o + ρ.off) = n
  else if ρ.vk = 2 then ∃ b : Bool, v = .bool b ∧ wn (areaOf k c).W (o + ρ.off) = b.toNat
  else if ρ.vk = 3 then ∃ xs : List Nat, v = .arr (xs.map NatList.numJ) ∧
    ListAt rawR c.LA.b c.LA.W ((areaOf k c).W.getD (o + ρ.off) 0) ((areaOf k c).W.getD (o + ρ.off + 1) 0) xs ∧
    NatListBelow c.LA (areaOf k c).W o ρ.off
  else ∃ vs os ot, v = .arr vs ∧ vs.mapM (decodeK ρ.sub) = .ok os ∧
    ListIn (areaOf ρ.sub c).b (areaOf ρ.sub c).n (blockWords ρ.sub) ((areaOf k c).W.getD (o + ρ.off) 0#64)
      ((areaOf k c).W.getD (o + ρ.off + 1) 0#64) ot ∧
    wn (areaOf k c).W (o + ρ.off + 1) = os.length ∧ (ρ.sub ≠ 4 → o + blockWords k ≤ ot) ∧
    ∀ i (hi : i < os.length), BlockAt ρ.sub c.LA c.IA c.RA (ot + blockWords ρ.sub * i) os[i]

theorem valAt_shape {k : Nat} {c : Cells} {ρ : Desc.Row} {o : Nat} {v : Json} (h : ValAt k c ρ o v) :
    Shape ρ v := by
  unfold ValAt at h
  unfold Shape
  by_cases h1 : ρ.vk = 1
  · simp only [h1, ↓reduceIte] at h ⊢; obtain ⟨n, hn, -⟩ := h; exact ⟨n, hn⟩
  by_cases h2 : ρ.vk = 2
  · simp only [h1, h2, ↓reduceIte] at h ⊢; obtain ⟨b, hb, -⟩ := h; exact ⟨b, hb⟩
  by_cases h3 : ρ.vk = 3
  · simp only [h1, h2, h3, ↓reduceIte] at h ⊢; obtain ⟨xs, hx, -⟩ := h; exact ⟨xs, hx⟩
  simp only [h1, h2, h3, ↓reduceIte] at h ⊢
  obtain ⟨vs, os, ot, hv, hm, -⟩ := h
  exact ⟨vs, os, hv, hm⟩

/-! ## Members -/

def MembersAt (k : Nat) (c : Cells) (o : Nat) (kvs : List (String × Json)) : Prop :=
  ∀ kv ∈ kvs, ∃ j, j < (Desc.tabOf k).m ∧ Key.ofString kv.1 = keyOf k j ∧ ValAt k c (rowOf k j) o kv.2

/-- **The loop's members**: as `MembersAt`, each row's bit among the seen bits `seen`. -/
def Members (k : Nat) (c : Cells) (o : Nat) (seen : Nat) (kvs : List (String × Json)) : Prop :=
  ∀ kv ∈ kvs, ∃ j, j < (Desc.tabOf k).m ∧ Key.ofString kv.1 = keyOf k j ∧ seen.testBit j = true ∧
    ValAt k c (rowOf k j) o kv.2

theorem Members.at {k : Nat} {c : Cells} {o seen : Nat} {kvs : List (String × Json)} (h : Members k c o seen kvs) :
    MembersAt k c o kvs := by
  intro kv hkv
  obtain ⟨j, hj, hk, -, hv⟩ := h kv hkv
  exact ⟨j, hj, hk, hv⟩

theorem Members.nil (k : Nat) (c : Cells) (o seen : Nat) : Members k c o seen [] := by
  intro kv hkv; simp at hkv

theorem Members.snoc {k : Nat} {c : Cells} {o seen : Nat} {kvs : List (String × Json)} (h : Members k c o seen kvs)
    {j : Nat} (hj : j < (Desc.tabOf k).m) {key : String} {v : Json} (hkey : Key.ofString key = keyOf k j)
    (hv : ValAt k c (rowOf k j) o v) : Members k c o (seen ||| 2 ^ j) (kvs ++ [(key, v)]) := by
  intro kv hkv
  rw [List.mem_append, List.mem_singleton] at hkv
  rcases hkv with hkv | rfl
  · obtain ⟨j', hj', hk', hs', hv'⟩ := h kv hkv
    exact ⟨j', hj', hk', by simp [Nat.testBit_or, hs'], hv'⟩
  · exact ⟨j, hj, hkey, by simp [Nat.testBit_or, Nat.testBit_two_pow], hv⟩

/-- **con-leche's fold over members that stand in the block**, for any relation `P` between the seen bits and the
state that each member keeps. -/
theorem part_gen {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {c : Cells} {o : Nat} (P : Nat → (kindOf k).σ → Prop)
    (hstep : ∀ s st j v f st', P s st → j < (Desc.tabOf k).m → (kindOf k).fields (keyOf k j) = some f →
      s.testBit j = false → ValAt k c (rowOf k j) o v → f.read v st = some st' → P (s ||| 2 ^ j) st') :
    ∀ (kvs : List (String × Json)) (s0 : UInt32) (st0 : (kindOf k).σ) (s : UInt32) (st : (kindOf k).σ),
      P s0.toNat st0 → decodeMembers (kindOf k).fields kvs s0 st0 = .ok (s, st) → MembersAt k c o kvs →
      P s.toNat st
  | [], s0, st0, s, st, hp, h, _ => by
    simp only [decodeMembers] at h
    cases h
    exact hp
  | (key, v) :: kvs, s0, st0, s, st, hp, h, hm => by
    obtain ⟨j, hj, hkey, hv⟩ := hm (key, v) (List.mem_cons_self ..)
    obtain ⟨f, hf, hmask, -⟩ := field_row h1 h5 hj
    simp only [decodeMembers] at h
    rw [hkey, hf] at h
    simp only at h
    by_cases hd : (s0 &&& f.mask) != 0
    · simp [hd] at h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : f.read v st0 with
      | none => simp [hr] at h
      | some st1 =>
        simp only [hr] at h
        have hfree : s0.toNat.testBit j = false := by
          have : s0 &&& f.mask = 0 := by simpa using hd
          rw [u32_and_eq_zero, hmask] at this
          exact (and_two_pow_eq_zero _ _).mp this
        have hp1 : P (s0 ||| f.mask).toNat st1 := by
          rw [UInt32.toNat_or, hmask]
          exact hstep _ _ j v f st1 hp hj hf hfree hv hr
        exact part_gen h1 h5 P hstep kvs _ _ s st hp1 h (fun kv hkv => hm kv (List.mem_cons_of_mem _ hkv))

/-! ## The values stand after the reader's later writes -/

/-- **The cells after a write of the reader at kind `k`'s block `o`**: the areas kept below their old tops except
at the block's own words (`ObjRes`'s form). -/
def Tr (k o : Nat) (c c' : Cells) : Prop :=
  c.Keep c' (if k = 4 then fun _ => False else Span o (blockWords k))
    (if k = 4 then Span o (blockWords k) else fun _ => False)

theorem Tr.refl (k o : Nat) (c : Cells) : Tr k o c c :=
  ⟨rfl, Area.Keep.refl _ _, Area.Keep.refl _ _, Area.Keep.refl _ _, Nat.le_refl _⟩

theorem Tr.trans {k o : Nat} {c c' c'' : Cells} (h1 : Tr k o c c') (h2 : Tr k o c' c'') : Tr k o c c'' :=
  ⟨h2.1.trans h1.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    Nat.le_trans h2.2.2.2.2 h1.2.2.2.2⟩

/-- A word below an area's top and outside the exception, read with any default, is kept. -/
theorem getD_keep {A A' : Area} {X : Nat → Prop} (hok : A.n ≤ A.W.length) (h : A.Keep A' X) {j : Nat}
    (hj : j < A.n) (hx : ¬ X j) (d : BitVec 64) : A'.W.getD j d = A.W.getD j d := by
  have e := h.2.2.2 j hj hx
  have h1 : j < A'.W.length := by rw [h.2.1]; omega
  have h2 : j < A.W.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at e ⊢
  exact e

/-- A RULE block survives RULEBUF's growth (the other areas do not matter to it). -/
theorem blockAt4_grows {LA LA' IA IA' RA RA' : Area} {o : Nat} {r : ObjRec} (h : BlockAt 4 LA IA RA o r)
    (hRn : RA.n ≤ RA.W.length) (hg : RA.Grows RA') (ho : o + 4 ≤ RA.n) : BlockAt 4 LA' IA' RA' o r := by
  cases r with
  | ru r => exact ⟨rfl, ruAt_grows hRn hg ho h.2⟩
  | ty _ => exact absurd h.1 (by decide)
  | ct _ => exact absurd h.1 (by decide)
  | rc _ => exact absurd h.1 (by decide)
  | ind _ _ _ => exact absurd h.1 (by decide)

theorem mul_add_lt {b i j n : Nat} (hj : j < b) (hi : i < n) : b * i + j < b * n := by
  have : b * (i + 1) ≤ b * n := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at this
  omega

/-- **A value stands after a later write of the reader** that keeps the row's own words: LISTBUF and the other
areas grown, the block's area changed only at the block's words. -/
theorem valAt_frame {k : Nat} {c c' : Cells} {ρ : Desc.Row} {o : Nat} {v : Json}
    (hv : ValAt k c ρ o v) (hok : c.OK) (htr : Tr k o c c') (hvk : 1 ≤ ρ.vk ∧ ρ.vk ≤ 4)
    (hsub : ρ.vk = 4 → (k = 3 ∧ ρ.sub = 4) ∨ (k = 5 ∧ 1 ≤ ρ.sub ∧ ρ.sub ≤ 3))
    (hw : ∀ i, i < width ρ → ∀ d,
      (areaOf k c').W.getD (o + ρ.off + i) d = (areaOf k c).W.getD (o + ρ.off + i) d) :
    ValAt k c' ρ o v := by
  obtain ⟨-, hL, hI, hR, -⟩ := htr
  have hgL : c.LA.Grows c'.LA := hL
  unfold ValAt at hv ⊢
  by_cases h1 : ρ.vk = 1
  · simp only [h1, ↓reduceIte] at hv ⊢
    obtain ⟨n, hn, hw0⟩ := hv
    have e := hw 0 (by simp [width, h1]) 0#64
    simp only [Nat.add_zero] at e
    exact ⟨n, hn, by simp only [wn, e]; exact hw0⟩
  by_cases h2 : ρ.vk = 2
  · simp only [h2, ↓reduceIte] at hv ⊢
    obtain ⟨b, hb, hw0⟩ := hv
    have e := hw 0 (by simp [width, h2]) 0#64
    simp only [Nat.add_zero] at e
    exact ⟨b, hb, by simp only [wn, e]; exact hw0⟩
  have hwd : width ρ = 2 := by simp only [width]; split <;> omega
  have w0 := hw 0 (by omega)
  have w1 := hw 1 (by omega)
  simp only [Nat.add_zero] at w0
  by_cases h3 : ρ.vk = 3
  · simp only [h1, h2, h3, ↓reduceIte] at hv ⊢
    obtain ⟨xs, hx, hl, hb⟩ := hv
    refine ⟨xs, hx, ?_, natListBelow_own hgL w0 w1 hb⟩
    rw [w0, w1]
    exact listAt_grows hok.1 hgL hl (by obtain ⟨lo, h⟩ := hb; exact ⟨lo, h⟩)
  have h4 : ρ.vk = 4 := by omega
  simp only [h1, h2, h3, ↓reduceIte] at hv ⊢
  obtain ⟨vs, os, ot, hx, hm, hin, hcnt, habove, hblk⟩ := hv
  have hcnt' : (((areaOf k c).W.getD (o + ρ.off + 1) 0#64)).toNat = os.length := hcnt
  rcases hsub h4 with ⟨rfl, hs4⟩ | ⟨rfl, hs1, hs3⟩
  · have hgR : c.RA.Grows c'.RA := by simpa using hR
    have hsA : ∀ c : Cells, areaOf ρ.sub c = c.RA := fun c => by simp [areaOf, hs4]
    have hbw : blockWords ρ.sub = 4 := by rw [hs4]; rfl
    rw [hsA] at hin ⊢
    rw [hbw] at hin hblk ⊢
    refine ⟨vs, os, ot, hx, hm, ?_, ?_, habove, ?_⟩
    · rw [w0, w1]; exact listIn_grows hgR hin
    · simp only [wn, w1]; exact hcnt
    · intro i hi
      have hb := hblk i hi
      rw [hs4] at hb ⊢
      have := hin.2
      rw [hcnt'] at this
      exact blockAt4_grows hb hok.2.2.1 hgR (by have := mul_add_lt (b := 4) (j := 3) (by omega) hi; omega)
  · have hk4 : ¬ (5 = 4) := by decide
    simp only [hk4, ↓reduceIte] at hI hR
    have hgR : c.RA.Grows c'.RA := hR
    have hsA : ∀ c : Cells, areaOf ρ.sub c = c.IA := fun c => by simp [areaOf]; omega
    have h5A : ∀ c : Cells, areaOf 5 c = c.IA := fun c => by simp [areaOf]
    rw [hsA] at hin ⊢
    rw [h5A] at hin hcnt hcnt' w0 w1 ⊢
    refine ⟨vs, os, ot, hx, hm, ?_, ?_, habove, ?_⟩
    · rw [w0, w1]
      exact ⟨by rw [hI.1]; exact hin.1, Nat.le_trans hin.2 hI.2.2.1⟩
    · simp only [wn, w1]; exact hcnt
    · intro i hi
      have hb := hblk i hi
      have hin2 := hin.2
      rw [hcnt'] at hin2
      refine blockAt_own (by omega) hb hok.1 hgL hok.2.2.1 hgR (fun h => absurd h (by omega)) ?_
      intro j hj d
      have hlt : blockWords ρ.sub * i + j < blockWords ρ.sub * os.length := mul_add_lt hj hi
      refine getD_keep hok.2.1.1 hI (by omega) ?_ d
      have := habove (by omega)
      simp only [Span]
      omega

/-- **The members stand after a later write of the reader** that keeps every seen row's words. -/
theorem members_frame {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) {c c' : Cells} {o seen : Nat}
    {kvs : List (String × Json)} (hm : Members k c o seen kvs) (hok : c.OK) (htr : Tr k o c c')
    (hw : ∀ j, j < (Desc.tabOf k).m → seen.testBit j = true → ∀ i, i < width (rowOf k j) → ∀ d,
      (areaOf k c').W.getD (o + (rowOf k j).off + i) d = (areaOf k c).W.getD (o + (rowOf k j).off + i) d) :
    Members k c' o seen kvs := by
  intro kv hkv
  obtain ⟨j, hj, hk, hs, hv⟩ := hm kv hkv
  obtain ⟨-, hv1, hv4, -, -, -, -, hsub, -⟩ := rows_ok k h1 h5 j hj
  exact ⟨j, hj, hk, hs, valAt_frame hv hok htr ⟨hv1, hv4⟩ hsub (hw j hj hs)⟩

/-! ## A value by its row's kind -/

theorem valAt1 {k : Nat} {c : Cells} {ρ : Desc.Row} {o : Nat} {v : Json} (h : ρ.vk = 1) (hv : ValAt k c ρ o v) :
    ∃ n : Nat, v = .num (n : Int) ∧ wn (areaOf k c).W (o + ρ.off) = n := by
  simpa [ValAt, h] using hv

theorem valAt2 {k : Nat} {c : Cells} {ρ : Desc.Row} {o : Nat} {v : Json} (h : ρ.vk = 2) (hv : ValAt k c ρ o v) :
    ∃ b : Bool, v = .bool b ∧ wn (areaOf k c).W (o + ρ.off) = b.toNat := by
  simpa [ValAt, h] using hv

theorem valAt3 {k : Nat} {c : Cells} {ρ : Desc.Row} {o : Nat} {v : Json} (h : ρ.vk = 3) (hv : ValAt k c ρ o v) :
    ∃ xs : List Nat, v = .arr (xs.map NatList.numJ) ∧
      ListAt rawR c.LA.b c.LA.W ((areaOf k c).W.getD (o + ρ.off) 0) ((areaOf k c).W.getD (o + ρ.off + 1) 0) xs ∧
      NatListBelow c.LA (areaOf k c).W o ρ.off := by
  simpa [ValAt, h] using hv

theorem valAt4 {k : Nat} {c : Cells} {ρ : Desc.Row} {o : Nat} {v : Json} (h : ρ.vk = 4) (hv : ValAt k c ρ o v) :
    ∃ vs os ot, v = .arr vs ∧ vs.mapM (decodeK ρ.sub) = .ok os ∧
      ListIn (areaOf ρ.sub c).b (areaOf ρ.sub c).n (blockWords ρ.sub) ((areaOf k c).W.getD (o + ρ.off) 0#64)
        ((areaOf k c).W.getD (o + ρ.off + 1) 0#64) ot ∧
      wn (areaOf k c).W (o + ρ.off + 1) = os.length ∧ (ρ.sub ≠ 4 → o + blockWords k ≤ ot) ∧
      ∀ i (hi : i < os.length), BlockAt ρ.sub c.LA c.IA c.RA (ot + blockWords ρ.sub * i) os[i] := by
  simpa [ValAt, h] using hv

/-- The required bits: `s &&& req = req` gives each bit of `req`. -/
theorem testBit_of_req {s req : Nat} (h : s &&& req = req) {i : Nat} (hi : req.testBit i = true) :
    s.testBit i = true := by
  have := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, hi, Bool.and_true] at this
  exact this

theorem testBit_or_pow_ne {s i j : Nat} (h : j ≠ i) : (s ||| 2 ^ j).testBit i = s.testBit i := by
  simp [Nat.testBit_or, Nat.testBit_two_pow, h]

theorem testBit_or_pow_eq (s j : Nat) : (s ||| 2 ^ j).testBit j = true := by
  simp [Nat.testBit_or, Nat.testBit_two_pow]

/-- `seen &&& req = req` on 32 bits, as numbers. -/
theorem req_nat {seen req : UInt32} (h : seen &&& req = req) : seen.toNat &&& req.toNat = req.toNat := by
  rw [← UInt32.toNat_and, h]

end ConLecheX86.Prove.F1.Obj
