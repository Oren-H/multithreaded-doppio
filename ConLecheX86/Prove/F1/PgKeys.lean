import ConLecheX86.Prove.F1.PgSpec
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.KeyLemmas
import X86WP.Heap.Window

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLeche.Frontend
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

set_option maxRecDepth 8192

instance instDecIsLetter_pk : DecidablePred Key.IsLetter := fun c => by unfold Key.IsLetter; infer_instance

theorem char_lt_pk {c : Char} (h : Key.IsLetter c) : c.toNat < 256 := by
  unfold Key.IsLetter at h; omega

theorem packNat_inj_pk : ∀ (n : Nat) (cs ds : List Char), cs.length = n → ds.length = n →
    (∀ c ∈ cs, c.toNat < 256) → (∀ d ∈ ds, d.toNat < 256) → Key.packNat cs = Key.packNat ds → cs = ds := by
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
    rw [Key.packNat_snoc, Key.packNat_snoc] at hp
    have e1 : c.toNat = d.toNat := by omega
    have e2 : Key.packNat cs' = Key.packNat ds' := by omega
    have := ih cs' ds' h1 h2 (fun x hx => hc x (by simp [hx])) (fun x hx => hd x (by simp [hx])) e2
    rw [this, show c = d from Char.ext (UInt32.toNat_inj.mp e1)]

theorem pack_inj_pk {cs ds : List Char} (hc : ∀ c ∈ cs, c.toNat < 256) (hd : ∀ d ∈ ds, d.toNat < 256)
    (hlc : cs.length ≤ 15) (hld : ds.length ≤ 15) (h : Key.PACK cs = Key.PACK ds) : cs = ds := by
  have pc := Key.packNat_lt cs hc
  have pd := Key.packNat_lt ds hd
  have e1 : (256 : Nat) ^ cs.length ≤ 2 ^ 120 := by
    calc (256 : Nat) ^ cs.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) hlc
      _ = 2 ^ 120 := by decide
  have e2 : (256 : Nat) ^ ds.length ≤ 2 ^ 120 := by
    calc (256 : Nat) ^ ds.length ≤ 256 ^ 15 := Nat.pow_le_pow_right (by omega) hld
      _ = 2 ^ 120 := by decide
  unfold Key.PACK at h
  have hl : cs.length = ds.length := by
    have h1 : (cs.length * 2 ^ 120 + Key.packNat cs) / 2 ^ 120 = cs.length := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; rfl
    have h2 : (ds.length * 2 ^ 120 + Key.packNat ds) / 2 ^ 120 = ds.length := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega)]; rfl
    rw [← h1, ← h2, h]
  exact packNat_inj_pk _ cs ds rfl hl.symm hc hd (by rw [hl] at h; omega)

/-- A letter text of at most 15 characters whose PACK is that of a spelling `s` of letters (at most 15) is `s`. -/
theorem ofList_of_pack_pk {cs : List Char} {s : String} (hl : ∀ c ∈ cs, Key.IsLetter c) (h15 : cs.length ≤ 15)
    (hsl : ∀ c ∈ s.toList, Key.IsLetter c) (hs15 : s.toList.length ≤ 15) (hp : Key.PACK cs = Key.PACK s.toList) :
    String.ofList cs = s := by
  have : cs = s.toList :=
    pack_inj_pk (fun c hc => char_lt_pk (hl c hc)) (fun c hc => char_lt_pk (hsl c hc)) h15 hs15 hp
  rw [this, String.ofList_toList]

/-- `decodeObject` with one record function, from `decodeObject` with another that it factors through
(`D` is the decoder named for the second). -/
theorem decObj_fin_pk {σ α β : Type} {fields : Key → Option (Field σ)} {req : UInt32} {init : σ} {f1 : σ → α}
    {f2 : σ → β} {g : β → α} (D : Json → Except DecodeErr β) (hD : ∀ v, D v = decodeObject fields req init f2 v)
    (hfg : ∀ st, f1 st = g (f2 st)) {v : Json} {x : α}
    (h : decodeObject fields req init f1 v = .ok x) : ∃ y, D v = .ok y ∧ x = g y := by
  rw [hD]
  cases v with
  | obj kvs =>
    simp only [decodeObject] at h ⊢
    cases hm : decodeMembers fields kvs 0 init with
    | error e => rw [hm] at h; cases h
    | ok p =>
      obtain ⟨seen, st⟩ := p
      rw [hm] at h
      change (if (seen &&& req != req) = true then Except.error DecodeErr.missingKey else Except.ok (f1 st)) =
        Except.ok x at h
      show ∃ y, (if (seen &&& req != req) = true then Except.error DecodeErr.missingKey else Except.ok (f2 st)) =
        Except.ok y ∧ x = g y
      split at h
      · cases h
      · rename_i hr
        refine ⟨f2 st, by simp [hr], ?_⟩
        cases h; exact hfg st
  | _ => cases h

/-! ## A. The line keys -/

/-- The 27 line keys of `pg_line__keys`, in row order (read from the table's words). -/
def keySpells : List String :=
  ["in", "il", "ie", "bvar", "sort", "succ", "param", "max", "imax", "str", "num", "app", "lam", "forallE",
   "letE", "const", "proj", "natVal", "strVal", "axiom", "def", "thm", "opaque", "quot", "inductive", "meta",
   "byteArrayVal"]

/-- Row r's key spelling (read the 27 rows of pg_line.s). -/
def keySpell (r : Nat) : String := keySpells.getD r ""
def keyAct (r : Nat) : Nat := (PgTables.keysW.getD (4 * r + 2) 0#64).toNat % 2 ^ 32
def keyCode (r : Nat) : Nat := (PgTables.keysW.getD (4 * r + 2) 0#64).toNat / 2 ^ 32
def keyDesc (r : Nat) : Nat := (PgTables.keysW.getD (4 * r + 3) 0#64).toNat % 2 ^ 32

/-- Every key row: its spelling's PACK, letters, at most 15; its action 1-9 (decided on the words). -/
theorem keys_l_pk : ∀ r ∈ List.range 27,
    Key.PACK (keySpell r).toList = Key.rowPack PgTables.keysW r ∧ (∀ c ∈ (keySpell r).toList, Key.IsLetter c) ∧
    (keySpell r).toList.length ≤ 15 ∧ 1 ≤ keyAct r ∧ keyAct r ≤ 9 := by
  decide +kernel

theorem keySpell_pk {r : Nat} {cs : List Char} (hr : r < 27) (hl : ∀ c ∈ cs, Key.IsLetter c)
    (h15 : cs.length ≤ 15) (hp : Key.PACK cs = Key.rowPack PgTables.keysW r) : String.ofList cs = keySpell r := by
  obtain ⟨hs, hsl, hsn, -, -⟩ := keys_l_pk r (List.mem_range.mpr hr)
  exact ofList_of_pack_pk hl h15 hsl hsn (hp.trans hs.symm)

theorem keyAct_pk {r : Nat} (hr : r < 27) : 1 ≤ keyAct r ∧ keyAct r ≤ 9 := by
  obtain ⟨-, -, -, h1, h8⟩ := keys_l_pk r (List.mem_range.mpr hr)
  exact ⟨h1, h8⟩

/-- The rows by action: each row's key (con-leche's `Key.ofString` of its spelling) and code (decided). -/
theorem act1_l_pk : ∀ r ∈ List.range 27, keyAct r = 1 → (keyCode r = 1 ∧ Key.ofString (keySpell r) = .kIn) ∨
    (keyCode r = 2 ∧ Key.ofString (keySpell r) = .kIl) ∨ (keyCode r = 3 ∧ Key.ofString (keySpell r) = .kIe) := by
  decide +kernel

theorem act2_l_pk : ∀ r ∈ List.range 27, keyAct r = 2 → (keyCode r = 7 ∧ Key.ofString (keySpell r) = .kBvar) ∨
    (keyCode r = 8 ∧ Key.ofString (keySpell r) = .kSort) ∨ (keyCode r = 3 ∧ Key.ofString (keySpell r) = .kSucc) ∨
    (keyCode r = 6 ∧ Key.ofString (keySpell r) = .kParam) := by
  decide +kernel

theorem act3_l_pk : ∀ r ∈ List.range 27, keyAct r = 3 → (keyCode r = 4 ∧ Key.ofString (keySpell r) = .kMax) ∨
    (keyCode r = 5 ∧ Key.ofString (keySpell r) = .kImax) := by
  decide +kernel

theorem act4d_l_pk : ∀ r ∈ List.range 27, keyAct r = 4 → keyDesc r = kdesc (keyCode r) := by
  decide +kernel

theorem act4_l_pk : ∀ r ∈ List.range 27, keyAct r = 4 →
    (keyCode r = 1 ∧ Key.ofString (keySpell r) = .kStr) ∨ (keyCode r = 2 ∧ Key.ofString (keySpell r) = .kNum) ∨
    (keyCode r = 9 ∧ Key.ofString (keySpell r) = .kConst) ∨ (keyCode r = 10 ∧ Key.ofString (keySpell r) = .kApp) ∨
    (keyCode r = 11 ∧ Key.ofString (keySpell r) = .kLam) ∨ (keyCode r = 12 ∧ Key.ofString (keySpell r) = .kForallE) ∨
    (keyCode r = 13 ∧ Key.ofString (keySpell r) = .kLetE) ∨ (keyCode r = 14 ∧ Key.ofString (keySpell r) = .kProj) ∨
    (keyCode r = 17 ∧ Key.ofString (keySpell r) = .kAxiom) ∨ (keyCode r = 18 ∧ Key.ofString (keySpell r) = .kDef) ∨
    (keyCode r = 19 ∧ Key.ofString (keySpell r) = .kThm) ∨ (keyCode r = 20 ∧ Key.ofString (keySpell r) = .kOpaque) ∨
    (keyCode r = 21 ∧ Key.ofString (keySpell r) = .kQuot) := by
  decide +kernel

theorem act5_l_pk : ∀ r ∈ List.range 27, keyAct r = 5 → keyCode r = 15 ∧ Key.ofString (keySpell r) = .kNatVal := by
  decide +kernel

theorem act6_l_pk : ∀ r ∈ List.range 27, keyAct r = 6 → keyCode r = 16 ∧ Key.ofString (keySpell r) = .kStrVal := by
  decide +kernel

theorem act7_l_pk : ∀ r ∈ List.range 27, keyAct r = 7 →
    keyCode r = 22 ∧ Key.ofString (keySpell r) = .kInductive := by
  decide +kernel

theorem act8_l_pk : ∀ r ∈ List.range 27, keyAct r = 8 → keyCode r = 23 ∧ Key.ofString (keySpell r) = .kMeta := by
  decide +kernel

theorem act9_l_pk : ∀ r ∈ List.range 27, keyAct r = 9 →
    keyCode r = 24 ∧ Key.ofString (keySpell r) = .kByteArrayVal := by
  decide +kernel

def ikOf (c : Nat) : IdxKey := if c = 1 then .in else if c = 2 then .il else .ie
def natPl (c n : Nat) : LinePayload :=
  if c = 7 then .expr (.bvar n) else if c = 8 then .expr (.sort n) else if c = 3 then .level (.succ n)
  else .level (.param n)
def pairPl (c a b : Nat) : LinePayload := if c = 4 then .level (.max a b) else .level (.imax a b)

theorem line_idx_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 1) {v : Json} {n : Nat} (hv : v.nat? = some n)
    (pl : LinePayload) :
    decodeLineMember (keySpell r) v none pl = .ok (some (ikOf (keyCode r), n), pl) ∧
      idxCode (some (ikOf (keyCode r), n)) = keyCode r ∧ 1 ≤ keyCode r ∧ keyCode r ≤ 3 := by
  rcases act1_l_pk r (List.mem_range.mpr hr) ha with ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rw [hc] <;>
    simp [decodeLineMember, hk, hv, ikOf, idxCode] <;> rfl

theorem line_nat_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 2) {v : Json} {n : Nat} (hv : v.nat? = some n)
    (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) v idx .absent = .ok (idx, natPl (keyCode r) n) ∧
      (keyCode r = 3 ∨ keyCode r = 6 ∨ keyCode r = 7 ∨ keyCode r = 8) := by
  rcases act2_l_pk r (List.mem_range.mpr hr) ha with ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rw [hc] <;>
    simp [decodeLineMember, hk, hv, natPl, LinePayload.isAbsent] <;> rfl

theorem line_pair_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 3) {v : Json} {a b : Nat}
    (hv : v.natList? = some [a, b]) (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) v idx .absent = .ok (idx, pairPl (keyCode r) a b) ∧
      (keyCode r = 4 ∨ keyCode r = 5) := by
  rcases act3_l_pk r (List.mem_range.mpr hr) ha with ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rw [hc] <;>
    simp [decodeLineMember, hk, hv, pairPl, LinePayload.isAbsent] <;> rfl

theorem line_natval_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 5) {s : String} {n : Nat}
    (hd : decimalValue? s = some n) (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) (.str s) idx .absent = .ok (idx, .expr (.natVal n)) ∧ keyCode r = 15 := by
  obtain ⟨hc, hk⟩ := act5_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hc⟩
  simp [decodeLineMember, hk, Json.natVal?, decimalValue_spec, hd, LinePayload.isAbsent]; rfl

theorem line_strval_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 6) (s : String) (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) (.str s) idx .absent = .ok (idx, .expr (.strVal s)) ∧ keyCode r = 16 := by
  obtain ⟨hc, hk⟩ := act6_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hc⟩
  simp [decodeLineMember, hk, Json.str?, LinePayload.isAbsent]; rfl

theorem line_byteval_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 9) {s : String} {b : ByteArray}
    (hb : Spec.hexValue? s = some b) (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) (.str s) idx .absent = .ok (idx, .expr (.byteArrayVal b)) ∧ keyCode r = 24 := by
  obtain ⟨hc, hk⟩ := act9_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hc⟩
  simp [decodeLineMember, hk, Json.byteArrayVal?, hb, LinePayload.isAbsent]; rfl

theorem line_ind_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 7) {v : Json} {d : DeclRec}
    (hv : decodeInductive v = .ok d) (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) v idx .absent = .ok (idx, .decl d) ∧ keyCode r = 22 := by
  obtain ⟨hc, hk⟩ := act7_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hc⟩
  simp [decodeLineMember, hk, hv, LinePayload.isAbsent]; rfl

theorem line_meta_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 8) (kvs : List (String × Json))
    (idx : Option (IdxKey × Nat)) :
    decodeLineMember (keySpell r) (.obj kvs) idx .absent = .ok (idx, .header) ∧ keyCode r = 23 := by
  obtain ⟨hc, hk⟩ := act8_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hc⟩
  simp [decodeLineMember, hk, LinePayload.isAbsent]; rfl

theorem line_obj_pk {r : Nat} (hr : r < 27) (ha : keyAct r = 4) :
    IsObjKind (keyCode r) ∧ keyDesc r = kdesc (keyCode r) ∧
    ∀ (v : Json) (pl' : LinePayload) (idx : Option (IdxKey × Nat)),
      decodeObject (okind (keyCode r)).fields (okind (keyCode r)).req (okind (keyCode r)).init
        (okind (keyCode r)).pay v = .ok pl' →
      decodeLineMember (keySpell r) v idx .absent = .ok (idx, pl') := by
  have hdesc := act4d_l_pk r (List.mem_range.mpr hr) ha
  have hrow := act4_l_pk r (List.mem_range.mpr hr) ha
  refine ⟨?_, hdesc, ?_⟩
  · rcases hrow with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ |
      ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [hc] <;> unfold IsObjKind <;> omega
  intro v pl' idx h
  rcases hrow with ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ |
      ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ | ⟨hc, hk⟩ <;> rw [hc] at h
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.name) decodeStrName (fun _ => rfl) (fun ⟨_, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.name) decodeNumName (fun _ => rfl) (fun ⟨_, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeConst (fun _ => rfl) (fun ⟨_, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeApp (fun _ => rfl) (fun ⟨_, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeLam (fun _ => rfl)
      (fun ⟨_, _, _, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeForall (fun _ => rfl)
      (fun ⟨_, _, _, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeLet (fun _ => rfl)
      (fun ⟨_, _, _, _, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.expr) decodeProj (fun _ => rfl)
      (fun ⟨_, _, _⟩ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.decl) decodeAxiom (fun _ => rfl) (fun _ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.decl) decodeDef (fun _ => rfl) (fun _ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.decl) decodeThm (fun _ => rfl) (fun _ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.decl) decodeOpaque (fun _ => rfl) (fun _ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl
  · obtain ⟨y, hy, rfl⟩ := decObj_fin_pk (g := LinePayload.decl) decodeQuot (fun _ => rfl) (fun _ => rfl) h
    simp [decodeLineMember, hk, hy, LinePayload.isAbsent]; rfl

/-! ## B. The descriptors -/

/-- The spellings of the rows of LREC kind `k`'s descriptor, in row order (read from `pg_line__desc`). -/
def descSpells (k : Nat) : List String :=
  if k = 1 then ["pre", "str"]
  else if k = 2 then ["i", "pre"]
  else if k = 9 then ["name", "us"]
  else if k = 10 then ["arg", "fn"]
  else if k = 11 ∨ k = 12 then ["binderInfo", "body", "name", "type"]
  else if k = 13 then ["body", "name", "nondep", "type", "value"]
  else if k = 14 then ["idx", "struct", "typeName"]
  else if k = 17 then ["isUnsafe", "levelParams", "name", "type"]
  else if k = 18 then ["all", "hints", "levelParams", "name", "safety", "type", "value"]
  else if k = 19 then ["all", "levelParams", "name", "type", "value"]
  else if k = 20 then ["all", "isUnsafe", "levelParams", "name", "type", "value"]
  else ["kind", "levelParams", "name", "type"]

def descSpell (k j : Nat) : String := (descSpells k).getD j ""

/-- The object kinds, as a list (for deciding). -/
def objKindsL : List Nat := [1, 2, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21]

theorem objKind_cases_pk {k : Nat} (hk : IsObjKind k) :
    k = 1 ∨ k = 2 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨
      k = 21 := by
  unfold IsObjKind at hk; omega

theorem objKind_mem_pk {k : Nat} (hk : IsObjKind k) : k ∈ objKindsL := by
  rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Every descriptor row: its spelling's PACK, letters, at most 15 (decided on the words). -/
theorem desc_l_pk : ∀ k ∈ objKindsL, ∀ j ∈ List.range (nrows k),
    Key.PACK (descSpell k j).toList = Key.rowPack (PgTables.descW.drop (kdesc k / 8 + 2)) j ∧
    (∀ c ∈ (descSpell k j).toList, Key.IsLetter c) ∧ (descSpell k j).toList.length ≤ 15 := by
  decide +kernel

/-- Every descriptor head (decided on the words). -/
theorem desc_hdr_l_pk : ∀ k ∈ objKindsL,
    dreq k = (okind k).req.toNat ∧ 1 ≤ nrows k ∧ nrows k ≤ 7 ∧ kdesc k % 8 = 0 ∧
      kdesc k / 8 + 2 + 4 * nrows k ≤ 208 := by
  decide +kernel

theorem descSpell_pk {k j : Nat} {cs : List Char} (hk : IsObjKind k) (hj : j < nrows k)
    (hl : ∀ c ∈ cs, Key.IsLetter c) (h15 : cs.length ≤ 15)
    (hp : Key.PACK cs = Key.rowPack (PgTables.descW.drop (kdesc k / 8 + 2)) j) :
    String.ofList cs = descSpell k j := by
  obtain ⟨hs, hsl, hsn⟩ := desc_l_pk k (objKind_mem_pk hk) j (List.mem_range.mpr hj)
  exact ofList_of_pack_pk hl h15 hsl hsn (hp.trans hs.symm)

theorem desc_hdr_pk {k : Nat} (hk : IsObjKind k) :
    dreq k = (okind k).req.toNat ∧ 1 ≤ nrows k ∧ nrows k ≤ 7 ∧ kdesc k % 8 = 0 ∧
      kdesc k / 8 + 2 + 4 * nrows k ≤ 208 :=
  desc_hdr_l_pk k (objKind_mem_pk hk)

/-- What a row's value kind reads (con-leche's `Json.*?`), as the row's `RV`. -/
def rvOf (vk : Nat) (v : Json) : Option RV :=
  if vk = 1 then v.nat?.map .nat else if vk = 2 then v.bool?.map .bool else if vk = 3 then v.natList?.map .nats
  else if vk = 4 then v.str?.map .str else if vk = 5 then v.binderInfo?.map .binfo
  else if vk = 6 then v.hints?.map .hints else v.natList?.map fun _ => .none

def FieldOK (K : OKind) (m j vk : Nat) (f : Field K.σ) : Prop :=
  ∀ v st rv, rvOf vk v = some rv →
    ∃ st', f.read v st = some st' ∧ K.get st' j = rv ∧ ∀ j', j' < m → j' ≠ j → K.get st' j' = K.get st j'

/-- The LREC words row j writes (none for vk 7; words 7, 8 for HINTS). -/
def rowWords (k j : Nat) : List Nat :=
  if drowVk k j = 3 ∨ drowVk k j = 4 then [drowW k j, drowW k j + 1]
  else if drowVk k j = 6 then [7, 8] else if drowVk k j = 7 then [] else [drowW k j]

/-- Every descriptor row's words (decided). -/
theorem desc_row_l_pk : ∀ k ∈ objKindsL, ∀ j ∈ List.range (nrows k),
    drowBit k j = 2 ^ j ∧ 1 ≤ drowVk k j ∧ drowVk k j ≤ 7 ∧ drowOff k j = 8 * drowW k j ∧
    (∀ w ∈ rowWords k j, 2 ≤ w ∧ w < 12) := by
  decide +kernel

/-- The rows' LREC words are disjoint (decided). -/
theorem desc_disj_l_pk : ∀ k ∈ objKindsL, ∀ j ∈ List.range (nrows k), ∀ j' ∈ List.range (nrows k), j ≠ j' →
    ∀ w ∈ rowWords k j, w ∉ rowWords k j' := by
  decide +kernel

/-- A field `Field.of mask get set` is `FieldOK` when `get` is the row's reader and `set` changes the row's value
only. -/
theorem fieldOK_of_pk {K : OKind} {m j vk : Nat} {α : Type} {mask : UInt32} {get : Json → Option α}
    {set : α → K.σ → K.σ} (wrap : α → RV) (hrv : ∀ v, rvOf vk v = (get v).map wrap)
    (hset : ∀ x st, K.get (set x st) j = wrap x ∧ ∀ j', j' < m → j' ≠ j → K.get (set x st) j' = K.get st j') :
    FieldOK K m j vk (Field.of mask get set) := by
  intro v st rv h
  rw [hrv] at h
  cases hg : get v with
  | none => rw [hg] at h; cases h
  | some x =>
    rw [hg] at h; cases h
    exact ⟨set x st, by simp [Field.of, hg], (hset x st).1, (hset x st).2⟩

/-- The other rows keep their values (`j'` below 8, by cases). -/
macro "frame_pk" : tactic => `(tactic| (intro j' hj' hne; rcases j' with _ | _ | _ | _ | _ | _ | _ | j' <;>
  first | omega | rfl))

/-- Row `j`'s field, by the row's value kind. -/
macro "row_pk" : tactic => `(tactic| first
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.nat (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.bool (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.nats (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.str (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.binfo (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk RV.hints (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩
  | exact ⟨_, rfl, rfl, fieldOK_of_pk (fun _ => RV.none) (fun _ => rfl) (fun _ _ => ⟨rfl, by frame_pk⟩)⟩)

/-- **Row `j`'s field** in con-leche's table of kind `k`, at the row's spelling. -/
theorem desc_field_pk {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) :
    ∃ f, (okind k).fields (Key.ofString (descSpell k j)) = some f ∧ f.mask.toNat = 2 ^ j ∧
      FieldOK (okind k) (nrows k) j (drowVk k j) f := by
  rcases objKind_cases_pk hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show nrows 1 = 2 by decide] at hj ⊢
    rcases j with _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 2 = 2 by decide] at hj ⊢
    rcases j with _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 9 = 2 by decide] at hj ⊢
    rcases j with _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 10 = 2 by decide] at hj ⊢
    rcases j with _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 11 = 4 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 12 = 4 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 13 = 5 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 14 = 3 by decide] at hj ⊢
    rcases j with _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 17 = 4 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 18 = 7 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 19 = 5 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 20 = 6 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | omega | row_pk
  · rw [show nrows 21 = 4 by decide] at hj ⊢
    rcases j with _ | _ | _ | _ | j <;> first | omega | row_pk

theorem desc_row_pk {k j : Nat} (hk : IsObjKind k) (hj : j < nrows k) :
    drowBit k j = 2 ^ j ∧ 1 ≤ drowVk k j ∧ drowVk k j ≤ 7 ∧ drowOff k j = 8 * drowW k j ∧
    (∀ w ∈ rowWords k j, 2 ≤ w ∧ w < 12) ∧
    ∃ f, (okind k).fields (Key.ofString (descSpell k j)) = some f ∧ f.mask.toNat = 2 ^ j ∧
      FieldOK (okind k) (nrows k) j (drowVk k j) f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := desc_row_l_pk k (objKind_mem_pk hk) j (List.mem_range.mpr hj)
  exact ⟨h1, h2, h3, h4, h5, desc_field_pk hk hj⟩

theorem desc_disj_pk {k j j' : Nat} (hk : IsObjKind k) (hj : j < nrows k) (hj' : j' < nrows k)
    (hne : j ≠ j') : ∀ w ∈ rowWords k j, w ∉ rowWords k j' :=
  desc_disj_l_pk k (objKind_mem_pk hk) j (List.mem_range.mpr hj) j' (List.mem_range.mpr hj') hne

/-! ## C. The small tables -/

/-- The spellings of `pg_line__binfo`, `pg_line__hstr`, `pg_line__hreg`, in row order. -/
def binfoSpell (r : Nat) : String := ["default", "implicit", "strictImplicit", "instImplicit"].getD r ""
def hstrSpell (r : Nat) : String := ["opaque", "abbrev"].getD r ""
def hregSpell (r : Nat) : String := ["regular"].getD r ""

theorem small_l_pk :
    (∀ r ∈ List.range 4, Key.PACK (binfoSpell r).toList = Key.rowPack PgTables.binfoW r ∧
      (∀ c ∈ (binfoSpell r).toList, Key.IsLetter c) ∧ (binfoSpell r).toList.length ≤ 15) ∧
    (∀ r ∈ List.range 2, Key.PACK (hstrSpell r).toList = Key.rowPack PgTables.hstrW r ∧
      (∀ c ∈ (hstrSpell r).toList, Key.IsLetter c) ∧ (hstrSpell r).toList.length ≤ 15) ∧
    (∀ r ∈ List.range 1, Key.PACK (hregSpell r).toList = Key.rowPack PgTables.hregW r ∧
      (∀ c ∈ (hregSpell r).toList, Key.IsLetter c) ∧ (hregSpell r).toList.length ≤ 15) := by
  decide +kernel

theorem binfo_pk {r : Nat} {cs : List Char} (hr : r < 4) (hl : ∀ c ∈ cs, Key.IsLetter c) (h15 : cs.length ≤ 15)
    (hp : Key.PACK cs = Key.rowPack PgTables.binfoW r) :
    ∃ b, BinderInfoRec.ofString? (String.ofList cs) = some b ∧ biCode b = r := by
  obtain ⟨hs, hsl, hsn⟩ := small_l_pk.1 r (List.mem_range.mpr hr)
  rw [ofList_of_pack_pk hl h15 hsl hsn (hp.trans hs.symm)]
  rcases r with _ | _ | _ | _ | r
  · exact ⟨.default, rfl, rfl⟩
  · exact ⟨.implicit, rfl, rfl⟩
  · exact ⟨.strictImplicit, rfl, rfl⟩
  · exact ⟨.instImplicit, rfl, rfl⟩
  · omega

theorem hstr_pk {r : Nat} {cs : List Char} (hr : r < 2) (hl : ∀ c ∈ cs, Key.IsLetter c) (h15 : cs.length ≤ 15)
    (hp : Key.PACK cs = Key.rowPack PgTables.hstrW r) :
    ∃ h, HintsRec.ofString? (String.ofList cs) = some h ∧ hCode h = r ∧ hHeight h = 0 := by
  obtain ⟨hs, hsl, hsn⟩ := small_l_pk.2.1 r (List.mem_range.mpr hr)
  rw [ofList_of_pack_pk hl h15 hsl hsn (hp.trans hs.symm)]
  rcases r with _ | _ | r
  · exact ⟨.opaque, rfl, rfl, rfl⟩
  · exact ⟨.abbrev, rfl, rfl, rfl⟩
  · omega

theorem hreg_pk {r : Nat} {cs : List Char} (hr : r < 1) (hl : ∀ c ∈ cs, Key.IsLetter c) (h15 : cs.length ≤ 15)
    (hp : Key.PACK cs = Key.rowPack PgTables.hregW r) : Key.ofString (String.ofList cs) = .kRegular := by
  obtain ⟨hs, hsl, hsn⟩ := small_l_pk.2.2 r (List.mem_range.mpr hr)
  rw [ofList_of_pack_pk hl h15 hsl hsn (hp.trans hs.symm)]
  obtain rfl : r = 0 := by omega
  decide

/-! ## D. The loads (from the read-only tables in any frame) -/

section Loads

variable [X86WP.XHost]

omit [X86WP.XHost] in
/-- The 32-bit load at a read-only 64-bit cell: its low half. -/
theorem lo32_pk {Q F : SepProp} {a v : BitVec 64} (h : Q ⊢ (a ↦₆₄ᵣ v) ∗ F) :
    MemRd (Satisfies Q) a .W32 (BitVec.ofNat 32 (v.toNat % 2 ^ 32)) := by
  have r := MemRd.of_pts64RO_low (w := .W32) h
  have e : (v.setWidth Width.W32.bits : BitVec 32) = BitVec.ofNat 32 (v.toNat % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  exact e ▸ r

omit [X86WP.XHost] in
/-- The 32-bit load at a read-only 64-bit cell plus 4: its high half. -/
theorem hi32_pk {Q F : SepProp} {a v : BitVec 64} (h : Q ⊢ (a ↦₆₄ᵣ v) ∗ F) :
    MemRd (Satisfies Q) (a + BitVec.ofNat 64 4) .W32 (BitVec.ofNat 32 (v.toNat / 2 ^ 32)) := by
  have r := MemRd.of_pts64RO_at (off := 4) (w := .W32) h (by decide)
  rw [wordOfBytes_bytesW64 v 4 .W32 (by decide)] at r
  have e : ((v >>> (8 * 4)).setWidth Width.W32.bits : BitVec 32) = BitVec.ofNat 32 (v.toNat / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Width.bits,
      Nat.shiftRight_eq_div_pow] <;> omega
  exact e ▸ r

omit [X86WP.XHost] in
/-- Cell `j` of a read-only word array, in front. -/
theorem cell_pk {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F)
    (hj : j < W.length) : ∃ F', Q ⊢ ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ W.getD j 0#64) ∗ F' := by
  rw [ConLecheX86.WordArrays.wordsRO_split a W j hj, ConLecheX86.WordArrays.ofNat_mul8,
    sepConj_assoc, sepConj_assoc, sepConj_left_comm] at h
  exact ⟨_, h⟩

omit [X86WP.XHost] in
/-- The two 32-bit halves of word `j` of a read-only word array. -/
theorem halves_pk {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F)
    (hj : j < W.length) :
    MemRd (Satisfies Q) (a + BitVec.ofNat 64 (8 * j)) .W32 (BitVec.ofNat 32 ((W.getD j 0#64).toNat % 2 ^ 32)) ∧
    MemRd (Satisfies Q) (a + BitVec.ofNat 64 (8 * j + 4)) .W32
      (BitVec.ofNat 32 ((W.getD j 0#64).toNat / 2 ^ 32)) := by
  obtain ⟨F', h'⟩ := cell_pk j h hj
  refine ⟨lo32_pk h', ?_⟩
  have r := hi32_pk h'
  rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at r

theorem tab_keys_pk {P F : SepProp} (h : P ⊢ PgTables.TabImg ∗ F) :
    ∃ F', P ⊢ (PgTables.keysAddr ↦₆₄ᵣ* PgTables.keysW) ∗ F' := by
  rw [PgTables.TabImg_def, sepConj_assoc] at h
  exact ⟨_, h⟩

theorem tab_desc_pk {P F : SepProp} (h : P ⊢ PgTables.TabImg ∗ F) :
    ∃ F', P ⊢ (PgTables.descAddr ↦₆₄ᵣ* PgTables.descW) ∗ F' := by
  rw [PgTables.TabImg_def, sepConj_assoc, sepConj_left_comm, sepConj_assoc] at h
  exact ⟨_, h⟩

theorem keys_rd_pk {P F : SepProp} (h : P ⊢ PgTables.TabImg ∗ F) {r : Nat} (hr : r < 27) :
    MemRd (Satisfies P) (PgTables.keysAddr + BitVec.ofNat 64 (32 * r + 16)) .W32 (BitVec.ofNat 32 (keyAct r)) ∧
    MemRd (Satisfies P) (PgTables.keysAddr + BitVec.ofNat 64 (32 * r + 20)) .W32 (BitVec.ofNat 32 (keyCode r)) ∧
    MemRd (Satisfies P) (PgTables.keysAddr + BitVec.ofNat 64 (32 * r + 24)) .W32 (BitVec.ofNat 32 (keyDesc r)) := by
  obtain ⟨F', h'⟩ := tab_keys_pk h
  have hl := PgTables.keysW_length
  obtain ⟨a1, a2⟩ := halves_pk (4 * r + 2) h' (by omega)
  obtain ⟨a3, -⟩ := halves_pk (4 * r + 3) h' (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 32 * r + 16 = 8 * (4 * r + 2) by omega]; exact a1
  · rw [show 32 * r + 20 = 8 * (4 * r + 2) + 4 by omega]; exact a2
  · rw [show 32 * r + 24 = 8 * (4 * r + 3) by omega]; exact a3

theorem desc_rd_pk {P F : SepProp} (h : P ⊢ PgTables.TabImg ∗ F) {k : Nat} (hk : IsObjKind k) :
    MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k)) .W32 (BitVec.ofNat 32 (nrows k)) ∧
    MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 4)) .W32 (BitVec.ofNat 32 (dreq k)) ∧
    ∀ j < nrows k,
      MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 32 * j + 32)) .W32
        (BitVec.ofNat 32 (drowBit k j)) ∧
      MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 32 * j + 36)) .W32
        (BitVec.ofNat 32 (drowVk k j)) ∧
      MemRd (Satisfies P) (PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 32 * j + 40)) .W32
        (BitVec.ofNat 32 (drowOff k j)) := by
  obtain ⟨F', h'⟩ := tab_desc_pk h
  have hl := PgTables.descW_length
  obtain ⟨-, h1, -, h8, h208⟩ := desc_hdr_pk hk
  obtain ⟨a1, a2⟩ := halves_pk (kdesc k / 8) h' (by omega)
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [show kdesc k = 8 * (kdesc k / 8) by omega]; exact a1
  · rw [show kdesc k + 4 = 8 * (kdesc k / 8) + 4 by omega]; exact a2
  obtain ⟨b1, b2⟩ := halves_pk (kdesc k / 8 + 2 + 4 * j + 2) h' (by omega)
  obtain ⟨b3, -⟩ := halves_pk (kdesc k / 8 + 2 + 4 * j + 3) h' (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [show kdesc k + 32 * j + 32 = 8 * (kdesc k / 8 + 2 + 4 * j + 2) by omega]; exact b1
  · rw [show kdesc k + 32 * j + 36 = 8 * (kdesc k / 8 + 2 + 4 * j + 2) + 4 by omega]; exact b2
  · rw [show kdesc k + 32 * j + 40 = 8 * (kdesc k / 8 + 2 + 4 * j + 3) by omega]; exact b3

theorem tab_rdok_pk (h : PgTables.TabAcc) :
    (∀ r < 27, ∀ o, o + 4 ≤ 32 → RdOK (PgTables.keysAddr + BitVec.ofNat 64 (32 * r + o)) 4) ∧
    (∀ b, b + 4 ≤ 1664 → RdOK (PgTables.descAddr + BitVec.ofNat 64 b) 4) := by
  obtain ⟨hk, hd, -⟩ := h
  exact ⟨fun r hr o ho => hk.sub _ _ (by omega), fun b hb => hd.sub _ _ (by omega)⟩

/-- The descriptor rows of kind k, lent to pi_key, and the rest. -/
theorem desc_split_pk {k : Nat} (hk : IsObjKind k) :
    (PgTables.descAddr ↦₆₄ᵣ* PgTables.descW) =
      ((PgTables.descAddr ↦₆₄ᵣ* PgTables.descW.take (kdesc k / 8 + 2)) ∗
        ((PgTables.descAddr + BitVec.ofNat 64 (kdesc k + 16)) ↦₆₄ᵣ* PgTables.descW.drop (kdesc k / 8 + 2))) := by
  obtain ⟨-, h1, -, h8, h208⟩ := desc_hdr_pk hk
  conv => lhs; rw [← List.take_append_drop (kdesc k / 8 + 2) PgTables.descW]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, List.length_take, PgTables.descW_length,
    show 8 * min (kdesc k / 8 + 2) 208 = kdesc k + 16 by omega]

end Loads

end ConLecheX86.Prove.F1.PgLine
