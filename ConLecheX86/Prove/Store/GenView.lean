import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.Store.Views

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-! ## Which nodes T_GEN holds -/

/-- A FIXED-shape node of T_GEN (`st_gen_fix`). -/
def genFixed : Node → Bool
  | .e (.fvar ..) | .e (.sort _) | .e (.const ..) | .e (.letE ..) | .e (.strLit _) | .e (.proj ..) => true
  | .e (.natLit v) => decide (v < 2 ^ 64)
  | .l _ | .n _ => true
  | _ => false

/-- A VARIABLE-size chunk of T_GEN (`st_gen_var`). -/
def genVar : Node → Bool
  | .ls _ | .s _ | .bs _ => true
  | .e (.natLit v) => decide (2 ^ 64 ≤ v)
  | _ => false

/-- The nodes T_GEN holds. -/
def inGen (v : Node) : Bool := genFixed v || genVar v

/-! ## The key words of a fixed node -/

/-- Word 1 of a fixed node (`rsi` at `st_gen_fix`). `l.zero`, `n.anonymous`: `0`. -/
def genW1 : Node → BitVec 64
  | .e (.fvar i ty) => pack i ty
  | .e (.sort u) => pack u 0
  | .e (.const n us) => pack n us
  | .e (.letE t v _) => pack t v
  | .e (.natLit v) => BitVec.ofNat 64 v
  | .e (.strLit s) => pack s 0
  | .e (.proj sn _ e) => pack sn e
  | .l (.succ u) => pack u 0
  | .l (.max u v) => pack u v
  | .l (.imax u v) => pack u v
  | .l (.param n) => pack n 0
  | .n (.str p s) => pack p s
  | .n (.num p _) => pack p 0
  | _ => 0#64

/-- Word 3 is part of the key (`r9 = -1` at `st_gen_fix`). -/
def genKey3 : Node → Bool
  | .e (.letE ..) | .e (.proj ..) | .n (.num ..) => true
  | _ => false

/-- Word 3 of a fixed node when it is key, else `0` (`rdx` at `st_gen_fix`). -/
def genW3 : Node → BitVec 64
  | .e (.letE _ _ b) => pack b 0
  | .e (.proj _ i _) => BitVec.ofNat 64 i
  | .n (.num _ k) => BitVec.ofNat 64 k
  | _ => 0#64

/-! ## The key words of a variable chunk -/

/-- A little-endian number of bytes. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- Bytes packed eight per word, little endian, the last word zero-padded. -/
def chunk8 (bs : List UInt8) : List (BitVec 64) :=
  if h : bs = [] then [] else BitVec.ofNat 64 (leNat (bs.take 8)) :: chunk8 (bs.drop 8)
termination_by bs.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr h; omega

/-- Handles packed two per word, the first in the low half, an odd last one with a zero high half. -/
def pairs : List Nat → List (BitVec 64)
  | [] => []
  | [a] => [pack a 0]
  | a :: b :: r => pack a b :: pairs r

/-- The `k` low limbs of `v`, least significant first. -/
def limbList : Nat → Nat → List (BitVec 64)
  | 0, _ => []
  | k + 1, v => BitVec.ofNat 64 v :: limbList k (v / 2 ^ 64)

/-- The UTF-8 bytes of a string. -/
def utf8Bytes (x : String) : List UInt8 := x.toByteArray.data.toList

/-- The KEY PART of a chunk after its key-tag word: the length field, then the payload. -/
def genKeyWords : Node → List (BitVec 64)
  | .s x => BitVec.ofNat 64 x.utf8ByteSize :: chunk8 (utf8Bytes x)
  | .bs b => BitVec.ofNat 64 b.size :: chunk8 b.data.toList
  | .ls us => BitVec.ofNat 64 us.length :: pairs us
  | .e (.natLit v) => BitVec.ofNat 64 (limbs v) :: limbList (limbs v) v
  | _ => []

/-- The key tag of a chunk (low byte of chunk word `o`): T_STR 28, L_LIST 21, T_NAT 29. -/
def genKeyTag : Node → Nat
  | .s _ | .bs _ => 28
  | .ls _ => 21
  | .e (.natLit _) => 29
  | _ => 0

/-- Words of a chunk before its key part (`rsi` at `st_gen_var`): 3 for a big literal (its E_NATLIT node). -/
def genOff : Node → Nat
  | .e (.natLit _) => 3
  | _ => 0

/-! ## The hash -/

/-- Four chains beside each other over the words of a long key: a round gives the chains `a`, `b`, `c`, `d` one word each. Behind the last round the four are folded into
one, and the words that are left, fewer than four, go into that one. -/
def keyFour : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64
  | w0 :: w1 :: w2 :: w3 :: ws, a, b, c, d => keyFour ws (HC * (a ^^^ w0)) (HC * (b ^^^ w1)) (HC * (c ^^^ w2)) (HC * (d ^^^ w3))
  | ws, a, b, c, d => ws.foldl (fun a w => HC * (a ^^^ w)) (HC * (HC * (HC * (a ^^^ b) ^^^ c) ^^^ d))

def keyLong : Node → Bool
  | .ls _ => false
  | v => decide (16 ≤ v.words)

/-- The 64-bit hash of a T_GEN node: a function of its key only. A chunk's key words go through one chain that starts from the key tag; in a long chunk the first key word
does, and the others go through four chains, the first of them this one. -/
def genH64 (v : Node) : BitVec 64 :=
  if genVar v then
    if keyLong v then
      keyFour ((genKeyWords v).drop 1) (((genKeyWords v).take 1).foldl (fun a w => HC * (a ^^^ w)) (HC * BitVec.ofNat 64 (genKeyTag v))) HC HC HC
    else (genKeyWords v).foldl (fun a w => HC * (a ^^^ w)) (HC * BitVec.ofNat 64 (genKeyTag v))
  else
    HC * ((HC * genW3 v) ^^^ genW1 v ^^^ BitVec.ofNat 64 (tagOf v))

/-- The slot's low half: bits 32..62 of the hash, bit 31 = the class. -/
def hash32 (v : Node) : Nat :=
  (genH64 v).toNat / 2 ^ 32 % 2 ^ 31 + (if genVar v then 2 ^ 31 else 0)

/-- The slot word of node `v` at handle `h`. -/
def slotWord (v : Node) (h : Nat) : BitVec 64 := BitVec.ofNat 64 (hash32 v + h * 2 ^ 32)

/-- The cache words of a NEW node: word 2 of every fixed node (an expression's
cache word, a name's declaration word, a level's free word; `st_gen_fix` writes it 0) and word 3 of a 4-word
fixed node whose word 3 is no key (a constant: `rdx` = `genW3 v` = 0); word 2 of a big literal's E_NATLIT node
(the maker writes it 0); none of a string or a level list (payload). -/
def freshW (v : Node) : List Nat :=
  if genFixed v then (if v.words = 4 ∧ genKey3 v = false then [2, 3] else [2])
  else match v with
    | .e (.natLit _) => [2]
    | _ => []

/-! ## The table image -/

structure GenImg where
  base : BitVec 64
  lg : Nat
  count : Nat
  limit : Nat
  slots : List (BitVec 64)
  /-- The first home of a node lies in the first `2 ^ flg` places. -/
  flg : Nat := lg

namespace GenImg
def n (t : GenImg) : Nat := 2 ^ t.lg
/-- Slot `i` (`0` = empty). -/
def slot (t : GenImg) (i : Nat) : BitVec 64 := t.slots.getD i 0#64
/-- The handle in slot `i`. -/
def hdl (t : GenImg) (i : Nat) : Nat := (t.slot i).toNat / 2 ^ 32
/-- The home slot of a node (the machine's byte offset is `8 *` it). -/
def home (t : GenImg) (v : Node) : Nat := (genH64 v).toNat / 2 ^ (64 - t.lg)
def walk (t : GenImg) (x d : Nat) : Nat := (x + d) % t.n
def occ (t : GenImg) : Nat := ((List.range t.n).filter (fun i => t.slot i != 0#64)).length
/-- The miss path: slot `i` gets the word `w`, the count + 1. -/
def put (t : GenImg) (i : Nat) (w : BitVec 64) : GenImg :=
  { t with count := t.count + 1, slots := t.slots.set i w }
end GenImg

/-- The cells of T_GEN: five state-block words at `S + 320 .. 352` (base, wrap mask `(n - 1) * 8`,
shift `61 - lg`, count, limit), the shift of the first home `61 - flg` at `S + 3704`, and the slots. -/
def GenCells (S : BitVec 64) (t : GenImg) : SepProp :=
  ((S + 320#64) ↦₆₄ t.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((t.n - 1) * 8)) ∗
    ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - t.lg)) ∗ ((S + 344#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗
    ((S + 352#64) ↦₆₄ BitVec.ofNat 64 t.limit) ∗ ((S + 3704#64) ↦₆₄ BitVec.ofNat 64 (61 - t.flg)) ∗ (t.base ↦₆₄* t.slots)

structure GenOK (st : Store) (t : GenImg) : Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 56
  len : t.slots.length = t.n
  count : t.count = t.occ
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0#64 →
    ∃ v, st.node? (t.hdl i) = some v ∧ inGen v = true ∧ t.slot i = slotWord v (t.hdl i)
  complete : ∀ (h : Handle) (v : Node), st.node? h = some v → inGen v = true →
    ∃ d, d < t.n ∧ t.slot (t.walk (t.home v) d) = slotWord v h ∧
      ∀ e, e < d → t.slot (t.walk (t.home v) e) ≠ 0#64
  lg_ge3 : 3 ≤ t.lg
  al8 : t.base.toNat % 8 = 0
  nowrap : t.base.toNat + 8 * t.n ≤ 2 ^ 64

/-! ## The arena words T_GEN reads (besides `ArenaOK`) -/

/-- The key part of the chunk of `v` at `h`: words `h + o + 1 ..` are `genKeyWords v`. -/
def ChunkKeyAt (ws : List (BitVec 64)) (h : Nat) (v : Node) : Prop :=
  ∀ j, j < (genKeyWords v).length → ws.getD (h + genOff v + 1 + j) 0#64 = (genKeyWords v).getD j 0#64

/-- The F_BIGNAT bit (header bit 11) of a natural literal says whether it is big. -/
def NatBitOK (w : BitVec 64) : Node → Prop
  | .e (.natLit v) => (fld w 11 1 = 1) = (2 ^ 64 ≤ v)
  | _ => True

/-- The arena words T_GEN compares: the key words of every live fixed node; the key part of every live chunk; a
big literal's word 1 is the handle of its NAT part (`h + 3`), whose header word is `T_NAT` (29); every natural
literal's F_BIGNAT bit. -/
structure PayloadOK (st : Store) (ws : List (BitVec 64)) : Prop where
  /-- Word 1 (and word 3 when key) of every live FIXED node are its key words: `st_gen_fix` compares them.
  (`ArenaOK`'s `FieldsOK` says the same except for `l.zero` / `n.anonymous`, whose word 1 is `0` here.) -/
  fixW : ∀ (h : Handle) (v : Node), st.node? h = some v → genFixed v = true →
    ws.getD (h + 1) 0#64 = genW1 v ∧ (genKey3 v = true → ws.getD (h + 3) 0#64 = genW3 v)
  key : ∀ (h : Handle) (v : Node), st.node? h = some v → genVar v = true → ChunkKeyAt ws h v
  bigLink : ∀ (h : Handle) (n : Nat), st.node? h = some (.e (.natLit n)) → 2 ^ 64 ≤ n →
    ws.getD (h + 1) 0#64 = BitVec.ofNat 64 (h + 3) ∧ ws.getD (h + 3) 0#64 = 29#64
  natBit : ∀ (h : Handle) (v : Node), st.node? h = some v → NatBitOK (ws.getD h 0#64) v

theorem gen_two_le_words (v : Node) : 2 ≤ v.words := by
  unfold Node.words; split <;> (try split) <;> omega

theorem gen_genFixed_genVar {v : Node} (hf : genFixed v = true) : genVar v = false := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp_all [genFixed, genVar]

theorem gen_inGen_of_natLit (n : Nat) : inGen (.e (.natLit n)) = true := by
  simp only [inGen, genFixed, genVar, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem gen_key3_words {v : Node} (hk : genKey3 v = true) : v.words = 4 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|(_|_|_)|_) <;> simp_all [genKey3, Node.words]

theorem gen_chunk8_length : ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n →
    (chunk8 bs).length = (bs.length + 7) / 8
  | 0, bs, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [chunk8]; simp
  | n + 1, bs, h => by
    rw [chunk8]
    split
    · rename_i he; subst he; simp
    · rename_i hne
      have hp := List.length_pos_iff.mpr hne
      simp only [List.length_cons]
      rw [gen_chunk8_length n (bs.drop 8) (by simp only [List.length_drop]; omega)]
      simp only [List.length_drop]
      omega

theorem gen_pairs_length : ∀ (l : List Nat), (pairs l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [pairs]
  | _ :: _ :: r => by
    simp only [pairs, List.length_cons, gen_pairs_length r]
    omega

theorem gen_limbList_length : ∀ (k v : Nat), (limbList k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp only [limbList, List.length_cons, gen_limbList_length k]

theorem gen_utf8Bytes_length (x : String) : (utf8Bytes x).length = x.utf8ByteSize := by
  unfold utf8Bytes
  rw [Array.length_toList, ← String.size_toByteArray]
  rfl

/-- The key part of a chunk lies inside the chunk's footprint. -/
theorem gen_chunk_span {v : Node} (hv : genVar v = true) :
    genOff v + 1 + (genKeyWords v).length ≤ v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|us|_|x|b) <;> simp only [genVar, Bool.false_eq_true] at hv
  · simp only [decide_eq_true_eq] at hv
    have : ¬ n < 2 ^ 64 := by omega
    simp only [genOff, genKeyWords, List.length_cons, gen_limbList_length, Node.words, this,
      ite_false]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, gen_pairs_length, Node.words]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), gen_utf8Bytes_length]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), Array.length_toList]
    show 0 + 1 + ((b.size + 7) / 8 + 1) ≤ 2 + (b.size + 7) / 8
    omega

/-! ### The STRING node of any byte string -/

theorem genKeyWords_bytes (b : ByteArray) :
    genKeyWords (bytesNode b) = BitVec.ofNat 64 b.size :: chunk8 b.data.toList := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem genVar_bytes (b : ByteArray) : genVar (bytesNode b) = true := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem genOff_bytes (b : ByteArray) : genOff (bytesNode b) = 0 := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem freshW_bytes (b : ByteArray) : freshW (bytesNode b) = [] := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem tagOf_bytes (b : ByteArray) : tagOf (bytesNode b) = 28 := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem hdrOf_bytes (st : Store) (b : ByteArray) : hdrOf st (bytesNode b) = {} := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

theorem resOf_bytes (st : Store) (b : ByteArray) : st.resOf (bytesNode b) = false := by
  rcases ConLecheX86.Link.bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl

/-- A live node of a well-formed store lies in `[1, top)`. -/
theorem gen_span {st : Store} (hwf : st.WF) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    1 ≤ (g : Nat) ∧ (g : Nat) + w.words ≤ st.top := by
  unfold Store.node? at hw
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact hwf.span g ent hent

/-- The two outcomes of a successful `intern`, as `node?`: found (store unchanged) or added at the top. -/
theorem gen_intern_node? {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    st' = st ∨ (h = st.top ∧ st'.top = st.top + v.words ∧ st.top + v.words ≤ st.cap ∧
      st.index[v]? = none ∧ ∀ g, st'.node? g = if g = st.top then some v else st.node? g) := by
  unfold Store.intern at hi
  split at hi
  · simp only [Option.some.injEq, Prod.mk.injEq] at hi
    exact Or.inl hi.2.symm
  · rename_i hidx
    split at hi
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine Or.inr ⟨rfl, rfl, hc.2, hidx, fun g => ?_⟩
      unfold Store.node?
      simp only [Std.HashMap.getElem?_insert]
      by_cases hg : g = st.top
      · subst hg; simp
      · have hb : (st.top == g) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => hg e.symm
        simp [hb, hg]
    · cases hi

theorem gen_intern_live {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st'))
    {g : Handle} {w : Node} (hw : st'.node? g = some w) :
    (g = st.top ∧ w = v) ∨ st.node? g = some w := by
  rcases gen_intern_node? hi with rfl | ⟨-, -, -, -, hn⟩
  · exact Or.inr hw
  · rw [hn] at hw
    split at hw
    · exact Or.inl ⟨‹_›, (Option.some.inj hw).symm⟩
    · exact Or.inr hw

/-- After a successful intern in a well-formed store, every old node is kept. -/
theorem gen_intern_old {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern v = some (h, st')) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    st'.node? g = some w := by
  rcases gen_intern_node? hi with rfl | ⟨-, -, -, -, hn⟩
  · exact hw
  · have := gen_span hwf hw
    have := gen_two_le_words w
    rw [hn, ite_eq_right (by simp only [Handle] at *; omega)]
    exact hw

/-! ## What a function that does not touch T_GEN keeps (pure lemmas) -/

/-- An intern of a node T_GEN does not hold keeps `GenOK` (the table's image unchanged). -/
theorem GenOK.of_intern_nonGen {st st' : Store} {t : GenImg} {v : Node} {h : Handle}
    (hg : GenOK st t) (hwf : st.WF) (hv : inGen v = false) (hi : st.intern v = some (h, st')) :
    GenOK st' t := by
  refine ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, ?_, ?_, hg.lg_ge3, hg.al8, hg.nowrap⟩
  · intro i hi' hs
    obtain ⟨w, hw, hin, hsw⟩ := hg.sound i hi' hs
    exact ⟨w, gen_intern_old hwf hi hw, hin, hsw⟩
  · intro g w hw hin
    rcases gen_intern_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hv] at hin; cases hin
    · exact hg.complete g w hw0 hin

/-- An intern of a node T_GEN does not hold keeps `PayloadOK` when the arena words below the old top are
unchanged and the new node is no natural literal. -/
theorem PayloadOK.of_intern_nonGen {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle}
    (hp : PayloadOK st img.ws) (hok : StoreImgOK st img) (hv : inGen v = false)
    (hi : st.intern v = some (h, st')) (hgr : Grow img img') : PayloadOK st' img'.ws := by
  have hwf := hok.wf
  have htop := hok.top
  have hold : ∀ j, j < st.top → img'.ws.getD j 0#64 = img.ws.getD j 0#64 :=
    fun j hj => hgr.old j (by omega)
  have hfx : genFixed v = false := by
    cases h1 : genFixed v
    · rfl
    · simp [inGen, h1] at hv
  have hvr : genVar v = false := by
    cases h1 : genVar v
    · rfl
    · simp [inGen, h1] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g w hw hf
    rcases gen_intern_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hfx] at hf; cases hf
    · obtain ⟨h1, h3⟩ := hp.fixW g w hw0 hf
      have hs := gen_span hwf hw0
      have h2 := gen_two_le_words w
      refine ⟨by rw [hold _ (by simp only [Handle] at *; omega)]; exact h1, fun hk => ?_⟩
      have h4 := gen_key3_words hk
      rw [hold _ (by simp only [Handle] at *; omega)]
      exact h3 hk
  · intro g w hw hvw
    rcases gen_intern_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hvr] at hvw; cases hvw
    · have hk := hp.key g w hw0 hvw
      have hs := gen_span hwf hw0
      have hc := gen_chunk_span hvw
      intro j hj
      rw [hold _ (by simp only [Handle] at *; omega)]
      exact hk j hj
  · intro g n hw hbig
    rcases gen_intern_live hi hw with ⟨-, hvn⟩ | hw0
    · subst hvn
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · obtain ⟨h1, h3⟩ := hp.bigLink g n hw0 hbig
      have hs := gen_span hwf hw0
      have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
        simp only [Node.words]
        have : ¬ n < 2 ^ 64 := by omega
        simp [this]
      rw [hw5] at hs
      rw [hold _ (by simp only [Handle] at *; omega), hold _ (by simp only [Handle] at *; omega)]
      exact ⟨h1, h3⟩
  · intro g w hw
    rcases gen_intern_live hi hw with ⟨-, rfl⟩ | hw0
    · rcases w with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp only [NatBitOK]
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · have hs := gen_span hwf hw0
      have h2 := gen_two_le_words w
      rw [hold _ (by simp only [Handle] at *; omega)]
      exact hp.natBit g w hw0

end ConLecheX86.Prove.Store
