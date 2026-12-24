-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLeche.Kernel.ExprOps
public import ConLecheX86.M1.Opt
public import Std.Data.HashSet

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- A handle: the node's word offset from the arena base. `0` is NONE. -/
abbrev Handle := Nat

/-! ## Nodes (one inductive per kind, children as handles) -/

/-- An expression node: `ConLeche.Expr`'s constructors with handles for children.
`natLit` holds the value itself (R0: inline below 2^64, limbs in the node's own chunk above);
`strLit w` holds the node's WORD 1: the handle of the STRING node of the literal's bytes, plus `byteMark`
(`2^32`: the upper half of the word is 1) for a byte array literal, so a string literal and a byte array literal
of the same bytes are two nodes over one STRING node. The child of the node is `litKid w`. -/
inductive NodeE where
  | bvar (i : Nat)
  | fvar (idx : Nat) (ty : Handle)
  | sort (u : Handle)
  | const (n : Handle) (us : Handle)
  | app (f a : Handle)
  | lam (ty body : Handle)
  | forallE (ty body : Handle)
  | letE (ty val body : Handle)
  | natLit (v : Nat)
  | strLit (w : Nat)
  | proj (sn : Handle) (idx : Nat) (e : Handle)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A level node: `ConLeche.Level` with handles. `param` points to a NAME node. -/
inductive NodeL where
  | zero
  | succ (u : Handle)
  | max (u v : Handle)
  | imax (u v : Handle)
  | param (n : Handle)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A name node: `ConLeche.Name` with handles. `str` points to a STRING node. -/
inductive NodeN where
  | anonymous
  | str (pre : Handle) (s : Handle)
  | num (pre : Handle) (k : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- What word 1 of a literal node holds above the handle of its bytes for a byte array literal. -/
def byteMark : Nat := 2 ^ 32

/-- The child of a literal node: the STRING node named by its word 1. -/
@[inline] def litKid (w : Nat) : Handle := if w < byteMark then w else w - byteMark

/-- A node of the one arena: an expression, a level, a level list, a name or a string. A STRING node holds a
byte string: `s x` when the bytes are the UTF-8 encoding of the string `x`, `bs b` when they are the encoding of
no string (`Node.fits`), so that every byte string has exactly one node (`bytesNode`). -/
inductive Node where
  | e (v : NodeE)
  | l (v : NodeL)
  | ls (us : List Handle)
  | n (v : NodeN)
  | s (x : String)
  | bs (b : ByteArray)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The STRING node of a byte string. -/
def bytesNode (b : ByteArray) : Node :=
  if h : b.IsValidUTF8 then .s (String.ofByteArray b h) else .bs b

/-- Number of 64-bit limbs of a natural number (`0` has none). -/
def limbs (v : Nat) : Nat := if v = 0 then 0 else Nat.log2 v / 64 + 1

/-- R0 rev 1 footprints: NW_BVAR 3, NW_FVAR 3, NW_SORT 3, NW_CONST 4, NW_APP 3, NW_BIN 3, NW_LET 4,
NW_NATLIT 3 (value < 2^64) or NW_BIGNAT_BASE 5 + k, NW_STRLIT 3, NW_PROJ 4, NW_LEVEL 3,
NW_LLIST_BASE 2 + ceil(k/2), NW_NAME 3, NW_NNUM 4, NW_STR_BASE 2 + ceil(len/8). -/
def Node.words : Node → Nat
  | .e (.const ..) | .e (.letE ..) | .e (.proj ..) => 4
  | .e (.natLit v) => if v < 2 ^ 64 then 3 else 5 + limbs v
  | .e _ => 3
  | .l _ => 3
  | .ls us => 2 + (us.length + 1) / 2
  | .n (.num ..) => 4
  | .n _ => 3
  | .s x => 2 + (x.utf8ByteSize + 7) / 8
  | .bs b => 2 + (b.size + 7) / 8

theorem Node.words_pos (v : Node) : 0 < v.words := by
  unfold Node.words; split <;> (try split) <;> omega

/-- The machine's field limits: bvar index < BVAR_LIMIT = 2^16 (the direct bvar table),
fvar index < 2^32, proj index and name number < 2^64, level-list length < 2^32, big-literal limb
count < 2^32, string length < 2^32 bytes. A STRING node is of the form `bs b` only where `b` is not valid
UTF-8. -/
def Node.fits : Node → Bool
  | .e (.bvar i) => decide (i < 2 ^ 16)
  | .e (.fvar idx _) => decide (idx < 2 ^ 32)
  | .e (.proj _ i _) => decide (i < 2 ^ 64)
  | .e (.natLit v) => decide (limbs v < 2 ^ 32)
  | .n (.num _ k) => decide (k < 2 ^ 64)
  | .ls us => decide (us.length < 2 ^ 32)
  | .s x => decide (x.utf8ByteSize < 2 ^ 32)
  | .bs b => decide (b.size < 2 ^ 32) && !b.validateUTF8
  | _ => true

/-! ## The derived header (the machine's header word, minus tag and hash) -/

/-- Saturation value of the loose-bvar range field. -/
def satLbr : Nat := 0xFFFF

/-- The derived header of a node. `lbr`: loose-bvar range, saturated at `satLbr` (exact below it);
`fv`: has an fvar (`Expr.hasFvar`); `lp`: has a level parameter (`Expr.hasLevelParam`,
`Level.hasParam`, `List.any Level.hasParam` on level lists). Meaningless fields are `0`/`false`.
The machine header's tag, size class (bits 28-31) and hash32 are NOT modelled: no value of the model
depends on them (the tag is the `Node` constructor; the hash only places a node in the intern table). -/
structure Hdr where
  lbr : Nat := 0
  fv : Bool := false
  lp : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- One arena entry: the node and its derived header. -/
structure Entry where
  node : Node
  hdr : Hdr
  deriving DecidableEq, Repr, Inhabited

/-! ## The store -/

/-- The abstract store. `nodes`: handle -> entry; `index`: node -> handle (the intern tables, all four of
R0's machine tables in one map); `top`: next free word offset; `cap`: one past the last usable word
offset (from the work region; `≤ 2^32` under `WF`). -/
structure Store where
  nodes : Std.HashMap Handle Entry
  index : Std.HashMap Node Handle
  top : Nat
  cap : Nat
  /-- The F_RES header bits: the handles marked "resolves in the current prefix
  environment". `intern` sets the bit of a NEW node to `resOf` (the AND of its expression children's
  bits; a `const` also needs its name's declaration word nonzero); the front door's walk sets it on
  parsed nodes (`setRes`). `WF`/`Ext` say nothing about it; its invariant (`ResOK`) is M2's.
  The machine keeps it in the header word. -/
  res : Std.HashSet Handle := ∅
  /-- The DECLARATION WORD of a name node: name handle
  -> declaration number, absent = 0 = not installed in the prefix chain. Written only by the
  environment's install; read by the environment lookup and by `intern` (for
  `res`). Its invariant (`EnvOK`) is the environment's. -/
  decl : Std.HashMap Handle Nat := ∅
  /-- What `Expr.constsResolve` asks of a literal: `natRes`, "the `Nat` trio is installed" (con-leche's
  `natLitStored`); `strRes.1`, "the constants of a string literal are installed" (`strLitStored`); `strRes.2`,
  "the constants of a byte array literal are installed" (`byteLitStored`). Written only by the environment's
  install (`setLitRes`; bits 0, 1 and 2 of a state-block word on the machine); read by `resOf`. -/
  natRes : Bool := false
  strRes : Bool × Bool := (false, false)
  ctx : List Handle := []

namespace Store

/-- The store with the open context `G`: every node as it is. -/
def withCtx (st : Store) (G : List Handle) : Store := { st with ctx := G }

@[simp] theorem withCtx_self (st : Store) : st.withCtx st.ctx = st := rfl
@[simp] theorem withCtx_withCtx (st : Store) (G G' : List Handle) : (st.withCtx G).withCtx G' = st.withCtx G' := rfl
@[simp] theorem withCtx_ctx (st : Store) (G : List Handle) : (st.withCtx G).ctx = G := rfl

/-- The empty store of a given capacity (`top = 1`: word 0 is not a node). -/
def empty (cap : Nat) : Store := ⟨∅, ∅, 1, cap, ∅, ∅, false, (false, false), []⟩

/-- The node at a handle. -/
@[inline] def node? (st : Store) (h : Handle) : Option Node := st.nodes[h]?.map Entry.node

/-- The derived header at a handle. -/
@[inline] def hdr? (st : Store) (h : Handle) : Option Hdr := st.nodes[h]?.map Entry.hdr

/-- The header read of a child (`{}` when absent; never absent under `WF`). -/
@[inline] def hdrD (st : Store) (h : Handle) : Hdr := (st.hdr? h).getD {}

/-- Views by kind. -/
@[inline] def viewE? (st : Store) (h : Handle) : Option NodeE :=
  match st.node? h with | some (.e v) => some v | _ => none
@[inline] def viewL? (st : Store) (h : Handle) : Option NodeL :=
  match st.node? h with | some (.l v) => some v | _ => none
@[inline] def viewLs? (st : Store) (h : Handle) : Option (List Handle) :=
  match st.node? h with | some (.ls us) => some us | _ => none
@[inline] def viewN? (st : Store) (h : Handle) : Option NodeN :=
  match st.node? h with | some (.n v) => some v | _ => none
@[inline] def viewS? (st : Store) (h : Handle) : Option String :=
  match st.node? h with | some (.s x) => some x | _ => none
/-- The bytes of a STRING node of either form. -/
@[inline] def viewB? (st : Store) (h : Handle) : Option ByteArray :=
  match st.node? h with | some (.s x) => some x.toUTF8 | some (.bs b) => some b | _ => none

end Store

/-! ## Option helpers: `opt2`, `opt3` are in `ConLecheX86.M1.Opt` -/

/-- A child read that requires the child to be smaller than its parent. -/
@[inline] def below {α : Type} (h c : Handle) (o : Option α) : Option α :=
  if c < h then o else none

/-! ## Decode (partial, hypothesis-free) -/

namespace Store

/-- A STRING node's string (`none` where its bytes are the encoding of no string). -/
def decodeS (st : Store) (h : Handle) : Option String := st.viewS? h

/-- A STRING node's bytes. -/
def decodeB (st : Store) (h : Handle) : Option ByteArray := st.viewB? h

/-- A NAME node's name. -/
def decodeN (st : Store) (h : Handle) : Option Name :=
  match st.viewN? h with
  | some .anonymous => some .anonymous
  | some (.str p x) =>
    if hp : p < h then opt2 Name.str (decodeN st p) (below h x (st.decodeS x)) else none
  | some (.num p k) =>
    if hp : p < h then (decodeN st p).map (Name.num · k) else none
  | none => none
termination_by h

/-- A LEVEL node's level. -/
def decodeL (st : Store) (h : Handle) : Option Level :=
  match st.viewL? h with
  | some .zero => some .zero
  | some (.succ u) => if hu : u < h then (decodeL st u).map .succ else none
  | some (.max u v) =>
    if hu : u < h then if hv : v < h then opt2 Level.max (decodeL st u) (decodeL st v) else none
    else none
  | some (.imax u v) =>
    if hu : u < h then if hv : v < h then opt2 Level.imax (decodeL st u) (decodeL st v) else none
    else none
  | some (.param n) => (below h n (st.decodeN n)).map .param
  | none => none
termination_by h

/-- Decode of a list of level handles (no smallness check here: `decodeLs` does it). -/
def decodeLList (st : Store) : List Handle → Option (List Level)
  | [] => some []
  | u :: us => opt2 List.cons (st.decodeL u) (decodeLList st us)

/-- A LEVEL LIST node's list. -/
def decodeLs (st : Store) (h : Handle) : Option (List Level) :=
  match st.viewLs? h with
  | some us => if us.all (· < h) then st.decodeLList us else none
  | none => none

/-- **The number under which a variable stands in the term**, for the node `h` with the number `idx`: a number below `2 ^ 29` is itself, where the open context
has no variable; a named variable's number is its place in the context. A variable that is neither has a number of its own that lies behind every place. -/
def numIn (ctx : List Handle) (h idx : Nat) : Nat :=
  if idx < 2 ^ 29 then (if ctx[idx]?.getD 0 = 0 then idx else 2 ^ 29 + (ctx.length + (2 * idx + 1)))
  else match ctx.idxOf? h with
    | some p => p
    | none => 2 ^ 29 + (ctx.length + 2 * h)

/-- With nothing open a number below `2 ^ 29` is itself. -/
theorem numIn_nil {h idx : Nat} (hi : idx < 2 ^ 29) : numIn [] h idx = idx := by simp [numIn, hi]

/-- A number below `2 ^ 29` means the same in every node. -/
theorem numIn_plain {ctx : List Handle} {h h' idx : Nat} (hi : idx < 2 ^ 29) : numIn ctx h idx = numIn ctx h' idx := by simp only [numIn, hi, if_true]

/-- Two variables with the same number are the same node, or have the same number below `2 ^ 29` in their nodes. -/
theorem numIn_inj {ctx : List Handle} {h h' i i' : Nat} (h0 : 0 < h) (h0' : 0 < h') (e : numIn ctx h i = numIn ctx h' i') :
    (i < 2 ^ 29 ∧ i = i') ∨ (2 ^ 29 ≤ i ∧ 2 ^ 29 ≤ i' ∧ h = h') := by
  have key : ∀ {x p : Nat}, ctx.idxOf? x = some p → p < ctx.length ∧ ctx[p]?.getD 0 = x := by
    intro x p hp
    rw [List.idxOf?_eq_some_iff] at hp
    obtain ⟨hlt, hx, -⟩ := hp
    refine ⟨hlt, ?_⟩
    simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa using hx
  by_cases hi : i < 2 ^ 29 <;> by_cases hi' : i' < 2 ^ 29 <;> simp only [numIn, hi, hi', if_true, if_false] at e
  · left; refine ⟨hi, ?_⟩
    split at e <;> split at e <;> omega
  · exfalso
    cases hp : ctx.idxOf? h' with
    | none => simp only [hp] at e; split at e <;> omega
    | some p =>
      obtain ⟨h1, h2⟩ := key hp
      simp only [hp] at e
      split at e
      · rename_i h3; subst e; exact Nat.ne_of_gt h0' (h2.symm.trans h3)
      · omega
  · exfalso
    cases hp : ctx.idxOf? h with
    | none => simp only [hp] at e; split at e <;> omega
    | some p =>
      obtain ⟨h1, h2⟩ := key hp
      simp only [hp] at e
      split at e
      · rename_i h3; subst e; exact Nat.ne_of_gt h0 (h2.symm.trans h3)
      · omega
  · right; refine ⟨by omega, by omega, ?_⟩
    cases hp : ctx.idxOf? h with
    | none =>
      cases hq : ctx.idxOf? h' with
      | none => simp only [hp, hq] at e; omega
      | some q => have := (key hq).1; simp only [hp, hq] at e; omega
    | some p =>
      have h1 := key hp
      cases hq : ctx.idxOf? h' with
      | none => simp only [hp, hq] at e; omega
      | some q =>
        simp only [hp, hq] at e
        subst e
        exact h1.2.symm.trans (key hq).2

/-- An EXPRESSION node's term. -/
def decodeE (st : Store) (h : Handle) : Option Expr :=
  match st.viewE? h with
  | some (.bvar i) => some (.bvar i)
  | some (.fvar idx ty) => if hty : ty < h then (decodeE st ty).map (.fvar (numIn st.ctx h idx)) else none
  | some (.sort u) => (below h u (st.decodeL u)).map .sort
  | some (.const n us) => opt2 Expr.const (below h n (st.decodeN n)) (below h us (st.decodeLs us))
  | some (.app f a) =>
    if hf : f < h then if ha : a < h then opt2 Expr.app (decodeE st f) (decodeE st a) else none
    else none
  | some (.lam ty b) =>
    if hty : ty < h then if hb : b < h then opt2 Expr.lam (decodeE st ty) (decodeE st b) else none
    else none
  | some (.forallE ty b) =>
    if hty : ty < h then if hb : b < h then opt2 Expr.forallE (decodeE st ty) (decodeE st b)
      else none
    else none
  | some (.letE ty v b) =>
    if hty : ty < h then if hv : v < h then if hb : b < h then
      opt3 Expr.letE (decodeE st ty) (decodeE st v) (decodeE st b)
    else none else none else none
  | some (.natLit v) => some (.lit (.natVal v))
  | some (.strLit x) =>
    if x < byteMark then (below h x (st.decodeS x)).map (fun s => .lit (.strVal s))
    else (below h (x - byteMark) (st.decodeB (x - byteMark))).map (fun b => .lit (.byteArrayVal b))
  | some (.proj sn i e) =>
    if he : e < h then opt2 (fun n x => Expr.proj n i x) (below h sn (st.decodeN sn)) (decodeE st e)
    else none
  | none => none
termination_by h

/-- The literal of an expression handle (`none` unless it decodes to `.lit`). -/
def decodeLit (st : Store) (h : Handle) : Option Literal :=
  match st.decodeE h with
  | some (.lit l) => some l
  | _ => none

/-- A node "decodes at its own kind" at handle `h`. -/
def Decodes (st : Store) (h : Handle) : Node → Prop
  | .e _ => (st.decodeE h).isSome
  | .l _ => (st.decodeL h).isSome
  | .ls _ => (st.decodeLs h).isSome
  | .n _ => (st.decodeN h).isSome
  | .s _ | .bs _ => True

end Store

/-! ## Derived header computation (what the machine computes at intern, from the children's headers) -/

/-- Saturating successor and predecessor of the loose-bvar range (con-leche's `satSucc`/`satPred`
shape at `satLbr`). -/
@[inline] def lbrSucc (i : Nat) : Nat := min (i + 1) satLbr
@[inline] def lbrPred (x : Nat) : Nat := if x = satLbr then satLbr else x - 1

/-- The header of a new node, from its children's headers in `st`. -/
def hdrOf (st : Store) : Node → Hdr
  | .e (.bvar i) => { lbr := lbrSucc i }
  | .e (.fvar _ ty) => { fv := true, lp := (st.hdrD ty).lp }
  | .e (.sort u) => { lp := (st.hdrD u).lp }
  | .e (.const _ us) => { lp := (st.hdrD us).lp }
  | .e (.app f a) =>
    let x := st.hdrD f; let y := st.hdrD a
    { lbr := max x.lbr y.lbr, fv := x.fv || y.fv, lp := x.lp || y.lp }
  | .e (.lam ty b) | .e (.forallE ty b) =>
    let x := st.hdrD ty; let y := st.hdrD b
    { lbr := max x.lbr (lbrPred y.lbr), fv := x.fv || y.fv, lp := x.lp || y.lp }
  | .e (.letE ty v b) =>
    let x := st.hdrD ty; let y := st.hdrD v; let z := st.hdrD b
    { lbr := max (max x.lbr y.lbr) (lbrPred z.lbr), fv := x.fv || y.fv || z.fv,
      lp := x.lp || y.lp || z.lp }
  | .e (.natLit _) | .e (.strLit _) => {}
  | .e (.proj _ _ e) => st.hdrD e
  | .l .zero => {}
  | .l (.succ u) => { lp := (st.hdrD u).lp }
  | .l (.max u v) | .l (.imax u v) => { lp := (st.hdrD u).lp || (st.hdrD v).lp }
  | .l (.param _) => { lp := true }
  | .ls us => { lp := us.any (fun u => (st.hdrD u).lp) }
  | .n _ | .s _ | .bs _ => {}

/-! ## Interning: find or add -/

namespace Store

/-- The F_RES bit of a handle. -/
@[inline] def resBit (st : Store) (h : Handle) : Bool := st.res.contains h

/-- The declaration word of a name handle (`0` = not installed). -/
@[inline] def declOf (st : Store) (n : Handle) : Nat := st.decl.getD n 0

def resOf (st : Store) : Node → Bool
  | .e (.fvar _ ty) => st.resBit ty
  | .e (.const n _) => st.declOf n != 0
  | .e (.app f a) => st.resBit f && st.resBit a
  | .e (.lam ty b) | .e (.forallE ty b) => st.resBit ty && st.resBit b
  | .e (.letE ty v b) => st.resBit ty && st.resBit v && st.resBit b
  | .e (.proj s _ e) => st.declOf s != 0 && st.resBit e
  | .e (.natLit _) => st.natRes
  | .e (.strLit w) => if w < byteMark then st.strRes.1 else st.strRes.2
  | .e (.bvar _) | .e (.sort _) => true
  | .l _ | .ls _ | .n _ | .s _ | .bs _ => false

/-- FIND OR ADD. Found: the existing handle, store unchanged. Absent: the node is placed at `top`
(header computed from the children's), `top` advances by its footprint. Gives up (`none`) only when
the node does not fit the machine's fields or the arena is full (the machine's `cl_exhausted`). -/
def intern (st : Store) (v : Node) : Option (Handle × Store) :=
  match st.index[v]? with
  | some h => some (h, st)
  | none =>
    if v.fits && decide (st.top + v.words ≤ st.cap) then
      some (st.top, { nodes := st.nodes.insert st.top ⟨v, hdrOf st v⟩,
                      index := st.index.insert v st.top,
                      top := st.top + v.words,
                      cap := st.cap,
                      res := if st.resOf v then st.res.insert st.top else st.res.erase st.top,
                      decl := st.decl,
                      natRes := st.natRes,
                      strRes := st.strRes,
                      ctx := st.ctx })
    else none

/-- `intern`'s add arm for compiled code: the store is taken apart before the tables are
updated, so they are not shared at the insert and are updated in place. Same value as `intern`. -/
@[noinline] def internAddFast (st : Store) (v : Node) (hd : Hdr) (r : Bool) : Handle × Store :=
  match st with
  | ⟨nodes, index, top, cap, res, decl, natRes, strRes, ctx⟩ =>
    (top, ⟨nodes.insert top ⟨v, hd⟩, index.insert v top, top + v.words, cap,
      if r then res.insert top else res.erase top, decl, natRes, strRes, ctx⟩)

/-- `intern` as compiled code runs it: the header and the resolution bit are read first, then the store
is handed to `internAddFast`. -/
def internFast (st : Store) (v : Node) : Option (Handle × Store) :=
  match st.index[v]? with
  | some h => some (h, st)
  | none =>
    if v.fits && decide (st.top + v.words ≤ st.cap) then
      some (internAddFast st v (hdrOf st v) (st.resOf v))
    else none

/-- Compiled code runs `internFast` for `intern` (kernel-checked equality; the theorems are about
`intern`). Declared before every maker, so the makers compiled below use it. -/
@[csimp] theorem intern_eq_internFast : @intern = @internFast := by
  funext st v
  cases st
  rfl

@[inline] def internE (st : Store) (v : NodeE) : Option (Handle × Store) := st.intern (.e v)
@[inline] def internL (st : Store) (v : NodeL) : Option (Handle × Store) := st.intern (.l v)
@[inline] def internLs (st : Store) (us : List Handle) : Option (Handle × Store) := st.intern (.ls us)
@[inline] def internN (st : Store) (v : NodeN) : Option (Handle × Store) := st.intern (.n v)
@[inline] def internS (st : Store) (x : String) : Option (Handle × Store) := st.intern (.s x)
/-- Interning a byte string. -/
@[inline] def internB (st : Store) (b : ByteArray) : Option (Handle × Store) := st.intern (bytesNode b)

/-! The constructors by name (each is `intern` of one node). -/
@[inline] def mkBVar (st : Store) (i : Nat) := st.internE (.bvar i)
/-- A variable that has a number of its own; from `2 ^ 29` on a number is a name (`numIn`), and there is no answer. -/
@[inline] def mkFVar (st : Store) (idx : Nat) (ty : Handle) := if idx < 2 ^ 29 then st.internE (.fvar idx ty) else none
@[inline] def mkSort (st : Store) (u : Handle) := st.internE (.sort u)
@[inline] def mkConst (st : Store) (n us : Handle) := st.internE (.const n us)
@[inline] def mkApp (st : Store) (f a : Handle) := st.internE (.app f a)
@[inline] def mkLam (st : Store) (ty b : Handle) := st.internE (.lam ty b)
@[inline] def mkForallE (st : Store) (ty b : Handle) := st.internE (.forallE ty b)
@[inline] def mkLetE (st : Store) (ty v b : Handle) := st.internE (.letE ty v b)
@[inline] def mkNatLit (st : Store) (v : Nat) := st.internE (.natLit v)
/-- A string literal over the STRING node `s`. -/
@[inline] def mkStrLit (st : Store) (s : Handle) := st.internE (.strLit s)
/-- A byte array literal over the STRING node `s`. -/
@[inline] def mkByteLit (st : Store) (s : Handle) := st.internE (.strLit (s + byteMark))
@[inline] def mkProj (st : Store) (sn : Handle) (i : Nat) (e : Handle) := st.internE (.proj sn i e)
@[inline] def mkLZero (st : Store) := st.internL .zero
@[inline] def mkLSucc (st : Store) (u : Handle) := st.internL (.succ u)
@[inline] def mkLMax (st : Store) (u v : Handle) := st.internL (.max u v)
@[inline] def mkLIMax (st : Store) (u v : Handle) := st.internL (.imax u v)
@[inline] def mkLParam (st : Store) (n : Handle) := st.internL (.param n)
@[inline] def mkNAnon (st : Store) := st.internN .anonymous
@[inline] def mkNStr (st : Store) (p s : Handle) := st.internN (.str p s)
@[inline] def mkNNum (st : Store) (p : Handle) (k : Nat) := st.internN (.num p k)

/-- Structural reads the reduction needs, from the header (O(1) on the machine). -/
@[inline] def lbr (st : Store) (h : Handle) : Nat := (st.hdrD h).lbr
@[inline] def hasFV (st : Store) (h : Handle) : Bool := (st.hdrD h).fv
@[inline] def hasLP (st : Store) (h : Handle) : Bool := (st.hdrD h).lp
/-- Length of a level list (the arity check). -/
@[inline] def lsLen? (st : Store) (h : Handle) : Option Nat := (st.viewLs? h).map List.length

/-- Setting the F_RES bit (the front door's walk; no other field changes). -/
@[inline] def setRes (st : Store) (h : Handle) : Store := { st with res := st.res.insert h }

/-- Writing a name's declaration word (the environment's install; no other field changes). -/
@[inline] def setDecl (st : Store) (n : Handle) (d : Nat) : Store := { st with decl := st.decl.insert n d }

/-- Writing the literal-resolution flags (the environment's install; no other field changes): of a `Nat`
literal, and of a string and a byte array literal. -/
@[inline] def setLitRes (st : Store) (nat : Bool) (str : Bool × Bool) : Store := { st with natRes := nat, strRes := str }

/-- The precondition of `intern`: every child of the node decodes at the kind the node expects. -/
def KidsOK (st : Store) : Node → Prop
  | .e (.bvar _) | .e (.natLit _) => True
  | .e (.fvar _ ty) => (st.decodeE ty).isSome
  | .e (.sort u) => (st.decodeL u).isSome
  | .e (.const n us) => (st.decodeN n).isSome ∧ (st.decodeLs us).isSome
  | .e (.app f a) => (st.decodeE f).isSome ∧ (st.decodeE a).isSome
  | .e (.lam ty b) | .e (.forallE ty b) => (st.decodeE ty).isSome ∧ (st.decodeE b).isSome
  | .e (.letE ty v b) => (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧ (st.decodeE b).isSome
  | .e (.strLit x) =>
    if x < byteMark then (st.decodeS x).isSome else (st.decodeB (x - byteMark)).isSome
  | .e (.proj sn _ e) => (st.decodeN sn).isSome ∧ (st.decodeE e).isSome
  | .l .zero => True
  | .l (.succ u) => (st.decodeL u).isSome
  | .l (.max u v) | .l (.imax u v) => (st.decodeL u).isSome ∧ (st.decodeL v).isSome
  | .l (.param n) => (st.decodeN n).isSome
  | .ls us => ∀ u ∈ us, (st.decodeL u).isSome
  | .n .anonymous => True
  | .n (.str p x) => (st.decodeN p).isSome ∧ (st.decodeS x).isSome
  | .n (.num p _) => (st.decodeN p).isSome
  | .s _ | .bs _ => True

/-! ## The invariant and the order -/

/-- `WF st`: well formed and interned. -/
structure WF (st : Store) : Prop where
  top_pos : 1 ≤ st.top
  top_le : st.top ≤ st.cap
  cap_le : st.cap ≤ 2 ^ 32
  /-- every entry lies inside `[1, top)` -/
  span : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → 1 ≤ h ∧ h + ent.node.words ≤ st.top
  /-- entries do not overlap -/
  apart : ∀ (h₁ : Handle) (e₁ : Entry) (h₂ : Handle) (e₂ : Entry), st.nodes[h₁]? = some e₁ → st.nodes[h₂]? = some e₂ → h₁ < h₂ →
    h₁ + e₁.node.words ≤ h₂
  /-- every node decodes at its kind (children defined, smaller, of the right kind) -/
  decodes : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st.Decodes h ent.node
  /-- every node fits the machine's fields -/
  fits : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ent.node.fits = true
  /-- every header is the function of its children's headers -/
  hdr : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ent.hdr = hdrOf st ent.node
  /-- the index is exactly the inverse of the node map (INTERNED: no two handles, one node) -/
  index : ∀ (v : Node) (h : Handle), st.index[v]? = some h ↔ st.node? h = some v

/-- The store only grows: every entry of `st` is in `st'` unchanged; same capacity. -/
structure Ext (st st' : Store) : Prop where
  nodes : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent
  top : st.top ≤ st'.top
  cap : st'.cap = st.cap
  /-- the same variables are open -/
  ctx : st'.ctx = st.ctx

instance : LE Store := ⟨Ext⟩

theorem Ext.withCtx {st st' : Store} (h : Ext st st') (G : List Handle) : Ext (st.withCtx G) (st'.withCtx G) := ⟨h.nodes, h.top, h.cap, rfl⟩

end Store

end ConLecheX86.Model
