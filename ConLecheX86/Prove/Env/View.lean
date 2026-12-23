import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M4a.Env
import ConLecheX86.M4b.Ovl

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-! ## Word fields -/

/-- The u32 number `m` of a u32 array that starts at word `p` (two per word, low half first). -/
def u32At (ws : List (BitVec 64)) (p m : Nat) : Nat := fld (ws.getD (p + m / 2) 0) (32 * (m % 2)) 32

/-- The words a counted u32 list of `len` elements occupies (count and elements, zero-padded to a word). -/
def listWords (len : Nat) : Nat := (len + 2) / 2

/-- A counted u32 list at word `p`, below `lim`: the u32 count, then the handles. -/
def ListAt (ws : List (BitVec 64)) (lim p : Nat) (hs : List Nat) : Prop :=
  p + listWords hs.length ≤ lim ∧ u32At ws p 0 = hs.length ∧
    ∀ i (hi : i < hs.length), u32At ws p (i + 1) = hs[i]

/-- A Bool in bit `b` of a word. -/
def BitIs (w : BitVec 64) (b : Nat) (v : Bool) : Prop := fld w b 1 = v.toNat

/-! ## The constant record -/

/-- A fire record at word `f` (0 = `.plain`): word `f` = kind (1 `.nested`, 2 `.levels`) in bits 0..7 and the level
count in bits 32..63; then the level handles as u32 from word `f + 1` with no count; for `.nested` then a counted
list of the pin expressions. -/
def FireAt (ws : List (BitVec 64)) (lim f : Nat) : RecRuleFireH → Prop
  | .plain => f = 0
  | .levels lvls => 0 < f ∧ f + 1 + (lvls.length + 1) / 2 ≤ lim ∧ fld (ws.getD f 0) 0 8 = 2 ∧
      fld (ws.getD f 0) 32 32 = lvls.length ∧ ∀ i (hi : i < lvls.length), u32At ws (f + 1) i = lvls[i]
  | .nested lvls pins => 0 < f ∧ f + 1 + (lvls.length + 1) / 2 ≤ lim ∧ fld (ws.getD f 0) 0 8 = 1 ∧
      fld (ws.getD f 0) 32 32 = lvls.length ∧ (∀ i (hi : i < lvls.length), u32At ws (f + 1) i = lvls[i]) ∧
      ListAt ws lim (f + 1 + (lvls.length + 1) / 2) pins

/-- A recursor rule at word `r` (2 words): (`ctor` | `nfields`), (`rhs` | fire offset). -/
def RuleAt (ws : List (BitVec 64)) (lim r : Nat) (rl : RecRuleH) : Prop :=
  r + 2 ≤ lim ∧ fld (ws.getD r 0) 0 32 = rl.ctor ∧ fld (ws.getD r 0) 32 32 = rl.nfields ∧
    fld (ws.getD (r + 1) 0) 0 32 = rl.rhs ∧ FireAt ws lim (fld (ws.getD (r + 1) 0) 32 32) rl.fire

/-- The reducibility hint of a DEFN CREC: c0 bits 8..15 (0 opaque, 1 abbrev, 2 regular), c3 the height. -/
def HintAt (w0 w3 : BitVec 64) : ReducibilityHint → Prop
  | .opaque => fld w0 8 8 = 0
  | .abbrev => fld w0 8 8 = 1
  | .regular h => fld w0 8 8 = 2 ∧ w3.toNat = h

/-- The `IndFlags` of an IND CREC: bit 18 present, bits 19..23 the five flags. -/
def FlagsAt (w0 : BitVec 64) : Option IndFlags → Prop
  | none => fld w0 18 1 = 0
  | some fl => fld w0 18 1 = 1 ∧ BitIs w0 19 fl.isImpredicative ∧ BitIs w0 20 fl.isK ∧
      BitIs w0 21 fl.hasProjections ∧ BitIs w0 22 fl.hasEta ∧ BitIs w0 23 fl.hasLargeElim

/-- The kind-specific words of a CREC at word `o` (`w0` = c0, ...). -/
def KindAt (ws : List (BitVec 64)) (lim o : Nat) : CInfoH → Prop
  | .axiomInfo _ => fld (ws.getD o 0) 0 8 = 1
  | .defnInfo _ v h => fld (ws.getD o 0) 0 8 = 2 ∧ fld (ws.getD (o + 2) 0) 32 32 = v ∧
      HintAt (ws.getD o 0) (ws.getD (o + 3) 0) h
  | .thmInfo _ => fld (ws.getD o 0) 0 8 = 3
  | .indInfo _ caps => fld (ws.getD o 0) 0 8 = 4 ∧ BitIs (ws.getD o 0) 16 caps.eta ∧
      BitIs (ws.getD o 0) 17 caps.neverZero ∧ FlagsAt (ws.getD o 0) caps.flags ∧
      fld (ws.getD (o + 3) 0) 0 32 = caps.nparams ∧ fld (ws.getD (o + 3) 0) 32 32 = caps.nIdx ∧
      ListAt ws lim (fld (ws.getD (o + 4) 0) 0 32) caps.all ∧ ListAt ws lim (fld (ws.getD (o + 4) 0) 32 32) caps.ctors
  | .ctorInfo _ np nf ind => fld (ws.getD o 0) 0 8 = 5 ∧ fld (ws.getD (o + 2) 0) 32 32 = ind ∧
      fld (ws.getD (o + 3) 0) 0 32 = np ∧ fld (ws.getD (o + 3) 0) 32 32 = nf
  | .recInfo _ mI rP isK rules => fld (ws.getD o 0) 0 8 = 6 ∧ BitIs (ws.getD o 0) 8 isK ∧
      fld (ws.getD (o + 3) 0) 0 32 = mI ∧ fld (ws.getD (o + 3) 0) 32 32 = rP ∧
      fld (ws.getD (o + 4) 0) 0 32 = rules.length ∧
      ∀ i (hi : i < rules.length), RuleAt ws lim (fld (ws.getD (o + 4) 0) 32 32 + 2 * i) rules[i]

/-- **The CREC at word `o` of `ws` stands for `c`** (every word it reads below `lim`): c1 = name | lps offset,
c2 low = type, then the kind's words. c0 bits 32..63 (the size) and the zero words of D8's table are machine-only. -/
def CRecOK (ws : List (BitVec 64)) (lim o : Nat) (c : CInfoH) : Prop :=
  o + 6 ≤ lim ∧ fld (ws.getD (o + 1) 0) 0 32 = c.cv.name ∧
    ListAt ws lim (fld (ws.getD (o + 1) 0) 32 32) c.cv.lps ∧ fld (ws.getD (o + 2) 0) 0 32 = c.cv.type ∧
    KindAt ws lim o c

/-- The kind byte of the CREC at word `o`. -/
def kindOf (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD o 0) 0 8

/-- The size word of the CREC at word `o`: c0 bits 32..63, its words including its tails and its table. -/
def crecSize (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD o 0) 32 32

/-- c5 of the CREC at word `o` (an IND's projection-table offset, 0 = none). -/
def c5Of (ws : List (BitVec 64)) (o : Nat) : Nat := fld (ws.getD (o + 5) 0) 0 32

/-- The projection table at word `p` read as M4a's `ProjTableH`, the structure's record being `c`: word `p` =
`ctor` | `numFields`, word `p + 1` low = `numParams`, then `numFields` u32 bodies from word `p + 2`; `structName`
and `levelParams` are the structure's own. -/
def tableAt (ws : List (BitVec 64)) (p : Nat) (c : CInfoH) : ProjTableH where
  structName := c.cv.name
  levelParams := c.cv.lps
  numParams := fld (ws.getD (p + 1) 0) 0 32
  ctor := fld (ws.getD p 0) 0 32
  numFields := fld (ws.getD p 0) 32 32
  bodies := Array.ofFn (fun i : Fin (fld (ws.getD p 0) 32 32) => u32At ws (p + 2) i.val)

/-- The words a table at word `p` occupies (2 header words, the bodies two per word). -/
def tableWords (nf : Nat) : Nat := 2 + (nf + 1) / 2

/-- The table of the prefix constant `k` (some iff it is an IND CREC with c5 ≠ 0). -/
def tableOfK (V : EnvV) (ews : List (BitVec 64)) (off : List Nat) (k : Nat) : Option ProjTableH :=
  match V.base.consts[k]?, off[k]? with
  | some c, some o =>
    if kindOf ews o = 4 ∧ c5Of ews o ≠ 0 then some (tableAt ews (c5Of ews o) c) else none
  | _, _ => none

/-! ## The image -/

/-- **The machine image of the environment** (a ghost of the contracts). -/
structure EnvImg where
  /-- ENV (the prefix CRECs): word `j` at `eb + 8j`; `S_ENV_BASE`. -/
  eb : BitVec 64
  ews : List (BitVec 64)
  /-- the first free word of ENV: `S_ENV_TOP = eb + 8 et`. -/
  et : Nat
  /-- ghost: the word offset in ENV of the CREC of constant `k` (install order, `k < |consts|`). -/
  off : List Nat
  /-- the overlay entries (`S_OVL_BASE`): entry `j` = words `2j` (the slot's value before push `j`) and `2j + 1`
  (slot index u32 | record word offset u32). -/
  ob : BitVec 64
  ows : List (BitVec 64)
  /-- entries in use (`S_OVL_N`). -/
  n : Nat
  /-- OVLMAP (`S_OVLMAP_BASE`): `2^21` slots, `name | record offset << 32`, 0 = empty. -/
  mb : BitVec 64
  mws : List (BitVec 64)
  /-- the overlay records (`S_OVLREC_BASE`). -/
  rb : BitVec 64
  rws : List (BitVec 64)
  rt : Nat

/-- The cells of the environment, state block `S` (`r14`): eight state words and the four areas. -/
def EnvCells (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

section Acc
variable [XHost]

/-- **The access facts of the environment**: the four areas (the state words are in `StoreAcc`'s
state block). -/
def EnvAcc (e : EnvImg) : Prop :=
  WrOK e.eb (8 * e.ews.length) ∧ WrOK e.ob (8 * e.ows.length) ∧ WrOK e.mb (8 * e.mws.length) ∧
    WrOK e.rb (8 * e.rws.length)

end Acc

/-- The geometry of the image: the areas' bases and lengths (they never move or resize in a run). -/
def EnvGeom (e e' : EnvImg) : Prop :=
  e'.eb = e.eb ∧ e'.ews.length = e.ews.length ∧ e'.ob = e.ob ∧ e'.ows.length = e.ows.length ∧
    e'.mb = e.mb ∧ e'.mws.length = e.mws.length ∧ e'.rb = e.rb ∧ e'.rws.length = e.rws.length

theorem EnvAcc.of_geom [XHost] {e e' : EnvImg} (h : EnvAcc e) (g : EnvGeom e e') : EnvAcc e' := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨g1 ▸ g2 ▸ h1, g3 ▸ g4 ▸ h2, g5 ▸ g6 ▸ h3, g7 ▸ g8 ▸ h4⟩

def EnvGrow (e e' : EnvImg) : Prop :=
  EnvGeom e e' ∧ e.et ≤ e'.et ∧ (∀ j, j < e.et → e'.ews.getD j 0#64 = e.ews.getD j 0#64) ∧
    e.off <+: e'.off ∧ (e'.off[e.off.length]?).getD e'.et = e.et

theorem EnvGrow.refl (e : EnvImg) : EnvGrow e e :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, List.prefix_refl _, by simp⟩

theorem EnvGrow.trans {a b c : EnvImg} (h1 : EnvGrow a b) (h2 : EnvGrow b c) : EnvGrow a c := by
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ht1, hw1, hp1, hn1⟩ := h1
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8⟩, ht2, hw2, hp2, hn2⟩ := h2
  refine ⟨⟨k1.trans g1, k2.trans g2, k3.trans g3, k4.trans g4, k5.trans g5, k6.trans g6, k7.trans g7,
    k8.trans g8⟩, Nat.le_trans ht1 ht2, fun j hj => (hw2 j (Nat.lt_of_lt_of_le hj ht1)).trans (hw1 j hj),
    hp1.trans hp2, ?_⟩
  obtain ⟨t1, ht1e⟩ := hp1
  obtain ⟨t2, ht2e⟩ := hp2
  cases t1 with
  | nil =>
    have hb : b.off = a.off := by rw [← ht1e, List.append_nil]
    rw [hb] at hn2
    have hnb : b.off[a.off.length]? = none := by rw [hb]; simp
    rw [hnb, Option.getD_none] at hn1
    rw [hn2]; exact hn1
  | cons v t1 =>
    have e1 : b.off[a.off.length]? = some v := by rw [← ht1e]; simp
    rw [e1, Option.getD_some] at hn1
    have e2 : c.off[a.off.length]? = some v := by rw [← ht2e, ← ht1e, List.append_assoc]; simp
    rw [e2, Option.getD_some]; exact hn1

/-- An image that keeps ENV (its words, top and offsets) and every area's place and size has grown (an overlay
push or pop). -/
theorem EnvGrow.of_keep {e e' : EnvImg} (g : EnvGeom e e') (ht : e'.et = e.et) (hw : e'.ews = e.ews)
    (ho : e'.off = e.off) : EnvGrow e e' :=
  ⟨g, by rw [ht]; exact Nat.le_refl _, fun j _ => by rw [hw], by rw [ho]; exact List.prefix_refl _, by rw [ho, ht]; simp⟩

/-! ## The overlay entries and OVLMAP -/

/-- OVLMAP's size: `C_OVLMAP_MASK + 1 = 2^21` slots. -/
def SLOTS : Nat := 2097152

/-- The overlay's capacity `C_OVL = 2^20` entries. -/
def COVL : Nat := 1048576

/-- The record area's words: `C_OVLREC / 8`. -/
def RECW : Nat := 25165824

/-- The NAME WORD of a name node `n` in the arena words `ws`: the low half of word `n + 2`. -/
def nw (ws : List (BitVec 64)) (n : Nat) : Nat := fld (ws.getD (n + 2) 0) 0 32

/-- Entry `j`'s saved slot value (word 0). -/
def entPrev (e : EnvImg) (j : Nat) : BitVec 64 := e.ows.getD (2 * j) 0
/-- Entry `j`'s slot index (word 1, low half). -/
def entSlot (e : EnvImg) (j : Nat) : Nat := fld (e.ows.getD (2 * j + 1) 0) 0 32
/-- Entry `j`'s record word offset (word 1, high half). -/
def entOff (e : EnvImg) (j : Nat) : Nat := fld (e.ows.getD (2 * j + 1) 0) 32 32
/-- Entry `j`'s name: the low half of c1 of its record. -/
def entName (e : EnvImg) (j : Nat) : Nat := fld (e.rws.getD (entOff e j + 1) 0) 0 32

/-- **OVLMAP after the first `j` pushes**: all slots empty, then each push writes
`name | offset << 32` into its slot. -/
def mapAt (e : EnvImg) : Nat → List (BitVec 64)
  | 0 => List.replicate SLOTS 0#64
  | j + 1 => (mapAt e j).set (entSlot e j) (pack (entName e j) (entOff e j))

/-- The `i`-th slot of the probe chain of a name `nm`: `(nm AND MASK) + i` mod `2^21`. -/
def chain (nm i : Nat) : Nat := (nm % SLOTS + i) % SLOTS

/-- **Where the probe for `nm` in the table `m` stops**: slot `s` = chain step `d`, every earlier slot of the chain
full with another name, slot `s` empty or holding `nm`. -/
def ProbeEnd (m : List (BitVec 64)) (nm s : Nat) : Prop :=
  ∃ d, d < SLOTS ∧ s = chain nm d ∧
    (∀ i, i < d → m.getD (chain nm i) 0 ≠ 0#64 ∧ fld (m.getD (chain nm i) 0) 0 32 ≠ nm) ∧
    (m.getD s 0 = 0#64 ∨ fld (m.getD s 0) 0 32 = nm)

namespace Laid

/-- The words a fire record occupies (`EnvFrame.fireWords`). -/
def fireWords : RecRuleFireH → Nat
  | .plain => 0
  | .levels lv => 1 + (lv.length + 1) / 2
  | .nested lv ps => 1 + (lv.length + 1) / 2 + listWords ps.length

def InTile (ws : List (BitVec 64)) (o p n : Nat) : Prop :=
  n = 0 ∨ (p = 0 ∧ n ≤ 1) ∨ (o + 6 ≤ p ∧ p + n ≤ o + crecSize ws o)

def rulesExtent (ews : List (BitVec 64)) (o : Nat) : Nat × Nat :=
  (fld (ews.getD (o + 4) 0) 32 32, 2 * fld (ews.getD (o + 4) 0) 0 32)

/-- The word of the fire record by position (`EnvFrame.fireBase`). -/
def fireBase (ews : List (BitVec 64)) (o : Nat) : Nat := (rulesExtent ews o).1 + (rulesExtent ews o).2

/-- Its level count (`EnvFrame.fireLv`). -/
def fireLv (ews : List (BitVec 64)) (o : Nat) : Nat := fld (ews.getD (fireBase ews o) 0) 32 32

/-- The word of its pin list (`EnvFrame.firePin`). -/
def firePin (ews : List (BitVec 64)) (o : Nat) : Nat := fireBase ews o + 1 + (fireLv ews o + 1) / 2

/-- Its kind byte (`EnvFrame.fireKind`): 1 `.nested`, 2 `.levels`; the text walks no other
(`cap_promote_fire`'s `movzbl (%rdi)`, then `cmpl $1` / `cmpl $2`). -/
def fireKind (ews : List (BitVec 64)) (o : Nat) : Nat := fld (ews.getD (fireBase ews o) 0) 0 8

def fireExtent (ews : List (BitVec 64)) (o : Nat) : Nat × Nat :=
  (fireBase ews o,
    if fireKind ews o = 1 then firePin ews o + (u32At ews (firePin ews o) 0 + 2) / 2 - fireBase ews o
    else if fireKind ews o = 2 then 1 + (fireLv ews o + 1) / 2
    else 1)

theorem fireExtent_fst (ews : List (BitVec 64)) (o : Nat) : (fireExtent ews o).1 = fireBase ews o := rfl

theorem fireExtent_one {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 1) :
    (fireExtent ews o).2 = firePin ews o + (u32At ews (firePin ews o) 0 + 2) / 2 - fireBase ews o := by
  show (if fireKind ews o = 1 then _ else _) = _
  rw [if_pos h]

theorem fireExtent_two {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 2) :
    (fireExtent ews o).2 = 1 + (fireLv ews o + 1) / 2 := by
  show (if fireKind ews o = 1 then _ else if fireKind ews o = 2 then _ else _) = _
  rw [ite_eq_right (show ¬ (fireKind ews o = 1) by omega), if_pos h]

/-- The extent holds the kind word, for every kind. -/
theorem fireExtent_pos (ews : List (BitVec 64)) (o : Nat) : 1 ≤ (fireExtent ews o).2 := by
  by_cases h1 : fireKind ews o = 1
  · rw [fireExtent_one h1]; simp only [firePin]; omega
  · by_cases h2 : fireKind ews o = 2
    · rw [fireExtent_two h2]; omega
    · show 1 ≤ (if fireKind ews o = 1 then _ else if fireKind ews o = 2 then _ else _)
      rw [ite_eq_right h1, ite_eq_right h2]
      exact Nat.le_refl 1

/-- At kind 1 or 2 the extent holds the levels: the pin word is at most one past it. -/
theorem fireExtent_lv {ews : List (BitVec 64)} {o : Nat} (h : fireKind ews o = 1 ∨ fireKind ews o = 2) :
    firePin ews o ≤ fireBase ews o + (fireExtent ews o).2 := by
  rcases h with h | h
  · rw [fireExtent_one h]; simp only [firePin]; omega
  · rw [fireExtent_two h]; simp only [firePin]; omega

/-- The text walks the fire record by position exactly here (`EnvFrame.FireWalked`, the 648 repair's fix 8). -/
def FireWalked (ws : List (BitVec 64)) (o : Nat) : Prop :=
  fld (ws.getD (o + 4) 0) 32 32 ≠ 0 ∧ fireBase ws o < o + crecSize ws o

instance (ws : List (BitVec 64)) (o : Nat) : Decidable (FireWalked ws o) := by
  unfold FireWalked; exact inferInstance

/-- The kind's own tails (`EnvFrame.KTails`). -/
def KTails (ws : List (BitVec 64)) (o : Nat) : CInfoH → Prop
  | .indInfo _ caps => InTile ws o (fld (ws.getD (o + 4) 0) 0 32) (listWords caps.all.length) ∧
      InTile ws o (fld (ws.getD (o + 4) 0) 32 32) (listWords caps.ctors.length) ∧
      (c5Of ws o ≠ 0 → InTile ws o (c5Of ws o) (tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)))
  | .recInfo _ _ _ _ rules => InTile ws o (fld (ws.getD (o + 4) 0) 32 32) (2 * rules.length) ∧
      (∀ i (hi : i < rules.length),
        InTile ws o (fld (ws.getD (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32) (fireWords rules[i].fire)) ∧
      (FireWalked ws o → InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) ∧
      (fld (ws.getD (o + 4) 0) 32 32 ≠ 0 → fld (ws.getD (o + 4) 0) 32 32 ≤ o + crecSize ws o)
  | _ => True

structure TRun where
  p : Nat
  n : Nat
  w : Bool

/-- A list run (`EnvFrame.listRun`). -/
def listRun (p len : Nat) : TRun := ⟨p, listWords len, decide (len ≠ 0)⟩

def tailRuns (ws : List (BitVec 64)) (o : Nat) : CInfoH → List TRun
  | .axiomInfo v => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .defnInfo v _ _ => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .thmInfo v => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .ctorInfo v _ _ _ => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length]
  | .indInfo v caps => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
      listRun (fld (ws.getD (o + 4) 0) 0 32) caps.all.length,
      listRun (fld (ws.getD (o + 4) 0) 32 32) caps.ctors.length,
      ⟨c5Of ws o, if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32), true⟩]
  | .recInfo v _ _ _ rules => [listRun (fld (ws.getD (o + 1) 0) 32 32) v.lps.length,
      ⟨fld (ws.getD (o + 4) 0) 32 32, 2 * rules.length, decide (rules.length ≠ 0)⟩,
      if FireWalked ws o then ⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ else ⟨0, 0, false⟩]

/-- Two runs share no word where one of them is written (`EnvFrame.RunsApart`). -/
def RunsApart (a b : TRun) : Prop :=
  (a.w = false ∧ b.w = false) ∨ a.n = 0 ∨ b.n = 0 ∨ a.p = 0 ∨ b.p = 0 ∨ a.p + a.n ≤ b.p ∨ b.p + b.n ≤ a.p

def TailsApart (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop :=
  (tailRuns ws o c).Pairwise RunsApart

/-- The record at `o` keeps to its tile (`EnvFrame.TailsIn`). -/
def TailsIn (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop :=
  6 ≤ crecSize ws o ∧ InTile ws o (fld (ws.getD (o + 1) 0) 32 32) (listWords c.cv.lps.length) ∧ KTails ws o c ∧
    TailsApart ws o c

/-- A REC rule's fire record is absent or the one by position (`Cap16.FireAtW`). -/
def FireAtW (ews : List (BitVec 64)) (o : Nat) : Prop :=
  kindOf ews o = 6 → ∀ i : Nat, i < (rulesExtent ews o).2 / 2 →
    fld (ews.getD ((rulesExtent ews o).1 + 2 * i + 1) 0) 32 32 = 0 ∨
    fld (ews.getD ((rulesExtent ews o).1 + 2 * i + 1) 0) 32 32 = (fireExtent ews o).1

def FireNamed (ws : List (BitVec 64)) (o : Nat) : Prop :=
  kindOf ws o = 6 → FireWalked ws o →
    ¬ (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) ∨
    (∃ i, i < (rulesExtent ws o).2 / 2 ∧ fld (ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0) 32 32 = fireBase ws o) ∨
    (rulesExtent ws o).2 = 0

def FireDead (ws : List (BitVec 64)) (st : Store) (o : Nat) : Prop :=
  kindOf ws o = 6 → FireWalked ws o → (rulesExtent ws o).2 = 0 →
    ((fld (ws.getD (fireBase ws o) 0) 0 8 = 1 ∨ fld (ws.getD (fireBase ws o) 0) 0 8 = 2) →
      ∀ i, i < fireLv ws o → u32At ws (fireBase ws o + 1) i < st.top ∧
        (st.node? (u32At ws (fireBase ws o + 1) i)).isSome) ∧
    (fld (ws.getD (fireBase ws o) 0) 0 8 = 1 →
      ∀ i, i < u32At ws (firePin ws o) 0 → u32At ws (firePin ws o) (i + 1) < st.top ∧
        (st.node? (u32At ws (firePin ws o) (i + 1))).isSome)

def LaidOut (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) : Prop :=
  TailsIn ws o c ∧ FireAtW ws o ∧ FireNamed ws o

/-- A record of kind other than REC needs nothing of its rules. -/
theorem fireAtW_of_kind {ws : List (BitVec 64)} {o : Nat} (hk : kindOf ws o ≠ 6) : FireAtW ws o :=
  fun h => absurd h hk

theorem fireNamed_of_kind {ws : List (BitVec 64)} {o : Nat} (hk : kindOf ws o ≠ 6) : FireNamed ws o :=
  fun h => absurd h hk

end Laid

/-! ## The relation -/

/-- **The bytes stand for the environment view `V` over the store `st`** (arena words `img.ws`). -/
structure EnvRep (st : Store) (V : EnvV) (img : StoreImg) (e : EnvImg) : Prop where
  et_pos : 1 ≤ e.et
  et_le : e.et ≤ e.ews.length
  /-- word offsets are u32. -/
  ews_cap : e.ews.length < 2 ^ 32
  rt_le : e.rt ≤ e.rws.length
  eb_geom : 0 < e.eb.toNat ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64
  rb_geom : 0 < e.rb.toNat ∧ e.rb.toNat + 8 * e.rws.length < 2 ^ 64
  /-- the overlay entry area does not wrap either: the third
  of the three area facts, read by `law_ovlRead`, where it was the
  explicit hypothesis `hob` until this field. Its discharge is where `eb_geom`'s and `rb_geom`'s is. -/
  ob_geom : 0 < e.ob.toNat ∧ e.ob.toNat + 8 * e.ows.length < 2 ^ 64
  ows_len : e.ows.length = 2 * COVL
  mws_len : e.mws.length = SLOTS
  rws_len : e.rws.length = RECW
  off_len : e.off.length = V.base.consts.size
  off_pos : ∀ (k o : Nat), e.off[k]? = some o → 0 < o
  off_mono : e.off.Pairwise (· < ·)
  crec : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → CRecOK e.ews e.et o c
  /-- a name node's word: 0 iff not declared; declaration number `k + 1` means the word is `off[k]`. -/
  word : ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) →
    (st.declOf h = 0 ↔ nw img.ws h = 0) ∧ ∀ k : Nat, st.declOf h = k + 1 → e.off[k]? = some (nw img.ws h)
  /-- a nonzero declaration number belongs to a NAME node (M4a's `EnvOK.word`; so a node made later has number 0). -/
  decl_name : ∀ (h : Handle), st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v)
  /-- the model's OWN: constant `k`'s name has declaration number `k + 1` (installs run on fresh names). -/
  own_decl : ∀ (k : Nat) (c : CInfoH), V.base.consts[k]? = some c → st.declOf c.cv.name = k + 1
  /-- NAME (sa-table 22:4x): the declaration number of a name node is that of the constant OF THAT NAME (the name
  word alone is not injective on handles; `pushConst` writes only `c.cv.name`'s entry). -/
  name : ∀ (h : Handle) (v : NodeN) (k : Nat) (c : CInfoH), st.node? h = some (.n v) → st.declOf h = k + 1 →
    V.base.consts[k]? = some c → c.cv.name = h
  /-- TILE: the CRECs tile ENV in install order by their size words; the last one ends at `et`. -/
  tile : ∀ (k o : Nat), e.off[k]? = some o → o + crecSize e.ews o = (e.off[k + 1]?).getD e.et
  /-- OWN: every prefix CREC is its own name's. -/
  own : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → nw img.ws c.cv.name = o
  /-- TABLES: the tables in install order are those of the IND CRECs with c5 ≠ 0. -/
  tables : V.base.tables.toList = (List.range V.base.consts.size).filterMap (tableOfK V e.ews e.off)
  tables_in : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o → kindOf e.ews o = 4 →
    c5Of e.ews o ≠ 0 → c5Of e.ews o + tableWords (fld (e.ews.getD (c5Of e.ews o) 0) 32 32) ≤ e.et
  n_le : e.n ≤ COVL
  ovl_len : V.ovl.length = e.n
  /-- entry `j` (oldest first) decodes at its record offset: `V.ovl = [c_{N-1}, ..., c_0]`. -/
  ovl : ∀ (j : Nat) (c : CInfoH), V.ovl.reverse[j]? = some c → CRecOK e.rws e.rt (entOff e j) c
  map : e.mws = mapAt e e.n
  probe : ∀ j, j < e.n → entSlot e j < SLOTS ∧ ProbeEnd (mapAt e j) (entName e j) (entSlot e j) ∧
    entPrev e j = (mapAt e j).getD (entSlot e j) 0
  /-- NAME-WORD-PREFIX: every overlay name is a NAME node (not 0) with a zero name word. -/
  fresh : ∀ j, j < e.n → entName e j ≠ 0 ∧ nw img.ws (entName e j) = 0 ∧
    ∃ v, st.node? (entName e j) = some (.n v)
  laid : ∀ (k : Nat) (c : CInfoH) (o : Nat), V.base.consts[k]? = some c → e.off[k]? = some o →
    Laid.LaidOut e.ews o c
  /-- ENV's reserved word 0 has a zero low half (`entry_layout` zeroes ENV; no install writes below `et`'s
  first value 1). -/
  w0 : u32At e.ews 0 0 = 0
  /-- a theorem CREC's c2 high half is 0 (`env_install_thm.s`: `c2 = cv.type | 0`; `CRecOK` reads only the low
  half, `KindAt`'s `thmInfo` arm only the kind byte). -/
  thm0 : ∀ (k o : Nat), e.off[k]? = some o → kindOf e.ews o = 3 → u32At e.ews (o + 2) 1 = 0

/-! ## What a lookup returns -/

/-- **Where `env_find` leaves a found constant `c`**: `rax` = the CREC's address, `rdx` = its list base: a prefix
CREC (`eb + 8o` in ENV) or an overlay CREC. -/
def CRecAt (e : EnvImg) (c : CInfoH) (rax rdx : BitVec 64) : Prop :=
  ∃ o, (rax = e.eb + BitVec.ofNat 64 (8 * o) ∧ rdx = e.eb ∧ CRecOK e.ews e.et o c) ∨
    (rax = e.rb + BitVec.ofNat 64 (8 * o) ∧ rdx = e.rb ∧ CRecOK e.rws e.rt o c)

/-- **Where `env_find_table` leaves a found table `t`**: `rax` = the table (word `p` of ENV), `rdx` = the IND CREC
(word `o`), `rcx` = ENV's base (the IND CREC's list base: tables are prefix-only). -/
def TableAt (e : EnvImg) (t : ProjTableH) (rax rdx rcx : BitVec 64) : Prop :=
  ∃ o p c, rcx = e.eb ∧ rdx = e.eb + BitVec.ofNat 64 (8 * o) ∧ rax = e.eb + BitVec.ofNat 64 (8 * p) ∧
    CRecOK e.ews e.et o c ∧ c.cv.name = t.structName ∧ kindOf e.ews o = 4 ∧ c5Of e.ews o = p ∧ 0 < p ∧
    p + tableWords t.numFields ≤ e.et ∧ tableAt e.ews p c = t

end ConLecheX86.Prove.Env
