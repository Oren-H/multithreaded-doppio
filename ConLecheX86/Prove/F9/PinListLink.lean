-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.Prove.F9.PinClosed
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M4a.WalksLink
open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

/-! ## The reads -/

/-- Slot `i` of the H area (a u32). -/
def sl (hs : List (BitVec 32)) (i : Nat) : Nat := (hs.getD i 0#32).toNat

/-- The low u32 of word `k` (byte offset `8k` of the list). -/
def lo32 (ws : List (BitVec 64)) (k : Nat) : Nat := u32At ws k 0

/-- The high u32 of word `k` (byte offset `8k + 4`). -/
def hi32 (ws : List (BitVec 64)) (k : Nat) : Nat := u32At ws k 1

/-- A BLOCK header word. -/
def hdrW (ws : List (BitVec 64)) (o : Nat) : Nat := (ws.getD o 0#64).toNat

/-- The header's three counts (16 bits each: `movzwl`). -/
def cntT (w : Nat) : Nat := w % 2 ^ 16
def cntC (w : Nat) : Nat := w / 2 ^ 16 % 2 ^ 16
def cntR (w : Nat) : Nat := w / 2 ^ 32 % 2 ^ 16

/-- **The member walk** (`blk_member`, and the walks of both passes): member 0 at word `o + 1`; a member
takes 4 words, and a member at an index `≥ ntc` (a REC) 2 more per rule (its `w2` high half). -/
def memW (ws : List (BitVec 64)) (o ntc : Nat) : Nat → Nat
  | 0 => o + 1
  | i + 1 => memW ws o ntc i + 4 + (if i < ntc then 0 else 2 * hi32 ws (memW ws o ntc i + 2))

/-- The u32 handles of the level-parameter list at word `L` (its u32 count first). -/
def lpsL (ws : List (BitVec 64)) (L : Nat) : List Nat :=
  (List.range (u32At ws L 0)).map fun k => u32At ws L (k + 1)

/-- The level-parameter name handles of the pin record at slot `b` (count at `b + 3`, names from `b + 4`). -/
def pinLps (hs : List (BitVec 32)) (b : Nat) : List Nat :=
  (List.range (sl hs (b + 3))).map fun k => sl hs (b + 4 + k)

/-- The class of member `i` by its position (1 TYPE, 2 CTOR, 3 REC). -/
def clsOf (nT ntc i : Nat) : Nat := if i < nT then 1 else if i < ntc then 2 else 3

/-- The REC flag of a member (`testl $256, (%rbx)`). -/
def isKM (ws : List (BitVec 64)) (m : Nat) : Nat := (ws.getD m 0#64).toNat / 256 % 2

/-! ## The callees, by the values their contracts return -/

/-- **`pin_eqe(h, p, M)`** with `M = (k, LP, LR)`: `lp`, `lr` the `k` handles at `LP` and `LR`. M4a's lockstep
compare of `h` against the pinned term `p` decodes to, instantiated at `lp`'s names by `lr`'s (`false` where a
decode fails: never under the views). -/
def pinEqeM (st : Store) (h p : Nat) (lp lr : List Nat) : Bool :=
  match st.decodeE p, st.decNs lp, st.decNs lr with
  | some ep, some np, some nr => st.pinEqE h (ep.instantiateLevelParams np (nr.map .param))
  | _, _, _ => false

/-- **`pin_link_ok(C, R, Rp, Cp)`**: con-leche's `pinLinkOk R' Rp' C' Cp'` on the decoded names (`false` where a
decode fails: never under the views). -/
def pinLinkM (st : Store) (R Rp C Cp : List Nat) : Bool :=
  match st.decNs R, st.decNs Rp, st.decNs C, st.decNs Cp with
  | some r, some rp, some c, some cp => pinLinkOk r rp c cp
  | _, _, _, _ => false

/-! ## `pin_list_ok`, PASS 1 (`listBeqBy pinCopyOk`) -/

def ruleOkM (st : Store) (ws : List (BitVec 64)) (hs : List (BitVec 32)) (m b : Nat) (lp lr : List Nat)
    (j : Nat) : Bool :=
  lo32 ws (m + 4 + 2 * j) == sl hs (b + 10 + 8 * j) &&
    hi32 ws (m + 4 + 2 * j) == sl hs (b + 10 + 8 * j + 1) && sl hs (b + 10 + 8 * j + 2) == 0 &&
    pinEqeM st (lo32 ws (m + 4 + 2 * j + 1)) (sl hs (b + 10 + 8 * j + 5)) lp lr

def fieldsOkM (st : Store) (ws : List (BitVec 64)) (hs : List (BitVec 32)) (k m b : Nat) (lp lr : List Nat) :
    Bool :=
  if k = 2 then
    lo32 ws (m + 3) == sl hs (b + 6) && hi32 ws (m + 3) == sl hs (b + 7) && hi32 ws (m + 2) == sl hs (b + 8)
  else if k = 3 then
    lo32 ws (m + 3) == sl hs (b + 6) && hi32 ws (m + 3) == sl hs (b + 7) && isKM ws m == sl hs (b + 8) &&
      hi32 ws (m + 2) == sl hs (b + 9) && (List.range (hi32 ws (m + 2))).all (ruleOkM st ws hs m b lp lr)
  else true

def memberOkM (st : Store) (ws : List (BitVec 64)) (hs : List (BitVec 32)) (cls m b : Nat) : Bool :=
  let L := hi32 ws (m + 1)
  let c := u32At ws L 0
  let lp := (List.range c).map fun k => sl hs (b + 4 + k)
  let lr := lpsL ws L
  cls == sl hs b && lo32 ws (m + 1) == sl hs (b + 1) && c == sl hs (b + 3) && nodupH lr &&
    pinEqeM st (lo32 ws (m + 2)) (sl hs (b + 2)) lp lr && fieldsOkM st ws hs (sl hs b) m b lp lr

/-- **PASS 1**: the counts `nT + nC + nR = n`, then every member against its pin. -/
def pass1M (st : Store) (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 n : Nat) : Bool :=
  let w := hdrW ws o
  let nT := cntT w
  let ntc := nT + cntC w
  ntc + cntR w == n &&
    (List.range n).all fun i => memberOkM st ws hs (clsOf nT ntc i) (memW ws o ntc i) (recBase (r0 + i))

/-! ## `pin_list_ok`, PASS 2 (`blockLinksOk`) -/

def findT (hs : List (BitVec 32)) (r0 n x : Nat) : Option Nat :=
  (List.range n).find? fun t => sl hs (recBase (r0 + t) + 1) == x

def linkOkM (st : Store) (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 n nT ntc i : Nat) : Bool :=
  if i < nT then true
  else if i < ntc then
    lpsL ws (hi32 ws (memW ws o ntc i + 1)) == lpsL ws (hi32 ws (memW ws o ntc 0 + 1))
  else (List.range (sl hs (recBase (r0 + i) + 9))).all fun j =>
    match findT hs r0 n (sl hs (recBase (r0 + i) + 10 + 8 * j)) with
    | none => false
    | some t => pinLinkM st (lpsL ws (hi32 ws (memW ws o ntc i + 1))) (pinLps hs (recBase (r0 + i)))
        (lpsL ws (hi32 ws (memW ws o ntc t + 1))) (pinLps hs (recBase (r0 + t)))

/-- **PASS 2**. -/
def pass2M (st : Store) (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 n : Nat) : Bool :=
  let w := hdrW ws o
  let nT := cntT w
  let ntc := nT + cntC w
  n == 0 || (List.range n).all (linkOkM st ws o hs r0 n nT ntc)

/-- **`pin_list_ok(H, P, n)` on the values it reads** (`H` = BLOCK word `o`, `P` = pin record `r0`): pass 1,
then (only if it held) pass 2. -/
def pinListM (st : Store) (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 n : Nat) : Bool :=
  pass1M st ws o hs r0 n && pass2M st ws o hs r0 n

/-! ## `basis_names_ok` -/

/-- **`basis_hit_at(H, P, c)`**: the counts' sum is `c` and member `i`'s name handle is pin `r0 + i`'s. -/
def hitM (ws : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (r0 c : Nat) : Bool :=
  let w := hdrW ws o
  let ntc := cntT w + cntC w
  ntc + cntR w == c &&
    (List.range c).all fun i => lo32 ws (memW ws o ntc i + 1) == sl hs (recBase (r0 + i) + 1)

/-- **`basis_reserved(x)`**: one of the 16 reserved name slots holds `x`. -/
def reservedM (hs : List (BitVec 32)) (x : Nat) : Bool := (hs.take 16).contains (BitVec.ofNat 32 x)

def basisNamesM (st : Store) (ws : List (BitVec 64)) (hs : List (BitVec 32)) (w0 w1 w3 : BitVec 64) : Bool :=
  let kind := w0.toNat % 256
  let nm := w1.toNat % 2 ^ 32
  if kind = 6 then
    let o := w3.toNat
    if hitM ws o hs 0 3 then pinListM st ws o hs 0 3
    else if hitM ws o hs 3 4 then pinListM st ws o hs 3 4
    else if hitM ws o hs 7 2 then pinListM st ws o hs 7 2
    else if hitM ws o hs 9 2 then pinListM st ws o hs 9 2
    else
      let w := hdrW ws o
      let ntc := cntT w + cntC w
      (List.range (ntc + cntR w)).all fun i => !reservedM hs (lo32 ws (memW ws o ntc i + 1))
  else if kind = 5 then true
  else if kind = 1 then nm == sl hs 15 || !reservedM hs nm
  else if kind = 2 ∨ kind = 3 ∨ kind = 4 then !reservedM hs nm
  else false

/-! ## Generic facts -/

theorem u32At_def (ws : List (BitVec 64)) (o j : Nat) :
    u32At ws o j = (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := rfl

theorem lo32_eq (ws : List (BitVec 64)) (k : Nat) : lo32 ws k = (ws.getD k 0#64).toNat % 2 ^ 32 := by
  simp [lo32, u32At_def]

theorem hi32_eq (ws : List (BitVec 64)) (k : Nat) : hi32 ws k = (ws.getD k 0#64).toNat / 2 ^ 32 := by
  simp only [hi32, u32At_def]
  have h := (ws.getD k 0#64).isLt
  have : (1 : Nat) / 2 = 0 := by decide
  rw [this, Nat.add_zero]
  have h2 : (ws.getD k 0#64).toNat / 2 ^ (32 * (1 % 2)) < 2 ^ 32 := by
    show (ws.getD k 0#64).toNat / 2 ^ 32 < 2 ^ 32
    omega
  exact Nat.mod_eq_of_lt h2

theorem hi32_lt (ws : List (BitVec 64)) (k : Nat) : hi32 ws k < 2 ^ 32 := by
  rw [hi32_eq]; have h := (ws.getD k 0#64).isLt; omega

theorem u32At_lt (ws : List (BitVec 64)) (o j : Nat) : u32At ws o j < 2 ^ 32 := by
  rw [u32At_def]; exact Nat.mod_lt _ (by decide)

theorem sl_lt (hs : List (BitVec 32)) (i : Nat) : sl hs i < 2 ^ 32 := (hs.getD i 0#32).isLt

theorem all_range_iff {n : Nat} {p : Nat → Bool} : (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem mapM_map' {α β γ : Type} (f : β → Option γ) (g : α → β) :
    ∀ l : List α, (l.map g).mapM f = l.mapM (fun a => f (g a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map' f g l]

/-- `listBeqBy` is equal lengths and the pointwise test. -/
theorem listBeqBy_iff {α : Type} {f : α → α → Bool} :
    ∀ {l l' : List α}, listBeqBy f l l' = true ↔
      l.length = l'.length ∧ ∀ j (h : j < l.length) (h' : j < l'.length), f l[j] l'[j] = true
  | [], [] => by
    have e : listBeqBy f ([] : List α) [] = true := rfl
    simp [e]
  | [], b :: l' => by
    have e : listBeqBy f ([] : List α) (b :: l') = false := rfl
    simp [e]
  | a :: l, [] => by
    have e : listBeqBy f (a :: l) ([] : List α) = false := rfl
    simp [e]
  | a :: l, b :: l' => by
    have e : listBeqBy f (a :: l) (b :: l') = (f a b && listBeqBy f l l') := rfl
    simp only [e, Bool.and_eq_true, listBeqBy_iff, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h0, hl, hj⟩
      refine ⟨hl, fun j h h' => ?_⟩
      cases j with
      | zero => exact h0
      | succ j => exact hj j (by omega) (by omega)
    · rintro ⟨hl, hj⟩
      exact ⟨hj 0 (by omega) (by omega), hl, fun j h h' => hj (j + 1) (by omega) (by omega)⟩

/-- A `mapM` in `Option`, read at an index (with the index's proofs). -/
theorem mapM_get {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) {i : Nat}
    (hi : i < l.length) : ∃ hr : i < r.length, f l[i] = some r[i] := by
  have hlen : r.length = l.length := mapM_some_length h
  obtain ⟨b, hb, hr⟩ := mapM_getElem? h (List.getElem?_eq_getElem hi)
  have hir : i < r.length := by omega
  refine ⟨hir, ?_⟩
  rw [List.getElem?_eq_getElem hir] at hr
  cases hr; exact hb

/-! ## Handles and names (M1's `decodeN_inj`) -/

/-- Two name handles that decode are equal iff their names are. -/
theorem beq_handle_name {st : Store} (hwf : st.WF) {a b : Handle} {x y : Name} (ha : st.decodeN a = some x)
    (hb : st.decodeN b = some y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; cases hb; rfl
  · rintro rfl; exact decodeN_inj hwf ha hb

/-- Two name-handle lists that decode are equal iff their names are. -/
theorem beq_handles_names {st : Store} (hwf : st.WF) :
    ∀ {a b : List Handle} {x y : List Name}, st.decNs a = some x → st.decNs b = some y → (a == b) = (x == y)
  | [], [], x, y, ha, hb => by
    change ([] : List Handle).mapM st.decodeN = some x at ha
    change ([] : List Handle).mapM st.decodeN = some y at hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha hb; subst ha hb; rfl
  | [], _ :: _, x, y, ha, hb => by
    change ([] : List Handle).mapM st.decodeN = some x at ha
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ha
    subst ha
    obtain ⟨c, cs, -, -, rfl⟩ := mapM_cons_some.mp hb
    rfl
  | _ :: _, [], x, y, ha, hb => by
    change ([] : List Handle).mapM st.decodeN = some y at hb
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
    subst hb
    obtain ⟨c, cs, -, -, rfl⟩ := mapM_cons_some.mp ha
    rfl
  | a :: as, b :: bs, x, y, ha, hb => by
    obtain ⟨c, cs, hc, hcs, rfl⟩ := mapM_cons_some.mp ha
    obtain ⟨d, ds, hd, hds, rfl⟩ := mapM_cons_some.mp hb
    have h1 := beq_handle_name hwf hc hd
    have h2 := beq_handles_names hwf (a := as) (b := bs) hcs hds
    simp only [List.cons_beq_cons, h1, h2]

/-- A handle that decodes to a term is below `2 ^ 32` (`Store.WF`: below `top ≤ cap ≤ 2 ^ 32`). -/
theorem decodeE_lt {st : Store} (hwf : st.WF) {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    h < 2 ^ 32 := by
  obtain ⟨v, hv, -⟩ := decodeE_view hd
  have hn := node?_of_viewE hv
  have e : st.node? h = st.nodes[h]?.map Entry.node := rfl
  rw [e, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  exact Nat.lt_of_lt_of_le (hwf.lt_top he) (Nat.le_trans hwf.top_le hwf.cap_le)

/-! ## A pinned record in the H area (from M6's `recG` and the pin view) -/

def kindCode : ConstantInfo → Nat
  | .indInfo .. => 1
  | .ctorInfo .. => 2
  | .recInfo .. => 3
  | .axiomInfo .. => 4
  | _ => 0

/-- A pinned rule's slots from `q`: ctor name, nfields, fire code (0 plain, 2 levels), rhs. -/
structure RuleAt (st : Store) (hs : List (BitVec 32)) (q : Nat) (rl : RecRule) : Prop where
  ctor : st.decodeN (sl hs q) = some rl.ctor
  nf : sl hs (q + 1) = rl.nfields
  fire : (sl hs (q + 2) = 0 ∧ rl.fire = .plain) ∨ (sl hs (q + 2) = 2 ∧ ∃ lv, rl.fire = .levels lv)
  rhs : st.decodeE (sl hs (q + 5)) = some rl.rhs

def PinFields (st : Store) (hs : List (BitVec 32)) (b : Nat) : ConstantInfo → Prop
  | .ctorInfo _ np nf ind => sl hs (b + 6) = np ∧ sl hs (b + 7) = nf ∧ st.decodeN (sl hs (b + 8)) = some ind
  | .recInfo _ mi rp isK rules => sl hs (b + 6) = mi ∧ sl hs (b + 7) = rp ∧ sl hs (b + 8) = isK.toNat ∧
      sl hs (b + 9) = rules.length ∧ ∀ j (hj : j < rules.length), RuleAt st hs (b + 10 + 8 * j) rules[j]
  | _ => True

/-- **The pinned record at slot `b` stands for `c`**, slot by slot, in the store. -/
structure PinAt (st : Store) (hs : List (BitVec 32)) (b : Nat) (c : ConstantInfo) : Prop where
  kind : sl hs b = kindCode c
  name : st.decodeN (sl hs (b + 1)) = some c.name
  type : st.decodeE (sl hs (b + 2)) = some c.toConstantVal.type
  cnt : sl hs (b + 3) = c.toConstantVal.levelParams.length
  lps : st.decNs (pinLps hs b) = some c.toConstantVal.levelParams
  fields : PinFields st hs b c

theorem ruleAt_of {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) {q : Nat} {rl : RecRule}
    (h : ruleG gH q = some rl) (hcl : rl.rhs.hasFvar = false) : RuleAt st hs q rl := by
  delta ruleG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none, Option.ite_none_right_eq_some,
    Option.bind_some] at h
  obtain ⟨c, hc, nf, hnf, fc, hfc, nl, -, -, lv, -, rhs, hrhs, h⟩ := h
  have hfc' : sl hs (q + 2) = fc := hP.raw hfc
  split at h
  · rename_i h0
    cases h; exact ⟨hP.name hc, hP.raw hnf, Or.inl ⟨by rw [hfc', h0], rfl⟩, hP.expr hrhs hcl⟩
  · split at h
    · rename_i h2
      cases h; exact ⟨hP.name hc, hP.raw hnf, Or.inr ⟨by rw [hfc', h2], lv, rfl⟩, hP.expr hrhs hcl⟩
    · cases h

/-- The pinned lps names: the `p` name slots from `b + 4` decode to them. -/
theorem pinLps_of {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) {b p : Nat} {lps : List Name}
    (hp : sl hs (b + 3) = p) (h : (List.range p).mapM (fun j => gN gH (b + 4 + j)) = some lps) :
    st.decNs (pinLps hs b) = some lps := by
  unfold pinLps
  show ((List.range (sl hs (b + 3))).map fun k => sl hs (b + 4 + k)).mapM st.decodeN = some lps
  rw [hp, mapM_map']
  exact mapM_mono (fun j x hj => hP.name hj) h

theorem pinAt_of {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) {r : Nat} {c : ConstantInfo}
    (h : recG gH (recBase r) = some c) : PinAt st hs (recBase r) c := by
  have hcl := recG_closed h
  obtain ⟨b, hb⟩ : ∃ b, b = recBase r := ⟨_, rfl⟩
  rw [← hb] at h ⊢
  delta recG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none, Option.ite_none_right_eq_some] at h
  obtain ⟨kind, hk, nm, hnm, ty, hty, p, hp, -, lps, hlps, h⟩ := h
  have hk' : sl hs b = kind := hP.raw hk
  have hp' : sl hs (b + 3) = p := hP.raw hp
  have hn' := hP.name hnm
  have ht' := fun hx => hP.expr hty hx
  have hl := pinLps_of hP hp' hlps
  have hlen : lps.length = p := by simpa using mapM_some_length hlps
  split at h
  · rename_i h1
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨np, -, ni, -, eta, -, nz, -, fl, -, na, -, -, all, -, nc, -, -, ctors, -, -, rfl⟩ := h
    exact ⟨by rw [hk', h1]; rfl, hn', ht' (type_closed hcl), by rw [hp', ← hlen]; rfl, hl, trivial⟩
  split at h
  · rename_i h2
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨np, hnp, nf, hnf, ind, hind, rfl⟩ := h
    exact ⟨by rw [hk', h2]; rfl, hn', ht' (type_closed hcl), by rw [hp', ← hlen]; rfl, hl,
      hP.raw hnp, hP.raw hnf, hP.name hind⟩
  split at h
  · rename_i h3
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨mi, hmi, rp, hrp, k, hkk, nr, hnr, -, rules, hrules, hk1, rfl⟩ := h
    have hrl : rules.length = nr := by simpa using mapM_some_length hrules
    have h9 : sl hs (b + 9) = nr := hP.raw hnr
    have h8 : sl hs (b + 8) = k := hP.raw hkk
    refine ⟨by rw [hk', h3]; rfl, hn', ht' (type_closed hcl), by rw [hp', ← hlen]; rfl, hl,
      hP.raw hmi, hP.raw hrp, ?_, by rw [h9, hrl], fun j hj => ?_⟩
    · show sl hs (b + 8) = (k == 1).toNat
      rw [h8]; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
    · have hjr : j < (List.range nr).length := by simp; omega
      obtain ⟨hjr2, hg⟩ := mapM_get hrules hjr
      simp only [List.getElem_range] at hg
      exact ruleAt_of hP hg (rule_closed hcl (List.getElem_mem hj))
  split at h
  · rename_i h4
    cases h
    exact ⟨by rw [hk', h4]; rfl, hn', ht' (type_closed hcl), by rw [hp', ← hlen]; rfl, hl, trivial⟩
  · cases h

/-! ## The block side -/

theorem lpsL_of {ws : List (BitVec 64)} {top L : Nat} {l : List Handle} (h : LpsAt ws top L l) :
    lpsL ws L = l := by
  obtain ⟨-, h0, hi⟩ := h
  apply List.ext_getElem
  · simp [lpsL, h0]
  · intro k h1 h2
    simp only [lpsL, List.getElem_map, List.getElem_range]
    exact hi k h2

theorem RulesAt.get {ws : List (BitVec 64)} :
    ∀ {p : Nat} {rs : List RecRuleH}, RulesAt ws p rs → ∀ j (hj : j < rs.length),
      (ws.getD (p + 2 * j) 0#64).toNat = rs[j].ctor + 2 ^ 32 * rs[j].nfields ∧ rs[j].ctor < 2 ^ 32 ∧
        (ws.getD (p + 2 * j + 1) 0#64).toNat = rs[j].rhs ∧ rs[j].fire = .plain
  | _, [], _, j, hj => by simp at hj
  | p, ru :: rs, ⟨h1, h2, h3, h4, h5⟩, j, hj => by
    cases j with
    | zero => exact ⟨by simpa using h1, h2, by simpa using h3, h4⟩
    | succ j =>
      have := RulesAt.get h5 j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rw [show p + 2 * (j + 1) = p + 2 + 2 * j by omega]
      exact this

theorem membersWords_take_succ :
    ∀ {ms : List CInfoH} {i : Nat} (hi : i < ms.length),
      membersWords (ms.take (i + 1)) = membersWords (ms.take i) + ciWords ms[i]
  | [], _, hi => by simp at hi
  | m :: ms, 0, _ => by
    have e0 : membersWords [] = 0 := rfl
    have e1 : membersWords [m] = ciWords m + membersWords [] := rfl
    simp [e0, e1]
  | m :: ms, i + 1, hi => by
    have e : ∀ l, membersWords (m :: l) = ciWords m + membersWords l := fun _ => rfl
    simp only [List.take_succ_cons, e, List.getElem_cons_succ]
    rw [membersWords_take_succ (by simpa using hi)]; omega

theorem MembersAt.get {ws : List (BitVec 64)} {top : Nat} :
    ∀ {p : Nat} {ms : List CInfoH}, MembersAt ws top p ms → ∀ i (hi : i < ms.length),
      MemberAt ws top (p + membersWords (ms.take i)) ms[i]
  | _, [], _, i, hi => by simp at hi
  | p, m :: ms, ⟨h1, h2⟩, 0, _ => by
    have e0 : membersWords [] = 0 := rfl
    simpa [e0] using h1
  | p, m :: ms, ⟨h1, h2⟩, i + 1, hi => by
    have := MembersAt.get h2 i (by simpa using hi)
    have e : ∀ l, membersWords (m :: l) = ciWords m + membersWords l := fun _ => rfl
    simp only [List.take_succ_cons, e, List.getElem_cons_succ]
    rw [show p + (ciWords m + membersWords (ms.take i)) = p + ciWords m + membersWords (ms.take i) by omega]
    exact this

theorem memW_eq {ws : List (BitVec 64)} {top o nT ntc : Nat} {block : List CInfoH} (hle : nT ≤ ntc)
    (hm : MembersAt ws top (o + 1) block)
    (hk : ∀ i (hi : i < block.length), ciKind block[i] = clsOf nT ntc i) :
    ∀ i, i ≤ block.length → memW ws o ntc i = o + 1 + membersWords (block.take i)
  | 0, _ => by
    have e0 : membersWords [] = 0 := rfl
    simp [memW, e0]
  | i + 1, hi => by
    have hi' : i < block.length := by omega
    have ih := memW_eq hle hm hk i (by omega)
    rw [memW, ih, membersWords_take_succ hi']
    have hmi := MembersAt.get hm i hi'
    have hki := hk i hi'
    generalize block[i] = c at hmi hki
    by_cases hlt : i < ntc
    · have h12 : clsOf nT ntc i = 1 ∨ clsOf nT ntc i = 2 := by
        unfold clsOf
        split
        · exact Or.inl rfl
        · exact Or.inr (by simp)
      have hw : ciWords c = 4 := by
        cases c with
        | recInfo cv major pre isK rules => change 3 = _ at hki; omega
        | indInfo _ _ => rfl
        | ctorInfo _ _ _ _ => rfl
        | _ => exact hmi.elim
      simp only [hlt, ↓reduceIte, hw]; omega
    · have h3 : clsOf nT ntc i = 3 := by
        unfold clsOf; simp [show ¬ i < nT by omega, hlt]
      rw [h3] at hki
      cases c with
      | recInfo cv major pre isK rules =>
        obtain ⟨-, -, h2, -⟩ := hmi
        have e : ciWords (.recInfo cv major pre isK rules) = 4 + 2 * rules.length := rfl
        simp only [hlt, ↓reduceIte, e, hi32_eq, h2]; omega
      | indInfo _ _ => change 1 = 3 at hki; omega
      | ctorInfo _ _ _ _ => change 2 = 3 at hki; omega
      | _ => exact hmi.elim

/-- A member's common data as the code reads it: name (`w1` low), lps list (at `w1` high), type (`w2` low). -/
theorem memberCV {ws : List (BitVec 64)} {top m : Nat} {c : CInfoH} (hm : MemberAt ws top m c)
    (ht : c.cv.type < 2 ^ 32) :
    lo32 ws (m + 1) = c.cv.name ∧ LpsAt ws top (hi32 ws (m + 1)) c.cv.lps ∧ lo32 ws (m + 2) = c.cv.type := by
  have hcv : CVAt ws top (ws.getD (m + 1) 0#64) (lo32 ws (m + 2)) c.cv := by
    cases c with
    | indInfo cv caps =>
      obtain ⟨-, -, ⟨h1, h2, h3⟩, -⟩ := hm
      change cv.type < 2 ^ 32 at ht
      change CVAt ws top (ws.getD (m + 1) 0#64) (lo32 ws (m + 2)) cv
      refine ⟨h1, h2, ?_⟩
      rw [lo32_eq, h3, Nat.mod_eq_of_lt ht]
    | ctorInfo cv nP nF T =>
      obtain ⟨-, hcv, -⟩ := hm
      change CVAt ws top (ws.getD (m + 1) 0#64) (lo32 ws (m + 2)) cv
      rw [lo32_eq]; exact hcv
    | recInfo cv major pre isK rules =>
      obtain ⟨-, hcv, -⟩ := hm
      change CVAt ws top (ws.getD (m + 1) 0#64) (lo32 ws (m + 2)) cv
      rw [lo32_eq]; exact hcv
    | _ => exact hm.elim
  obtain ⟨h1, h2, h3⟩ := hcv
  refine ⟨by rw [lo32_eq]; exact h1, ?_, h3⟩
  have : hi32 ws (m + 1) = (ws.getD (m + 1) 0#64).toNat / 2 ^ 32 := hi32_eq ws (m + 1)
  rw [this]; exact h2

/-! ## The callees' values on decoded arguments -/

theorem pinEqeM_eq {st : Store} {h p : Nat} {lp lr : List Nat} {t e : Expr} {np nr : List Name}
    (hd : st.decodeE h = some t) (hp : st.decodeE p = some e) (hlp : st.decNs lp = some np)
    (hlr : st.decNs lr = some nr) :
    pinEqeM st h p lp lr = (t == e.instantiateLevelParams np (nr.map .param)) := by
  unfold pinEqeM; rw [hp, hlp, hlr]; exact pinEqE_eq hd _

theorem pinLinkM_eq {st : Store} {R Rp C Cp : List Nat} {r rp c cp : List Name}
    (h1 : st.decNs R = some r) (h2 : st.decNs Rp = some rp) (h3 : st.decNs C = some c)
    (h4 : st.decNs Cp = some cp) : pinLinkM st R Rp C Cp = pinLinkOk r rp c cp := by
  unfold pinLinkM; rw [h1, h2, h3, h4]

theorem decNs_length {st : Store} {l : List Handle} {ns : List Name} (h : st.decNs l = some ns) :
    ns.length = l.length := mapM_some_length h

/-! ## PASS 1, one rule and one member -/

theorem ruleOk_eq {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {m b : Nat} {lp lr : List Nat}
    {lps ps : List Name} (hwf : st.WF) (j : Nat) {ru : RecRuleH} {rr prl : RecRule}
    (h1 : (ws.getD (m + 4 + 2 * j) 0#64).toNat = ru.ctor + 2 ^ 32 * ru.nfields) (h2 : ru.ctor < 2 ^ 32)
    (h3 : (ws.getD (m + 4 + 2 * j + 1) 0#64).toNat = ru.rhs) (h4 : ru.fire = .plain)
    (hd : st.decRule ru = some rr) (hp : RuleAt st hs (b + 10 + 8 * j) prl)
    (hlp : st.decNs lp = some lps) (hlr : st.decNs lr = some ps) :
    ruleOkM st ws hs m b lp lr j =
      RecRule.beqP rr { prl with rhs := prl.rhs.instantiateLevelParams lps (ps.map Level.param),
                                 fire := prl.fire.atLps lps (ps.map Level.param) } := by
  have e : st.decRule ru = (st.decodeN ru.ctor).bind fun c => (st.decFire ru.fire).bind fun f =>
      (st.decodeE ru.rhs).bind fun r => some ⟨c, ru.nfields, f, r⟩ := rfl
  have ef : st.decFire .plain = some .plain := rfl
  rw [e, h4, ef] at hd
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Option.bind_some] at hd
  obtain ⟨cn, hcn, rh, hrh, rfl⟩ := hd
  have hq0 : lo32 ws (m + 4 + 2 * j) = ru.ctor := by
    rw [lo32_eq, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hq1 : hi32 ws (m + 4 + 2 * j) = ru.nfields := by
    rw [hi32_eq, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt h2, Nat.zero_add]
  have hq2 : lo32 ws (m + 4 + 2 * j + 1) = ru.rhs := by
    rw [lo32_eq, h3]; exact Nat.mod_eq_of_lt (decodeE_lt hwf hrh)
  have hc : (ru.ctor == sl hs (b + 10 + 8 * j)) = (cn == prl.ctor) := beq_handle_name hwf hcn hp.ctor
  unfold ruleOkM
  rw [hq0, hq1, hq2, hc, hp.nf, pinEqeM_eq hrh hp.rhs hlp hlr]
  have e : ∀ a b : RecRule, RecRule.beqP a b =
      (a.ctor == b.ctor && a.nfields == b.nfields && a.fire.beqP b.fire && a.rhs == b.rhs) := fun _ _ => rfl
  rw [e]
  rcases hp.fire with ⟨hf0, hf⟩ | ⟨hf2, lv, hf⟩
  · rw [hf0, hf]; rfl
  · rw [hf2, hf]
    have e2 : RecRuleFire.beqP .plain (RecRuleFire.atLps lps (ps.map Level.param) (.levels lv)) = false := rfl
    simp only [e2]
    simp

theorem rulesOk_eq {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {m b : Nat} {lp lr : List Nat}
    {lps ps : List Name} (hwf : st.WF) {rules : List RecRuleH} {rs' prules : List RecRule}
    (hr : RulesAt ws (m + 4) rules) (hd : rules.mapM st.decRule = some rs')
    (hpr : ∀ j (hj : j < prules.length), RuleAt st hs (b + 10 + 8 * j) prules[j])
    (hlen : rules.length = prules.length) (hlp : st.decNs lp = some lps) (hlr : st.decNs lr = some ps) :
    (List.range rules.length).all (ruleOkM st ws hs m b lp lr) =
      listBeqBy RecRule.beqP rs' (prules.map fun rl =>
        { rl with rhs := rl.rhs.instantiateLevelParams lps (ps.map Level.param),
                  fire := rl.fire.atLps lps (ps.map Level.param) }) := by
  have hl' : rs'.length = rules.length := mapM_some_length hd
  rw [Bool.eq_iff_iff, all_range_iff, listBeqBy_iff]
  constructor
  · intro h
    refine ⟨by simp [hl', hlen], fun j hj hj' => ?_⟩
    have hjr : j < rules.length := by omega
    obtain ⟨g1, g2, g3, g4⟩ := RulesAt.get hr j hjr
    obtain ⟨hjr', hdj⟩ := mapM_get hd hjr
    have := ruleOk_eq hwf j g1 g2 (by rw [show m + 4 + 2 * j + 1 = m + 4 + 2 * j + 1 from rfl]; exact g3) g4
      hdj (hpr j (by omega)) hlp hlr
    simp only [List.getElem_map]; rw [← this]; exact h j hjr
  · rintro ⟨-, h⟩ j hj
    obtain ⟨g1, g2, g3, g4⟩ := RulesAt.get hr j hj
    obtain ⟨hjr', hdj⟩ := mapM_get hd hj
    rw [ruleOk_eq hwf j g1 g2 g3 g4 hdj (hpr j (by omega)) hlp hlr]
    have := h j hjr' (by simp; omega)
    simpa only [List.getElem_map] using this

/-- The kind code of a decoded member is its kind by position. -/
theorem kindCode_decCI {st : Store} {ws : List (BitVec 64)} {top m : Nat} {c : CInfoH} {ci : ConstantInfo}
    (hm : MemberAt ws top m c) (hc : st.decCI c = some ci) : kindCode ci = ciKind c := by
  have hs := decCI_some hc
  cases c with
  | indInfo _ _ => cases ci <;> first | rfl | exact hs.elim
  | ctorInfo _ _ _ _ => cases ci <;> first | rfl | exact hs.elim
  | recInfo _ _ _ _ _ => cases ci <;> first | rfl | exact hs.elim
  | _ => exact hm.elim

theorem kindCode_atLps (pin : ConstantInfo) (ps : List Name) : kindCode (pin.atLps ps) = kindCode pin := by
  cases pin <;> rfl

/-- `pinAgrees` across kinds is `false`. -/
theorem pinAgrees_ne {a b : ConstantInfo} (h : kindCode a ≠ kindCode b) (ha : kindCode a ≠ 0) :
    pinAgrees a b = false := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim | exact (ha rfl).elim

theorem memberOk_eq {st : Store} {ws : List (BitVec 64)} {top : Nat} {hs : List (BitVec 32)} {m b : Nat}
    {c : CInfoH} {ci pin : ConstantInfo} (hwf : st.WF) (hm : MemberAt ws top m c) (hc : st.decCI c = some ci)
    (hp : PinAt st hs b pin) : memberOkM st ws hs (ciKind c) m b = pinCopyOk ci pin := by
  have hcv := decCI_cv hc
  obtain ⟨hdn, hdl, hdt⟩ := decCV_iff.mp hcv
  obtain ⟨hname, hlps, htype⟩ := memberCV hm (decodeE_lt hwf hdt)
  have hlr : lpsL ws (hi32 ws (m + 1)) = c.cv.lps := lpsL_of hlps
  have hcnt : u32At ws (hi32 ws (m + 1)) 0 = c.cv.lps.length := hlps.2.1
  have hlen : ci.toConstantVal.levelParams.length = c.cv.lps.length := decNs_length hdl
  have A2 : (lo32 ws (m + 1) == sl hs (b + 1)) = (ci.name == pin.name) := by
    rw [hname]; exact beq_handle_name hwf hdn hp.name
  have A4 : nodupH c.cv.lps = Name.nodup ci.toConstantVal.levelParams := nodupH_eq hwf hdl
  have eC : pinCopyOk ci pin = (Name.nodup ci.toConstantVal.levelParams &&
      ci.toConstantVal.levelParams.length == pin.toConstantVal.levelParams.length &&
      pinAgrees ci (pin.atLps ci.toConstantVal.levelParams)) := rfl
  have eM : memberOkM st ws hs (ciKind c) m b = (ciKind c == sl hs b && lo32 ws (m + 1) == sl hs (b + 1) &&
      u32At ws (hi32 ws (m + 1)) 0 == sl hs (b + 3) && nodupH (lpsL ws (hi32 ws (m + 1))) &&
      pinEqeM st (lo32 ws (m + 2)) (sl hs (b + 2))
        ((List.range (u32At ws (hi32 ws (m + 1)) 0)).map fun k => sl hs (b + 4 + k)) (lpsL ws (hi32 ws (m + 1))) &&
      fieldsOkM st ws hs (sl hs b) m b ((List.range (u32At ws (hi32 ws (m + 1)) 0)).map fun k => sl hs (b + 4 + k))
        (lpsL ws (hi32 ws (m + 1)))) := rfl
  rw [eC, eM, hlr, hcnt, A2, A4, hp.cnt, hp.kind]
  rcases Decidable.em ¬ (c.cv.lps.length = pin.toConstantVal.levelParams.length) with hce | hce
  · have h1 : (c.cv.lps.length == pin.toConstantVal.levelParams.length) = false := by simp [hce]
    have h2 : (ci.toConstantVal.levelParams.length == pin.toConstantVal.levelParams.length) = false := by
      simp [hlen, hce]
    rw [h1, h2]; simp
  have hce : c.cv.lps.length = pin.toConstantVal.levelParams.length := Decidable.not_not.mp hce
  have hlp : ((List.range c.cv.lps.length).map fun k => sl hs (b + 4 + k)) = pinLps hs b := by
    unfold pinLps; rw [hp.cnt, hce]
  rw [hlp, pinEqeM_eq (by rw [htype]; exact hdt) hp.type hp.lps hdl]
  have h1 : (c.cv.lps.length == pin.toConstantVal.levelParams.length) = true := by simp [hce]
  have h2 : (ci.toConstantVal.levelParams.length == pin.toConstantVal.levelParams.length) = true := by
    simp [hlen, hce]
  rw [h1, h2]
  have hkc := kindCode_decCI hm hc
  rcases Decidable.em ¬ (ciKind c = kindCode pin) with hk | hk
  · have e1 : (ciKind c == kindCode pin) = false := by simp [hk]
    have e2 : pinAgrees ci (pin.atLps ci.toConstantVal.levelParams) = false := by
      apply pinAgrees_ne
      · rw [kindCode_atLps, hkc]; exact hk
      · rw [hkc]; cases c <;> first | exact hm.elim | (intro h; cases h)
    rw [e1, e2]; simp
  have hk : ciKind c = kindCode pin := Decidable.not_not.mp hk
  rw [hk, beq_self_eq_true]
  have hsome := decCI_some hc
  cases c with
  | indInfo cv caps =>
    cases ci with
    | indInfo v kc =>
      cases pin with
      | indInfo pv pc =>
        have hF : fieldsOkM st ws hs (kindCode (.indInfo pv pc)) m b (pinLps hs b) cv.lps = true := rfl
        have hA : pinAgrees (.indInfo v kc) ((ConstantInfo.indInfo pv pc).atLps v.levelParams) =
            (v.name == pv.name && v.levelParams == v.levelParams &&
              v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param)) := rfl
        change (true && v.name == pv.name && true && Name.nodup v.levelParams &&
          v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param) &&
          fieldsOkM st ws hs (kindCode (.indInfo pv pc)) m b (pinLps hs b) cv.lps) =
          (Name.nodup v.levelParams && true && pinAgrees (.indInfo v kc) ((ConstantInfo.indInfo pv pc).atLps v.levelParams))
        rw [hF, hA]
        simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.and_assoc]
        exact Bool.and_left_comm _ _ _
      | _ => exact absurd hk (Nat.ne_of_beq_eq_false rfl)
    | _ => exact hsome.elim
  | ctorInfo cv nP nF T =>
    cases ci with
    | ctorInfo v a' b' T' =>
      obtain ⟨-, rfl, rfl, hT⟩ := hsome
      cases pin with
      | ctorInfo pv np nf ind =>
        obtain ⟨h6, h7, h8⟩ := hp.fields
        obtain ⟨-, -, hw2, hw3, hnP⟩ := hm
        have r3 : lo32 ws (m + 3) = nP := by rw [lo32_eq, hw3]; omega
        have r4 : hi32 ws (m + 3) = nF := by rw [hi32_eq, hw3]; omega
        have r5 : hi32 ws (m + 2) = T := by rw [hi32_eq]; exact hw2
        have hF : fieldsOkM st ws hs (kindCode (.ctorInfo pv np nf ind)) m b (pinLps hs b) cv.lps =
            (nP == np && nF == nf && T' == ind) := by
          have e : kindCode (.ctorInfo pv np nf ind) = 2 := rfl
          rw [e]; unfold fieldsOkM
          rw [ite_eq_left rfl, r3, r4, r5, h6, h7, beq_handle_name hwf hT h8]
        have hA : pinAgrees (.ctorInfo v nP nF T') ((ConstantInfo.ctorInfo pv np nf ind).atLps v.levelParams) =
            (v.name == pv.name && v.levelParams == v.levelParams &&
              v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param) &&
              nP == np && nF == nf && T' == ind) := rfl
        change (true && v.name == pv.name && true && Name.nodup v.levelParams &&
          v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param) &&
          fieldsOkM st ws hs (kindCode (.ctorInfo pv np nf ind)) m b (pinLps hs b) cv.lps) =
          (Name.nodup v.levelParams && true &&
            pinAgrees (.ctorInfo v nP nF T') ((ConstantInfo.ctorInfo pv np nf ind).atLps v.levelParams))
        rw [hF, hA]
        simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.and_assoc]
        exact Bool.and_left_comm _ _ _
      | _ => exact absurd hk (Nat.ne_of_beq_eq_false rfl)
    | _ => exact hsome.elim
  | recInfo cv major pre isK rules =>
    cases ci with
    | recInfo v a' b' k' rs' =>
      obtain ⟨-, rfl, rfl, rfl, hrs⟩ := hsome
      cases pin with
      | recInfo pv mi rp pk prules =>
        obtain ⟨h6, h7, h8, h9, hR⟩ := hp.fields
        obtain ⟨hw0, -, hw2, hw3, hmaj, hRA⟩ := hm
        have hdl' : st.decNs cv.lps = some v.levelParams := hdl
        have hpl : st.decNs (pinLps hs b) = some pv.levelParams := hp.lps
        have r3 : lo32 ws (m + 3) = major := by rw [lo32_eq, hw3]; omega
        have r4 : hi32 ws (m + 3) = pre := by rw [hi32_eq, hw3]; omega
        have r5 : hi32 ws (m + 2) = rules.length := by rw [hi32_eq]; exact hw2
        have rK : isKM ws m = isK.toNat := by
          unfold isKM; rw [hw0]; have := Bool.toNat_le isK; omega
        have eK : (isK.toNat == pk.toNat) = (isK == pk) := by cases isK <;> cases pk <;> rfl
        have hL : (rules.length == prules.length &&
            (List.range rules.length).all (ruleOkM st ws hs m b (pinLps hs b) cv.lps)) =
            listBeqBy RecRule.beqP rs' (prules.map fun rl =>
              { rl with rhs := rl.rhs.instantiateLevelParams pv.levelParams (v.levelParams.map Level.param),
                        fire := rl.fire.atLps pv.levelParams (v.levelParams.map Level.param) }) := by
          rcases Decidable.em (rules.length = prules.length) with hrl | hrl
          · rw [rulesOk_eq hwf hRA hrs hR hrl hpl hdl']; simp [hrl]
          · have e1 : (rules.length == prules.length) = false := by simp [hrl]
            have hl' : rs'.length = rules.length := mapM_some_length hrs
            have e2 : listBeqBy RecRule.beqP rs' (prules.map fun rl =>
              { rl with rhs := rl.rhs.instantiateLevelParams pv.levelParams (v.levelParams.map Level.param),
                        fire := rl.fire.atLps pv.levelParams (v.levelParams.map Level.param) }) = false := by
              rw [Bool.eq_false_iff]; intro h
              have := (listBeqBy_iff.mp h).1
              simp only [List.length_map] at this; omega
            rw [e1, e2]; rfl
        have hF : fieldsOkM st ws hs (kindCode (.recInfo pv mi rp pk prules)) m b (pinLps hs b) cv.lps =
            (major == mi && pre == rp && isK == pk &&
              listBeqBy RecRule.beqP rs' (prules.map fun rl =>
                { rl with rhs := rl.rhs.instantiateLevelParams pv.levelParams (v.levelParams.map Level.param),
                          fire := rl.fire.atLps pv.levelParams (v.levelParams.map Level.param) })) := by
          have e : kindCode (.recInfo pv mi rp pk prules) = 3 := rfl
          rw [e]; unfold fieldsOkM
          rw [ite_eq_right (by decide : ¬ (3 : Nat) = 2), ite_eq_left rfl, r3, r4, r5, rK, h6, h7, h8, h9, eK, ← hL, Bool.and_assoc _ _ (List.all _ _)]
        have hA : pinAgrees (.recInfo v major pre isK rs') ((ConstantInfo.recInfo pv mi rp pk prules).atLps v.levelParams) =
            (v.name == pv.name && v.levelParams == v.levelParams &&
              v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param) &&
              major == mi && pre == rp && isK == pk &&
              listBeqBy RecRule.beqP rs' (prules.map fun rl =>
                { rl with rhs := rl.rhs.instantiateLevelParams pv.levelParams (v.levelParams.map Level.param),
                          fire := rl.fire.atLps pv.levelParams (v.levelParams.map Level.param) })) := rfl
        change (true && v.name == pv.name && true && Name.nodup v.levelParams &&
          v.type == pv.type.instantiateLevelParams pv.levelParams (v.levelParams.map .param) &&
          fieldsOkM st ws hs (kindCode (.recInfo pv mi rp pk prules)) m b (pinLps hs b) cv.lps) =
          (Name.nodup v.levelParams && true &&
            pinAgrees (.recInfo v major pre isK rs') ((ConstantInfo.recInfo pv mi rp pk prules).atLps v.levelParams))
        rw [hF, hA]
        simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.and_assoc]
        exact Bool.and_left_comm _ _ _
      | _ => exact absurd hk (Nat.ne_of_beq_eq_false rfl)
    | _ => exact hsome.elim
  | _ => exact hm.elim

/-! ## PASS 1 -/

/-- What `BlockAt` gives the walks: the header's counts, and member `i` at `memW` with its class. -/
theorem blockAt_facts {ws : List (BitVec 64)} {top o : Nat} {block : List CInfoH} (hB : BlockAt ws top o block) :
    ∃ nT nC nR, cntT (hdrW ws o) = nT ∧ cntC (hdrW ws o) = nC ∧ cntR (hdrW ws o) = nR ∧
      block.length = nT + nC + nR ∧
      ∀ i (hi : i < block.length), MemberAt ws top (memW ws o (nT + nC) i) block[i] ∧
        ciKind block[i] = clsOf nT (nT + nC) i := by
  obtain ⟨nT, nC, nR, h1, h2, h3, hlen, hw, hk, -, hms⟩ := hB
  refine ⟨nT, nC, nR, ?_, ?_, ?_, hlen, fun i hi => ⟨?_, hk i hi⟩⟩
  · unfold cntT hdrW; rw [hw]; omega
  · unfold cntC hdrW; rw [hw]; omega
  · unfold cntR hdrW; rw [hw]; omega
  · rw [memW_eq (by omega) hms hk i (by omega)]
    exact MembersAt.get hms i hi

/-- Record `j` of the pinned run, read in the H area. -/
theorem pinAt_get {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) {r0 n : Nat} {pins : List ConstantInfo}
    (hR : recsG gH r0 n = some pins) (j : Nat) (hj : j < pins.length) :
    PinAt st hs (recBase (r0 + j)) pins[j] :=
  pinAt_of hP (recsG_get hR (List.getElem?_eq_getElem hj))

theorem recsG_length {r0 n : Nat} {pins : List ConstantInfo} (hR : recsG gH r0 n = some pins) :
    pins.length = n := by
  have := mapM_some_length hR; simpa using this

/-- **PASS 1 is `listBeqBy pinCopyOk`** of the decoded block against the pinned records. -/
theorem pass1M_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)} {r0 n : Nat}
    {block : List CInfoH} {blk pins : List ConstantInfo} (hwf : st.WF) (hB : BlockAt ws top o block)
    (hP : PinsOK st hs) (hR : recsG gH r0 n = some pins) (hD : block.mapM st.decCI = some blk) :
    pass1M st ws o hs r0 n = listBeqBy pinCopyOk blk pins := by
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, hM⟩ := blockAt_facts hB
  have hlb : blk.length = block.length := mapM_some_length hD
  have hlp : pins.length = n := recsG_length hR
  have e : pass1M st ws o hs r0 n = (cntT (hdrW ws o) + cntC (hdrW ws o) + cntR (hdrW ws o) == n &&
      (List.range n).all fun i => memberOkM st ws hs (clsOf (cntT (hdrW ws o)) (cntT (hdrW ws o) + cntC (hdrW ws o)) i)
        (memW ws o (cntT (hdrW ws o) + cntC (hdrW ws o)) i) (recBase (r0 + i))) := rfl
  rw [e, eT, eC, eR, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, all_range_iff, listBeqBy_iff]
  have key : ∀ i (hi : i < n) (h1 : i < blk.length) (h2 : i < pins.length), nT + nC + nR = n →
      memberOkM st ws hs (clsOf nT (nT + nC) i) (memW ws o (nT + nC) i) (recBase (r0 + i)) =
        pinCopyOk blk[i] pins[i] := by
    intro i hi h1 h2 hn
    have hib : i < block.length := by omega
    obtain ⟨hmi, hki⟩ := hM i hib
    obtain ⟨hib2, hci⟩ := mapM_get hD hib
    rw [← hki]
    exact memberOk_eq hwf hmi hci (pinAt_get hP hR i h2)
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨by omega, fun j h1 h2 => ?_⟩
    rw [← key j (by omega) h1 h2 hn]; exact h j (by omega)
  · rintro ⟨hl, h⟩
    have hn : nT + nC + nR = n := by omega
    refine ⟨hn, fun i hi => ?_⟩
    rw [key i hi (by omega) (by omega) hn]; exact h i (by omega) (by omega)

/-! ## PASS 2 -/

def linkPair (blk pins : List ConstantInfo) (former : List Name) : ConstantInfo × ConstantInfo → Bool
  | (c, p) =>
    match c, p with
    | .ctorInfo cv _ _ _, _ => cv.levelParams == former
    | .recInfo cv .., .recInfo cvp _ _ _ rules =>
      rules.all fun rl =>
        match constNamed? blk rl.ctor, constNamed? pins rl.ctor with
        | some C, some Cp =>
          pinLinkOk cv.levelParams cvp.levelParams C.toConstantVal.levelParams Cp.toConstantVal.levelParams
        | _, _ => false
    | _, _ => true

theorem blockLinksOk_eq (blk pins : List ConstantInfo) : blockLinksOk blk pins =
    (List.zip blk pins).all (linkPair blk pins ((blk.head?.map (·.toConstantVal.levelParams)).getD [])) := rfl

theorem pinListOk_eq (blk pins : List ConstantInfo) :
    pinListOk blk pins = (listBeqBy pinCopyOk blk pins && blockLinksOk blk pins) := rfl

theorem constNamed_eq (l : List ConstantInfo) (n : Name) : constNamed? l n = l.find? (fun c => c.name == n) := rfl

theorem getD_get {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem all_zip_iff {α β : Type} {f : α × β → Bool} :
    ∀ {l : List α} {l' : List β}, (List.zip l l').all f = true ↔
      ∀ i (h : i < l.length) (h' : i < l'.length), f (l[i], l'[i]) = true
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, all_zip_iff, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ i hi hi'
      cases i with
      | zero => exact h0
      | succ i => exact h i (by omega) (by omega)
    · intro h
      exact ⟨h 0 (by omega) (by omega), fun i hi hi' => h (i + 1) (by omega) (by omega)⟩

theorem all_range_eq {α : Type} (l : List α) (g : Nat → Bool) (f : α → Bool)
    (h : ∀ j (hj : j < l.length), g j = f l[j]) : (List.range l.length).all g = l.all f := by
  rw [Bool.eq_iff_iff, all_range_iff, List.all_eq_true]
  constructor
  · intro H x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← h j hj]; exact H j hj
  · intro H j hj
    rw [h j hj]; exact H _ (List.getElem_mem hj)

theorem find?_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (List.mem_cons_self ..),
      find?_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `find?` on a list is `find?` over its indices. -/
theorem find?_range {α : Type} (p : α → Bool) (d : α) :
    ∀ l : List α, l.find? p = ((List.range l.length).find? fun t => p (l.getD t d)).map fun t => l.getD t d
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_cons, List.find?_map]
    have e0 : (a :: l).getD 0 d = a := rfl
    rw [e0]
    cases hp : p a with
    | true => rfl
    | false =>
      simp only [Option.map_map]
      rw [find?_range p d l]
      rfl

/-- What a held member check says first: its class is the pin's kind, its name handle the pin's. -/
theorem memberOkM_true {st : Store} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {cls m b : Nat}
    (h : memberOkM st ws hs cls m b = true) : cls = sl hs b ∧ lo32 ws (m + 1) = sl hs (b + 1) := by
  unfold memberOkM at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩

theorem linkOk_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)} {r0 n nT ntc : Nat}
    {block : List CInfoH} {blk pins : List ConstantInfo} (hwf : st.WF) (hP : PinsOK st hs)
    (hR : recsG gH r0 n = some pins) (hD : block.mapM st.decCI = some blk) (hlb : block.length = n)
    (hM : ∀ i (hi : i < block.length),
      MemberAt ws top (memW ws o ntc i) block[i] ∧ ciKind block[i] = clsOf nT ntc i)
    (hN : ∀ t (h1 : t < blk.length) (h2 : t < pins.length), blk[t].name = pins[t].name)
    (hKp : ∀ t (h : t < pins.length), kindCode pins[t] = clsOf nT ntc t)
    (i : Nat) (hi : i < n) (h1 : i < blk.length) (h2 : i < pins.length) :
    linkOkM st ws o hs r0 n nT ntc i =
      linkPair blk pins ((blk.head?.map (·.toConstantVal.levelParams)).getD []) (blk[i], pins[i]) := by
  have hlB : blk.length = n := by rw [mapM_some_length hD, hlb]
  have hlP : pins.length = n := recsG_length hR
  have mem : ∀ t (ht : t < n), ∃ h1 : t < blk.length,
      st.decNs (lpsL ws (hi32 ws (memW ws o ntc t + 1))) = some blk[t].toConstantVal.levelParams ∧
      kindCode blk[t] = clsOf nT ntc t := by
    intro t ht
    have htb : t < block.length := by omega
    obtain ⟨hmt, hkt⟩ := hM t htb
    obtain ⟨htb', hct⟩ := mapM_get hD htb
    obtain ⟨-, hdl, hdt⟩ := decCV_iff.mp (decCI_cv hct)
    obtain ⟨-, hlps, -⟩ := memberCV hmt (decodeE_lt hwf hdt)
    refine ⟨htb', ?_, (kindCode_decCI hmt hct).trans hkt⟩
    rw [lpsL_of hlps]; exact hdl
  obtain ⟨hib1, hdi, hki⟩ := mem i hi
  unfold linkOkM
  by_cases hT : i < nT
  · rw [ite_eq_left hT]
    have hc1 : clsOf nT ntc i = 1 := by unfold clsOf; rw [ite_eq_left hT]
    rw [hc1] at hki
    generalize blk[i] = ci at hki ⊢
    cases ci <;> first | rfl | exact absurd hki (Nat.ne_of_beq_eq_false rfl)
  rw [ite_eq_right hT]
  by_cases hC : i < ntc
  · rw [ite_eq_left hC]
    have hc2 : clsOf nT ntc i = 2 := by unfold clsOf; rw [ite_eq_right hT, ite_eq_left hC]
    rw [hc2] at hki
    obtain ⟨h0b, hd0, hk0⟩ := mem 0 (by omega)
    have hhead : blk.head? = some blk[0] := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0b]
    rw [beq_handles_names hwf hdi hd0, hhead]
    generalize blk[i] = ci at hki ⊢
    cases ci <;> first | exact absurd hki (Nat.ne_of_beq_eq_false rfl) | rfl
  rw [ite_eq_right hC]
  have hc3 : clsOf nT ntc i = 3 := by unfold clsOf; rw [ite_eq_right hT, ite_eq_right hC]
  have hkp := hKp i h2
  rw [hc3] at hki hkp
  have hpi := pinAt_get hP hR i h2
  have hfind : ∀ (c : Name) (x : Nat), st.decodeN x = some c →
      findT hs r0 n x = (List.range n).find? (fun t => (pins.getD t default).name == c) := by
    intro c x hx
    unfold findT
    apply find?_congr'
    intro t ht
    have ht' : t < n := List.mem_range.mp ht
    have htp : t < pins.length := by omega
    rw [getD_get _ _ htp]
    exact beq_handle_name hwf (pinAt_get hP hR t htp).name hx
  have hcp : ∀ c : Name, constNamed? pins c =
      ((List.range n).find? (fun t => (pins.getD t default).name == c)).map (fun t => pins.getD t default) := by
    intro c; rw [constNamed_eq, find?_range _ default pins, hlP]
  have hcb : ∀ c : Name, constNamed? blk c =
      ((List.range n).find? (fun t => (pins.getD t default).name == c)).map (fun t => blk.getD t default) := by
    intro c; rw [constNamed_eq, find?_range _ default blk, hlB]
    congr 1
    apply find?_congr'
    intro t ht
    have ht' : t < n := List.mem_range.mp ht
    rw [getD_get _ _ (by omega : t < blk.length), getD_get _ _ (by omega : t < pins.length),
      hN t (by omega) (by omega)]
  generalize pins[i] = pi at hkp hpi ⊢
  generalize blk[i] = ci at hki hdi ⊢
  cases ci <;> try exact absurd hki (Nat.ne_of_beq_eq_false rfl)
  cases pi <;> try exact absurd hkp (Nat.ne_of_beq_eq_false rfl)
  rename_i cv mI rP isK rs cvp mi rp pk rules
  obtain ⟨-, -, -, -, hpl, hf⟩ := hpi
  obtain ⟨-, -, -, f9, hRu⟩ := hf
  rw [f9]
  show _ = rules.all _
  apply all_range_eq
  intro j hj
  rw [hfind _ _ (hRu j hj).ctor, hcb, hcp]
  cases hTj : (List.range n).find? (fun t => (pins.getD t default).name == rules[j].ctor) with
  | none => rfl
  | some t =>
    have ht : t < n := List.mem_range.mp (List.mem_of_find?_eq_some hTj)
    obtain ⟨htb, hdt, hkt⟩ := mem t ht
    show pinLinkM st _ _ _ _ = pinLinkOk _ _ (blk.getD t default).toConstantVal.levelParams
      (pins.getD t default).toConstantVal.levelParams
    rw [pinLinkM_eq hdi hpl hdt (pinAt_get hP hR t (by omega)).lps,
      getD_get _ _ (by omega : t < blk.length), getD_get _ _ (by omega : t < pins.length)]
    rfl

/-- **PASS 2 is `blockLinksOk`**, once pass 1 has held. -/
theorem pass2M_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)} {r0 n : Nat}
    {block : List CInfoH} {blk pins : List ConstantInfo} (hwf : st.WF) (hB : BlockAt ws top o block)
    (hP : PinsOK st hs) (hR : recsG gH r0 n = some pins) (hD : block.mapM st.decCI = some blk)
    (h1 : pass1M st ws o hs r0 n = true) : pass2M st ws o hs r0 n = blockLinksOk blk pins := by
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, hM⟩ := blockAt_facts hB
  have e : pass2M st ws o hs r0 n = (n == 0 || (List.range n).all
      (linkOkM st ws o hs r0 n (cntT (hdrW ws o)) (cntT (hdrW ws o) + cntC (hdrW ws o)))) := rfl
  have e1 : pass1M st ws o hs r0 n = (cntT (hdrW ws o) + cntC (hdrW ws o) + cntR (hdrW ws o) == n &&
      (List.range n).all fun i => memberOkM st ws hs (clsOf (cntT (hdrW ws o)) (cntT (hdrW ws o) + cntC (hdrW ws o)) i)
        (memW ws o (cntT (hdrW ws o) + cntC (hdrW ws o)) i) (recBase (r0 + i))) := rfl
  rw [e1, eT, eC, eR] at h1
  rw [e, eT, eC, blockLinksOk_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, all_range_iff] at h1
  obtain ⟨hn, hall⟩ := h1
  have hlb : block.length = n := by omega
  have hlB : blk.length = n := by rw [mapM_some_length hD, hlb]
  have hlP : pins.length = n := recsG_length hR
  have hN : ∀ t (h1 : t < blk.length) (h2 : t < pins.length), blk[t].name = pins[t].name := by
    intro t ht1 ht2
    have hmo := memberOkM_true (hall t (by omega))
    obtain ⟨hmt, -⟩ := hM t (by omega)
    obtain ⟨htb', hct⟩ := mapM_get hD (by omega : t < block.length)
    obtain ⟨hdn, -, hdt⟩ := decCV_iff.mp (decCI_cv hct)
    obtain ⟨hnm, -, -⟩ := memberCV hmt (decodeE_lt hwf hdt)
    have hpn := (pinAt_get hP hR t ht2).name
    rw [← hmo.2, hnm, hdn] at hpn
    exact Option.some.inj hpn
  have hKp : ∀ t (h : t < pins.length), kindCode pins[t] = clsOf nT (nT + nC) t := by
    intro t ht
    have hmo := memberOkM_true (hall t (by omega))
    rw [← (pinAt_get hP hR t ht).kind, ← hmo.1]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, all_range_iff, all_zip_iff]
  constructor
  · rintro (h0 | h) i hi hi'
    · omega
    · rw [← linkOk_eq hwf hP hR hD hlb hM hN hKp i (by omega) hi hi']; exact h i (by omega)
  · intro h
    right
    intro i hi
    rw [linkOk_eq hwf hP hR hD hlb hM hN hKp i hi (by omega) (by omega)]
    exact h i (by omega) (by omega)

theorem pinListM_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)} {r0 n : Nat}
    {block : List CInfoH} {blk pins : List ConstantInfo} (hB : BlockAt ws top o block) (hP : PinsOK st hs)
    (hwf : st.WF) (hR : recsG gH r0 n = some pins) (hD : block.mapM st.decCI = some blk) :
    pinListM st ws o hs r0 n = pinListOk blk pins := by
  have e : pinListM st ws o hs r0 n = (pass1M st ws o hs r0 n && pass2M st ws o hs r0 n) := rfl
  rw [pinListOk_eq, e, ← pass1M_eq hwf hB hP hR hD]
  cases h1 : pass1M st ws o hs r0 n with
  | false => rfl
  | true => rw [pass2M_eq hwf hB hP hR hD h1]

/-! ## `basis_names_ok` -/

/-- **`basis_reserved`**: the first 16 slots hold the handle iff its name is a reserved one. -/
theorem reservedM_eq {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) (hwf : st.WF) {x : Nat} {N : Name}
    (hx : st.decodeN x = some N) (hx32 : x < 2 ^ 32) : reservedM hs x = reservedBasisNames.contains N := by
  have hl : hs.length = 4096 := hP.1
  have hrl : reservedBasisNames.length = 16 := rfl
  unfold reservedM
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi16 : i < 16 := by simp at hi; omega
    have hih : i < hs.length := by omega
    refine ⟨i, by rw [hrl]; exact hi16, ?_⟩
    have hdi := hP.reserved (List.getElem?_eq_getElem (by rw [hrl]; exact hi16))
    rw [List.getElem_take] at he
    rw [getD_get _ _ hih, he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32, hx] at hdi
    exact (Option.some.inj hdi).symm
  · rintro ⟨i, hi, he⟩
    have hi16 : i < 16 := by rw [hrl] at hi; exact hi
    have hih : i < hs.length := by omega
    refine ⟨i, by simp; omega, ?_⟩
    have hdi := hP.reserved (List.getElem?_eq_getElem hi)
    rw [he] at hdi
    have hsx : (hs.getD i 0#32).toNat = x := decodeN_inj hwf hdi hx
    rw [getD_get _ _ hih] at hsx
    rw [List.getElem_take]
    apply BitVec.eq_of_toNat_eq
    rw [hsx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32]

/-- **`basis_hit_at`**: the counts' sum is `c` and the name handles agree position by position iff the decoded
names are the pinned run's names. -/
theorem hitM_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)} {r0 c : Nat}
    {block : List CInfoH} {blk pins : List ConstantInfo} (hwf : st.WF) (hB : BlockAt ws top o block)
    (hP : PinsOK st hs) (hR : recsG gH r0 c = some pins) (hD : block.mapM st.decCI = some blk) :
    hitM ws o hs r0 c = (pins.map (·.name) == blk.map (·.name)) := by
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, hM⟩ := blockAt_facts hB
  have hlb : blk.length = block.length := mapM_some_length hD
  have hlp : pins.length = c := recsG_length hR
  have e : hitM ws o hs r0 c = (cntT (hdrW ws o) + cntC (hdrW ws o) + cntR (hdrW ws o) == c &&
      (List.range c).all fun i => lo32 ws (memW ws o (cntT (hdrW ws o) + cntC (hdrW ws o)) i + 1) ==
        sl hs (recBase (r0 + i) + 1)) := rfl
  rw [e, eT, eC, eR, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, all_range_iff]
  have key : ∀ i (hi : i < c) (hib : i < block.length),
      (lo32 ws (memW ws o (nT + nC) i + 1) == sl hs (recBase (r0 + i) + 1)) =
        ((blk[i]'(by omega)).name == (pins[i]'(by omega)).name) := by
    intro i hi hib
    obtain ⟨hmi, -⟩ := hM i hib
    obtain ⟨hib2, hci⟩ := mapM_get hD hib
    obtain ⟨hdn, -, hdt⟩ := decCV_iff.mp (decCI_cv hci)
    obtain ⟨hnm, -, -⟩ := memberCV hmi (decodeE_lt hwf hdt)
    rw [hnm]
    exact beq_handle_name hwf hdn (pinAt_get hP hR i (by omega)).name
  constructor
  · rintro ⟨hn, h⟩
    apply List.ext_getElem
    · simp only [List.length_map]; omega
    · intro i h1 h2
      simp only [List.getElem_map]
      have := h i (by simpa [hlp] using h1)
      rw [key i (by simpa [hlp] using h1) (by simp at h2; omega)] at this
      exact (beq_iff_eq.mp this).symm
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_map] at hl
    refine ⟨by omega, fun i hi => ?_⟩
    rw [key i hi (by omega)]
    have := congrArg (fun l => l[i]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < pins.length by omega),
      List.getElem?_eq_getElem (show i < blk.length by omega), Option.map_some, Option.some.injEq] at this
    exact beq_iff_eq.mpr this.symm

def basisOkInd (blk : List ConstantInfo) : Bool :=
  match basisNameHit blk with
  | some kind => pinListOk blk kind.decls
  | none => blk.all fun c => !reservedBasisNames.contains c.name

theorem basisNamesOk_ind (blk : List ConstantInfo) (nP : Nat) :
    basisNamesOk (.indDecl blk nP) = basisOkInd blk := rfl

theorem basisNameHit_eq' (blk : List ConstantInfo) : basisNameHit blk =
    [BasisKind.eqK, .natK, .emptyK, .falseK].find? fun k => k.decls.map (·.name) == blk.map (·.name) := rfl

/-- The IND arm: the four hit tests in the text's order, then `pin_list_ok` or the reserved walk. -/
theorem basisInd_eq {st : Store} {ws : List (BitVec 64)} {top o : Nat} {hs : List (BitVec 32)}
    {block : List CInfoH} {blk : List ConstantInfo} (hwf : st.WF) (hB : BlockAt ws top o block)
    (hP : PinsOK st hs) (hD : block.mapM st.decCI = some blk) :
    (if hitM ws o hs 0 3 then pinListM st ws o hs 0 3
      else if hitM ws o hs 3 4 then pinListM st ws o hs 3 4
      else if hitM ws o hs 7 2 then pinListM st ws o hs 7 2
      else if hitM ws o hs 9 2 then pinListM st ws o hs 9 2
      else (List.range (cntT (hdrW ws o) + cntC (hdrW ws o) + cntR (hdrW ws o))).all fun i =>
        !reservedM hs (lo32 ws (memW ws o (cntT (hdrW ws o) + cntC (hdrW ws o)) i + 1))) = basisOkInd blk := by
  obtain ⟨g0, g3, g7, g9, -⟩ := gH_basis
  rw [hitM_eq hwf hB hP g0 hD, hitM_eq hwf hB hP g3 hD, hitM_eq hwf hB hP g7 hD, hitM_eq hwf hB hP g9 hD,
    pinListM_eq hB hP hwf g0 hD, pinListM_eq hB hP hwf g3 hD, pinListM_eq hB hP hwf g7 hD,
    pinListM_eq hB hP hwf g9 hD]
  unfold basisOkInd
  rw [basisNameHit_eq']
  simp only [List.find?_cons, List.find?_nil]
  cases h0 : (BasisKind.eqK.decls.map (·.name) == blk.map (·.name)) <;> simp only [↓reduceIte, Bool.false_eq_true]
  cases h1 : (BasisKind.natK.decls.map (·.name) == blk.map (·.name)) <;> simp only [↓reduceIte, Bool.false_eq_true]
  cases h2 : (BasisKind.emptyK.decls.map (·.name) == blk.map (·.name)) <;> simp only [↓reduceIte, Bool.false_eq_true]
  cases h3 : (BasisKind.falseK.decls.map (·.name) == blk.map (·.name)) <;> simp only [↓reduceIte, Bool.false_eq_true]
  obtain ⟨nT, nC, nR, eT, eC, eR, hlen, hM⟩ := blockAt_facts hB
  have hlb : blk.length = block.length := mapM_some_length hD
  rw [eT, eC, eR, show nT + nC + nR = blk.length by omega]
  apply all_range_eq
  intro i hi
  have hib : i < block.length := by omega
  obtain ⟨hmi, -⟩ := hM i hib
  obtain ⟨hib2, hci⟩ := mapM_get hD hib
  obtain ⟨hdn, -, hdt⟩ := decCV_iff.mp (decCI_cv hci)
  obtain ⟨hnm, -, -⟩ := memberCV hmi (decodeE_lt hwf hdt)
  rw [hnm, reservedM_eq hP hwf hdn (by rw [← hnm, lo32_eq]; exact Nat.mod_lt _ (by decide))]
  rfl

theorem nameArm {st : Store} {hs : List (BitVec 32)} (hP : PinsOK st hs) (hwf : st.WF) {w1 : BitVec 64}
    {cv : CValH} {N : Name} (hn : w1.toNat % 2 ^ 32 = cv.name) (hd : st.decodeN cv.name = some N) :
    reservedM hs (w1.toNat % 2 ^ 32) = reservedBasisNames.contains N := by
  rw [hn]; exact reservedM_eq hP hwf hd (by rw [← hn]; exact Nat.mod_lt _ (by decide))

theorem basisNamesM_eq {st : Store} {ws : List (BitVec 64)} {top : Nat} {hs : List (BitVec 32)}
    {w0 w1 w2 w3 : BitVec 64} {r : DeclH} {D : Declaration} (hd : DeclAt ws top w0 w1 w2 w3 r)
    (hP : PinsOK st hs) (hwf : st.WF) (hD : st.decD r = some D) :
    basisNamesOkH st r = some (basisNamesM st ws hs w0 w1 w3) := by
  rw [basisNamesOkH_eq hD]
  congr 1
  have htag := hd.tag
  unfold basisNamesM
  cases r with
  | axiomDecl cv =>
    have e : st.decD (.axiomDecl cv) = (st.decCV cv).bind fun v => some (.axiomDecl v) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨v, hv, hDv⟩ := hD
    cases hDv
    have hk : w0.toNat % 256 = 1 := htag
    obtain ⟨hdn, -, -⟩ := decCV_iff.mp hv
    obtain ⟨-, ⟨hn, -, -⟩, -⟩ := hd
    have h15 : reservedBasisNames[15]? = some quotSoundName := rfl
    rw [hk]
    simp only [↓reduceIte, Nat.reduceEqDiff]
    have h15' : st.decodeN (sl hs 15) = some quotSoundName := hP.reserved h15
    rw [nameArm hP hwf hn hdn, hn, beq_handle_name hwf hdn h15']
    rfl
  | defnDecl cv x h =>
    have e : st.decD (.defnDecl cv x h) =
        (st.decCV cv).bind fun v => (st.decodeE x).bind fun y => some (.defnDecl v y h) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨v, hv, hDv⟩ := hD
    rw [Option.bind_eq_some_iff] at hDv
    obtain ⟨y, -, hDv⟩ := hDv
    cases hDv
    have hk : w0.toNat % 256 = 2 := htag
    obtain ⟨hdn, -, -⟩ := decCV_iff.mp hv
    obtain ⟨-, ⟨hn, -, -⟩, -⟩ := hd
    rw [hk]
    simp only [↓reduceIte, Nat.reduceEqDiff, true_or, false_or]
    rw [nameArm hP hwf hn hdn]
    rfl
  | thmDecl cv x =>
    have e : st.decD (.thmDecl cv x) =
        (st.decCV cv).bind fun v => (st.decodeE x).bind fun y => some (.thmDecl v y) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨v, hv, hDv⟩ := hD
    rw [Option.bind_eq_some_iff] at hDv
    obtain ⟨y, -, hDv⟩ := hDv
    cases hDv
    have hk : w0.toNat % 256 = 3 := htag
    obtain ⟨hdn, -, -⟩ := decCV_iff.mp hv
    obtain ⟨-, ⟨hn, -, -⟩, -⟩ := hd
    rw [hk]
    simp only [↓reduceIte, Nat.reduceEqDiff, true_or, or_true]
    rw [nameArm hP hwf hn hdn]
    rfl
  | opaqueDecl cv x =>
    have e : st.decD (.opaqueDecl cv x) =
        (st.decCV cv).bind fun v => (st.decodeE x).bind fun y => some (.opaqueDecl v y) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨v, hv, hDv⟩ := hD
    rw [Option.bind_eq_some_iff] at hDv
    obtain ⟨y, -, hDv⟩ := hDv
    cases hDv
    have hk : w0.toNat % 256 = 4 := htag
    obtain ⟨hdn, -, -⟩ := decCV_iff.mp hv
    obtain ⟨-, ⟨hn, -, -⟩, -⟩ := hd
    rw [hk]
    simp only [↓reduceIte, Nat.reduceEqDiff, or_true]
    rw [nameArm hP hwf hn hdn]
    rfl
  | quotDecl k cv =>
    have e : st.decD (.quotDecl k cv) = (st.decCV cv).bind fun v => some (.quotDecl k v) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨v, hv, hDv⟩ := hD
    cases hDv
    have hk : w0.toNat % 256 = 5 := htag
    rw [hk]
    simp only [↓reduceIte, Nat.reduceEqDiff]
    rfl
  | indDecl block nP =>
    have e : st.decD (.indDecl block nP) = (block.mapM st.decCI).bind fun b => some (.indDecl b nP) := rfl
    rw [e, Option.bind_eq_some_iff] at hD
    obtain ⟨blk, hb, hDv⟩ := hD
    cases hDv
    have hk : w0.toNat % 256 = 6 := htag
    obtain ⟨-, -, hB, -⟩ := hd
    rw [hk, basisNamesOk_ind]
    simp only [↓reduceIte]
    exact (basisInd_eq hwf hB hP hb).symm

/-- The same for record `k` of DECL. -/
theorem basisNamesM_eq_rec {st : Store} {dw ws : List (BitVec 64)} {top k : Nat} {hs : List (BitVec 32)}
    {r : DeclH} {D : Declaration} (hd : RecAt dw ws top k r) (hP : PinsOK st hs) (hwf : st.WF)
    (hD : st.decD r = some D) :
    basisNamesOkH st r =
      some (basisNamesM st ws hs (dw.getD (4 * k) 0#64) (dw.getD (4 * k + 1) 0#64) (dw.getD (4 * k + 3) 0#64)) :=
  basisNamesM_eq hd hP hwf hD

end ConLecheX86.Prove.F9.PinList
