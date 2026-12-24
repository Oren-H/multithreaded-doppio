import ConLecheX86.Prove.Env.BlockView
import ConLecheX86.Prove.Env.Base

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl isLit litByte natB byteB strB dcl)

namespace ConLecheX86.Prove.Env.Block

/-! ## Name words -/

/-! ## The store after a push -/

theorem declOf_setDecl (st : Store) (n d h : Nat) :
    (st.setDecl n d).declOf h = if n = h then d else st.declOf h := by
  unfold Store.declOf Store.setDecl
  rw [Std.HashMap.getD_insert]
  by_cases hnh : n = h
  · simp [hnh]
  · simp [hnh]

theorem node?_setDecl (st : Store) (n d h : Nat) : (st.setDecl n d).node? h = st.node? h := rfl

theorem instStep_node? (wk : Wk) (p : Store × EnvT) (c : CInfoH) (h : Nat) :
    (instStep wk p c).1.node? h = p.1.node? h := by
  unfold instStep; split <;> rfl

theorem instAll_node? (wk : Wk) (L : List CInfoH) (p : Store × EnvT) (h : Nat) :
    (instAll wk L p).1.node? h = p.1.node? h := by
  induction L generalizing p with
  | nil => rfl
  | cons c L ih => exact (ih _).trans (instStep_node? wk p c h)

/-! ## The invariant of the walk -/

theorem findH_isSome {st : Store} {E : EnvT} {h : Nat} (hlt : ∀ k, st.declOf h = k + 1 → k < E.consts.size) :
    (E.findH st h).isSome ↔ st.declOf h ≠ 0 := by
  unfold EnvT.findH
  cases hd : st.declOf h with
  | zero => simp
  | succ k =>
    have := hlt k hd
    simp [Array.getElem?_eq_getElem this]

/-! ## The literal byte of one install -/

/-- The H slot of a well-known name is its handle. -/
theorem hsl_wk {hs : List (BitVec 32)} {wk : Wk} (hW : WkSlots hs wk) (k : WkN) : hsl hs k.idx = wk.get k := hW k

/-- The text's literal-name test is the model's (`litNameH`, in its order). -/
theorem isLit_eq {hs : List (BitVec 32)} {wk : Wk} (hW : WkSlots hs wk) (n : Nat) : isLit hs n = litNameH wk n := by
  unfold isLit litSlots litNameH nameIs
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [show (3 : Nat) = WkN.natName.idx from rfl,
    show (4 : Nat) = WkN.natZeroName.idx from rfl,
    show (5 : Nat) = WkN.natSuccName.idx from rfl,
    show (94 : Nat) = WkN.byteArrayName.idx from rfl,
    show (95 : Nat) = WkN.byteArrayMkName.idx from rfl,
    show (96 : Nat) = WkN.arrayName.idx from rfl,
    show (97 : Nat) = WkN.arrayMkName.idx from rfl,
    show (98 : Nat) = WkN.uint8Name.idx from rfl,
    show (99 : Nat) = WkN.uint8OfNatName.idx from rfl,
    show (18 : Nat) = WkN.listName.idx from rfl,
    show (19 : Nat) = WkN.listNilName.idx from rfl,
    show (20 : Nat) = WkN.listConsName.idx from rfl,
    show (16 : Nat) = WkN.stringName.idx from rfl,
    show (100 : Nat) = WkN.stringOfByteArrayName.idx from rfl,
    show (22 : Nat) = WkN.charOfNatName.idx from rfl]
  have hc : ∀ a b : Nat, (a == b) = (b == a) := fun a b => by
    by_cases hab : a = b
    · subst hab; rfl
    · rw [beq_false_of_ne hab, beq_false_of_ne (Ne.symm hab)]
  simp only [hsl_wk hW]
  rw [hc (wk.get WkN.natName) n,
    hc (wk.get WkN.natZeroName) n,
    hc (wk.get WkN.natSuccName) n,
    hc (wk.get WkN.byteArrayName) n,
    hc (wk.get WkN.byteArrayMkName) n,
    hc (wk.get WkN.arrayName) n,
    hc (wk.get WkN.arrayMkName) n,
    hc (wk.get WkN.uint8Name) n,
    hc (wk.get WkN.uint8OfNatName) n,
    hc (wk.get WkN.listName) n,
    hc (wk.get WkN.listNilName) n,
    hc (wk.get WkN.listConsName) n,
    hc (wk.get WkN.stringName) n,
    hc (wk.get WkN.stringOfByteArrayName) n,
    hc (wk.get WkN.charOfNatName) n]
  simp only [Bool.or_assoc]

theorem wkLitNames_instStep {st : Store} {E : EnvT} {wk : Wk} {c : CInfoH} (h : WkLitNames st wk) :
    WkLitNames (instStep wk (st, E) c).1 wk := by
  intro i hi k hk
  rw [instStep_node?]
  exact h i hi k hk

/-- The byte `putW lr 0 .W8 v` is `v`. -/
theorem putW8_mod (lr : BitVec 64) (v : BitVec 8) : (putW lr 0 .W8 v).toNat % 2 ^ 8 = v.toNat := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have hv := v.isLt
  show (lr.toNat % 2 ^ (8 * 0) + v.toNat * 2 ^ (8 * 0) + lr.toNat / 2 ^ (8 * (0 + 1)) * 2 ^ (8 * (0 + 1))) % 2 ^ 8 =
    v.toNat
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  omega

/-- The chain's offsets are at least its start. -/
theorem chainOffs_ge (ews : List (BitVec 64)) (j0 n : Nat) : ∀ o ∈ chainOffs ews j0 n, j0 ≤ o := by
  induction n generalizing j0 with
  | zero => intro o ho; simp [chainOffs] at ho
  | succ n ih =>
    intro o ho
    rw [chainOffs_succ, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact Nat.le_refl _
    · have := ih _ o ho; omega

end ConLecheX86.Prove.Env.Block
