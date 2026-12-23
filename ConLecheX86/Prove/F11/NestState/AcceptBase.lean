import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.LendContract
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NctxFix NsCells NsAcc nsOut NfsChain)

/-! ## The code: the function's four blocks -/

/-- `ib_nest_accept_group`'s blocks (`b13` entry, `b14` the loop body, `b15` the step, `b16` the return). -/
def acceptCode : Program :=
  NestState.Code.b13 ++ NestState.Code.b14 ++ NestState.Code.b15 ++ NestState.Code.b16

/-! ## The model, one group entry further -/

/-- The key the text builds for a group entry: the entry's name with the seed's levels and parameters. -/
@[reducible] def keyOf (us : Handle) (ds : List Handle) (c : Handle) : NestKey := ⟨c, us, ds⟩

theorem nestAcceptGroup_cons (us : Handle) (ds : List Handle) (c ty : Handle)
    (grp : List (Handle × Handle)) (keys : Array NestKey) :
    nestAcceptGroup us ds ((c, ty) :: grp) keys =
      nestAcceptGroup us ds grp
        (if keys.contains (keyOf us ds c) then keys else keys.push (keyOf us ds c)) := by
  simp only [nestAcceptGroup, keyOf]
  split <;> rfl

/-- **The fold over an append**: the entries of `l₁` first, then those of `l₂`. -/
theorem nestAcceptGroup_append (us : Handle) (ds : List Handle) (l₁ l₂ : List (Handle × Handle)) :
    ∀ keys : Array NestKey,
      nestAcceptGroup us ds (l₁ ++ l₂) keys =
        nestAcceptGroup us ds l₂ (nestAcceptGroup us ds l₁ keys) := by
  induction l₁ with
  | nil => intro keys; rfl
  | cons a l ih =>
    intro keys
    obtain ⟨c, ty⟩ := a
    rw [List.cons_append, nestAcceptGroup_cons, nestAcceptGroup_cons, ih]

/-- The keys after the first `i` entries of the group. -/
@[reducible] def keysAt (us : Handle) (ds : List Handle) (grp : List (Handle × Handle))
    (keys : Array NestKey) (i : Nat) : Array NestKey :=
  nestAcceptGroup us ds (grp.take i) keys

/-- At `i = |grp|` nothing is left: the keys are the whole fold's. -/
theorem keysAt_all (us : Handle) (ds : List Handle) (grp : List (Handle × Handle))
    (keys : Array NestKey) {i : Nat} (hi : grp.length ≤ i) :
    keysAt us ds grp keys i = nestAcceptGroup us ds grp keys := by
  rw [keysAt, List.take_of_length_le hi]

/-- One step of `keysAt`. -/
theorem keysAt_succ (us : Handle) (ds : List Handle) (grp : List (Handle × Handle))
    (keys : Array NestKey) {i : Nat} (hi : i < grp.length) :
    keysAt us ds grp keys (i + 1) =
      (if (keysAt us ds grp keys i).contains (keyOf us ds grp[i].1) then keysAt us ds grp keys i
        else (keysAt us ds grp keys i).push (keyOf us ds grp[i].1)) := by
  rw [keysAt, keysAt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    nestAcceptGroup_append]
  exact nestAcceptGroup_cons us ds (grp[i]).1 (grp[i]).2 [] _

/-! ## `contains` does not see the order -/

private theorem elem_append {α : Type} [BEq α] (k : α) : ∀ (l₁ l₂ : List α),
    List.elem k (l₁ ++ l₂) = (List.elem k l₁ || List.elem k l₂)
  | [], l₂ => by simp only [List.nil_append, List.elem, Bool.false_or]
  | a :: l, l₂ => by
    simp only [List.cons_append, List.elem]
    cases h : (k == a) <;> simp only [h, Bool.true_or, elem_append k l l₂]

private theorem elem_reverse {α : Type} [BEq α] (k : α) : ∀ l : List α,
    List.elem k l.reverse = List.elem k l
  | [] => rfl
  | a :: l => by
    rw [List.reverse_cons, elem_append, elem_reverse k l]
    simp only [List.elem]
    cases h : (k == a) <;> simp only [h, Bool.or_true, Bool.or_false]

/-- `List.contains` is the same on a list and on its reverse (any `BEq`). -/
theorem contains_reverse {α : Type} [BEq α] (l : List α) (k : α) :
    l.reverse.contains k = l.contains k :=
  elem_reverse k l

private theorem elem_eq_any {α : Type} [BEq α] (k : α) : ∀ l : List α,
    List.elem k l = l.any (fun b => k == b)
  | [] => rfl
  | a :: l => by
    simp only [List.elem, List.any_cons]
    cases h : (k == a) <;> simp only [h, Bool.true_or, Bool.false_or, elem_eq_any k l]

/-- The chain of the state's KEY cells (the list `keys` reversed) answers `contains` as the model's array. -/
theorem chain_contains (keys : Array NestKey) (k : NestKey) :
    keys.toList.reverse.contains k = keys.contains k := by
  rw [contains_reverse, List.contains, elem_eq_any, Array.any_toList]
  rfl

/-- A push's chain is the new key in front of the old chain. -/
theorem push_reverse (keys : Array NestKey) (k : NestKey) :
    (keys.push k).toList.reverse = k :: keys.toList.reverse := by
  rw [Array.toList_push, List.reverse_append]
  rfl

/-! ## The read-only views are duplicable -/

theorem roPlain_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih => rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

variable [XHost]

theorem roPlain_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) := by
  unfold HsRO
  exact ROPlain.sepExists fun vs => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem roPlain_KeyRO (A : BitVec 64) (k : NestKey) : ROPlain (KeyRO A k) := by
  unfold Nest.KeyRO
  exact ROPlain.sepExists fun kw =>
    (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_KChain : ∀ (h : BitVec 64) (ks : List NestKey), ROPlain (KChain h ks)
  | _, [] => by rw [Nest.KChain]; exact ROPlain.pure _
  | h, k :: ks => by
    rw [Nest.KChain]
    exact ROPlain.sepExists fun nx =>
      (ROPlain.pure _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
        ((roPlain_KeyRO _ _).sepConj (roPlain_KChain _ ks)))

theorem KChain_dup (h : BitVec 64) (ks : List NestKey) : KChain h ks ⊢ KChain h ks ∗ KChain h ks :=
  Lend.dup (roPlain_KChain h ks)

theorem HsRO_dup (L : BitVec 64) (hs : List Handle) : HsRO L hs ⊢ HsRO L hs ∗ HsRO L hs :=
  Lend.dup (roPlain_HsRO L hs)

/-! ## Lending a word list, and the permanent weakening to read-only -/

theorem lends_words64 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), Lends (a ↦₆₄* ws) (a ↦₆₄ᵣ* ws)
  | _, [] => by rw [pointsToWords64_nil, pointsToWords64RO_nil]; exact Lends.emp
  | a, w :: ws => by
    rw [pointsToWords64_cons, pointsToWords64RO_cons]
    exact Lends.sepConj (Lends.pointsTo64 a w) (lends_words64 _ ws)

/-- **Owned bytes become their read-only image, for good.** A corollary of the rule library's `Lend.core`
(clause (1) at `X := Lent ∗ Q`): what a function has written and will not write again may be handed on as the
read-only view of the same bytes. The maker of a W_IB record freezes it this way. Nothing is added to what is trusted: `Lend.core` is the rule library's own lemma. -/
theorem sat_freeze {Own Lent Q R : SepProp} {m : Mem 64} (hl : Lends Own Lent)
    (h : m ⊨ (Own ∗ Q) ∗ R) : m ⊨ (Lent ∗ Q) ∗ R := by
  obtain ⟨R'', hstart, hback, -⟩ := Lend.core hl h
  exact hback m (Lent ∗ Q) hstart

/-! ## The state's four head words, opened -/

/-- **The state with its four head words named**: `NsCells`' body (`NC_KEYS`, `NC_ACTIVE`, `NC_NFS`, `NC_NNFS`
written in place, the chains they head read-only). The proof carries `kh` as a ghost because the loop reads and
writes `NC_KEYS` and hands the chain to `ib_key_in`. -/
def NsOpen (C kh ah nh nn : BitVec 64) (ns : NestState) : SepProp :=
  ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
    ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
    KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse

theorem NsOpen_NsCells (C kh ah nh nn : BitVec 64) (ns : NestState) :
    NsOpen C kh ah nh nn ns ⊢ NsCells C ns :=
  Entails.sepExists_right kh (Entails.sepExists_right ah (Entails.sepExists_right nh
    (Entails.sepExists_right nn (Entails.refl _))))

/-- A KEY cell of 32 bytes written at `A` and frozen: the state's chain one key longer. -/
theorem KChain_cons_intro {A nx : BitVec 64} {k : NestKey} {ks : List NestKey}
    (hA : A ≠ 0#64) (hrd : RdOK A 32) :
    (A ↦₆₄ᵣ nx) ∗ (KeyRO (A + 8#64) k ∗ KChain nx ks) ⊢ KChain A (k :: ks) := by
  rw [Nest.KChain]
  refine Entails.sepExists_right nx
    (entails_trans (pure_intro (show A ≠ 0#64 ∧ RdOK A 32 from ⟨hA, hrd⟩)) ?_)
  xent

end ConLecheX86.Prove.F11.NestSt.Accept
