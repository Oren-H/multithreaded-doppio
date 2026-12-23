import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.M1.LinkHC
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.F2.Prove.F11.Pins
open_if_ns ConLecheX86.Prove.F11.Pins
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## 1. Interning a present name is a hit -/

theorem runW_hit {σ : RState} {v : Node} {h : Handle} (hi : σ.store.intern2 v = some (h, σ.store)) :
    Red.runW (·.intern2 v) σ = .ok (h, σ) := by
  simp only [Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hi, set,
    StateT.set, Except.bind, Except.pure]

variable (T : TierI)

theorem intern_hitT {σ : RState} {v : Node} {h : Handle} (hwf : σ.store.WF) (hv : σ.store.node? h = some v) :
    @internF2 RState T.I v σ = .ok (h, σ) := by
  rw [tier_intern]; exact runW_hit (intern2_hit hwf hv)

theorem internName_str (pre : ConLeche.Name) (x : String) :
    @internNameF2 RState T.I (.str pre x) = (do
      let p ← @internNameF2 RState T.I pre
      let sh ← @internSF2 RState T.I x
      @internNNodeF2 RState T.I (.str p sh)) := rfl

theorem internName_num (pre : ConLeche.Name) (k : Nat) :
    @internNameF2 RState T.I (.num pre k) = (do
      let p ← @internNameF2 RState T.I pre
      @internNNodeF2 RState T.I (.num p k)) := rfl

/-- **A name the store holds is interned as a hit**: the handle it decodes from, the state unchanged. -/
theorem internName_hit {σ : RState} (hwf : σ.store.WF) :
    ∀ (N : ConLeche.Name) {h : Handle}, σ.store.decodeN h = some N → @internNameF2 RState T.I N σ = .ok (h, σ)
  | .anonymous, h, hd => by
    have hv := ConLecheX86.Link.decodeN_inv hd
    simp only at hv
    exact intern_hitT T hwf (ConLecheX86.Link.node?_of_viewN hv)
  | .str pre x, h, hd => by
    obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := ConLecheX86.Link.decodeN_inv hd
    have ip := internName_hit hwf pre hp
    have is : @internSF2 RState T.I x σ = .ok (xh, σ) :=
      intern_hitT T hwf (ConLecheX86.Link.node?_of_viewS hx)
    have in2 : @internNNodeF2 RState T.I (.str ph xh) σ = .ok (h, σ) :=
      intern_hitT T hwf (ConLecheX86.Link.node?_of_viewN hv)
    rw [internName_str, RM.bind_ok ip, RM.bind_ok is, in2]
  | .num pre k, h, hd => by
    obtain ⟨ph, hv, -, hp⟩ := ConLecheX86.Link.decodeN_inv hd
    have ip := internName_hit hwf pre hp
    have in2 : @internNNodeF2 RState T.I (.num ph k) σ = .ok (h, σ) :=
      intern_hitT T hwf (ConLecheX86.Link.node?_of_viewN hv)
    rw [internName_num, RM.bind_ok ip, in2]

/-- **A list of present names is interned as hits.** -/
theorem mapM_internName_hit {σ : RState} (hwf : σ.store.WF) :
    ∀ (l : List ConLeche.Name) (f : Nat → Handle),
      (∀ i, i < l.length → σ.store.decodeN (f i) = some (l.getD i .anonymous)) →
      (l.mapM (@internNameF2 RState T.I)) σ = .ok ((List.range l.length).map f, σ)
  | [], f, _ => rfl
  | N :: l, f, hf => by
    have h0 := internName_hit T hwf N (hf 0 (by simp))
    have ih := mapM_internName_hit hwf l (fun i => f (i + 1)) (fun i hi => by
      simpa using hf (i + 1) (by simp; omega))
    rw [List.mapM_cons, RM.bind_ok h0, RM.bind_ok ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    rfl

/-! ## 2. `reservedRecName` at the H slots -/

/-- The 36 slot handles. -/
def resH (hs : List (BitVec 32)) : List Handle := (List.range 36).map fun i => hslot hs (resSlots.getD i 0)

/-- Where `litGuardNames` stands in `resNames`. -/
def litIx : List Nat := [0, 1, 2, 3, 8, 5, 6, 7, 9, 10, 11, 12, 13, 14]

/-- Where `byteOpNames` stands in `resNames`. -/
def byteIx : List Nat := [15, 16, 14]

/-- Where `ofListGateNames` stands in `resNames`. -/
def gateIx : List Nat := [4, 17]

theorem resNames_lit : ∀ i, i < 14 → resNames.getD (litIx.getD i 0) .anonymous =
    ConLeche.litGuardNames.getD i .anonymous := by decide
theorem resNames_op : ∀ i, i < 7 → resNames.getD (18 + i) .anonymous = ConLeche.natOpNames.getD i .anonymous := by
  decide
theorem resNames_dm : ∀ i, i < 8 → resNames.getD (25 + i) .anonymous =
    ConLeche.natDivModNames.getD i .anonymous := by decide
theorem resNames_byte : ∀ i, i < 3 → resNames.getD (byteIx.getD i 0) .anonymous =
    ConLeche.byteOpNames.getD i .anonymous := by decide
theorem resNames_gate : ∀ i, i < 2 → resNames.getD (gateIx.getD i 0) .anonymous =
    ConLeche.ofListGateNames.getD i .anonymous := by decide
theorem resNames_bool : resNames.getD 33 .anonymous = ConLeche.boolName ∧
    resNames.getD 34 .anonymous = ConLeche.boolTrueName ∧ resNames.getD 35 .anonymous = ConLeche.boolFalseName := by
  decide

theorem litIx_lt : ∀ i, i < 14 → litIx.getD i 0 < 36 := by decide
theorem byteIx_lt : ∀ i, i < 3 → byteIx.getD i 0 < 36 := by decide
theorem gateIx_lt : ∀ i, i < 2 → gateIx.getD i 0 < 36 := by decide

/-- The indices in the order of con-leche's test: its seven lists one after the other. -/
def modelIx : List Nat :=
  (List.range 14).map (fun i => litIx.getD i 0) ++ ((List.range 7).map (fun i => 18 + i) ++
    ((List.range 8).map (fun i => 25 + i) ++ ((List.range 3).map (fun i => byteIx.getD i 0) ++
      ((List.range 2).map (fun i => gateIx.getD i 0) ++ [33, 34, 35]))))

/-- con-leche's lists hold the same names as the compares. -/
theorem modelIx_mem : ∀ i, i ∈ modelIx ↔ i ∈ List.range 36 := by
  have h1 : ∀ i ∈ modelIx, i ∈ List.range 36 := by decide
  have h2 : ∀ i ∈ List.range 36, i ∈ modelIx := by decide
  exact fun i => ⟨h1 i, h2 i⟩

/-- Two index lists with the same members give the same membership test. -/
theorem contains_map_congr {A B : List Nat} (h : ∀ i, i ∈ A ↔ i ∈ B) (g : Nat → Handle) (n : Handle) :
    (A.map g).contains n = (B.map g).contains n := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map, List.mem_map]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, (h i).1 hi, e⟩, fun ⟨i, hi, e⟩ => ⟨i, (h i).2 hi, e⟩⟩

/-- **`reservedRecName` at 36 handles of the reserved names**: at a well-formed store where `g i` decodes to the
`i`-th reserved name (`i < 36`), the model's interns are hits (the state unchanged) and the answer is whether `n`
is one of the `g i`. -/
theorem reservedRecName_of {σ : RState} (hwf : σ.store.WF) (g : Nat → Handle)
    (hsl : ∀ i, i < 36 → σ.store.decodeN (g i) = some (resNames.getD i .anonymous))
    (n : Handle) : @reservedRecNameF2 RState T.I n σ = .ok (((List.range 36).map g).contains n, σ) := by
  have hl := mapM_internName_hit T hwf ConLeche.litGuardNames (fun i => g (litIx.getD i 0))
    (fun i hi => by
      have hi' : i < 14 := hi
      rw [hsl _ (litIx_lt i hi'), resNames_lit i hi'])
  have ho := mapM_internName_hit T hwf ConLeche.natOpNames (fun i => g (18 + i))
    (fun i hi => by
      have hi' : i < 7 := hi
      rw [hsl (18 + i) (by omega), resNames_op i hi'])
  have hd := mapM_internName_hit T hwf ConLeche.natDivModNames (fun i => g (25 + i))
    (fun i hi => by
      have hi' : i < 8 := hi
      rw [hsl (25 + i) (by omega), resNames_dm i hi'])
  have hy := mapM_internName_hit T hwf ConLeche.byteOpNames (fun i => g (byteIx.getD i 0))
    (fun i hi => by
      have hi' : i < 3 := hi
      rw [hsl _ (byteIx_lt i hi'), resNames_byte i hi'])
  have hg := mapM_internName_hit T hwf ConLeche.ofListGateNames (fun i => g (gateIx.getD i 0))
    (fun i hi => by
      have hi' : i < 2 := hi
      rw [hsl _ (gateIx_lt i hi'), resNames_gate i hi'])
  have hb := internName_hit T hwf ConLeche.boolName (by rw [hsl 33 (by omega), resNames_bool.1])
  have ht := internName_hit T hwf ConLeche.boolTrueName (by rw [hsl 34 (by omega), resNames_bool.2.1])
  have hf := internName_hit T hwf ConLeche.boolFalseName (by rw [hsl 35 (by omega), resNames_bool.2.2])
  have e1 : ConLeche.litGuardNames.length = 14 := rfl
  have e2 : ConLeche.natOpNames.length = 7 := rfl
  have e3 : ConLeche.natDivModNames.length = 8 := rfl
  have e4 : ConLeche.byteOpNames.length = 3 := rfl
  have e5 : ConLeche.ofListGateNames.length = 2 := rfl
  rw [e1] at hl; rw [e2] at ho; rw [e3] at hd; rw [e4] at hy; rw [e5] at hg
  rw [← contains_map_congr modelIx_mem g n]
  simp only [modelIx, List.map_append, List.map_map, List.map_cons, List.map_nil, List.contains_append,
    List.contains_cons, List.contains_nil, Bool.or_false]
  rw [show (g ∘ fun i => litIx.getD i 0) = fun i => g (litIx.getD i 0) from rfl,
    show (g ∘ fun i => 18 + i) = fun i => g (18 + i) from rfl,
    show (g ∘ fun i => 25 + i) = fun i => g (25 + i) from rfl,
    show (g ∘ fun i => byteIx.getD i 0) = fun i => g (byteIx.getD i 0) from rfl,
    show (g ∘ fun i => gateIx.getD i 0) = fun i => g (gateIx.getD i 0) from rfl]
  generalize (List.range 14).map (fun i => g (litIx.getD i 0)) = L1 at hl ⊢
  generalize (List.range 7).map (fun i => g (18 + i)) = L2 at ho ⊢
  generalize (List.range 8).map (fun i => g (25 + i)) = L3 at hd ⊢
  generalize (List.range 3).map (fun i => g (byteIx.getD i 0)) = L4 at hy ⊢
  generalize (List.range 2).map (fun i => g (gateIx.getD i 0)) = L5 at hg ⊢
  generalize g 33 = b at hb ⊢
  generalize g 34 = t at ht ⊢
  generalize g 35 = f at hf ⊢
  unfold reservedRecNameF2
  rw [show @litGuardNamesShF2 RState T.I = ConLeche.litGuardNames.mapM (@internNameF2 RState T.I) from rfl,
    RM.bind_ok hl]
  cases c1 : L1.contains n
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @natOpNamesShF2 RState T.I = ConLeche.natOpNames.mapM (@internNameF2 RState T.I) from rfl, RM.bind_ok ho]
  cases c2 : L2.contains n
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @natDivModNamesShF2 RState T.I = ConLeche.natDivModNames.mapM (@internNameF2 RState T.I) from rfl,
    RM.bind_ok hd]
  cases c3 : L3.contains n
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @byteOpNamesShF2 RState T.I = ConLeche.byteOpNames.mapM (@internNameF2 RState T.I) from rfl, RM.bind_ok hy]
  cases c4 : L4.contains n
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @ofListGateNamesShF2 RState T.I = ConLeche.ofListGateNames.mapM (@internNameF2 RState T.I) from rfl,
    RM.bind_ok hg]
  cases c5 : L5.contains n
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  unfold reservedRecBoolShF2
  rw [show @pinBoolF2 RState T.I = @internNameF2 RState T.I ConLeche.boolName from rfl, RM.bind_ok hb]
  cases c6 : (n == b)
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @pinBoolTrueF2 RState T.I = @internNameF2 RState T.I ConLeche.boolTrueName from rfl, RM.bind_ok ht]
  cases c7 : (n == t)
  case true => simp only [↓reduceIte, Bool.true_or]; rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  rw [show @pinBoolFalseF2 RState T.I = @internNameF2 RState T.I ConLeche.boolFalseName from rfl, RM.bind_ok hf]
  rfl

/-- **`blockRecNamesUnreserved` at 36 handles of the reserved names**, the state unchanged. -/
theorem unreserved_of {σ : RState} (hwf : σ.store.WF) (g : Nat → Handle)
    (hsl : ∀ i, i < 36 → σ.store.decodeN (g i) = some (resNames.getD i .anonymous)) :
    ∀ (rcs : List RecShape), @blockRecNamesUnreservedF2 RState T.I rcs σ =
      .ok (rcs.all (fun rc => !((List.range 36).map g).contains rc.cvR.name), σ)
  | [] => rfl
  | rc :: rest => by
    have ih := unreserved_of hwf g hsl rest
    have hr := reservedRecName_of T hwf g hsl rc.cvR.name
    show (do if ← @reservedRecNameF2 RState T.I rc.cvR.name then pure false
              else @blockRecNamesUnreservedF2 RState T.I rest) σ = _
    rw [RM.bind_ok hr]
    cases e : ((List.range 36).map g).contains rc.cvR.name
    · simp only [e, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.not_false, Bool.true_and]; exact ih
    · simp only [e, ↓reduceIte, List.all_cons, Bool.not_true, Bool.false_and]; rfl

/-- **`blockRecNamesUnreserved` is the slot compare over the recursors**, the state unchanged. -/
theorem unreserved_hit {σ : RState} {hs : List (BitVec 32)} (hwf : σ.store.WF)
    (hsl : ∀ i, i < 36 → σ.store.decodeN (hslot hs (resSlots.getD i 0)) = some (resNames.getD i .anonymous))
    (rcs : List RecShape) : @blockRecNamesUnreservedF2 RState T.I rcs σ =
      .ok (rcs.all (fun rc => !(resH hs).contains rc.cvR.name), σ) :=
  unreserved_of T hwf (fun i => hslot hs (resSlots.getD i 0)) hsl rcs

/-! ### The compares and the slot handles -/

/-- The slot handles as the slots' list mapped. -/
theorem resH_map (hs : List (BitVec 32)) : resH hs = resSlots.map (hslot hs) := rfl

/-- A word that differs from every slot's of `L` is none of their handles. -/
theorem not_contains_hslot (hs : List (BitVec 32)) (v : BitVec 32) :
    ∀ (L : List Nat), (∀ j ∈ L, v ≠ hs.getD j 0#32) → (L.map (hslot hs)).contains v.toNat = false
  | [], _ => rfl
  | j :: L, h => by
    rw [List.map_cons, List.contains_cons, Bool.or_eq_false_iff]
    refine ⟨?_, not_contains_hslot hs v L (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))⟩
    rw [beq_eq_false_iff_ne]
    intro he
    exact h j List.mem_cons_self (BitVec.eq_of_toNat_eq he)

/-- **No reserved name** from the compares' fall-through fact. -/
theorem resH_miss {hs : List (BitVec 32)} {v : BitVec 32} (h : ∀ j ∈ resSlots, v ≠ hs.getD j 0#32) :
    (resH hs).contains v.toNat = false := by
  rw [resH_map]; exact not_contains_hslot hs v resSlots h

/-- Every reserved slot is below 4096. -/
theorem resSlots_lt : ∀ j ∈ resSlots, j < 4096 := by decide

/-! ### The slots from the table of well-known names -/

/-- The reserved names as well-known names, in the order of the compares. -/
def resWk : List WkN :=
  [.natName, .natZeroName, .natSuccName, .stringName, .stringOfListName, .listName, .listNilName, .listConsName,
   .stringOfByteArrayName, .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name, .uint8OfNatName,
   .byteArraySizeName, .byteArrayGetAsNatName, .charOfNatName] ++ WkN.natOpNames ++ WkN.natDivModNames ++
    [.boolName, .boolTrueName, .boolFalseName]

theorem resWk_getD_name : ∀ i, i < 36 → (resWk.getD i .natName).name = resNames.getD i .anonymous := by decide

theorem resWk_getD_idx : ∀ i, i < 36 → (resWk.getD i .natName).idx = resSlots.getD i 0 := by decide

/-! ## 3. The positional decode splits -/

end ConLecheX86.F2.Prove.F11.Pins
