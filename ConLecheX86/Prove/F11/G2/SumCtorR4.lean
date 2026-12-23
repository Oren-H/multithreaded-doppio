import ConLecheX86.Prove.F11.G2.SumCtorCuts
import ConLecheX86.Prove.F7.KArm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, by forward steps only. -/
local syntax "xdropR " ident : tactic
macro_rules
  | `(tactic| xdropR $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

/-- `xcallKX4 hc with y (frame := f)`: `xcallK` for a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKX4 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKX4 $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section Tools

variable [XHost]

omit [XHost] in
theorem r_idx_take2 {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {P Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (he : P ⊢ ROCells R ∗ Q) (hm : m ⊨ P) :
    m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q)) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans he ?_
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  xent

omit [XHost] in
theorem r_idx_give2 {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q))) :
    m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

theorem r_idx_wpS_take2 {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (he : P ⊢ ROCells R ∗ Q)
    (hw : wpS p Qp E s (SepProp.Satisfies ((a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q))))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => r_idx_take2 h1 h2 he hm) hw

omit [XHost] in
/-- The spine buffer as its first `n` arguments and the rest. -/
theorem r_idx_split (L : BitVec 64) (xs : List Handle) (n : Nat) (hn : n ≤ xs.length) :
    IbList L (u32s xs) = IbList L (u32s (xs.take n)) ∗ IbList (L + BitVec.ofNat 64 (4 * n)) (u32s (xs.drop n)) := by
  have e := X86WP.Heap.WordList.words32_append L (u32s (xs.take n)) (u32s (xs.drop n))
  simp only [u32s] at e ⊢
  rw [← List.map_append, List.take_append_drop, List.length_map, List.length_take, Nat.min_eq_left hn] at e
  exact e

omit [XHost] in
theorem r_idx_getD_u32 (xs : List Handle) (j : Nat) (hj : j < xs.length) (hlt : xs[j] < 2 ^ 32) :
    (BitVec.setWidth 64 ((u32s xs).getD j 0#32)).toNat = xs[j] := by
  have h1 : (xs[j] : Nat) % 2 ^ 32 = xs[j] := Nat.mod_eq_of_lt hlt
  rw [BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]

omit [XHost] in
theorem r_idx_give2' {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {P Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (he : P ⊢ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q)))
    (hm : m ⊨ P) : m ⊨ ROCells R ∗ Q :=
  r_idx_give2 h1 h2 (Satisfies.mono he hm)

omit [XHost] in
theorem r_idx_r8 (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x <<< 32 ||| y).toNat = y.toNat + x.toNat * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hy]
  omega

omit [XHost] in
theorem r_idx_liveL_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]
  rfl

omit [XHost] in
theorem r_idx_pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

omit [XHost] in
theorem r_idx_ibList_memRegion (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil =>
    simp only [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact fun _ h => h
  | cons v vs ih =>
    simp only [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, memRegion_split _ 4 _ (by omega)]
    exact sepConj_mono (r_idx_pts32_memRegion _ _) (ih (L + 4#64) (by omega))

omit [XHost] in
theorem r_idx_join (a b : BitVec 64) (i j : Nat) (hb : a + BitVec.ofNat 64 i = b) (h : i + j ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion b j = memRegion a (i + j) := by
  rw [memRegion_split a i j h, hb]

omit [XHost] in
/-- A list made in the room between two stretches of it, folded into one stretch. -/
theorem r_idx_fold {a r c : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hn : vs.length = n)
    (h1 : a.toNat ≤ r.toNat) (h2 : r.toNat + 4 * n ≤ c.toNat) :
    memRegion a (r.toNat - a.toNat) ∗ (IbList r vs ∗
      memRegion (r + BitVec.ofNat 64 (4 * n)) (c.toNat - (r.toNat + 4 * n))) ⊢
      memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  subst hn
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (r_idx_ibList_memRegion r vs (by omega)))) ?_
  rw [← sepConj_assoc, r_idx_join a r _ _ (by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega),
    r_idx_join a _ _ _ (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega),
    show r.toNat - a.toNat + 4 * vs.length + (c.toNat - (r.toNat + 4 * vs.length)) = c.toNat - a.toNat by omega]
  exact SepProp.entails_refl _

omit [XHost] in
theorem r_idx_foldR {a r c : BitVec 64} {vs : List (BitVec 32)} {n : Nat} {Rest : SepProp} (hn : vs.length = n)
    (h1 : a.toNat ≤ r.toNat) (h2 : r.toNat + 4 * n ≤ c.toNat) :
    memRegion a (r.toNat - a.toNat) ∗ (IbList r vs ∗
      (memRegion (r + BitVec.ofNat 64 (4 * n)) (c.toNat - (r.toNat + 4 * n)) ∗ Rest)) ⊢
      memRegion a (c.toNat - a.toNat) ∗ Rest := by
  have e : memRegion a (r.toNat - a.toNat) ∗ (IbList r vs ∗
      (memRegion (r + BitVec.ofNat 64 (4 * n)) (c.toNat - (r.toNat + 4 * n)) ∗ Rest)) =
      (memRegion a (r.toNat - a.toNat) ∗ (IbList r vs ∗
        memRegion (r + BitVec.ofNat 64 (4 * n)) (c.toNat - (r.toNat + 4 * n)))) ∗ Rest := by
    simp only [sepConj_assoc]
  rw [e]
  exact sepConj_mono_left (r_idx_fold hn h1 h2)

omit [XHost] in
/-- **The room's used part at the field sorts**: the three lists (the spine buffer in two pieces) and the stretches
between them, folded into one stretch `[rt, rtN)`. -/
theorem r_idx_room {rt cqL xqL A X rtN : BitVec 64} {cq xq xs : List Handle} {nP nF nI : Nat}
    (h1 : rt.toNat ≤ cqL.toNat) (h2 : cqL.toNat + 4 * nP ≤ xqL.toNat) (h3 : xqL.toNat + 4 * nF ≤ A.toNat)
    (h4 : A.toNat + 4 * (nP + nI) ≤ rtN.toNat) (hcq : cq.length = nP) (hxq : xq.length = nF)
    (hxs : xs.length = nP + nI) (hX : A + BitVec.ofNat 64 (4 * nP) = X) :
    memRegion rt (cqL.toNat - rt.toNat) ∗ (IbList cqL (u32s cq) ∗
      (memRegion (cqL + BitVec.ofNat 64 (4 * nP)) (xqL.toNat - (cqL.toNat + 4 * nP)) ∗ (IbList xqL (u32s xq) ∗
      (memRegion (xqL + BitVec.ofNat 64 (4 * nF)) (A.toNat - (xqL.toNat + 4 * nF)) ∗
      (IbList A (u32s (xs.take nP)) ∗ (IbList X (u32s (xs.drop nP)) ∗
      memRegion (A + BitVec.ofNat 64 (4 * (nP + nI))) (rtN.toNat - (A.toNat + 4 * (nP + nI))))))))) ⊢
      memRegion rt (rtN.toNat - rt.toNat) := by
  subst hX
  rw [← sepConj_assoc (IbList A (u32s (xs.take nP))), ← r_idx_split A xs nP (by omega)]
  refine SepProp.entails_trans (r_idx_foldR (by simp [hcq]) h1 h2) ?_
  refine SepProp.entails_trans (r_idx_foldR (by simp [hxq]) (by omega) h3) ?_
  exact r_idx_fold (by simp [hxs]) (by omega) h4

omit [XHost] in
theorem r_idx_cut8 (x : BitVec 64) (c c' n n' : Nat) (hc' : c' = c + 8) (hn : n' = 8 + n) (hlt : 8 + n ≤ 2 ^ 64) :
    memRegion (x + BitVec.ofNat 64 c) n' =
      memRegion (x + BitVec.ofNat 64 c) 8 ∗ memRegion (x + BitVec.ofNat 64 c') n := by
  subst hc' hn
  rw [memRegion_split _ 8 n hlt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- **The stack area at the frame**: the eleven words below the return cell, then the area below `rsp`. -/
theorem r_idx_frame11 {lo x : BitVec 64} (h1 : lo.toNat ≤ x.toNat) (h2 : x.toNat + 88 < 2 ^ 64) :
    memRegion lo ((x + 88#64).toNat - lo.toNat) =
      memRegion x 8 ∗ memRegion (x + 8#64) 8 ∗ memRegion (x + 16#64) 8 ∗ memRegion (x + 24#64) 8 ∗
      memRegion (x + 32#64) 8 ∗ memRegion (x + 40#64) 8 ∗ memRegion (x + 48#64) 8 ∗ memRegion (x + 56#64) 8 ∗
      memRegion (x + 64#64) 8 ∗ memRegion (x + 72#64) 8 ∗ memRegion (x + 80#64) 8 ∗
      memRegion lo (x.toNat - lo.toNat) := by
  have e88 : (x + 88#64).toNat = x.toNat + 88 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 88) (by omega), e88,
    show x + 88#64 - BitVec.ofNat 64 88 = x from BitVec.add_sub_cancel _ _,
    show x.toNat + 88 - 88 - lo.toNat = x.toNat - lo.toNat by omega,
    show memRegion x 88 = memRegion x 8 ∗ memRegion (x + 8#64) 80 from memRegion_split x 8 80 (by decide),
    r_idx_cut8 x 8 16 72 80 rfl rfl (by decide), r_idx_cut8 x 16 24 64 72 rfl rfl (by decide),
    r_idx_cut8 x 24 32 56 64 rfl rfl (by decide), r_idx_cut8 x 32 40 48 56 rfl rfl (by decide),
    r_idx_cut8 x 40 48 40 48 rfl rfl (by decide), r_idx_cut8 x 48 56 32 40 rfl rfl (by decide),
    r_idx_cut8 x 56 64 24 32 rfl rfl (by decide), r_idx_cut8 x 64 72 16 24 rfl rfl (by decide),
    r_idx_cut8 x 72 80 8 16 rfl rfl (by decide)]
  simp only [sepConj_assoc]

end Tools

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.G2.SumCtor
