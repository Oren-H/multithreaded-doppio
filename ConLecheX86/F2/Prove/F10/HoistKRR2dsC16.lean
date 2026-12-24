import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

set_option exponentiation.threshold 1000

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Pure helpers -/

omit [XHost] in
/-- The byte offset of a part from a base. -/
private theorem rds_offK (a : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) : (a + BitVec.ofNat 64 o - a).toNat = o := by
  have e : a + BitVec.ofNat 64 o - a = BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = D
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

omit [XHost] in
/-- The byte offset of cell `r` from a base. -/
private theorem rds_idx4K (a r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    (a + r * 4#64 - a).toNat = 4 * r.toNat := by
  have e : a + r * 4#64 - a = r * 4#64 := by
    generalize r * 4#64 = D
    bv_omega
  rw [e]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem rds_r8_cellsK (M : Nat) : 4 * (r8Of M / 4) = r8Of M := by
  unfold r8Of; omega

omit [XHost] in
private theorem rds_r8_geK (M : Nat) : M ≤ r8Of M / 4 := by
  unfold r8Of; omega

omit [XHost] in
private theorem rds_getD_set_neK (l : List (BitVec 64)) {i j : Nat} (v : BitVec 64) {d : BitVec 64} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
private theorem rds_getD_set_eqK (l : List (BitVec 64)) {i : Nat} (v : BitVec 64) {d : BitVec 64}
    (h : i < l.length) : (l.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
private theorem rds_succ64K (n : Nat) (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The base of `addq <base>, %rax` cancelled (the offset of `movzbl (%rax)` from DECL's base). -/
private theorem rds_cancel_rightK (a b : BitVec 64) : a + b - b = a := by
  generalize a = A; generalize b = B; bv_omega

attribute [local xnorm] rds_cancel_rightK

omit [XHost] in
/-- `shlq $5` on a zero-extended u32: `32 c`. -/
private theorem rds_shl5K (v : BitVec 32) : (BitVec.setWidth 64 v <<< 5).toNat = 32 * v.toNat := by
  have hv := v.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

omit [XHost] in
private theorem rds_shl5_eqK (v : BitVec 32) : BitVec.setWidth 64 v <<< 5 = BitVec.ofNat 64 (32 * v.toNat) := by
  have hv := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [rds_shl5K, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem rds_lea16K (a : BitVec 64) (c : Nat) (h : 32 * c + 16 < 2 ^ 64) :
    a + BitVec.ofNat 64 (32 * c) + 16#64 = a + BitVec.ofNat 64 (8 * (4 * c + 2) + 4 * 0) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
private theorem rds_cancel3K (a b : BitVec 64) : a + b + 24#64 - a = b + 24#64 := by
  generalize a = A; generalize b = B; bv_omega

omit [XHost] in
private theorem rds_off3K (a : BitVec 64) (v : BitVec 32) (h : 32 * v.toNat + 24 < 2 ^ 64) :
    (a + BitVec.setWidth 64 v <<< 5 + 24#64 - a).toNat / 8 = 4 * v.toNat + 3 := by
  rw [rds_cancel3K, BitVec.toNat_add, rds_shl5K]
  simp only [BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `movzx %dx / shrq $16 / shrq $32` on the block header word: `nT + nC + nR`. -/
private theorem rds_hdrK (w : BitVec 64) (nT nC nR : Nat) (hT : nT < 2 ^ 16) (hC : nC < 2 ^ 16)
    (hR : nR < 2 ^ 16) (h : w.toNat = nT + 2 ^ 16 * nC + 2 ^ 32 * nR) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32)))
      + (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16)))
        + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)))
      = BitVec.ofNat 64 (nT + nC + nR) := by
  have k1 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) = BitVec.ofNat 64 nT := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have k2 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16)))
      = BitVec.ofNat 64 nC := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have k3 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32)))
      = BitVec.ofNat 64 nR := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [k1, k2, k3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `movq %rax, 200(%rsp)` after `addq $8, %rax`: the block's first member word. -/
private theorem rds_q8K (a w : BitVec 64) (h : 8 * w.toNat + 8 < 2 ^ 64) :
    a + w * 8#64 + 8#64 = a + BitVec.ofNat 64 (8 * (w.toNat + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `subq`ing the block pointer and 1 from BTOP: `top - q`. -/
private theorem rds_topsubK (top : Nat) (w : BitVec 64) (hw : w.toNat + 1 ≤ top) (ht : top < 2 ^ 64) :
    BitVec.ofNat 64 top - w - 1#64 = BitVec.ofNat 64 (top - (w.toNat + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The BLOCK word index of the block pointer. -/
private theorem rds_bidxK (w : BitVec 64) (h : 8 * w.toNat < 2 ^ 64) : (w * 8#64).toNat / 8 = w.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `leal 1(%rbx)` stored as a u32 cell: `enc (some i)`. -/
private theorem rds_tvalK (i : Nat) (h : i + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64) = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- STK's end is STK's base plus its cells. -/
private theorem rds_aEK (x : HArgs hoistV) (g : Geo) (h : eOff x g < 2 ^ 64) :
    aE x g = aS x g + BitVec.ofNat 64 (4 * R0Of x g) := by
  show (hiOf x).hb + BitVec.ofNat 64 (eOff x g) =
    (hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g) + BitVec.ofNat 64 (4 * R0Of x g)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The HAS word -/

omit [XHost] in
/-- The shift count of `shlq %cl, %rax` when `cl` holds `o < 15`. -/
private theorem rds_clK (o : Nat) (ho : o < 15) :
    (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 o)).toNat &&& 63 = o := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_zero]
  omega

omit [XHost] in
/-- `orq (1 << o)` on the HAS word: the bit `o` set. -/
private theorem rds_hasK {has o : Nat} (h64 : has < 2 ^ 64) (ho : o < 15) :
    BitVec.ofNat 64 has ||| 1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 o)).toNat &&& 63) =
      BitVec.ofNat 64 (has ||| 2 ^ o) := by
  have hbit : ∀ i, 64 ≤ i → (has ||| 2 ^ o).testBit i = false := by
    intro i hi
    rw [Nat.testBit_or]
    have h1 : has.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h64
      (Nat.pow_le_pow_right (by omega) hi))
    have h2 : (2 ^ o).testBit i = false := by
      simp only [Nat.testBit_two_pow, decide_eq_false_iff_not]
      omega
    rw [h1, h2]
    rfl
  have hlt : has ||| 2 ^ o < 2 ^ 64 := Nat.lt_pow_two_of_testBit _ hbit
  have hpo : (2 : Nat) ^ o < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [rds_clK o ho]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hlt]
  rw [show 1 % 2 ^ 64 * 2 ^ o % 2 ^ 64 = 2 ^ o from by omega]

/-! ## The frame words this region leaves alone -/

/-- Frame words that agree but at the generation (19), HAS (20), VCNT (23) and the root state (24-29). -/
private def rds_AgK (fw fw' : List (BitVec 64)) : Prop :=
  fw'.length = fw.length ∧
    ∀ j, j ≠ 19 → j ≠ 20 → j ≠ 23 → (j < 24 ∨ 29 < j) → fw'.getD j 0 = fw.getD j 0

omit [XHost] in
private theorem rds_Ag_reflK (fw : List (BitVec 64)) : rds_AgK fw fw := ⟨rfl, fun _ _ _ _ _ => rfl⟩

omit [XHost] in
private theorem rds_Ag_setK {fw fw' : List (BitVec 64)} (h : rds_AgK fw fw') {i : Nat} (v : BitVec 64)
    (hi : i = 19 ∨ i = 20 ∨ i = 23 ∨ (24 ≤ i ∧ i ≤ 29)) : rds_AgK fw (fw'.set i v) :=
  ⟨by rw [List.length_set, h.1], fun j h1 h2 h3 h4 => by
    rw [rds_getD_set_neK _ _ (by omega)]; exact h.2 j h1 h2 h3 h4⟩

private theorem rds_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (ha : rds_AgK fw fw') : FixC x g fw' := by
  obtain ⟨hl, hj⟩ := ha
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨l1, l2, l3⟩, f5, f10, f11, f12, f13, f14, f15, f16, f78⟩ := h
  refine ⟨⟨by rw [hl, h0], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hj _ (by omega) (by omega) (by omega) (by omega)]; assumption)

private theorem rds_h2tK {x : HArgs hoistV} {g : Geo} {im : FImg} {fw' : List (BitVec 64)} (h : H2T x g im)
    (ha : rds_AgK im.fw fw') : H2T x g { im with fw := fw' } := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨⟨cnt, hc, hcl, hix, hnz⟩, hfp, ⟨hol, ho18, hos⟩⟩ := h
  refine ⟨⟨cnt, ?_, hcl, hix, hnz⟩, ?_, ⟨hol, ?_, ?_⟩⟩
  · show fw'.getD 8 0 = _
    rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact hc
  · intro j hj15
    show fw'.getD (33 + j) 0 = _
    rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact hfp j hj15
  · show fw'.getD 18 0 = _
    rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact ho18
  · intro j hjl
    obtain ⟨a, b⟩ := hos j hjl
    have : j < 15 := by omega
    exact ⟨by rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact a,
      by rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact b⟩

private theorem rds_opAtK {x : HArgs hoistV} {im : FImg} {og : OpG} {fw' : List (BitVec 64)} (h : OpAt x im og)
    (ha : rds_AgK im.fw fw') : OpAt x { im with fw := fw' } og := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · show fw'.getD 30 0 = _
    rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact h2
  · show fw'.getD 31 0 = _
    rw [hj _ (by omega) (by omega) (by omega) (by omega)]; exact h3

/-! ## The DFS step -/

omit [XHost] in
private theorem rds_backK (l : List Nat) (a : Nat) : (l ++ [a]).toArray.back! = a := by
  have hs : (l ++ [a]).toArray.size = l.length + 1 := by simp
  have hb : (l ++ [a]).toArray.back! = (l ++ [a]).toArray[(l ++ [a]).toArray.size - 1] :=
    getElem!_pos _ _ (by omega)
  rw [hb]
  simp

omit [XHost] in
private theorem rds_popK (l : List Nat) (a : Nat) : (l ++ [a]).toArray.pop = l.toArray := by
  simp

/-- The DFS goal after the pop of `k` and the store of its target (`DfsR.step`). -/
private theorem rds_dfsGoalK {x : HArgs hoistV} {og : OpG} {ds0 : List Nat} {kk : Nat}
    (hgoal : DfsGoal x og og.tg (ds0 ++ [kk]).toArray) (htgk : og.tg[kk]? = none) :
    DfsGoal x og (og.tg.insert kk (opI x og.o))
      (pushAll (opI x og.o) kk ds0.toArray (edgeFH x.st (xsOf x) kk)) := by
  intro r hr
  refine hgoal r ?_
  refine DfsR.step og.tg _ r (by simp) (fun tk htk => ?_) ?_
  · rw [rds_backK] at htk; rw [htgk] at htk; cases htk
  · rw [rds_backK, rds_popK]; exact hr

/-! ## The record ORDER names -/

omit [XHost] in
private theorem rds_ts_set_eqK (l : List (BitVec 32)) {i : Nat} (v d : BitVec 32) (h : i < l.length) :
    (l.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
private theorem rds_ts_set_neK (l : List (BitVec 32)) {i j : Nat} (v d : BitVec 32) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- Position `p` names record `ORDER[p]` of `all`. -/
private theorem rds_xsK (x : HArgs hoistV) (hmle : x.o.m ≤ x.o.cells.length)
    (hcb : ∀ j, j < x.o.m → (x.o.cells.getD j 0#32).toNat < x.all.size) {p : Nat} (hp : p < x.o.m) :
    ∃ hc : (x.o.cells.getD p 0#32).toNat < x.all.size,
      (xsOf x)[p]! = x.all[(x.o.cells.getD p 0#32).toNat] := by
  have hlen : (olOf x).length = x.o.m := by
    simp only [olOf, List.length_map, List.length_take]; omega
  have hgd : ∀ j, j < x.o.m → (olOf x).getD j 0 = (x.o.cells.getD j 0#32).toNat := by
    intro j hj
    simp only [olOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos hj]
    cases x.o.cells[j]? <;> rfl
  have hol : ∀ c ∈ olOf x, c < x.all.size := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < x.o.m := by rw [← hlen]; exact hj
    have h := hgd j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
    rw [h]; exact hcb j hj'
  refine ⟨hcb p hp, ?_⟩
  rw [xsOf, ofOrder_get x.all (olOf x) hol p (by rw [hlen]; exact hp), hgd p hp,
    getElem!_pos x.all _ (hcb p hp)]

/-! ## The kind byte -/

omit [XHost] in
private theorem rds_tag_eqK {w : BitVec 64} {n : Nat} (hn : n < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 n) : w.toNat % 256 = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
private theorem rds_tag_neK {w : BitVec 64} {n : Nat} (hn : n < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.ofNat 32 n) = false) : w.toNat % 256 ≠ n := by
  intro he
  have hx : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 n :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  simp [hx] at h

/-! ## The op positions -/

/-- The op positions are strictly increasing, so the position of an op determines its number. -/
private theorem rds_opI_injK (x : HArgs hoistV) {a b : Nat} (ha : a < (opsL x).length)
    (hb : b < (opsL x).length) (h : opI x a = opI x b) : a = b := by
  have hp := opsF_sorted x.st (xsOf x) x.o.m
  have hg : ∀ i j (hi : i < (opsL x).length) (hj : j < (opsL x).length), i < j →
      (opsL x)[i] < (opsL x)[j] := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.1 hp) i j hi hj hij
  have ea : opI x a = (opsL x)[a] := by
    simp only [opI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  have eb : opI x b = (opsL x)[b] := by
    simp only [opI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [ea, eb] at h
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (hg a b ha hb hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (hg b a hb ha hgt))

omit [XHost] in
/-- A block's roots are no more than the words its members take. -/
private theorem rds_flat_lenK (ms : List CInfoH) : (ms.flatMap rootsCI).length ≤ membersWords ms := by
  induction ms with
  | nil => simp [membersWords]
  | cons m ms ih =>
    rw [List.flatMap_cons, List.length_append]
    have hm : (rootsCI m).length ≤ ciWords m := by
      cases m <;> simp [rootsCI, ciWords] <;> omega
    simp only [membersWords]
    omega

/-! ## The root state -/

omit [XHost] in
/-- A QUOT record has no root. -/
private theorem rds_quotK {r : DeclH} (h : declTag r = 5) : rootsH r = [] := by
  cases r with
  | quotDecl kq cv => rfl
  | _ => exact absurd h (by simp [declTag])

omit [XHost] in
/-- An AX record has one root. -/
private theorem rds_len1K {r : DeclH} (h : declTag r = 1) : (rootsH r).length = 1 := by
  cases r with
  | axiomDecl cv => rfl
  | _ => exact absurd h (by simp [declTag])

omit [XHost] in
/-- A DEF, THM or OPQ record has two roots. -/
private theorem rds_len2K {r : DeclH} (h : declTag r = 2 ∨ declTag r = 3 ∨ declTag r = 4) :
    (rootsH r).length = 2 := by
  cases r with
  | defnDecl cv v hh => rfl
  | thmDecl cv v => rfl
  | opaqueDecl cv v => rfl
  | _ => exact absurd h (by simp [declTag])

omit [XHost] in
/-- The kind byte of a record is one of the six. -/
private theorem rds_tag_rangeK (r : DeclH) : declTag r = 1 ∨ declTag r = 2 ∨ declTag r = 3 ∨
    declTag r = 4 ∨ declTag r = 5 ∨ declTag r = 6 := by
  cases r <;> simp [declTag]

private theorem rds_roots_boundK {x : HArgs hoistV} {c : Nat} {r : DeclH}
    (hrec : RecAt x.d.dw x.d.bw x.d.top c r) (htop : x.d.top ≤ 2 ^ 30) :
    (rootsH r).length ≤ 2 ^ 31 := by
  cases r with
  | axiomDecl cv => show 1 ≤ 2 ^ 31; omega
  | defnDecl cv v hh => show 2 ≤ 2 ^ 31; omega
  | thmDecl cv v => show 2 ≤ 2 ^ 31; omega
  | opaqueDecl cv v => show 2 ≤ 2 ^ 31; omega
  | quotDecl kq cv => show 0 ≤ 2 ^ 31; omega
  | indDecl blk nP =>
    obtain ⟨-, -, hblk, -⟩ := hrec
    obtain ⟨nT, nC, nR, -, -, -, -, -, -, hwords, -⟩ := hblk
    have h1 := rds_flat_lenK blk
    rw [rootsH_ind]
    omega

omit [XHost] in
/-- The low half of a word is u32 index 0 of its u32 list. -/
private theorem rds_u32_0K (dw : List (BitVec 64)) (o : Nat) :
    u32At dw o 0 = (dw.getD o 0#64).toNat % 2 ^ 32 := by
  simp only [u32At]
  rw [show o + 0 / 2 = o from by omega, show (2:Nat) ^ (32 * (0 % 2)) = 1 from rfl, Nat.div_one]

omit [XHost] in
/-- The high half of a word is u32 index 1 of its u32 list. -/
private theorem rds_u32_1K (dw : List (BitVec 64)) (o : Nat) :
    u32At dw o 1 = (dw.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 32 := by
  simp only [u32At]
  rw [show o + 1 / 2 = o from by omega, show (2:Nat) ^ (32 * (1 % 2)) = 2 ^ 32 from rfl]

/-- The roots of a flat record are read back from the 32-bit halves of its DECL word `4c + 2`. The AX case
needs the type handle to fit in 32 bits: `DeclAt` puts the WHOLE word there, the code reads the low half. -/
private theorem rds_flat_u32K {dw bw : List (BitVec 64)} {top c : Nat} {r : DeclH}
    (hrec : RecAt dw bw top c r) (ht : declTag r = 1 ∨ declTag r = 2 ∨ declTag r = 3 ∨ declTag r = 4)
    (hax : declTag r = 1 → (dw.getD (4 * c + 2) 0#64).toNat < 2 ^ 32) :
    ∀ i < (rootsH r).length, u32At dw (4 * c + 2) i = (rootsH r).getD i 0 := by
  have hw2 : (dw.getD (4 * c + 2) 0#64).toNat < 2 ^ 64 := (dw.getD (4 * c + 2) 0#64).isLt
  cases r with
  | axiomDecl cv =>
    obtain ⟨-, ⟨-, -, hty⟩, -⟩ := hrec
    have h32 := hax rfl
    intro i hi
    replace hi : i < 1 := hi
    rcases (by omega : i = 0) with rfl
    rw [rds_u32_0K]
    show (dw.getD (4 * c + 2) 0#64).toNat % 2 ^ 32 = cv.type
    rw [← hty]
    exact Nat.mod_eq_of_lt h32
  | defnDecl cv v hh =>
    obtain ⟨-, ⟨-, -, hty⟩, hv, -⟩ := hrec
    intro i hi
    replace hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rds_u32_0K]
      show (dw.getD (4 * c + 2) 0#64).toNat % 2 ^ 32 = cv.type
      exact hty
    · rw [rds_u32_1K]
      show (dw.getD (4 * c + 2) 0#64).toNat / 2 ^ 32 % 2 ^ 32 = v
      rw [← hv]
      exact Nat.mod_eq_of_lt (by omega)
  | thmDecl cv v =>
    obtain ⟨-, ⟨-, -, hty⟩, hv, -⟩ := hrec
    intro i hi
    replace hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rds_u32_0K]
      show (dw.getD (4 * c + 2) 0#64).toNat % 2 ^ 32 = cv.type
      exact hty
    · rw [rds_u32_1K]
      show (dw.getD (4 * c + 2) 0#64).toNat / 2 ^ 32 % 2 ^ 32 = v
      rw [← hv]
      exact Nat.mod_eq_of_lt (by omega)
  | opaqueDecl cv v =>
    obtain ⟨-, ⟨-, -, hty⟩, hv, -⟩ := hrec
    intro i hi
    replace hi : i < 2 := hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rds_u32_0K]
      show (dw.getD (4 * c + 2) 0#64).toNat % 2 ^ 32 = cv.type
      exact hty
    · rw [rds_u32_1K]
      show (dw.getD (4 * c + 2) 0#64).toNat / 2 ^ 32 % 2 ^ 32 = v
      rw [← hv]
      exact Nat.mod_eq_of_lt (by omega)
  | quotDecl kq cv => exact absurd ht (by simp [declTag])
  | indDecl blk nP => exact absurd ht (by simp [declTag])

private theorem rds_ax32K {x : HArgs hoistV} {c : Nat} {r : DeclH} (hwf : x.st.WF)
    (hrec : RecAt x.d.dw x.d.bw x.d.top c r) (hd : ∀ h ∈ rootsH r, (x.st.decodeE h).isSome)
    (h1 : declTag r = 1) : (x.d.dw.getD (4 * c + 2) 0#64).toNat < 2 ^ 32 := by
  cases r with
  | axiomDecl cv =>
    obtain ⟨-, ⟨-, -, hty⟩, -⟩ := hrec
    obtain ⟨v, hv⟩ := live_of_decodeE (hd cv.type (by simp [rootsH]))
    rw [hty]
    exact (handle_bounds hwf hv).2
  | _ => exact absurd h1 (by simp [declTag])

/-- The root state of a flat record (`RootSt`'s second case at `j = 0`). -/
private theorem rds_flat_rootStK {x : HArgs hoistV} {fw : List (BitVec 64)} {k c : Nat}
    (hcc : (x.o.cells.getD k 0#32).toNat = c) (h24 : fw.getD 24 0 = 1)
    (hle : (rootsH (xsOf x)[k]!).length ≤ 2)
    (hlt : 32 * (x.o.cells.getD k 0#32).toNat + 16 < 2 ^ 64)
    (h25 : fw.getD 25 0 = x.d.db + BitVec.setWidth 64 (x.o.cells.getD k 0#32) <<< 5 + 16#64)
    (h26 : fw.getD 26 0 = BitVec.ofNat 64 (rootsH (xsOf x)[k]!).length)
    (hu : ∀ i < (rootsH (xsOf x)[k]!).length,
      u32At x.d.dw (4 * c + 2) i = (rootsH (xsOf x)[k]!).getD i 0) :
    RootSt x fw k (rootsH (xsOf x)[k]!) := by
  refine Or.inr (Or.inl ⟨h24, hle, 0, Nat.zero_le _, List.drop_zero.symm, ?_, ?_, ?_⟩)
  · show fw.getD 25 0 = x.d.db + BitVec.ofNat 64 (8 * (4 * (x.o.cells.getD k 0#32).toNat + 2) + 4 * 0)
    rw [h25, rds_shl5_eqK, rds_lea16K _ _ hlt,
      show 8 * (4 * (x.o.cells.getD k 0#32).toNat + 2) + 4 * 0
        = 32 * (x.o.cells.getD k 0#32).toNat + 16 from by omega]
  · show fw.getD 26 0 = BitVec.ofNat 64 ((rootsH (xsOf x)[k]!).length - 0)
    rw [Nat.sub_zero]
    exact h26
  · show ∀ i < (rootsH (xsOf x)[k]!).length,
        u32At x.d.dw (4 * (x.o.cells.getD k 0#32).toNat + 2) i = (rootsH (xsOf x)[k]!).getD i 0
    rw [hcc]
    exact hu

private theorem rds_headK {x : HArgs hoistV} {im : FImg} {og : OpG} (hfwlen : im.fw.length = 79)
    (e19 : im.fw.getD 19 0#64 = BitVec.ofNat 64 (genOf x.o.m og.tg))
    (e30 : im.fw.getD 30 0#64 = BitVec.ofNat 64 og.o) (hg : genOf x.o.m og.tg + 1 < 2 ^ 64)
    (V : BitVec 64) (hV : V = im.fw.getD 20 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63)) :
    rds_AgK im.fw (((im.fw.set 20 V).set 19 (im.fw.getD 19 0#64 + 1#64)).set 23 0#64) ∧
      (((im.fw.set 20 V).set 19 (im.fw.getD 19 0#64 + 1#64)).set 23 0#64).getD 19 0 =
        BitVec.ofNat 64 (genOf x.o.m og.tg + 1) ∧
      (((im.fw.set 20 V).set 19 (im.fw.getD 19 0#64 + 1#64)).set 23 0#64).getD 20 0 =
        im.fw.getD 20 0 ||| 1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 og.o)).toNat &&& 63) ∧
      (((im.fw.set 20 V).set 19 (im.fw.getD 19 0#64 + 1#64)).set 23 0#64).getD 23 0 = 0 := by
  refine ⟨rds_Ag_setK (rds_Ag_setK (rds_Ag_setK (rds_Ag_reflK _) _ (by omega)) _ (by omega)) _ (by omega),
    ?_, ?_, ?_⟩
  · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_eqK _ _ (by simp only [List.length_set]; omega)]
    show im.fw.getD 19 0#64 + 1#64 = _
    rw [e19, rds_succ64K _ (by omega)]
  · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
      rds_getD_set_eqK _ _ (by omega)]
    show V = _
    rw [hV, e30]
    rfl
  · exact rds_getD_set_eqK _ _ (by simp only [List.length_set]; omega)

/-- `dsCur` at the start of an expansion: the DFS stack after the pop. -/
private theorem rds_dsCurK (x : HArgs hoistV) (og : OpG) (ds0 : List Nat) (kk : Nat) (rest : List Handle) :
    dsCur x og ⟨ds0, kk, ∅, #[], [], rest, 0⟩ = ds0 := by
  simp [dsCur, pushAll]

/-! ## The `root` cut's register facts at the start of an expansion -/

private theorem rds_root_preK {x : HArgs hoistV} {g : Geo} {im : FImg} {og : OpG} {ds0 : List Nat} {kk : Nat}
    {t s : MachineData} {fw' : List (BitVec 64)} {ts' : List (BitVec 32)} {rest : List Handle}
    (hcom : Com x t s) (hfix : FixC x g im.fw) (hgeo : GeoOK x g) (hlen : LenC x g im)
    (hh2t : H2T x g im) (hopat : OpAt x im og) (hgi : 1 ≤ og.gi)
    (htg : TgAt x im og.tg (og.o + 1)) (hvis : VISPre g.vlg im.vs (genOf x.o.m og.tg))
    (hcs : im.cs = x.o.cells) (hstk : StkOK (R0Of x g) im.sk ds0 [])
    (h21 : im.fw.getD 21 0 = BitVec.ofNat 64 ds0.length) (h22 : im.fw.getD 22 0 = 0)
    (h17 : im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g - ds0.length))
    (hds0 : ∀ m ∈ ds0, opI x og.o < m ∧ m < x.o.m)
    (hgoal : DfsGoal x og og.tg (ds0 ++ [kk]).toArray)
    (hik : opI x og.o < kk) (hkM : kk < x.o.m) (htgk : og.tg[kk]? = none)
    (hopl : (opsL x).length ≤ 15) (hkts : kk < im.ts.length) (hgm : genOf x.o.m og.tg + 1 < 2 ^ 32)
    (hoi32 : opI x og.o + 1 < 2 ^ 32)
    (hag : rds_AgK im.fw fw')
    (hts : ts' = im.ts.set kk (BitVec.ofNat 32 (opI x og.o + 1)))
    (h19 : fw'.getD 19 0 = BitVec.ofNat 64 (genOf x.o.m og.tg + 1))
    (h20 : fw'.getD 20 0 = im.fw.getD 20 0 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 og.o)).toNat &&& 63))
    (h23 : fw'.getD 23 0 = 0)
    (hrs : RootSt x fw' kk rest) (hwe : WalkEq x kk ∅ #[] rest)
    (h12 : s.regs.r12.toBitVec = aS x g + BitVec.ofNat 64 (4 * ds0.length))
    (h13 : s.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * R0Of x g))
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 kk) :
    Base x g { im with fw := fw', ts := ts' } t s ∧ H2T x g { im with fw := fw', ts := ts' } ∧
      WkAt x g { im with fw := fw', ts := ts' } og ⟨ds0, kk, ∅, #[], [], rest, 0⟩ s ∧
      (⟨ds0, kk, ∅, #[], [], rest, 0⟩ : WalkG).ws = [] ∧ WalkEq x kk ∅ #[] rest := by
  have hole : og.o < (opsL x).length := hopat.1
  have hdc : dsCur x og ⟨ds0, kk, ∅, #[], [], rest, 0⟩ = ds0 := rds_dsCurK x og ds0 kk rest
  have hgi1 : genOf x.o.m (og.tg.insert kk (opI x og.o)) = genOf x.o.m og.tg + 1 := genOf_insert hkM htgk
  obtain ⟨hts0, hval, ⟨has, hh, hbits⟩, hgen⟩ := htg
  have h64 : has < 2 ^ 64 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases hbi : has.testBit i with
    | false => rfl
    | true => exact absurd ((hbits i).1 hbi).1 (by omega)
  have hh' : im.fw.getD 20 0#64 = BitVec.ofNat 64 has := hh
  have htgN : TgAt x { im with fw := fw', ts := ts' } (og.tg.insert kk (opI x og.o)) (og.o + 1) := by
    refine ⟨?_, ?_, ⟨has ||| 2 ^ og.o, ?_, ?_⟩, ?_⟩
    · intro q hq
      show ts'.getD q 0 = _
      rw [hts, Std.HashMap.getElem?_insert]
      by_cases hqk : kk = q
      · subst hqk
        rw [rds_ts_set_eqK _ _ _ hkts]
        simp only [beq_self_eq_true, ite_true, enc]
      · have hb : (kk == q) = false := by simpa using hqk
        rw [rds_ts_set_neK _ _ _ hqk, hb]
        simp only [Bool.false_eq_true, ite_false]
        exact hts0 q hq
    · intro q tq hq
      rw [Std.HashMap.getElem?_insert] at hq
      by_cases hqk : kk = q
      · subst hqk
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hq
        subst hq
        exact ⟨hik, hkM, og.o, by omega, hole, rfl⟩
      · have hb : (kk == q) = false := by simpa using hqk
        rw [hb] at hq
        simp only [Bool.false_eq_true, ite_false] at hq
        exact hval q tq hq
    · show fw'.getD 20 0 = _
      rw [h20, hh]
      exact rds_hasK h64 (by omega)
    · intro o'
      rw [Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro (hb | hb)
        · obtain ⟨hlt, q, hq⟩ := (hbits o').1 hb
          refine ⟨hlt, q, ?_⟩
          rw [Std.HashMap.getElem?_insert]
          by_cases hqk : kk = q
          · subst hqk; rw [htgk] at hq; cases hq
          · have hbq : (kk == q) = false := by simpa using hqk
            rw [hbq]; simpa using hq
        · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hb
          subst hb
          exact ⟨hole, kk, by rw [Std.HashMap.getElem?_insert]; simp⟩
      · rintro ⟨hlt, q, hq⟩
        rw [Std.HashMap.getElem?_insert] at hq
        by_cases hqk : kk = q
        · subst hqk
          simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hq
          have hoe : og.o = o' := rds_opI_injK x hole hlt hq
          subst hoe
          refine Or.inr ?_
          simp only [Nat.testBit_two_pow, decide_eq_true_eq]
        · have hbq : (kk == q) = false := by simpa using hqk
          rw [hbq] at hq
          simp only [Bool.false_eq_true, ite_false] at hq
          exact Or.inl ((hbits o').2 ⟨hlt, q, hq⟩)
    · show fw'.getD 19 0 = _
      rw [hgi1, h19]
  refine ⟨⟨hcom, rds_fixCK hfix hag, hgeo, ?_⟩, rds_h2tK hh2t hag, ⟨rds_opAtK hopat hag, hgi, htgN, hkM, hik,
    htgk, hds0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, hrs, hbx, hbp, hcs⟩, rfl, hwe⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hlen
    exact ⟨a, by rw [hts, List.length_set]; exact b, c, d, e, f⟩
  · exact rds_dfsGoalK hgoal htgk
  · show StkOK _ im.sk _ _
    rw [hdc]; exact hstk
  · show fw'.getD 21 0 = _
    rw [hdc, hag.2 _ (by omega) (by omega) (by omega) (by omega)]; exact h21
  · show fw'.getD 22 0 = _
    rw [hag.2 _ (by omega) (by omega) (by omega) (by omega)]; exact h22
  · show fw'.getD 17 0 = _
    rw [hdc, hag.2 _ (by omega) (by omega) (by omega) (by omega)]
    simp only [List.length_nil, Nat.sub_zero]
    exact h17
  · rw [hdc]; exact h12
  · simp only [List.length_nil, Nat.sub_zero]; exact h13
  · show VISOK g.vlg im.vs _ _ _
    rw [hgi1]; exact vis_newgen hvis hgm
  · show fw'.getD 23 0 = _
    rw [h23]; rfl

/-! ## The measure step -/

omit [XHost] in
/-- The step of the measure at the start of an expansion: the generation grows by one. -/
private theorem rds_measK (B L G1 G2 W : Nat) (hG : G2 = G1 + 1) (hW : W + 1 < 2 ^ 300) :
    B + G1 * 2 ^ 300 + L + W + 1 < B + G2 * 2 ^ 300 + L := by
  subst hG
  rw [Nat.add_mul, Nat.one_mul]
  omega

omit [XHost] in
/-- The walk's measure at the start of an expansion is below one generation's step. -/
private theorem rds_walkM_ltK (g : Geo) (w : WalkG) (hvlg : g.vlg ≤ 26) (hvc : w.vcnt = 0)
    (hws : w.ws = []) (hr : w.rest.length ≤ 2 ^ 31) : walkM g w 0 + 1 < 2 ^ 300 := by
  have h1 : 2 ^ g.vlg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by omega) hvlg
  have h2 : (2 ^ g.vlg - w.vcnt) * 2 ^ 200 ≤ 2 ^ 26 * 2 ^ 200 :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  have h3 : (2 * w.rest.length + w.ws.length + 0) * 2 ^ 100 ≤ 2 ^ 32 * 2 ^ 100 := by
    refine Nat.mul_le_mul ?_ (Nat.le_refl _)
    rw [hws]
    simp only [List.length_nil]
    omega
  have e2 : (2 : Nat) ^ 26 * 2 ^ 200 = 2 ^ 226 := by rw [← Nat.pow_add]
  have e3 : (2 : Nat) ^ 32 * 2 ^ 100 = 2 ^ 132 := by rw [← Nat.pow_add]
  have e4 : (2 : Nat) ^ 226 + 2 ^ 132 + 1 < 2 ^ 300 := by
    have b1 : (2 : Nat) ^ 227 ≤ 2 ^ 300 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [e2] at h2
  rw [e3] at h3
  unfold walkM
  omega

/-! ## Exploration -/

set_option maxHeartbeats 4000000 in
theorem r_dsetK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (ds0 : List Nat) (kk : Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.dset g im og ds0 kk) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hbase, hh2t, hopat, hgi, htg, hvis, hcs, hbx, hstk, h21, h22, h17, h12, hds0, hgoal,
    hik, hkM, htgk, hbp, hrcx⟩ := hpre
  obtain ⟨hcom, hfix, hgeo, hlen⟩ := id hbase
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  obtain ⟨hok, hds, hneeds, hmle, hcb⟩ := id hargs
  obtain ⟨hsa, hda, hoa, hha⟩ := id hacc
  obtain ⟨hgl, hv10, hv26, hfit⟩ := id hgeo
  obtain ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩ := id hlen
  obtain ⟨⟨hfwlen, hf0, hf1, hf2, hf3, hf4, hf32⟩, hfL, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16,
    hf78⟩ := id hfix
  obtain ⟨hole, hf30, hf31, hgile⟩ := id hopat
  have hopl : (opsL x).length ≤ 15 := hh2t.2.2.1
  have hoo : og.o < 15 := by omega
  have hAw : WrOK (hiOf x).hb (hxOf x) := by
    have h := hha.1
    rw [hneeds.zero, List.length_replicate] at h
    exact h
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hBw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hS : WrOK s.regs.r14.toBitVec 4096 := hsa.1
  have hlg31 : g.lg ≤ 31 := hgl.2.1
  have htOff : (aT x g - (hiOf x).hb).toNat = tOff g := by
    refine rds_offK _ _ ?_
    show 8 * 2 ^ g.lg < 2 ^ 64
    omega
  have hTw : WrOK (aT x g) (4 * im.ts.length) := by
    refine hAw.within ?_
    rw [htOff, htsl, rds_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m ≤ hxOf x
    omega
  have hkk64 : s.regs.rbp.toBitVec.toNat = kk := by
    rw [hbp, BitVec.toNat_ofNat]; omega
  have a4 : (s.regs.rcx.toBitVec + s.regs.rbp.toBitVec * 4#64 - aT x g).toNat = 4 * kk := by
    rw [hrcx, rds_idx4K _ _ (by omega), hkk64]
  have htsm : kk < im.ts.length := by
    rw [htsl]; have := rds_r8_geK x.o.m; omega
  have hcsm : kk < im.cs.length := by rw [hcsl]; omega
  have hTwR : WrOK s.regs.rcx.toBitVec (4 * im.ts.length) := by rw [hrcx]; exact hTw
  have e1 : im.fw.getD 1 0#64 = x.o.ob := hf1
  have e2 : im.fw.getD 2 0#64 = x.d.db := hf2
  have e3 : im.fw.getD 3 0#64 = x.d.bb := hf3
  have e4w : im.fw.getD 4 0#64 = BitVec.ofNat 64 x.d.top := hf4
  have e78 : im.fw.getD 78 0#64 = aE x g := hf78
  have e30 : im.fw.getD 30 0#64 = BitVec.ofNat 64 og.o := hf30
  have e19 : im.fw.getD 19 0#64 = BitVec.ofNat 64 (genOf x.o.m og.tg) := htg.2.2.2
  have hdn : x.d.n = x.all.size := hds.size
  have hdcap : x.d.dw.length = 4 * x.d.cap := hds.dlen
  have hnc : x.d.n ≤ x.d.cap := hds.nle
  have hc58 : x.d.cap < 2 ^ 58 := hds.cap58
  have hcc : (im.cs.getD kk 0#32).toNat < x.all.size := by rw [hcs]; exact hcb kk hkM
  have hc4 : 4 * (im.cs.getD kk 0#32).toNat < x.d.dw.length := by omega
  have jrbp : (s.regs.rbp.toBitVec * 4#64).toNat = 4 * kk := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have jrbp4 : (s.regs.rbp.toBitVec * 4#64).toNat / 4 = kk := by rw [jrbp]; omega
  have hsh : (BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5).toNat = 32 * (im.cs.getD kk 0#32).toNat :=
    rds_shl5K _
  have hsh8 : (BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5).toNat / 8 =
      4 * (im.cs.getD kk 0#32).toNat := by rw [hsh]; omega
  have heOff : eOff x g ≤ hxOf x := by
    show 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg + 4 * R0Of x g ≤ hxOf x
    unfold R0Of r10Of
    omega
  have hgenle : genOf x.o.m og.tg ≤ x.o.m := genOf_le _ _
  have h13 : im.fw.getD 78 0#64 = aS x g + BitVec.ofNat 64 (4 * R0Of x g) := by
    rw [e78, rds_aEK x g (by omega)]
  simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
  rw [← hrcx]
  have E0 := fun (_ : Unit) => (⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨htgk, hbp, hrcx, hsp, h14, h15, hdf,
      hm6, hn28⟩, ⟨ht30, hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl⟩, ⟨hskl, hcsl, hf0, hf1, hf2, hf3, hf4, hf32,
      hf5⟩, ⟨hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78, hole⟩, ⟨hf30, hf31, hgile, hopl, hoo, hAw, hOw, hDw,
      hBw⟩, ⟨hS, hlg31, htOff, hTw, a4, hcsm, e1, e2, e3⟩, ⟨e4w, e78, e30, e19, hdn, hdcap, hnc, hc58, hcc⟩, ⟨hc4,
      jrbp4, hsh, hsh8, heOff, hgenle, h13⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hx34 hgi hcs hbx h21 h22 h17 h12 hik htgk hbp hrcx hsp h14 h15 hdf hm6 hn28 ht30 hmle hv10 hv26 hfit hixl htsl
    hosl hvsl hskl hcsl hf0 hf1 hf2 hf3 hf4 hf32 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hole hf30 hf31 hgile hopl
    hoo hAw hOw hDw hBw hS hlg31 htOff hTw a4 hcsm e1 e2 e3 e4w e78 e30 e19 hdn hdcap hnc hc58 hcc hc4 jrbp4 hsh hsh8
    heOff hgenle h13
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame
    (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rcx.toBitVec im.ts))
    (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E0 () with
    | ⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨htgk, hbp, hrcx, hsp, h14, h15, hdf, hm6, hn28⟩,
              ⟨ht30, hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl⟩, ⟨hskl, hcsl, hf0, hf1, hf2, hf3, hf4, hf32,
              hf5⟩, ⟨hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78, hole⟩, ⟨hf30, hf31, hgile, hopl, hoo, hAw, hOw,
              hDw, hBw⟩, ⟨hS, hlg31, htOff, hTw, a4, hcsm, e1, e2, e3⟩, ⟨e4w, e78, e30, e19, hdn, hdcap, hnc, hc58,
              hcc⟩, ⟨hc4, jrbp4, hsh, hsh8, heOff, hgenle, h13⟩⟩ => ?_
  simp (disch := omega) only [rds_getD_set_neK]
  rw [e1]
  have E1 := fun (_ : Unit) => (⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨htgk, hbp, hrcx, hsp, h14, h15, hdf,
      hm6, hn28⟩, ⟨ht30, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hf0, hf1, hf2, hf3, hf4, hf32, hf5, hf10,
      hf11⟩, ⟨hf12, hf13, hf14, hf15, hf16, hf78, hole, hf30, hf31⟩, ⟨hgile, hopl, hoo, hAw, hDw, hBw, hS, hlg31,
      htOff⟩, ⟨hTw, a4, htsm, hTwR, e1, e2, e3, e4w, e78⟩, ⟨e30, e19, hdn, hdcap, hnc, hc58, hcc, hc4, jrbp4⟩, ⟨hsh,
      hsh8, heOff, hgenle, h13⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hx34 hgi hcs hbx h21 h22 h17 h12 hik htgk hbp hrcx hsp h14 h15 hdf hm6 hn28 ht30 hv10 hv26 hfit hixl htsl hosl
    hvsl hskl hf0 hf1 hf2 hf3 hf4 hf32 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hole hf30 hf31 hgile hopl hoo hAw
    hDw hBw hS hlg31 htOff hTw a4 htsm hTwR e1 e2 e3 e4w e78 e30 e19 hdn hdcap hnc hc58 hcc hc4 jrbp4 hsh hsh8 heOff
    hgenle h13
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame
    (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (ConLecheX86.Prove.Store.pointsToWords32 x.o.ob im.cs))
    (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E1 () with
    | ⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨htgk, hbp, hrcx, hsp, h14, h15, hdf, hm6, hn28⟩,
              ⟨ht30, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hf0, hf1, hf2, hf3, hf4, hf32, hf5, hf10,
              hf11⟩, ⟨hf12, hf13, hf14, hf15, hf16, hf78, hole, hf30, hf31⟩, ⟨hgile, hopl, hoo, hAw, hDw, hBw, hS,
              hlg31, htOff⟩, ⟨hTw, a4, htsm, hTwR, e1, e2, e3, e4w, e78⟩, ⟨e30, e19, hdn, hdcap, hnc, hc58, hcc, hc4,
              jrbp4⟩, ⟨hsh, hsh8, heOff, hgenle, h13⟩⟩ => ?_
  simp (disch := omega) only [rds_getD_set_neK]
  rw [jrbp4, e2]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (x.d.db ↦₆₄* x.d.dw)) (by xent) (fun F0 hF0 => ?_)
  xstep 1
  all_goals subst hF0
  rw [hsh8]
  obtain ⟨hcc2, hxse⟩ := rds_xsK x hmle hcb hkM
  have hce : x.o.cells.getD kk 0#32 = im.cs.getD kk 0#32 := by rw [hcs]
  have hrecc : RecAt x.d.dw x.d.bw x.d.top (im.cs.getD kk 0#32).toNat (xsOf x)[kk]! := by
    rw [hxse, ← hce]; exact hds.recs _ hcc2
  have htagv : (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64).toNat % 256
      = declTag (xsOf x)[kk]! := DeclAt.tag hrecc
  have hdecd : (x.st.decD (xsOf x)[kk]!).isSome := by
    refine hneeds.dec _ ?_
    rw [hxse]
    exact List.getElem_mem _
  have hwe : WalkEq x kk ∅ #[] (rootsH (xsOf x)[kk]!) :=
    ⟨usedH_eq x.st (xsOf x)[kk]!, roots_dec hdecd⟩
  have hrootsB : (rootsH (xsOf x)[kk]!).length ≤ 2 ^ 31 := rds_roots_boundK hrecc ht30
  have hgltM : genOf x.o.m og.tg < x.o.m := by
    have h1 := genOf_le x.o.m (og.tg.insert kk (opI x og.o))
    rw [genOf_insert hkM htgk] at h1
    omega
  have hgm : genOf x.o.m og.tg + 1 < 2 ^ 32 := by omega
  have hoi32 : opI x og.o + 1 < 2 ^ 32 := by omega
  have htsv : im.ts.set kk (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64))
      = im.ts.set kk (BitVec.ofNat 32 (opI x og.o + 1)) := by
    rw [hbx, rds_tvalK _ (by omega)]
  obtain ⟨hagA, h19A, h20A, h23A⟩ := rds_headK (x := x) (og := og) hfwlen e19 e30 (by omega) _ rfl
  have hfwAlen : (((im.fw.set 20 (im.fw.getD 20 0#64 |||
      1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63))).set 19
      (im.fw.getD 19 0#64 + 1#64)).set 23 0#64).length = 79 := by
    simp only [List.length_set]; exact hfwlen
  have hcc32 : 32 * (im.cs.getD kk 0#32).toNat + 16 < 2 ^ 64 := by
    have := (im.cs.getD kk 0#32).isLt
    omega
  have E2 := fun (_ : Unit) => (⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨hkM, htgk, hbp, hrcx, hsp, h14, h15,
      hdf, hm6⟩, ⟨hmn, hn28, ht30, hmle, hv10, hv26, hfit, hixl, htsl⟩, ⟨hosl, hvsl, hskl, hcsl, hf0, hf1, hf2, hf3,
      hf4⟩, ⟨hf32, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16⟩, ⟨hf78, hole, hf30, hf31, hgile, hopl, hoo, hAw,
      hOw⟩, ⟨hBw, hS, hlg31, htOff, hTw, hkk64, a4, htsm, hcsm⟩, ⟨hTwR, e1, e2, e3, e4w, e78, e30, e19, jrbp⟩, ⟨jrbp4,
      hsh8, heOff, hgenle, h13, hxse, hce, htagv, hrootsB⟩, ⟨hgltM, hgm, hoi32, htsv, h19A, h20A, h23A, hfwAlen⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hx34 hgi hcs hbx h21 h22 h17 h12 hik hkM htgk hbp hrcx hsp h14 h15 hdf hm6 hmn hn28 ht30 hmle hv10 hv26 hfit
    hixl htsl hosl hvsl hskl hcsl hf0 hf1 hf2 hf3 hf4 hf32 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hole hf30 hf31
    hgile hopl hoo hAw hOw hBw hS hlg31 htOff hTw hkk64 a4 htsm hcsm hTwR e1 e2 e3 e4w e78 e30 e19 jrbp jrbp4 hsh8
    heOff hgenle h13 hxse hce htagv hrootsB hgltM hgm hoi32 htsv h19A h20A h23A hfwAlen
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (x.d.db ↦₆₄* x.d.dw)) (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E2 () with
    | ⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨hkM, htgk, hbp, hrcx, hsp, h14, h15, hdf, hm6⟩,
              ⟨hmn, hn28, ht30, hmle, hv10, hv26, hfit, hixl, htsl⟩, ⟨hosl, hvsl, hskl, hcsl, hf0, hf1, hf2, hf3,
              hf4⟩, ⟨hf32, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16⟩, ⟨hf78, hole, hf30, hf31, hgile, hopl, hoo,
              hAw, hOw⟩, ⟨hBw, hS, hlg31, htOff, hTw, hkk64, a4, htsm, hcsm⟩, ⟨hTwR, e1, e2, e3, e4w, e78, e30, e19,
              jrbp⟩, ⟨jrbp4, hsh8, heOff, hgenle, h13, hxse, hce, htagv, hrootsB⟩, ⟨hgltM, hgm, hoi32, htsv, h19A,
              h20A, h23A, hfwAlen⟩⟩ => ?_
  ·
    have hc5 : BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) = 5#32 := by assumption
    have ht5 : declTag (xsOf x)[kk]! = 5 := by rw [← htagv]; exact rds_tag_eqK (by omega) hc5
    generalize hfwA : ((im.fw.set 20 (im.fw.getD 20 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63))).set 19
        (im.fw.getD 19 0#64 + 1#64)).set 23 0#64 = fwA
    rw [hfwA] at hagA h19A h20A h23A hfwAlen
    xcut (.root g ⟨fwA.set 24 0#64, im.ixs, im.ts.set kk (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)), im.os, im.vs, im.sk, im.cs⟩ og ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩)
    · exact rds_root_preK hcom hfix hgeo hlen hh2t hopat hgi htg hvis hcs hstk h21 h22 h17 hds0 hgoal
        hik hkM htgk hopl htsm hgm hoi32 (rds_Ag_setK hagA _ (by omega)) htsv
        (by rw [rds_getD_set_neK _ _ (by omega)]; exact h19A)
        (by rw [rds_getD_set_neK _ _ (by omega)]; exact h20A)
        (by rw [rds_getD_set_neK _ _ (by omega)]; exact h23A)
        (Or.inl ⟨rds_getD_set_eqK _ _ (by rw [hfwAlen]; omega), rds_quotK ht5⟩) hwe h12 h13 hbx hbp
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      rw [← hrcx]
      xnormt
      xsep hm
    · rw [rds_dsCurK x og ds0 kk _]
      exact rds_measK _ _ _ _ _ (by omega)
        (rds_walkM_ltK g ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩ hv26 rfl rfl hrootsB)
  ·
    have hc1 : BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) = 1#32 := by assumption
    have ht1 : declTag (xsOf x)[kk]! = 1 := by rw [← htagv]; exact rds_tag_eqK (by omega) hc1
    have hlen1 : (rootsH (xsOf x)[kk]!).length = 1 := rds_len1K ht1
    generalize hfwA : ((im.fw.set 20 (im.fw.getD 20 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63))).set 19
        (im.fw.getD 19 0#64 + 1#64)).set 23 0#64 = fwA
    rw [hfwA] at hagA h19A h20A h23A hfwAlen
    xcut (.root g ⟨((fwA.set 24 1#64).set 25 (x.d.db + BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5 + 16#64)).set 26 1#64, im.ixs, im.ts.set kk (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)), im.os, im.vs, im.sk, im.cs⟩ og ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩)
    · refine rds_root_preK hcom hfix hgeo hlen hh2t hopat hgi htg hvis hcs hstk h21 h22 h17 hds0 hgoal
        hik hkM htgk hopl htsm hgm hoi32 (rds_Ag_setK (rds_Ag_setK
          (rds_Ag_setK hagA _ (by omega)) _ (by omega)) _ (by omega)) htsv ?_ ?_ ?_ ?_
        hwe h12 h13 hbx hbp
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h19A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h20A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h23A
      · refine rds_flat_rootStK (by rw [hce]) ?_ (by omega) (by rw [hce]; omega) ?_ ?_
          (rds_flat_u32K hrecc (Or.inl ht1) (rds_ax32K hok.wf hrecc hwe.2))
        · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega)]
          exact rds_getD_set_eqK _ _ (by rw [hfwAlen]; omega)
        · rw [rds_getD_set_neK _ _ (by omega)]
          rw [rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega), hce]
        · rw [hlen1]
          exact rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega)
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      rw [← hrcx]
      xnormt
      xsep hm
    · rw [rds_dsCurK x og ds0 kk _]
      exact rds_measK _ _ _ _ _ (by omega)
        (rds_walkM_ltK g ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩ hv26 rfl rfl hrootsB)
  ·
    have hn5 : (BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) == 5#32) = false := by assumption
    have hn6 : (BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) == 6#32) = false := by assumption
    have hn1 : (BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) == 1#32) = false := by assumption
    have ht234 : declTag (xsOf x)[kk]! = 2 ∨ declTag (xsOf x)[kk]! = 3 ∨ declTag (xsOf x)[kk]! = 4 := by
      have e5 := rds_tag_neK (n := 5) (by omega) hn5
      have e6 := rds_tag_neK (n := 6) (by omega) hn6
      have e1 := rds_tag_neK (n := 1) (by omega) hn1
      rw [htagv] at e5 e6 e1
      rcases rds_tag_rangeK (xsOf x)[kk]! with h | h | h | h | h | h <;> omega
    have hlen2 : (rootsH (xsOf x)[kk]!).length = 2 := rds_len2K ht234
    generalize hfwA : ((im.fw.set 20 (im.fw.getD 20 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63))).set 19
        (im.fw.getD 19 0#64 + 1#64)).set 23 0#64 = fwA
    rw [hfwA] at hagA h19A h20A h23A hfwAlen
    xcut (.root g ⟨((fwA.set 24 1#64).set 25 (x.d.db + BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5 + 16#64)).set 26 2#64, im.ixs, im.ts.set kk (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)), im.os, im.vs, im.sk, im.cs⟩ og ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩)
    · refine rds_root_preK hcom hfix hgeo hlen hh2t hopat hgi htg hvis hcs hstk h21 h22 h17 hds0 hgoal
        hik hkM htgk hopl htsm hgm hoi32 (rds_Ag_setK (rds_Ag_setK
          (rds_Ag_setK hagA _ (by omega)) _ (by omega)) _ (by omega))
        htsv ?_ ?_ ?_ ?_ hwe h12 h13 hbx hbp
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h19A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h20A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega)]
        exact h23A
      · refine rds_flat_rootStK (by rw [hce]) ?_ (by omega) (by rw [hce]; omega) ?_ ?_
          (rds_flat_u32K hrecc (Or.inr ht234) (fun h => absurd h (by omega)))
        · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega)]
          exact rds_getD_set_eqK _ _ (by rw [hfwAlen]; omega)
        · rw [rds_getD_set_neK _ _ (by omega)]
          rw [rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega), hce]
        · rw [hlen2]
          exact rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega)
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      rw [← hrcx]
      xnormt
      xsep hm
    · rw [rds_dsCurK x og ds0 kk _]
      exact rds_measK _ _ _ _ _ (by omega)
        (rds_walkM_ltK g ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩ hv26 rfl rfl hrootsB)
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    have hc6 : BitVec.setWidth 32 (BitVec.setWidth 8
        (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat) 0#64)) = 6#32 := by assumption
    have ht6 : declTag (xsOf x)[kk]! = 6 := by rw [← htagv]; exact rds_tag_eqK (by omega) hc6
    obtain ⟨blk, nP, hrr⟩ : ∃ blk nP, (xsOf x)[kk]! = .indDecl blk nP := by
      cases hr : (xsOf x)[kk]! with
      | indDecl blk nP => exact ⟨blk, nP, rfl⟩
      | _ => rw [hr] at ht6; exact absurd ht6 (by simp [declTag])
    rw [hrr] at hrecc
    obtain ⟨-, -, hblk, -⟩ := hrecc
    obtain ⟨nT, nC, nR, hnT, hnC, hnR, hblen, hhdr, hkind, hwords, hmem⟩ := hblk
    have hidx3 : (x.d.db + BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5 + 24#64 - x.d.db).toNat / 8
        = 4 * (im.cs.getD kk 0#32).toNat + 3 := rds_off3K _ _ (by omega)
    have hidx3' : (BitVec.setWidth 64 (im.cs.getD kk 0#32) <<< 5 + 24#64).toNat / 8
        = 4 * (im.cs.getD kk 0#32).toNat + 3 := by
      have h := hidx3; rwa [X86WP.Heap.add_add_sub_self] at h
    have hblen2 : x.d.bw.length = x.d.bcap := hds.blen
    have htle : x.d.top ≤ x.d.bcap := hds.tle
    have hq : (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64).toNat < x.d.bw.length := by
      omega
    simp (disch := omega) only [rds_getD_set_neK]
    simp only [hidx3', e3]
    have hw3b : 8 * (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64).toNat + 8 < 2 ^ 64 := by
      have := hds.bcap32
      omega
    have E3 := fun (_ : Unit) => (⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨hkM, htgk, hbp, hrcx, hsp, h14,
        h15, hdf, hm6⟩, ⟨hmn, hn28, ht30, hmle, hv10, hv26, hfit, hixl, htsl⟩, ⟨hosl, hvsl, hskl, hcsl, hf0, hf1, hf2,
        hf3, hf4⟩, ⟨hf32, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16⟩, ⟨hf78, hole, hf30, hf31, hgile, hopl, hoo,
        hAw, hOw⟩, ⟨hDw, hS, hlg31, htOff, hTw, hkk64, a4, htsm, hcsm⟩, ⟨hTwR, e1, e2, e3, e4w, e78, e30, e19, hdn⟩,
        ⟨hdcap, hnc, hc58, hcc, hc4, jrbp, jrbp4, hsh, hsh8⟩, ⟨heOff, hgenle, h13, hxse, hce, htagv, hrootsB, hgltM,
        hgm⟩, ⟨hoi32, htsv, h19A, h20A, h23A, hfwAlen, hcc32, hc6, ht6⟩, ⟨hrr, hnT, hnC, hnR, hblen, hhdr, hidx3,
        hidx3', hblen2, htle⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hx34 hgi hcs hbx h21 h22 h17 h12 hik hkM htgk hbp hrcx hsp h14 h15 hdf hm6 hmn hn28 ht30 hmle hv10 hv26 hfit
      hixl htsl hosl hvsl hskl hcsl hf0 hf1 hf2 hf3 hf4 hf32 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hole hf30
      hf31 hgile hopl hoo hAw hOw hDw hS hlg31 htOff hTw hkk64 a4 htsm hcsm hTwR e1 e2 e3 e4w e78 e30 e19 hdn hdcap
      hnc hc58 hcc hc4 jrbp jrbp4 hsh hsh8 heOff hgenle h13 hxse hce htagv hrootsB hgltM hgm hoi32 htsv h19A h20A h23A
      hfwAlen hcc32 hc6 ht6 hrr hnT hnC hnR hblen hhdr hidx3 hidx3' hblen2 htle
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (x.d.bb ↦₆₄* x.d.bw)) (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E3 () with
      | ⟨⟨hx34, hgi, hcs, hbx, h21, h22, h17, h12, hik⟩, ⟨hkM, htgk, hbp, hrcx, hsp, h14, h15, hdf, hm6⟩,
                ⟨hmn, hn28, ht30, hmle, hv10, hv26, hfit, hixl, htsl⟩, ⟨hosl, hvsl, hskl, hcsl, hf0, hf1, hf2, hf3,
                hf4⟩, ⟨hf32, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16⟩, ⟨hf78, hole, hf30, hf31, hgile, hopl,
                hoo, hAw, hOw⟩, ⟨hDw, hS, hlg31, htOff, hTw, hkk64, a4, htsm, hcsm⟩, ⟨hTwR, e1, e2, e3, e4w, e78, e30,
                e19, hdn⟩, ⟨hdcap, hnc, hc58, hcc, hc4, jrbp, jrbp4, hsh, hsh8⟩, ⟨heOff, hgenle, h13, hxse, hce,
                htagv, hrootsB, hgltM, hgm⟩, ⟨hoi32, htsv, h19A, h20A, h23A, hfwAlen, hcc32, hc6, ht6⟩, ⟨hrr, hnT,
                hnC, hnR, hblen, hhdr, hidx3, hidx3', hblen2, htle⟩⟩ => ?_
    generalize hfwA : ((im.fw.set 20 (im.fw.getD 20 0#64 |||
        1#64 <<< ((BitVec.extractLsb' 0 8 (im.fw.getD 30 0#64)).toNat &&& 63))).set 19
        (im.fw.getD 19 0#64 + 1#64)).set 23 0#64 = fwA
    rw [hfwA] at hagA h19A h20A h23A hfwAlen
    xcut (.root g ⟨(((((fwA.set 24 0#64).set 29 (im.fw.getD 4 0#64 - x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64 - 1#64)).set 26 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD ((x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64 * 8#64).toNat / 8) 0#64 >>> 32))) + (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD ((x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64 * 8#64).toNat / 8) 0#64 >>> 16))) + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD ((x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64 * 8#64).toNat / 8) 0#64)))))).set 25 (x.d.bb + x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64 * 8#64 + 8#64)).set 27 0#64).set 24 2#64, im.ixs, im.ts.set kk (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)), im.os, im.vs, im.sk, im.cs⟩ og ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩)
    · refine rds_root_preK hcom hfix hgeo hlen hh2t hopat hgi htg hvis hcs hstk h21 h22 h17 hds0 hgoal
        hik hkM htgk hopl htsm hgm hoi32 (rds_Ag_setK (rds_Ag_setK (rds_Ag_setK (rds_Ag_setK (rds_Ag_setK
          (rds_Ag_setK hagA _ (by omega)) _ (by omega)) _ (by omega)) _ (by omega)) _ (by omega)) _
          (by omega)) htsv ?_ ?_ ?_ ?_ hwe h12 h13 hbx hbp
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega)]
        exact h19A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega)]
        exact h20A
      · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
          rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega)]
        exact h23A
      · refine Or.inr (Or.inr ⟨?_, (x.d.dw.getD (4 * (im.cs.getD kk 0#32).toNat + 3) 0#64).toNat + 1,
          blk, by omega, ?_, ?_, hmem, ?_, Or.inl ⟨?_, ?_⟩⟩)
        · exact rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega)
        · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
            rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega)]
          exact rds_q8K _ _ hw3b
        · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
            rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
            rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega), e4w]
          exact rds_topsubK _ _ (by omega) (by omega)
        · rw [rds_getD_set_neK _ _ (by omega), rds_getD_set_neK _ _ (by omega),
            rds_getD_set_neK _ _ (by omega),
            rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega), hblen,
            rds_bidxK _ (by omega)]
          exact rds_hdrK _ nT nC nR hnT hnC hnR hhdr
        · rw [rds_getD_set_neK _ _ (by omega)]
          exact rds_getD_set_eqK _ _ (by simp only [List.length_set]; rw [hfwAlen]; omega)
        · rw [hrr, rootsH_ind]
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      rw [← hrcx]
      xnormt
      xsep hm
    · rw [rds_dsCurK x og ds0 kk _]
      exact rds_measK _ _ _ _ _ (by omega)
        (rds_walkM_ltK g ⟨ds0, kk, ∅, #[], [], rootsH (xsOf x)[kk]!, 0⟩ hv26 rfl rfl hrootsB)

end ConLecheX86.F2.Prove.F10.HoistC16
