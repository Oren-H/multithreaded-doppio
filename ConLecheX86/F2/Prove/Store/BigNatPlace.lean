import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.BigPlace

/-- The unit of limb 0 of the big number's chunk made next. -/
def limb0 (img : StoreImg2) : Nat := img.top + img.top % 2 + 10

/-- `movq 72(%r14), %rax; addq $11, %rax; andq $-2, %rax` of `nat_big`. -/
theorem place_l {top : Nat} (h : top < 2 ^ 62) :
    (BitVec.ofNat 64 top + 11#64 &&& 18446744073709551614#64) = BitVec.ofNat 64 (top + top % 2 + 10) := by
  have e : BitVec.ofNat 64 top + 11#64 = BitVec.ofNat 64 (top + 10) + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e, ConLecheX86.F2.Prove.Store.GenChunkMk.place_code (by omega)]
  congr 1; omega

/-- `nat_big`'s address is `leaq 40(%r8), %r10` of `st_mk_bignat`. -/
theorem place_eq (B : BitVec 64) (p : Nat) :
    B + BitVec.ofNat 64 (p + 10) * 4#64 = B + BitVec.ofNat 64 p * 4#64 + 40#64 := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- The room test of `nat_big`: the `C` words from the place on are inside the arena. -/
theorem room_l {lim p C : Nat} (hp : p < 2 ^ 34) (hl : lim ≤ 2 ^ 32) (hC : C < 2 ^ 53)
    (h : (BitVec.ofNat 64 lim).ult (BitVec.ofNat 64 p + BitVec.ofNat 64 C * 2#64) = false) : p + 2 * C ≤ lim := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  omega

/-- A read-only word and an owned word stand at different addresses. -/
theorem rd_wr_ne {m : Mem 64} {a b v u : BitVec 64} {R : SepProp}
    (h : m ⊨ (a ↦₆₄ᵣ v) ∗ (b ↦₆₄ u) ∗ R) : a ≠ b := by
  rintro rfl
  obtain ⟨H, hH, -⟩ := h
  obtain ⟨h1, h2, hd, -, h1h, h2h⟩ := hH
  obtain ⟨g1, g2, -, rfl, hg1, -⟩ := h2h
  obtain ⟨p1, p2, -, rfl, hp1, -⟩ := h1h
  obtain ⟨q1, q2, -, rfl, hq1, -⟩ := hg1
  have e1 : p1 = Heap.singletonRO (a + 0#64) (v.extractLsb' 0 8) := hp1
  have e2 : q1 = Heap.singleton (a + 0#64) (u.extractLsb' 0 8) := hq1
  have := hd.1 (a + 0#64)
  subst e1; subst e2
  simp [Heap.union, Heap.singletonRO, Heap.singleton, Heap.CellDisjoint] at this

/-- Read-only limbs outside the arena do not start at a unit of the arena. -/
theorem limbs_ne_unit {m : Mem 64} {a B : BitVec 64} {ls : List (BitVec 64)} {us : List (BitVec 32)} {R : SepProp}
    {j : Nat} (h : m ⊨ (a ↦₆₄ᵣ* ls) ∗ (X86WP.Heap.pointsToWords32 B us) ∗ R) (hl : ls ≠ []) (hj : j + 1 < us.length) :
    a ≠ B + BitVec.ofNat 64 (4 * j) := by
  obtain ⟨v, vs, rfl⟩ : ∃ v vs, ls = v :: vs := by
    cases ls with
    | nil => exact absurd rfl hl
    | cons v vs => exact ⟨v, vs, rfl⟩
  rw [WordsU.words32_pair B us j hj, pointsToWords64RO_cons] at h
  simp only [sepConj_assoc] at h
  rw [sepConj_left_comm ((a + 8#64) ↦₆₄ᵣ* vs)] at h
  exact rd_wr_ne h

theorem imgs_us [XHost] {st : Store} {img : StoreImg2} {g : GenImg} (h : GenImgsOK2 st img g) {us1 : List (BitVec 32)}
    (hlen : us1.length = img.us.length) (hag : ∀ j, j < img.top → us1.getD j 0 = img.us.getD j 0) :
    GenImgsOK2 st { img with us := us1 } g :=
  ⟨by
    have hp : ∀ top : Nat, placeU top (.e (.app 0 0)) = top := fun _ => rfl
    exact ConLecheX86.F2.Prove.Store.GenChunkMk.StoreImgOK2.pad (.e (.app 0 0)) h.1 us1 hlen hag
      (by rw [hp]; exact h.1.wf2.top_le) (fun hlt => absurd hlt (by rw [hp]; exact Nat.lt_irrefl _)), h.2.1,
    ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree h.1.wf2 h.2.2
      (fun j hj => hag j (by rw [h.1.top]; exact hj))⟩

/-- A maker's post over the image with other units from the top on is its post over the image before. -/
theorem post_us {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat} {p : Nat}
    {t s : MachineData} {us1 : List (BitVec 32)} (hlen : us1.length = img.us.length)
    (hag : ∀ j, j < img.top → us1.getD j 0 = img.us.getD j 0) :
    GenMadePost2 m { img with us := us1 } g fw p t s ⊢ GenMadePost2 m img g fw p t s := by
  unfold GenMadePost2
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
  intro H hH
  obtain ⟨h1, h2, hd, hu, ⟨he, hf⟩, h2h⟩ := hH
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hf
  exact ⟨st', img', g', h1, h2, hd, hu, ⟨he, a1, a2, a3, a4,
    ⟨a5.len.trans hlen, fun j hj => (a5.old j hj).trans (hag j hj), a5.top, a5.tabs, a5.keep⟩, a6, a7, a8, a9⟩, h2h⟩

open ConLecheX86.F2.Prove.Store.GenChunkMk (set64 bnUs bnBase bnUs_zero bnUs_succ u64At_set64_ne)

/-- Writing the word that stands there changes nothing. -/
theorem set64_same (us : List (BitVec 32)) (j : Nat) (hj : j + 1 < us.length) : set64 us j (u64At us j) = us := by
  have h0 : j < us.length := by omega
  unfold set64
  rw [WordsU.u64At_lo, WordsU.u64At_hi]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getD_eq_getElem?_getD]
    by_cases e1 : j + 1 = i
    · subst e1; simp [List.getElem?_eq_getElem hj]
    · by_cases e0 : j = i
      · subst e0; simp [List.getElem?_eq_getElem h0]
      · simp [e1, e0]

/-- The five header words and the pad leave the words from the limbs' place on. -/
theorem bnBase_above (us : List (BitVec 32)) {c0 c j k : Nat} (hd : BitVec 64) (hc : c0 ≤ c) (hj : c + 10 ≤ j) :
    u64At (bnBase us c0 c hd k) j = u64At us j := by
  unfold bnBase
  rw [u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega),
    u64At_set64_ne _ _ (by omega), u64At_set64_ne _ _ (by omega)]
  unfold u64At
  rw [X86WP.Heap.getD_set_ne us _ _ (by omega), X86WP.Heap.getD_set_ne us _ _ (by omega)]

/-- **With the limbs in their place, nothing is left to copy.** -/
theorem bnUs_place (us : List (BitVec 32)) {c0 c : Nat} (hd : BitVec 64) (ls : List (BitVec 64)) (hc : c0 ≤ c)
    (hlen : c + 10 + 2 * ls.length ≤ us.length)
    (hls : ∀ j, j < ls.length → u64At us (c + 10 + 2 * j) = ls.getD j 0#64) :
    ∀ i, i ≤ ls.length → bnUs us c0 c hd ls i = bnUs us c0 c hd ls 0
  | 0, _ => rfl
  | i + 1, hi => by
    have hl0 := ConLecheX86.F2.Prove.Store.GenChunkMk.bnUs_length us c0 c hd ls 0
    rw [bnUs_succ, bnUs_place us hd ls hc hlen hls i (by omega), ← hls i (by omega)]
    have e : u64At us (c + 10 + 2 * i) = u64At (bnUs us c0 c hd ls 0) (c + 10 + 2 * i) := by
      rw [bnUs_zero, bnBase_above us hd hc (by omega)]
    rw [e]
    exact set64_same _ _ (by omega)

end ConLecheX86.F2.Prove.Store.BigPlace

namespace ConLecheX86.F2.Prove.Store.MkBigNat

open ConLecheX86.F2.Prove.Store.BigPlace

variable [XHost]

/-- The limbs' own cells: the caller's when they stand outside the arena, none when they stand in their place. -/
def limCell (p : Bool) (a : BitVec 64) (ls : List (BitVec 64)) : SepProp :=
  match p with
  | false => a ↦₆₄ᵣ* ls
  | true => emp

/-- The limbs stand in their place: the address, the room, the arena's words from there on. -/
def InPlace (img : StoreImg2) (ls : List (BitVec 64)) (B a : BitVec 64) : Prop :=
  a = B + BitVec.ofNat 64 (limb0 img) * 4#64 ∧ limb0 img + 2 * ls.length ≤ img.limit ∧
    ∀ j, j < ls.length → u64At img.us (limb0 img + 2 * j) = ls.getD j 0#64

/-- **The contract of `st_mk_bignat`, for limbs outside the arena (`p = false`: `mkBigNatC`) and for limbs in their place
(`p = true`)**. The value, the post and the ends are the same. -/
def mkBigNatGC (p : Bool) : Contract Args where
  pre x t := ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
    LitCell t.regs.r14.toBitVec x.lr) ∗ limCell p t.regs.rdi.toBitVec x.ls
  args x t := (GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ t.regs.rsi.toBitVec.toNat = x.ls.length) ∧
    (p = true → InPlace x.img x.ls t.regs.r15.toBitVec t.regs.rdi.toBitVec)
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    (p = false → RdOK t.regs.rdi.toBitVec (8 * x.ls.length))
  post x t s := (GenMadePost2 (x.st.mkNatLitC2 (limbVal x.ls)) x.img x.g [2]
      (placeU x.img.top (.e (.natLit (limbVal x.ls)))) t s ∗ LitCell t.regs.r14.toBitVec x.lr) ∗
    limCell p t.regs.rdi.toBitVec x.ls
  ends _ t a s := MakerEnds t a s

/-- `mkBigNatC` is the family at `p = false`. -/
theorem meets_of_gc {d : Nat} {e : Int64} (h : (mkBigNatGC false).Meets d e) : mkBigNatC.Meets d e :=
  fun x R ra t hc ha hac hs =>
    h x R ra t hc ⟨ha, fun h => Bool.noConfusion h⟩ ⟨hac.1, hac.2.1, fun _ => hac.2.2⟩ hs

/-- The contract for limbs in their place, without the empty cells. -/
theorem gc_true_pre (x : Args) (t : MachineData) : (mkBigNatGC true).pre x t =
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
      LitCell t.regs.r14.toBitVec x.lr) := by
  show _ ∗ emp = _
  rw [sepConj_emp]

theorem gc_true_post (x : Args) (t s : MachineData) : (mkBigNatGC true).post x t s =
    (GenMadePost2 (x.st.mkNatLitC2 (limbVal x.ls)) x.img x.g [2]
      (placeU x.img.top (.e (.natLit (limbVal x.ls)))) t s ∗ LitCell t.regs.r14.toBitVec x.lr) := by
  show _ ∗ emp = _
  rw [sepConj_emp]

end ConLecheX86.F2.Prove.Store.MkBigNat
