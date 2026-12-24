import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Hand.Kept.FrLpu
import ConLecheX86.Hand.Prove.Lpu.TopSpec
import ConLecheX86.Hand.Prove.Lpu2.TopSpec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Lp (DictOK LpInvU)
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off c2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Lp (LpInv2)
open ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.Hand.Compose.LpuKept

/-! ## 1. The tenant's cells as the contract's region -/

/-- The upper half of the tenant's count word: the code reads and writes only its lower half. -/
def hiCell (S : BitVec 64) (v : BitVec 32) : SepProp := (S + BitVec.ofNat 64 (FrLpu.cntOff + 4)) ↦₃₂ v

theorem rOff_dict (S : BitVec 64) : S + rOff = S + BitVec.ofNat 64 FrLpu.dictOff := rfl

theorem rOff_cnt (S : BitVec 64) : S + rOff + 256#64 = S + BitVec.ofNat 64 FrLpu.cntOff := by
  rw [BitVec.add_assoc]; rfl

theorem rOff_tbl (S : BitVec 64) : S + rOff + tOff = S + BitVec.ofNat 64 FrLpu.tblOff := by
  rw [BitVec.add_assoc]; rfl

theorem cnt_hi (S : BitVec 64) : S + BitVec.ofNat 64 FrLpu.cntOff + 4#64 = S + BitVec.ofNat 64 (FrLpu.cntOff + 4) := by
  rw [BitVec.add_assoc]; rfl

/-- The lower half of the count word is the dictionary's length. -/
theorem lo_count (f : FrLpu.Img) : f.cw.extractLsb' 0 32 = BitVec.ofNat 32 (FrLpu.dict f).length := by
  rw [FrLpu.dict_length]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, FrLpu.count, Nat.mod_mod]

/-- The upper half of the tenant's second count word: the code reads and writes only its lower half. -/
def hi2Cell (S : BitVec 64) (v : BitVec 32) : SepProp := (S + BitVec.ofNat 64 (FrLpu.cnt2Off + 4)) ↦₃₂ v

theorem rOff_dict2 (S : BitVec 64) : S + rOff + d2Off = S + BitVec.ofNat 64 FrLpu.dict2Off := by
  rw [BitVec.add_assoc]; rfl

theorem rOff_cnt2 (S : BitVec 64) : S + rOff + c2Off = S + BitVec.ofNat 64 FrLpu.cnt2Off := by
  rw [BitVec.add_assoc]; rfl

theorem rOff_tbl2 (S : BitVec 64) : S + rOff + sOff = S + BitVec.ofNat 64 FrLpu.tbl2Off := by
  rw [BitVec.add_assoc]; rfl

theorem cnt2_hi (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.cnt2Off + 4#64 = S + BitVec.ofNat 64 (FrLpu.cnt2Off + 4) := by
  rw [BitVec.add_assoc]; rfl

/-- The lower half of the second count word is the second dictionary's length. -/
theorem lo_count2 (f : FrLpu.Img) : f.cw2.extractLsb' 0 32 = BitVec.ofNat 32 (FrLpu.dict2 f).length := by
  rw [FrLpu.dict2_length]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat, FrLpu.count2, FrLpu.count2W,
    Nat.mod_mod]

/-- The first tier's cells are the contract's first region with the count word's upper half beside. -/
theorem cells1_split (S : BitVec 64) (f : FrLpu.Img) :
    FrLpu.cells1 S f = (RCells (S + rOff) (FrLpu.dict f) f.dw f.ws ∗ hiCell S (f.cw.extractLsb' 32 32)) := by
  unfold FrLpu.cells1 RCells hiCell
  rw [rOff_cnt, rOff_tbl, rOff_dict, pointsTo64_halves, cnt_hi, lo_count]
  ac_rfl

/-- The second tier's cells are the contract's second region with the second count word's upper half beside. -/
theorem cells2_split (S : BitVec 64) (f : FrLpu.Img) :
    FrLpu.cells2 S f = (R2Cells (S + rOff) (FrLpu.dict2 f) f.dw2 f.ws2 ∗ hi2Cell S (f.cw2.extractLsb' 32 32)) := by
  unfold FrLpu.cells2 R2Cells hi2Cell
  rw [rOff_cnt2, rOff_tbl2, rOff_dict2, pointsTo64_halves, cnt2_hi, lo_count2]
  ac_rfl

/-- **The tenant's cells are the contract's two regions with the count words' upper halves beside.** -/
theorem cells_split (S : BitVec 64) (f : FrLpu.Img) :
    FrLpu.cells S f = ((RCells (S + rOff) (FrLpu.dict f) f.dw f.ws ∗ hiCell S (f.cw.extractLsb' 32 32)) ∗
      (R2Cells (S + rOff) (FrLpu.dict2 f) f.dw2 f.ws2 ∗ hi2Cell S (f.cw2.extractLsb' 32 32))) := by
  rw [FrLpu.cells_tiers, cells1_split, cells2_split]

/-- The count word of a dictionary of `n` names, with the upper half `hi`. -/
def cwOf (hi : BitVec 32) (n : Nat) : BitVec 64 := BitVec.ofNat 64 (hi.toNat * 2 ^ 32 + n)

/-- **The tenant's image after a call** that returns the dictionary `D` (words `dw`) and the table `ws`, the second
dictionary `D2` (words `dw2`) and the side table `ws2`, the count words' upper halves `hi`, `hi2` kept. -/
def imgOf (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (hi : BitVec 32)
    (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (hi2 : BitVec 32) : FrLpu.Img :=
  ⟨dw, cwOf hi D.length, ws, dw2, cwOf hi2 D2.length, ws2⟩

theorem cwOf_toNat (hi : BitVec 32) {n : Nat} (hn : n < 2 ^ 32) : (cwOf hi n).toNat = hi.toNat * 2 ^ 32 + n := by
  have := hi.isLt
  simp only [cwOf, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  lia

theorem lo_cwOf (hi : BitVec 32) {n : Nat} (hn : n < 2 ^ 32) : (cwOf hi n).toNat % 2 ^ 32 = n := by
  rw [cwOf_toNat hi hn, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]

theorem count_imgOf {D : List Handle} (dw : List (BitVec 32)) (ws : List (BitVec 64)) (hi : BitVec 32)
    {D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} {hi2 : BitVec 32}
    (hD : D.length < 2 ^ 32) : FrLpu.count (imgOf D dw ws hi D2 dw2 ws2 hi2) = D.length := by
  unfold FrLpu.count imgOf
  exact lo_cwOf hi hD

theorem hi_imgOf {D : List Handle} (dw : List (BitVec 32)) (ws : List (BitVec 64)) (hi : BitVec 32)
    {D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} {hi2 : BitVec 32}
    (hD : D.length < 2 ^ 32) : (imgOf D dw ws hi D2 dw2 ws2 hi2).cw.extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_toNat_eq
  have := hi.isLt
  rw [imgOf, BitVec.extractLsb'_toNat, cwOf_toNat hi hD, Nat.shiftRight_eq_div_pow]
  have e : (hi.toNat * 2 ^ 32 + D.length) / 2 ^ 32 = hi.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hD, Nat.zero_add]
  rw [e, Nat.mod_eq_of_lt this]

theorem dict_imgOf {D : List Handle} {dw : List (BitVec 32)} (ws : List (BitVec 64)) (hi : BitVec 32)
    {D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} {hi2 : BitVec 32}
    (hd : DictOK D dw) (hD : D.length < 2 ^ 32) : FrLpu.dict (imgOf D dw ws hi D2 dw2 ws2 hi2) = D := by
  apply List.ext_getElem
  · rw [FrLpu.dict_length, count_imgOf dw ws hi hD]
  · intro j h1 h2
    rw [FrLpu.dict_getElem]
    exact hd.2 j h2

theorem count2_imgOf {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)} {hi : BitVec 32}
    {D2 : List Handle} (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (hi2 : BitVec 32)
    (hD2 : D2.length < 2 ^ 32) : FrLpu.count2 (imgOf D dw ws hi D2 dw2 ws2 hi2) = D2.length := by
  unfold FrLpu.count2 FrLpu.count2W imgOf
  exact lo_cwOf hi2 hD2

theorem hi2_imgOf {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)} {hi : BitVec 32}
    {D2 : List Handle} (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (hi2 : BitVec 32)
    (hD2 : D2.length < 2 ^ 32) : (imgOf D dw ws hi D2 dw2 ws2 hi2).cw2.extractLsb' 32 32 = hi2 := by
  apply BitVec.eq_of_toNat_eq
  have := hi2.isLt
  rw [imgOf, BitVec.extractLsb'_toNat, cwOf_toNat hi2 hD2, Nat.shiftRight_eq_div_pow]
  have e : (hi2.toNat * 2 ^ 32 + D2.length) / 2 ^ 32 = hi2.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hD2, Nat.zero_add]
  rw [e, Nat.mod_eq_of_lt this]

theorem dict2_imgOf {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)} {hi : BitVec 32}
    {D2 : List Handle} {dw2 : List (BitVec 32)} (ws2 : List (BitVec 64)) (hi2 : BitVec 32)
    (hd : DictOK D2 dw2) (hD2 : D2.length < 2 ^ 32) : FrLpu.dict2 (imgOf D dw ws hi D2 dw2 ws2 hi2) = D2 := by
  apply List.ext_getElem
  · rw [FrLpu.dict2_length, count2_imgOf dw2 ws2 hi2 hD2]
  · intro j h1 h2
    rw [FrLpu.dict2_getElem]
    exact hd.2 j h2

/-- **The image's cells are the contract's regions at `D`, `dw`, `ws` and `D2`, `dw2`, `ws2`, with the upper
halves beside.** -/
theorem cells_imgOf (S : BitVec 64) {D : List Handle} {dw : List (BitVec 32)} (ws : List (BitVec 64)) (hi : BitVec 32)
    {D2 : List Handle} {dw2 : List (BitVec 32)} (ws2 : List (BitVec 64)) (hi2 : BitVec 32)
    (hd : DictOK D dw) (hD : D.length < 2 ^ 32) (hd2 : DictOK D2 dw2) (hD2 : D2.length < 2 ^ 32) :
    FrLpu.cells S (imgOf D dw ws hi D2 dw2 ws2 hi2) =
      ((RCells (S + rOff) D dw ws ∗ hiCell S hi) ∗ (R2Cells (S + rOff) D2 dw2 ws2 ∗ hi2Cell S hi2)) := by
  rw [cells_split, dict_imgOf ws hi hd hD, hi_imgOf dw ws hi hD, dict2_imgOf ws2 hi2 hd2 hD2,
    hi2_imgOf dw2 ws2 hi2 hD2]
  rfl

theorem tWords_eq : tWords = FrLpu.tblWords := rfl

theorem length_lt {st : Store} {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)}
    (hR : RInv st D dw ws) : D.length < 2 ^ 32 := by
  have := hR.2.2.length_le
  lia

theorem sWords_eq : sWords = FrLpu.tbl2Words := rfl

theorem length2_lt {st : Store} {D D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)}
    (hR : RInv2 st D D2 dw2 ws2) : D2.length < 2 ^ 32 := by
  have := hR.2.2.length_le
  lia

/-! ## 2. The clause, the place and the access facts -/

/-- **The contract's facts of the region**, from the tenant's clause at a well-formed store. -/
theorem rinv_of_ok {fe : EnvV} {σ : RState} {f : FrLpu.Img} (h : FrLpu.OK fe σ f) (hwf : σ.store.WF) :
    RInv σ.store (FrLpu.dict f) f.dw f.ws :=
  ⟨FrLpu.dictOK f h.dwLen, h.wsLen, h.inv hwf⟩

/-- **The contract's facts of the second region**, from the tenant's clause at a well-formed store. -/
theorem rinv2_of_ok {fe : EnvV} {σ : RState} {f : FrLpu.Img} (h : FrLpu.OK fe σ f) (hwf : σ.store.WF) :
    RInv2 σ.store (FrLpu.dict f) (FrLpu.dict2 f) f.dw2 f.ws2 :=
  ⟨FrLpu.dict2OK f h.dw2Len, h.ws2Len, h.inv2 hwf⟩

/-- **The tenant's clause of the image after a call**, from the contract's facts of the region. -/
theorem ok_imgOf {fe : EnvV} {σ : RState} {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)}
    (hi : BitVec 32) {D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} (hi2 : BitVec 32)
    (hR : RInv σ.store D dw ws) (hR2 : RInv2 σ.store D D2 dw2 ws2) :
    FrLpu.OK fe σ (imgOf D dw ws hi D2 dw2 ws2 hi2) := by
  have hD := length_lt hR
  have hD2 := length2_lt hR2
  have hc2 : FrLpu.count2W (imgOf D dw ws hi D2 dw2 ws2 hi2).cw2 = D2.length := count2_imgOf dw2 ws2 hi2 hD2
  have hd2 : FrLpu.dict2W (imgOf D dw ws hi D2 dw2 ws2 hi2).dw2 (imgOf D dw ws hi D2 dw2 ws2 hi2).cw2 = D2 :=
    dict2_imgOf ws2 hi2 hR2.1 hD2
  refine ⟨hR.1.1, hR.2.1, ?_, fun _ => ?_, hR2.1.1, hR2.2.1, ?_, fun _ => ?_⟩
  · rw [count_imgOf dw ws hi hD]
    exact hR.2.2.length_le
  · rw [dict_imgOf ws hi hR.1 hD]
    exact hR.2.2
  · rw [hc2]
    exact hR2.2.2.length_le
  · rw [dict_imgOf ws hi hR.1 hD, hd2]
    exact hR2.2.2

/-- **The image after a call is in the tenant's place.** -/
theorem same_imgOf {fe : EnvV} {σ : RState} {f : FrLpu.Img} {D : List Handle} {dw : List (BitVec 32)}
    {ws : List (BitVec 64)} (hi : BitVec 32) {D2 : List Handle} {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)}
    (hi2 : BitVec 32) (h : FrLpu.OK fe σ f) (hR : RInv σ.store D dw ws) (hR2 : RInv2 σ.store D D2 dw2 ws2) :
    FrLpu.Same f (imgOf D dw ws hi D2 dw2 ws2 hi2) :=
  ⟨h.dwLen.trans hR.1.1.symm, h.wsLen.trans hR.2.1.symm, h.dw2Len.trans hR2.1.1.symm,
    h.ws2Len.trans hR2.2.1.symm⟩

/-- Two writable runs end to end are one. -/
theorem WrOK.append [XHost] {a : BitVec 64} {n m : Nat} (h1 : WrOK a n) (h2 : WrOK (a + BitVec.ofNat 64 n) m) :
    WrOK a (n + m) := by
  intro j hj
  by_cases hjn : j < n
  · exact h1 j hjn
  · have h := h2 (j - n) (by lia)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have e : ((a.toNat + n % 2 ^ 64) % 2 ^ 64 + (j - n)) % 2 ^ 64 = (a.toNat + j) % 2 ^ 64 := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      lia
    rw [e] at h
    exact h

/-- A shorter run of a writable run is writable. -/
theorem WrOK.mono [XHost] {a : BitVec 64} {n m : Nat} (h : WrOK a n) (hm : m ≤ n) : WrOK a m :=
  fun j hj => h j (by lia)

/-- **The contract's access facts of the region**, from the tenant's access facts and clause. -/
theorem acc_of [XHost] {S : BitVec 64} {fe : EnvV} {σ : RState} {f : FrLpu.Img} (ha : FrLpu.Acc S f)
    (h : FrLpu.OK fe σ f) :
    WrOK (S + rOff) 260 ∧ WrOK (S + rOff + tOff) (8 * tWords) := by
  obtain ⟨h1, h2, h3, -⟩ := ha
  refine ⟨?_, ?_⟩
  · rw [h.1] at h1
    have e : S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 (4 * FrLpu.dictWords) =
        S + BitVec.ofNat 64 FrLpu.cntOff := by
      rw [BitVec.add_assoc]; rfl
    rw [rOff_dict]
    exact WrOK.mono (WrOK.append h1 (by rw [e]; exact h2)) (by decide)
  · rw [rOff_tbl, tWords_eq, ← h.2.1]
    exact h3

/-- **The contract's access facts of the second region**, from the tenant's access facts and clause. -/
theorem acc2_of [XHost] {S : BitVec 64} {fe : EnvV} {σ : RState} {f : FrLpu.Img} (ha : FrLpu.Acc S f)
    (h : FrLpu.OK fe σ f) :
    WrOK (S + rOff + d2Off) 260 ∧ WrOK (S + rOff + sOff) (8 * sWords) := by
  have h1 := ha.dict2
  have h2 := ha.cnt2
  refine ⟨?_, ?_⟩
  · rw [h.dw2Len] at h1
    have e : S + BitVec.ofNat 64 FrLpu.dict2Off + BitVec.ofNat 64 (4 * FrLpu.dict2Words) =
        S + BitVec.ofNat 64 FrLpu.cnt2Off := by
      rw [BitVec.add_assoc]; rfl
    rw [rOff_dict2]
    exact WrOK.mono (WrOK.append h1 (by rw [e]; exact h2)) (by decide)
  · have h3 := ha.tbl2
    rw [rOff_tbl2, sWords_eq, ← h.ws2Len]
    exact h3

/-- **The region does not wrap**, from the tenant's window not wrapping. -/
theorem fit_of {S : BitVec 64} (hS : S.toNat + FrLpu.tblOff + 8 * FrLpu.tblWords ≤ 2 ^ 64) :
    (S + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 := by
  have e1 : (S + rOff).toNat ≤ S.toNat + 276824064 := by
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (by simp)
  have e2 : tOff.toNat = 4194304 := rfl
  have e3 : FrLpu.tblOff = 281018368 := rfl
  have e4 : FrLpu.tblWords = tWords := rfl
  rw [e3, e4] at hS
  rw [e2]
  omega

/-- The region does not wrap, from the tenant's access facts. -/
theorem fit_lpu [XHost] {S : BitVec 64} {f : FrLpu.Img} (ha : FrLpu.Acc S f) :
    (S + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 :=
  fit_of (FrLpu.Acc.fit ha)

/-- **The second region does not wrap**, from the tenant's window not wrapping. -/
theorem fit2_of {S : BitVec 64} (hS : S.toNat + FrLpu.tbl2Off + 8 * FrLpu.tbl2Words ≤ 2 ^ 64) :
    (S + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 := by
  have e1 : (S + rOff).toNat ≤ S.toNat + 276824064 := by
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (by simp)
  have e2 : sOff.toNat = 20971520 := rfl
  have e3 : FrLpu.tbl2Off = 297795584 := rfl
  have e4 : FrLpu.tbl2Words = sWords := rfl
  rw [e3, e4] at hS
  rw [e2]
  omega

/-- The second region does not wrap, from the tenant's access facts. -/
theorem fit2_lpu [XHost] {S : BitVec 64} {f : FrLpu.Img} (ha : FrLpu.Acc S f) :
    (S + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 :=
  fit2_of (FrLpu.Acc.fit2 ha)

/-! ## 3. The kept image after a call of `all_lparams_defined` -/

open ConLecheX86.F2.Prove.View (KeptW irTailW)

/-- **The kept image after the call**: the walk's generation `g` and words `ws`, the table's tenant `f`. -/
def keptU (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrLpu.Img) : KeptW :=
  { k with gen := g, walk := ws, mem := { k.mem with fr := { k.mem.fr with lpu := f } } }

/-- The last atom of the kept cells but the table's tenant: `S_IR_K48`, the memo code's cells, the zero side's mask
word and the other five tenants. -/
def irTailU (S : BitVec 64) (k : KeptW) : SepProp :=
  ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblCells S k.mem ∗ ((S + 640#64) ↦₆₄ k.mem.zmask) ∗ FrLx.cells S k.mem.fr.lx ∗
    FrWsc.cells S k.mem.fr.wsc ∗ FrLlq.cells S k.mem.fr.llq ∗ FrPwm.cells S k.mem.fr.pwm ∗
    FrXs.cells S k.mem.fr.xs ∗ FrCtx.cells S k.mem.fr.ctx ∗ FrAsk.cells S k.mem.fr.ask ∗ FrHome.cells S k.mem.fr.home ∗ FrLater.cells S k.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ k.mem.fr.len)

/-- **The last atom of the kept cells is the table's tenant's cells and the rest.** -/
theorem irTailW_split (S : BitVec 64) (k : KeptW) :
    irTailW S k = (irTailU S k ∗ FrLpu.cells S k.mem.fr.lpu) := by
  simp only [irTailW, tblAll, tblRest, frCells, irTailU]
  ac_rfl

theorem irTailU_keptU (S : BitVec 64) (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrLpu.Img) :
    irTailU S (keptU k g ws f) = irTailU S k := rfl

theorem lpu_keptU (k : KeptW) (g : BitVec 32) (ws : List (BitVec 64)) (f : FrLpu.Img) :
    (keptU k g ws f).mem.fr.lpu = f := rfl

/-- **The kept clause over the map after the call.** -/
theorem keptOK_U {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) {g : BitVec 32} {ws : List (BitVec 64)}
    {f : FrLpu.Img} (hl : ws.length = aWords) (hs : StampsLe g ws) (hf : FrLpu.OK fe σ f) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (keptU k g ws f) σ :=
  ⟨{ h.1 with walkLen := hl, stamps := hs }, { h.2 with mem := ⟨h.2.mem.1, hf, h.2.mem.2.2⟩ }⟩

/-- **The kept memo field after the call is in its place.** -/
theorem memSame_U {k : KeptW} {g : BitVec 32} {ws : List (BitVec 64)} {f : FrLpu.Img}
    (hf : FrLpu.Same k.mem.fr.lpu f) : MemSame k.mem (keptU k g ws f).mem :=
  ⟨TblSame.refl k.mem, hf, FrLx.Same.refl _, FrWsc.Same.refl _, FrLlq.Same.refl _, FrPwm.Same.refl _,
    FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩

/-- The tenant's access facts out of the kept tables' over the map. -/
theorem acc_lpu [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : KeptW}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : FrLpu.Acc S k.mem.fr.lpu :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The kept tables' access facts over the map after the call**, when the new walk words have the old length
and the new image is in the tenant's place. -/
theorem keptAccW_U [XHost] {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {S B : BitVec 64} {k : KeptW}
    {g : BitVec 32} {ws : List (BitVec 64)} {f : FrLpu.Img}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hl : ws.length = k.walk.length)
    (hs : FrLpu.Same k.mem.fr.lpu f) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (keptU k g ws f) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := h
  refine ⟨k1, k2, k3, k4, k5, ?_, ?_, k8, k9, k10, k11, k12, k13, k14.1, FrLpu.Acc.same hs k14.2.1, k14.2.2⟩
  · show WrOK k.wb (8 * ws.length)
    rw [hl]; exact k6
  · show k.wb.toNat + 8 * ws.length ≤ 2 ^ 64
    rw [hl]; exact k7

/-- The tenant's clause out of the kept clause over the map. -/
theorem ok_lpu {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L2 : Lim2} {fe : EnvV}
    {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) : FrLpu.OK fe σ k.mem.fr.lpu :=
  h.2.mem.2.1

/-! ## 4. The kept cells but the walk's three and the table's tenant -/

section
open ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

/-- The kept tables' cells other than the walk's three and the table's tenant, over the map: `keptRestW` with
`irTailU` for its last atom. -/
abbrev keptRestU (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailU S k

end

end ConLecheX86.Hand.Compose.LpuKept
