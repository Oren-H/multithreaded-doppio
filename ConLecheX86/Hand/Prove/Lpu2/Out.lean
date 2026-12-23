import ConLecheX86.Hand.Prove.Lpu2.Cuts
import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.F2.Prove.F9.LpMark
import ConLecheX86.F2.Prove.F9.LpSet2
import ConLecheX86.Prove.F9.LpFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Hand.Prove.Lpu (tOff tOff8 tWords uidx uoff RCells)

namespace ConLecheX86.Hand.Prove.Lpu2

/-! ## 1. The first table's slot (read only) -/

/-- The first table's slot number of a handle: its bits 1..20 (the slot's index is twice it). -/
def uslot (h : BitVec 64) : Nat := (h.toNat / 2) % 2 ^ 20

theorem uslot_lt (h : BitVec 64) : uslot h < 2 ^ 20 := by
  unfold uslot
  omega

/-- The register's index is twice the slot number. -/
theorem uidx_toNat (h : BitVec 64) : (uidx h).toNat = 2 * uslot h := by
  unfold uidx uslot
  have e0 : (h &&& 2097150#64) &&& (h &&& 1#64) = 0#64 := by
    rw [show (h &&& 2097150#64) &&& (h &&& 1#64) = (h &&& h) &&& (2097150#64 &&& 1#64) by ac_rfl,
      BitVec.and_self, show (2097150#64 &&& 1#64) = 0#64 by decide, BitVec.and_zero]
  have e1 : (h &&& 2097150#64) + (h &&& 1#64) = h &&& 2097151#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ e0, ← BitVec.and_or_distrib_left]
    rfl
  have e2 := congrArg BitVec.toNat e1
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e2
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hle : h.toNat &&& 2097150 % 2 ^ 64 ≤ 2097150 := Nat.and_le_right
  rw [show (2097151 % 2 ^ 64 : Nat) = 2 ^ 21 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (1 % 2 ^ 64 : Nat) = 1 by decide, Nat.and_one_is_mod] at e2
  omega

theorem uslot_words (h : BitVec 64) : 2 * uslot h + 1 < tWords := by
  have := uslot_lt h
  unfold tWords; omega

/-- The register after `movl` and `andl $0x1ffffe` holds the slot index. -/
theorem idx_eq (h : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 2097150#32) = uidx h := by
  apply BitVec.eq_of_toNat_eq
  unfold uidx
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have hle : h.toNat &&& 2097150 % 2 ^ 64 ≤ 2097150 := Nat.and_le_right
  rw [show (2097150 % 2 ^ 32 : Nat) = 2097150 % 2 ^ 32 from rfl, ← Nat.and_mod_two_pow,
    show (2097150 % 2 ^ 64 : Nat) = 2097150 by decide] at *
  omega

theorem uoff_toNat (h : BitVec 64) : (uoff h).toNat = 16 * uslot h := by
  unfold uoff
  have := uslot_lt h
  rw [BitVec.toNat_mul, uidx_toNat, BitVec.toNat_ofNat]
  omega

/-- The first table's slot key address, from the region `b`: the table plus `16 * uslot h`. -/
theorem uslot_key (b h : BitVec 64) : b + uoff h + tOff = (b + tOff) + BitVec.ofNat 64 (16 * uslot h) := by
  have hu := uslot_lt h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, uoff_toNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- The first table's slot mask address. -/
theorem uslot_mask (b h : BitVec 64) :
    b + uoff h + tOff8 = (b + tOff) + BitVec.ofNat 64 (16 * uslot h) + 8#64 := by
  rw [ConLecheX86.Hand.Prove.Lpu.tOff8_eq, ← uslot_key b h]
  simp only [← BitVec.add_assoc]

/-! ## 2. The side table's slot -/

/-- The side slot number of a handle: its bits 1..17. -/
def sslot (h : BitVec 64) : Nat := (h.toNat / 2) % 2 ^ 17

theorem sslot_lt (h : BitVec 64) : sslot h < 2 ^ 17 := by
  unfold sslot
  omega

/-- The masked handle is twice the side slot number. -/
theorem sand_toNat (h : BitVec 64) : (h &&& 262142#64).toNat = 2 * sslot h := by
  unfold sslot
  have e0 : (h &&& 262142#64) &&& (h &&& 1#64) = 0#64 := by
    rw [show (h &&& 262142#64) &&& (h &&& 1#64) = (h &&& h) &&& (262142#64 &&& 1#64) by ac_rfl,
      BitVec.and_self, show (262142#64 &&& 1#64) = 0#64 by decide, BitVec.and_zero]
  have e1 : (h &&& 262142#64) + (h &&& 1#64) = h &&& 262143#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ e0, ← BitVec.and_or_distrib_left]
    rfl
  have e2 := congrArg BitVec.toNat e1
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e2
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hle : h.toNat &&& 262142 % 2 ^ 64 ≤ 262142 := Nat.and_le_right
  rw [show (262143 % 2 ^ 64 : Nat) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (1 % 2 ^ 64 : Nat) = 1 by decide, Nat.and_one_is_mod] at e2
  omega

/-- The doubled side index is four times the side slot number. -/
theorem sidx2_toNat (h : BitVec 64) : (sidx2 h).toNat = 4 * sslot h := by
  unfold sidx2
  have := sslot_lt h
  rw [BitVec.toNat_add, sand_toNat]
  omega

theorem sslot_words (h : BitVec 64) : 4 * sslot h + 2 < sWords := by
  have := sslot_lt h
  unfold sWords; omega

/-- The register after `movl` and `andl $262142` holds the masked handle. -/
theorem sand_eq (h : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 262142#32) = h &&& 262142#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have hle : h.toNat &&& 262142 % 2 ^ 64 ≤ 262142 := Nat.and_le_right
  rw [show (262142 % 2 ^ 32 : Nat) = 262142 % 2 ^ 32 from rfl, ← Nat.and_mod_two_pow,
    show (262142 % 2 ^ 64 : Nat) = 262142 by decide] at *
  omega

/-- The register after `movl`, `andl $262142` and `addq %rcx, %rcx` holds the doubled side index. -/
theorem sidx2_eq (h : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 262142#32) + BitVec.setWidth 64 (BitVec.setWidth 32 h &&& 262142#32) =
      sidx2 h := by
  rw [sand_eq]; rfl

/-- The side slot's key address, from the region `b`: the side table plus `32 * sslot h`. -/
theorem sslot_key (b h : BitVec 64) : b + sidx2 h * 8#64 + sOff = (b + sOff) + BitVec.ofNat 64 (32 * sslot h) := by
  have hu := sslot_lt h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, sidx2_toNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The side slot's first mask address. -/
theorem sslot_m1 (b h : BitVec 64) :
    b + sidx2 h * 8#64 + sOff8 = (b + sOff) + BitVec.ofNat 64 (32 * sslot h) + 8#64 := by
  rw [sOff8_eq, ← sslot_key b h]
  simp only [← BitVec.add_assoc]

/-- The side slot's second mask address. -/
theorem sslot_m2 (b h : BitVec 64) :
    b + sidx2 h * 8#64 + sOff16 = (b + sOff) + BitVec.ofNat 64 (32 * sslot h) + 8#64 + 8#64 := by
  rw [sOff16_eq, show sOff + 16#64 = sOff + 8#64 + 8#64 by decide, ← sslot_key b h]
  simp only [← BitVec.add_assoc]

/-- The side table's words outside the first three words of the 32-byte slot at byte `J`. -/
def Rest3 (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) : SepProp :=
  (a ↦₆₄* ws.take (J / 8)) ∗ ((a + BitVec.ofNat 64 J + 8#64 + 8#64 + 8#64) ↦₆₄* ws.drop (J / 8 + 3))

private theorem drop_cons3 {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **The slot at byte `J` of the side table as three 8-byte cells** (`J = 32 j`: the key, the first and the second
mask word). -/
theorem slot_split3 (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h32 : J % 32 = 0)
    (hJ : J / 8 + 2 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 J) ↦₆₄ ws.getD (J / 8) 0#64) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ ws.getD (J / 8 + 1) 0#64) ∗
        (((a + BitVec.ofNat 64 J + 8#64 + 8#64) ↦₆₄ ws.getD (J / 8 + 2) 0#64) ∗ Rest3 a ws J)) := by
  rw [X86WP.Heap.WordList.words_cell a ws (J / 8) (by omega)]
  have e8 : 8 * (J / 8) = J := by omega
  rw [e8, drop_cons3 (show J / 8 + 1 < ws.length by omega), pointsToWords64_cons,
    drop_cons3 (show J / 8 + 1 + 1 < ws.length by omega), pointsToWords64_cons,
    show J / 8 + 1 + 1 + 1 = J / 8 + 3 by omega, show J / 8 + 1 + 1 = J / 8 + 2 by omega]
  unfold Rest3
  congr 1
  rw [sepConj_left_comm, sepConj_left_comm (a ↦₆₄* ws.take (J / 8))]

private theorem take_set_ge3 {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | omega | rfl

private theorem drop_set_lt3 {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | omega | rfl

theorem rest3_set (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (k W V : BitVec 64) :
    Rest3 a (((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V) J = Rest3 a ws J := by
  unfold Rest3
  rw [take_set_ge3 _ (by omega), take_set_ge3 _ (by omega), take_set_ge3 _ (by omega), drop_set_lt3 _ (by omega),
    drop_set_lt3 _ (by omega), drop_set_lt3 _ (by omega)]

/-- **The three stores folded back**: the three cells after the text's stores, with the rest, are the side table
with the slot's three words set. -/
theorem slot_join3 (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h32 : J % 32 = 0)
    (hJ : J / 8 + 2 < ws.length) (k W V : BitVec 64) :
    ((a + BitVec.ofNat 64 J) ↦₆₄ k) ∗ (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ W) ∗
      (((a + BitVec.ofNat 64 J + 8#64 + 8#64) ↦₆₄ V) ∗ Rest3 a ws J)) =
      (a ↦₆₄* ((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V) := by
  have hl : J / 8 + 2 < (((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V).length := by
    simp only [List.length_set]; exact hJ
  rw [slot_split3 a _ h32 hl, rest3_set]
  have g1 : (((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V).getD (J / 8) 0#64 = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), Option.getD_some]
  have g2 : (((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V).getD (J / 8 + 1) 0#64 = W := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp only [List.length_set]; omega), Option.getD_some]
  have g3 : (((ws.set (J / 8) k).set (J / 8 + 1) W).set (J / 8 + 2) V).getD (J / 8 + 2) 0#64 = V := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp only [List.length_set]; omega),
      Option.getD_some]
  rw [g1, g2, g3]

/-! ## 3. The outcomes -/

variable [XHost]

omit [XHost] in
theorem u2_post_intro {x : U2Args} {s : MachineData} {D2 : List Handle} {dw2 : List (BitVec 32)}
    {ws2 : List (BitVec 64)} {r : BitVec 64} (hok : U2Post x s D2 dw2 ws2) :
    U2Cells x D2 dw2 ws2 r ⊢ ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32), ∃∗ ws2' : List (BitVec 64),
      ⌜U2Post x s D2' dw2' ws2'⌝ ∗ U2Cells x D2' dw2' ws2' r :=
  X86WP.Heap.Entails.sepExists_right D2 (X86WP.Heap.Entails.sepExists_right dw2
    (X86WP.Heap.Entails.sepExists_right ws2 (SepProp.pure_intro hok)))

/-- **A return with nothing pushed**, the region at `D2`, `dw2`, `ws2`. -/
theorem u2_ret0 {x : U2Args} {R : SepProp} {ra : Int64} {t st : MachineData} {D2 : List Handle}
    {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : U2Post x st.noMem D2 dw2 ws2)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (U2Cells x D2 dw2 ws2 t.regs.rsp.toBitVec ∗ R)) :
    lpu2C.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (u2_post_intro hok)))

/-- **A return after the pops**: the three pushed words go back into the stack area. -/
theorem u2_ret3 {x : U2Args} {R : SepProp} {ra : Int64} {t st : MachineData} {D2 : List Handle}
    {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} (hlo : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : U2Post x st.noMem D2 dw2 ws2)
    (hm : st.dmem ⊨ Mem3 x R ra t D2 dw2 ws2) :
    lpu2C.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine u2_ret0 (D2 := D2) (dw2 := dw2) (ws2 := ws2) hrsp hdf hsaved hkept hok (SepProp.Satisfies.mono ?_ hm)
  simp only [Mem3, U2Cells]
  have hm3 := ConLecheX86.Prove.F9.Lp.frame3_merge hlo t.regs.rbp.toBitVec t.regs.r13.toBitVec
  rw [memRegion_zero]
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
      (pointsTo64_memRegion _ _) (SepProp.entails_refl _))))) ?_
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ RCells x.R x.D x.dw x.ws ∗
          R2Cells x.R D2 dw2 ws2) ∗
          (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
            memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono
    (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left hm3)))) ?_
  xent

/-- **A give-up at `cl_exhausted`** with `r14`, `r15`, `df` and the machine constants as at the entry. -/
theorem u2_exh {x : U2Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A B : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ A ∗ (B ∗ R)) :
    lpu2C.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  rw [← SepProp.sepConj_assoc] at hm
  exact Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩,
    SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩

end ConLecheX86.Hand.Prove.Lpu2
