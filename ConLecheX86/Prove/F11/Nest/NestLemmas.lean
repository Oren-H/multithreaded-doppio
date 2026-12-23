import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Compose.Bridge.B14
import X86WP.Loop.Tactic
import X86WP.Heap.Lend

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest

variable [XHost]

/-! ## Writing one slot -/

theorem getD_set_eq (l : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < l.length) :
    (l.set i w).getD i 0#64 = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]

theorem getD_set_ne (l : List (BitVec 64)) (i j : Nat) (w : BitVec 64) (h : j ≠ i) :
    (l.set i w).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    if_neg (show ¬ (i = j) from fun hh => h hh.symm)]

/-- A write keeps the nine slots nine. -/
theorem length_set (l : List (BitVec 64)) (i : Nat) (w : BitVec 64) : (l.set i w).length = l.length :=
  List.length_set ..

theorem slot8_word (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ w : BitVec 64, (a ↦₆₄ w) := by
  intro h hh
  rw [memRegion_holds (by decide)] at hh
  obtain ⟨bs, hbl, rfl⟩ := hh
  obtain ⟨w, hw⟩ := bytesW_W64_surj bs hbl
  refine ⟨w, ?_⟩
  show (a ↦₆₄ w).holds _
  rw [pointsTo64_eq, ← bytesW_W64, hw]
  exact pointsToBytes_holds.mpr ⟨by omega, rfl⟩

/-- `8 n` owned bytes are `n` words. -/
theorem slot_words (a : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    memRegion a (8 * n) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = n⌝ ∗ (a ↦₆₄* ws) := by
  induction n generalizing a with
  | zero =>
    intro h hh
    refine ⟨[], ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨rfl, ?_⟩
    rw [pointsToWords64_nil]
    rw [Nat.mul_zero, memRegion_zero] at hh
    exact hh
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, memRegion_split a 8 _ (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, rfl, h1p, h2p⟩ := hh
    obtain ⟨w, hw⟩ := slot8_word a h1 h1p
    obtain ⟨ws, hws⟩ := ih (a + BitVec.ofNat 64 8) (by omega) h2 h2p
    dsimp only at hws
    rw [pure_sepConj] at hws
    refine ⟨w :: ws, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hws.1], ?_⟩
    rw [pointsToWords64_cons]
    exact ⟨h1, h2, hd, rfl, hw, hws.2⟩

theorem wpS_sepEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ v, wpS p Q E s (P v).Satisfies) :
    wpS p Q E s (∃∗ v, P v).Satisfies :=
  fun m ⟨hh, ⟨v, hv⟩, hk⟩ => h v m ⟨hh, hv, hk⟩

theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem getD_take_lt' {γ : Type} (l : List γ) {n m : Nat} (d : γ) (h : m < n) :
    (l.take n).getD m d = l.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-- The words of BLOCK that hold the counted list of `ks` at word `l`. -/
def blkLw (b : Blk) (l : Nat) (ks : List Handle) : List (BitVec 64) :=
  (b.bw.drop l).take (ConLecheX86.Prove.F1.Decl.lpsWords ks.length)

theorem blkLw_getD (b : Blk) (l : Nat) (ks : List Handle) {j : Nat}
    (hj : j < ConLecheX86.Prove.F1.Decl.lpsWords ks.length) :
    (blkLw b l ks).getD j 0#64 = b.bw.getD (l + j) 0#64 := by
  rw [blkLw, getD_take_lt' _ _ hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_drop]

/-- The 32-bit halves of those words are BLOCK's own `u32At`. -/
theorem blkLw_u32At (b : Blk) (l : Nat) (ks : List Handle) {j : Nat}
    (hj : j / 2 < ConLecheX86.Prove.F1.Decl.lpsWords ks.length) :
    (ConLecheX86.Prove.F11.u32At (blkLw b l ks) j).toNat
      = ConLecheX86.Prove.F1.Decl.u32At b.bw l j := by
  unfold ConLecheX86.Prove.F11.u32At ConLecheX86.Prove.F1.Decl.u32At
  simp only [lo32, hi32, blkLw_getD b l ks hj]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · simp only [h0, ite_true, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ite_false, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_one]

theorem blkLw_lpsAt {b : Blk} {l : Nat} {ks : List Handle}
    (hl : ConLecheX86.Prove.F1.Decl.LpsAt b.bw b.top l ks) (htop : b.top ≤ b.bw.length) :
    ConLecheX86.Prove.F11.LpsAt ks (blkLw b l ks) := by
  obtain ⟨hb, h0, hi⟩ := hl
  unfold ConLecheX86.Prove.F1.Decl.lpsWords at hb
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [blkLw, List.length_take, List.length_drop]
    unfold ConLecheX86.Prove.F1.Decl.lpsWords
    omega
  · rw [blkLw_u32At b l ks (by unfold ConLecheX86.Prove.F1.Decl.lpsWords; omega)]; exact h0
  · rw [blkLw_u32At b l ks (by unfold ConLecheX86.Prove.F1.Decl.lpsWords; omega)]; exact hi j hj

/-- A read-only word list splits at word `l` into the words before, `n` words, and the rest. -/
theorem wordsRO_split3 (A : BitVec 64) (ws : List (BitVec 64)) (l n : Nat) (hle : l ≤ ws.length) :
    (A ↦₆₄ᵣ* ws) = (A ↦₆₄ᵣ* ws.take l) ∗
      (((A + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* (ws.drop l).take n) ∗
        ((A + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * ((ws.drop l).take n).length)) ↦₆₄ᵣ*
          (ws.drop l).drop n)) := by
  have e1 := ConLecheX86.WordArrays.pointsToWords64RO_append A (ws.take l) (ws.drop l)
  rw [List.take_append_drop, List.length_take_of_le hle] at e1
  have e2 := ConLecheX86.WordArrays.pointsToWords64RO_append (A + BitVec.ofNat 64 (8 * l))
    ((ws.drop l).take n) ((ws.drop l).drop n)
  rw [List.take_append_drop] at e2
  rw [e1, e2]

omit [XHost] in
/-- Pull a factor out of the middle group (the shape `wordsRO_split3` leaves after `lps_split`). -/
theorem sep_pull (P X Y R : SepProp) : P ∗ ((X ∗ Y) ∗ R) = X ∗ (P ∗ (Y ∗ R)) := by
  rw [sepConj_assoc, sepConj_left_comm]

/-- **Take a duplicable factor out of the middle group and give the group back whole.** `hsp` carves `X` out
of `Y`, `hjn` puts it back, and `X` being read-only (`hX`) is what lets the caller hold it twice: once as the
callee's `xcells`, once inside the frame it keeps. This is the move, free of BLOCK: `Y` is the words of the
list, `W` what `lps_split` leaves beside it, `P` and `R` the words before and after. -/
theorem dup_middle {P X Y R W : SepProp} (hX : ROPlain X) (hsp : Y ⊢ X ∗ W) (hjn : X ∗ W ⊢ Y) :
    P ∗ (Y ∗ R) ⊢ X ∗ (P ∗ (Y ∗ R)) := by
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hsp)) ?_
  refine entails_trans (Entails.of_eq (sep_pull P X W R)) ?_
  refine entails_trans (sepConj_mono_left (Lend.dup hX)) ?_
  refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  exact sepConj_mono_right (entails_trans (Entails.of_eq (sep_pull P X W R).symm)
    (sepConj_mono_right (sepConj_mono_left hjn)))

/-- BLOCK's cells split around the counted list's words at word `l`. -/
theorem blk_cells_split (b : Blk) (l : Nat) (ks : List Handle) (hle : l ≤ b.bw.length) :
    b.cells = (b.bb ↦₆₄ᵣ* b.bw.take l) ∗
      (((b.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* blkLw b l ks) ∗
        ((b.bb + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 (8 * (blkLw b l ks).length)) ↦₆₄ᵣ*
          (b.bw.drop l).drop (ConLecheX86.Prove.F1.Decl.lpsWords ks.length))) :=
  wordsRO_split3 b.bb b.bw l (ConLecheX86.Prove.F1.Decl.lpsWords ks.length) hle

theorem blk_lpsRO {b : Blk} {A : BitVec 64} {ks : List Handle}
    (hL : b.LpsL A ks) (hacc : b.acc) (htop : b.top ≤ b.bw.length) :
    b.cells ⊢ LpsRO A ks ∗ b.cells := by
  obtain ⟨l, rfl, hlps⟩ := hL
  have hb := hlps.1
  unfold ConLecheX86.Prove.F1.Decl.lpsWords at hb
  have hlpsAt := blkLw_lpsAt hlps htop
  have hrd : RdOK (b.bb + BitVec.ofNat 64 (8 * l)) (4 * (ks.length + 1)) :=
    hacc.sub (8 * l) (4 * (ks.length + 1)) (by omega)
  rw [blk_cells_split b l ks (by omega)]
  exact dup_middle (roPlain_LpsRO _ _)
    (ConLecheX86.Compose.Bridge.B14.lps_split hlpsAt hrd)
    (ConLecheX86.Compose.Bridge.B14.lps_join hlpsAt)


end ConLecheX86.Prove.F11.Nest
