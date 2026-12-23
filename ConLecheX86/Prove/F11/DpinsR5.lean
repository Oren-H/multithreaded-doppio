import ConLecheX86.Prove.F11.DpinsCuts
import X86WP.Rules.AddrArith
import ConLecheX86.Prove.F11.DpinsR3
import ConLecheX86.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

syntax "r5callK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| r5callK $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

namespace ConLecheX86.Prove.F11.Pins

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

namespace R5

/-- An exit whose memory opens into an existential: one exit per witness. -/
theorem exitS_sat_ex {α : Sort _} {E : Int64 → MachineData → Prop} {l : Int64} {s : MachineData}
    {P : SepProp} {Q : α → SepProp} (hPQ : P ⊢ ∃∗ x, Q x) (h : ∀ x, ExitS E l s (Satisfies (Q x))) :
    ExitS E l s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := Satisfies.mono hPQ hm
  exact h x m ⟨hh, hx, hk⟩

/-- An exit whose memory carries a pure fact in front. -/
theorem exitS_sat_pure {φ : Prop} {E : Int64 → MachineData → Prop} {l : Int64} {s : MachineData}
    {P : SepProp} (h : φ → ExitS E l s (Satisfies P)) : ExitS E l s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, hx, hk⟩ := hm
  rw [pure_sepConj] at hx
  exact h hx.1 m ⟨hh, hx.2, hk⟩

/-- Weakening of a `Satisfies` memory assertion. -/
theorem wpS_sat {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (hPQ : ∀ m, m ⊨ P → m ⊨ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  wpS_conseq hPQ h

/-- The 32-bit compare of two counters below `2^32`. -/
theorem ult32_iff {x y : BitVec 64} {i n : Nat} (hx : x.toNat = i) (hy : y.toNat = n) (hi : i < 2 ^ 32)
    (hn : n < 2 ^ 32) : (BitVec.setWidth 32 x).ult (BitVec.setWidth 32 y) = decide (i < n) := by
  simp only [BitVec.ult, BitVec.toNat_setWidth, hx, hy, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn]

/-- The frame's string buffer, unwritten, is some 16 bytes. -/
theorem frame_buf_open (t : MachineData) (ra : Int64) (rt0 : BitVec 64) (o24 : Option (BitVec 64))
    (o32 : Option (BitVec 32)) (r : BitVec 64) :
    FrameM t ra rt0 o24 o32 none r ⊢
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 16⌝ ∗ FrameM t ra rt0 o24 o32 (some bs) r := by
  intro h hh
  obtain ⟨h1, r1, d1, rfl, c1, h2, r2, d2, rfl, c2, h3, r3, d3, rfl, c3, h4, r4, d4, rfl, c4, h5, r5, d5, rfl, c5,
    h6, r6, d6, rfl, c6, h7, r7, d7, rfl, c7, h8, r8, d8, rfl, c8, h9, h10, d9, rfl, c9, c10⟩ := hh
  change (memRegion r 16).holds h10 at c10
  rw [memRegion_eq_bytes (by decide)] at c10
  obtain ⟨bs, hb⟩ := c10
  dsimp only at hb
  rw [pure_sepConj] at hb
  refine ⟨bs, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hb.1, h1, _, d1, rfl, c1, h2, _, d2, rfl, c2, h3, _, d3, rfl, c3, h4, _, d4, rfl, c4, h5, _, d5, rfl,
    c5, h6, _, d6, rfl, c6, h7, _, d7, rfl, c7, h8, _, d8, rfl, c8, h9, h10, d9, rfl, c9, hb.2⟩

/-- One byte of a byte list, as a cell, between the bytes before and after it. -/
theorem bytes_split (r : BitVec 64) (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) :
    (r ↦ₛ bs) = (r ↦ₛ bs.take j) ∗ ((r + BitVec.ofNat 64 j) ↦₈ bs.getD j 0#8) ∗
      ((r + BitVec.ofNat 64 (j + 1)) ↦ₛ bs.drop (j + 1)) := by
  conv => lhs; rw [← List.take_append_drop j bs]
  rw [pointsToBytes_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj), List.drop_eq_getElem_cons hj,
    pointsToBytes_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  congr 3
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-- A byte between two byte lists. -/
theorem bytes_mid (r : BitVec 64) (xs ys : List (BitVec 8)) (d : BitVec 8) :
    (r ↦ₛ (xs ++ d :: ys)) = (r ↦ₛ xs) ∗ ((r + BitVec.ofNat 64 xs.length) ↦₈ d) ∗
      ((r + BitVec.ofNat 64 (xs.length + 1)) ↦ₛ ys) := by
  rw [pointsToBytes_append, pointsToBytes_cons, BitVec.add_assoc]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-- The digit byte the text stores: `dl` after `addl $48, %edx`. -/
theorem dig_byte {x y : BitVec 64} {q : Nat} (hx : x.toNat = q) (hq : q < 2 ^ 32) (hy : y.toNat = 10) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x % BitVec.setWidth 32 y + 48#32) = digB (q % 10) := by
  apply BitVec.eq_of_toNat_eq
  have h10 : q % 10 < 10 := Nat.mod_lt _ (by decide)
  have e1 : (BitVec.setWidth 32 x % BitVec.setWidth 32 y).toNat = q % 10 := by
    simp only [BitVec.toNat_umod, BitVec.toNat_setWidth, hx, hy, Nat.mod_eq_of_lt hq, Nat.reducePow,
      Nat.reduceMod]
  simp only [digB, BitVec.toNat_setWidth, BitVec.toNat_add, e1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The quotient the text keeps: `eax` after `divl %ecx`. -/
theorem dig_quot {x y : BitVec 64} {q : Nat} (hx : x.toNat = q) (hq : q < 2 ^ 32) (hy : y.toNat = 10) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x / BitVec.setWidth 32 y)).toNat = q / 10 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_udiv, hx, hy, Nat.mod_eq_of_lt hq]
  have : q / 10 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q / 10 < 2 ^ 64)]

/-- Replace a piece `X` of the precondition by a weaker `Y`, the rest inferred. -/
theorem wpS_swap {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P X Y Rest : SepProp} (hP : P ⊢ X ∗ Rest) (hXY : X ⊢ Y) (h : wpS p Q E s (Satisfies (Y ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  wpS_sat (fun _ hm => SepProp.Satisfies.mono (SepProp.entails_trans hP (SepProp.sepConj_mono_left hXY)) hm) h

/-- The bytes of `"rec_"` and the digits after them. -/
theorem join_rec {A B1 B2 : BitVec 64} {v : BitVec 32} {d : BitVec 8} {ys : List (BitVec 8)}
    (hv : bytesW .W32 v = [0x72#8, 0x65#8, 0x63#8, 0x5f#8]) (h1 : A + 4#64 = B1) (h2 : A + 5#64 = B2) :
    ((A ↦₃₂ v) ∗ (B1 ↦₈ d) ∗ (B2 ↦ₛ ys)) ⊢ (A ↦ₛ ([0x72#8, 0x65#8, 0x63#8, 0x5f#8] ++ d :: ys)) := by
  have e : (A ↦₃₂ v) = (A ↦ₛ [0x72#8, 0x65#8, 0x63#8, 0x5f#8]) := by
    rw [show (A ↦₃₂ v) = (A ↦ₛ bytesW .W32 v) from ptsW_eq .W32 A v, hv]
  rw [pointsToBytes_append, e]
  show _ ⊢ _ ∗ (((A + BitVec.ofNat 64 4) ↦₈ d) ∗ ((A + BitVec.ofNat 64 4 + 1#64) ↦ₛ ys))
  have e2 : A + BitVec.ofNat 64 4 + 1#64 = B2 := by rw [← h2, BitVec.add_assoc]; rfl
  rw [e2, show A + BitVec.ofNat 64 4 = B1 from h1]
  exact SepProp.entails_refl _

/-- A callee's give-up: only the caller's frame kept (as R4's `toEnd2`). -/
theorem toEnd2 {X R Q : SepProp} {m : DataMem} (h : X ⊢ R ∗ Q) (hm : m ⊨ anyHeap ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (sepConj_mono_right h) hm
  have e : anyHeap ∗ (R ∗ Q) = R ∗ (anyHeap ∗ Q) := by ac_rfl
  rw [e] at h1
  have h2 := SepProp.Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h1
  rw [sepConj_comm] at h2
  exact h2

/-- The live list is writable (it lies in the room's writable bytes; as R3's `list_rd`). -/
theorem list_wr {rt L top lim : BitVec 64} {lv : List (BitVec 32)} (hw : WrOK rt (lim.toNat - rt.toNat))
    (hok : ListsOK rt L lv top) (htl : top.toNat ≤ lim.toNat) : WrOK L (4 * lv.length) := by
  obtain ⟨h1, h2, h3⟩ := hok
  have := hw.sub (L.toNat - rt.toNat) (4 * lv.length) (by omega)
  have e : rt + BitVec.ofNat 64 (L.toNat - rt.toNat) = L := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := L.isLt; have := rt.isLt
    rw [Nat.mod_eq_of_lt (by omega : L.toNat - rt.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  rwa [e] at this

/-- The buffer's two pieces back into the 16 junk bytes. -/
theorem buf_join {r A : BitVec 64} {xs ys : List (BitVec 8)} (hA : r + BitVec.ofNat 64 xs.length = A)
    (hl : xs.length + ys.length = 16) : ((r ↦ₛ xs) ∗ (A ↦ₛ ys)) ⊢ memRegion r 16 := by
  refine SepProp.entails_trans (SepProp.sepConj_mono (pointsToBytes_memRegion r xs) (pointsToBytes_memRegion A ys)) ?_
  rw [← hl, memRegion_split r xs.length ys.length (by omega), hA]
  exact SepProp.entails_refl _

/-- The live list after the store at `i`, read back. -/
theorem holds_set {lv : List (BitVec 32)} {acc : List Handle} {i : Nat} {v : BitVec 32} {h : Handle}
    (hh : ListHolds lv acc i) (hal : acc.length = i) (hi : i < lv.length) (hv : v.toNat = h) :
    ListHolds (lv.set i v) (acc ++ [h]) (i + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j i with hlt | hge
  · have e1 : (lv.set i v).getD j 0#32 = lv.getD j 0#32 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hlt)]
    have e2 : (acc ++ [h]).getD j 0 = acc.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < acc.length by omega)]
    rw [e1, e2]; exact hh j hlt
  · have hji : j = i := by omega
    subst hji
    have e1 : (lv.set j v).getD j 0#32 = v := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
    have e2 : (acc ++ [h]).getD j 0 = h := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show acc.length ≤ j by omega), hal,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [e1, e2]; exact hv

end R5

open R5

end ConLecheX86.Prove.F11.Pins
