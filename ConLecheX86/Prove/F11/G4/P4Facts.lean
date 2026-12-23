import ConLecheX86.Prove.F11.G4T.MSpec
import X86WP.Heap.Extra
import X86WP.Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P4

open ConLecheX86.Prove.F11

theorem paramLvlsAt_ext {st st' : Store} {lps : List Handle} {lv : Handle} (hx : st.Ext st')
    (h : G4T.IbTargetMajorOf.ParamLvlsAt st lps lv) : G4T.IbTargetMajorOf.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => hx.node? (hq q hq'), hx.node? hv⟩

theorem decodeL_isSome_ext' {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeL h).isSome) :
    (st'.decodeL h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeL_ext hx hn]; rfl

theorem roomAcc_up [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  obtain ⟨a0, a1, a2, a3⟩ := h
  refine ⟨a0, a1, a2, ?_⟩
  have := a3.sub (rt'.toNat - rt.toNat) (rl.toNat - rt'.toNat) (by omega)
  rwa [show rt + BitVec.ofNat 64 (rt'.toNat - rt.toNat) = rt' by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := rt'.isLt
    omega] at this

theorem pointsToWords64_append [XHost] : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = ((a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys))
  | a, [], ys => by
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    rw [show (a ↦₆₄* ([] : List (BitVec 64))) = emp from rfl, emp_sepConj]
  | a, x :: xs, ys => by
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_append (a + 8#64) xs ys,
      sepConj_assoc]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
    omega

theorem list8 {α : Type} {l : List α} (h : l.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, l = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  match l, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

theorem flatten_length_snoc {tms : List (List (BitVec 64))} {tm : List (BitVec 64)} {i : Nat}
    (h : tms.flatten.length = 8 * i) (h8 : tm.length = 8) : (tms ++ [tm]).flatten.length = 8 * (i + 1) := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, h, h8]
  omega

/-- 8 words at `a`, one cell each. -/
theorem words8 [XHost] (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗ ((a + 32#64) ↦₆₄ w4) ∗
        ((a + 40#64) ↦₆₄ w5) ∗ ((a + 48#64) ↦₆₄ w6) ∗ ((a + 56#64) ↦₆₄ w7)) := by
  simp only [pointsToWords64_cons, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show ((a + 64#64) ↦₆₄* ([] : List (BitVec 64))) = emp from rfl, sepConj_emp]

/-- 64 bytes at `d`, one 8-byte region each, then the rest. -/
theorem region8 [XHost] (d : BitVec 64) (k : Nat) (h : d.toNat + 64 + k ≤ 2 ^ 64) :
    memRegion d (64 + k) =
      (memRegion d 8 ∗ memRegion (d + 8#64) 8 ∗ memRegion (d + 16#64) 8 ∗ memRegion (d + 24#64) 8 ∗
        memRegion (d + 32#64) 8 ∗ memRegion (d + 40#64) 8 ∗ memRegion (d + 48#64) 8 ∗ memRegion (d + 56#64) 8) ∗
        memRegion (d + 64#64) k := by
  have hd := d.isLt
  have e : 64 + k = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + k))))))) := by omega
  rw [e]
  rw [memRegion_split _ 8 (8 + (8 + (8 + (8 + (8 + (8 + (8 + k))))))) (by omega)]
  rw [memRegion_split _ 8 (8 + (8 + (8 + (8 + (8 + (8 + k)))))) (by omega)]
  rw [memRegion_split _ 8 (8 + (8 + (8 + (8 + (8 + k))))) (by omega)]
  rw [memRegion_split _ 8 (8 + (8 + (8 + (8 + k)))) (by omega)]
  rw [memRegion_split _ 8 (8 + (8 + (8 + k))) (by omega)]
  rw [memRegion_split _ 8 (8 + (8 + k)) (by omega)]
  rw [memRegion_split _ 8 (8 + k) (by omega)]
  rw [memRegion_split _ 8 (k) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem wpS_sepEx [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := fun m hm => by
  obtain ⟨h0, ⟨x, hx⟩, hk⟩ := hm
  exact h x m ⟨h0, hx, hk⟩

theorem wpS_pureF [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

end ConLecheX86.Prove.F11.G4.P4
