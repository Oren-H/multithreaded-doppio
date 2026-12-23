import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.Lend
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.NestN.PosOuts
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA allocIC shCtors ShapeHdr AbsA absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA paramLevelsG)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.NestN.PosCode (code)

/-! ## The heap side: an owned u32 list around the cell at a scaled index -/

variable [XHost]

/-! ## The cuts -/

/-- The byte a `movzbl` of a kind word leaves, as a number. -/
theorem kind_byte (k : NestFieldKind) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k)))).toNat
      = nkCode k % 256 := by
  rw [BitVec.toNat_setWidth, nkCode_byte]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- A kind whose byte is 0, 1 or 2 is flat (the text's three `cmpl`s). -/
theorem kind_flat_of_byte (k : NestFieldKind) (c : BitVec 32)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k))) = c)
    (hc : c = 0#32 ∨ c = 1#32 ∨ c = 2#32) :
    NestFieldKind.flat k = true := by
  rw [← nkCode_low_lt_three_iff_flat, ← kind_byte k, h]
  rcases hc with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem kind_not_flat_of_byte (k : NestFieldKind)
    (h0 : (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k))) == 0#32) = false)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k))) == 1#32) = false)
    (h2 : (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (nkCode k))) == 2#32) = false) :
    NestFieldKind.flat k = false := by
  have hb := kind_byte k
  rcases hf : NestFieldKind.flat k with _ | _
  · rfl
  · exfalso
    rcases (nkCode_low_lt_three_iff_flat k).mpr hf with h | h | h <;> rw [h] at hb
    · rw [BitVec.eq_of_toNat_eq (y := 0#32) hb] at h0; simp at h0
    · rw [BitVec.eq_of_toNat_eq (y := 1#32) hb] at h1; simp at h1
    · rw [BitVec.eq_of_toNat_eq (y := 2#32) hb] at h2; simp at h2

variable (T : TierI)

/-- The address of the entry after the one at `A.length`. -/
theorem outs_addr_succ (O : BitVec 64) (n : Nat) :
    O + BitVec.ofNat 64 (16 * n) + 16#64 = O + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * n)) 16#64, ofNat_sixteen_succ]

/-- **One OUTS entry closed again**, from its two words, its kinds array and the pure facts. -/
theorem outs_one (P kp w0 : BitVec 64) (ks : List NestFieldKind) (cl : Handle)
    (rest : List (List NestFieldKind × Handle))
    (h1 : (lo32 [w0, kp] 0).toNat = cl) (h2 : (hi32 [w0, kp] 0).toNat = ks.length)
    (h3 : WrOK kp (4 * ks.length)) :
    (P ↦₆₄* [w0, kp]) ∗
      (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k))) ∗
      OutsCells (P + 16#64) rest ⊢ OutsCells P ((ks, cl) :: rest) := by
  rw [outsCells_cons]
  exact Entails.sepExists_right w0 (Entails.sepExists_right kp
    (Entails.pure_right ⟨h1, h2, h3⟩ (SepProp.entails_refl _)))

theorem outs_close (O P kp w0 : BitVec 64) (ks : List NestFieldKind) (cl : Handle)
    (A B : List (List NestFieldKind × Handle)) (hP : P = O + BitVec.ofNat 64 (16 * A.length))
    (h1 : (lo32 [w0, kp] 0).toNat = cl) (h2 : (hi32 [w0, kp] 0).toNat = ks.length)
    (h3 : WrOK kp (4 * ks.length)) :
    OutsCells O A ∗ (P ↦₆₄* [w0, kp]) ∗
        (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k))) ∗
        OutsCells (P + 16#64) B
      ⊢ OutsCells O (A ++ (ks, cl) :: B) := by
  rw [outsCells_append A ((ks, cl) :: B) O, ← hP]
  exact sepConj_mono_right (outs_one P kp w0 ks cl B h1 h2 h3)

theorem outs_next (O P kp w0 : BitVec 64) (ks : List NestFieldKind) (cl : Handle)
    (A B : List (List NestFieldKind × Handle)) (hP : P = O + BitVec.ofNat 64 (16 * A.length))
    (h1 : (lo32 [w0, kp] 0).toNat = cl) (h2 : (hi32 [w0, kp] 0).toNat = ks.length)
    (h3 : WrOK kp (4 * ks.length)) :
    OutsCells O A ∗ (P ↦₆₄* [w0, kp]) ∗
        (ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k))) ∗
        OutsCells (P + 16#64) B
      ⊢ OutsCells O (A ++ [(ks, cl)]) ∗ OutsCells (P + 16#64) B := by
  rw [outsCells_append A [(ks, cl)] O, ← hP, sepConj_assoc]
  refine sepConj_mono_right ?_
  refine SepProp.entails_trans ?_ (sepConj_mono_left (outs_one P kp w0 ks cl [] h1 h2 h3))
  rw [outsCells_nil, sepConj_emp]
  xent

/-- `⊨` through an existential of the assertion. -/
theorem satisfies_sepExists {α : Sort _} (Q : α → SepProp) (m : DataMem) :
    (m ⊨ ∃∗ x, Q x) ↔ ∃ x, m ⊨ Q x := by
  constructor
  · rintro ⟨h, ⟨x, hx⟩, hm⟩; exact ⟨x, h, hx, hm⟩
  · rintro ⟨x, h, hx, hm⟩; exact ⟨h, ⟨x, hx⟩, hm⟩

/-- `⊨` through a pure factor of the assertion. -/
theorem satisfies_pure_sepConj (φ : Prop) (Q : SepProp) (m : DataMem) :
    (m ⊨ ⌜φ⌝ ∗ Q) ↔ φ ∧ m ⊨ Q := by
  rw [pure_sepConj]
  constructor
  · rintro ⟨h, ⟨hφ, hQ⟩, hm⟩; exact ⟨hφ, h, hQ, hm⟩
  · rintro ⟨hφ, h, hQ, hm⟩; exact ⟨h, ⟨hφ, hQ⟩, hm⟩

/-- **One OUTS entry peeled out of a tree**, its two words and its kinds array named and its pure facts
floated to the top (`Q1` is what stands before the array, `Q2` what stands after it). -/
theorem peel_ent (Q1 Q2 : SepProp) (P : BitVec 64) (ks : List NestFieldKind) (cl : Handle)
    (B : List (List NestFieldKind × Handle)) :
    (Q1 ∗ OutsCells P ((ks, cl) :: B)) ∗ Q2 ⊢
      ∃∗ w0 : BitVec 64, ∃∗ kp : BitVec 64,
        ⌜(lo32 [w0, kp] 0).toNat = cl ∧ (hi32 [w0, kp] 0).toNat = ks.length ∧
          WrOK kp (4 * ks.length)⌝ ∗
        ((Q1 ∗ (P ↦₆₄* [w0, kp]) ∗
            ConLecheX86.Prove.F9.pointsToWords32RO kp (ks.map fun k => BitVec.ofNat 32 (nkCode k)) ∗
            OutsCells (P + 16#64) B) ∗ Q2) := by
  rw [outsCells_cons]
  simp only [sepConj_sepExists, sepExists_sepConj, sepConj_pure_left_comm, sepConj_assoc]
  exact SepProp.entails_refl _

/-! ## The OUTS array and root's span as the room's bytes -/

/-- Satisfaction drops a right part (satisfaction is not exact: `KMatches` of a union gives it of each side). -/
theorem pos_sat_drop_right {P Q : SepProp} {m : DataMem} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨_, ⟨h1, _, _, rfl, hP, -⟩, hk⟩ := h
  exact ⟨h1, hP, Heap.KMatches.union_left hk⟩

/-- One OUTS entry's two words, owned, as 16 room bytes. -/
theorem outs_words_room (O w0 kp : BitVec 64) : (O ↦₆₄* [w0, kp]) ⊢ RoomBytes O 16 := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  refine SepProp.entails_trans ?_ (memRegion_entails_roomBytes O 16)
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split O 8 8 (by decide)]
  exact SepProp.entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _))
    (sepConj_mono_right (pointsTo64_memRegion _ _))

/-- The step of `outs_room`: the entry's words and the rest's bytes kept, its pure facts and its kinds array
taken by the `anyHeap`. -/
theorem outs_room_step {P W RO RB X : SepProp} (hW : W ⊢ X) :
    P ∗ W ∗ RO ∗ (RB ∗ anyHeap) ⊢ (X ∗ RB) ∗ anyHeap := by
  have e : P ∗ W ∗ RO ∗ (RB ∗ anyHeap) = (W ∗ RB) ∗ (P ∗ RO ∗ anyHeap) := by ac_rfl
  rw [e]
  exact SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left hW))
    (sepConj_mono_right (entails_anyHeap _))

/-- **The OUTS array as room bytes**: its words owned, the kinds arrays' read-only copies left in `anyHeap`. -/
theorem outs_room : ∀ (L : List (List NestFieldKind × Handle)) (O : BitVec 64), 16 * L.length ≤ 2 ^ 64 →
    OutsCells O L ⊢ RoomBytes O (16 * L.length) ∗ anyHeap
  | [], O, _ => by
    rw [outsCells_nil, List.length_nil, Nat.mul_zero, roomBytes_zero, emp_sepConj]
    exact entails_anyHeap _
  | (ks, cl) :: rest, O, hl => by
    have hl' : 16 * rest.length ≤ 2 ^ 64 := by simp only [List.length_cons] at hl; omega
    rw [outsCells_cons, List.length_cons, show 16 * (rest.length + 1) = 16 + 16 * rest.length by omega,
      roomBytes_split O 16 (16 * rest.length) (by simp only [List.length_cons] at hl; omega)]
    refine sepExists_elim fun w0 => sepExists_elim fun kp => ?_
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (outs_room rest (O + 16#64) hl')))) ?_
    exact outs_room_step (outs_words_room O w0 kp)

/-- Two adjacent room spans joined. -/
theorem room_join (b c : BitVec 64) (k : Nat) (h : b.toNat + k ≤ c.toNat) :
    RoomBytes b k ∗ RoomBytes (b + BitVec.ofNat 64 k) (c.toNat - (b.toNat + k)) ⊢
      RoomBytes b (c.toNat - b.toNat) := by
  have hc := c.isLt
  rw [show c.toNat - b.toNat = k + (c.toNat - (b.toNat + k)) by omega, roomBytes_split b _ _ (by omega)]
  exact SepProp.entails_refl _

/-- **The OUTS array and root's span after it as the room `[rt0, rt')`**, the kinds arrays in `anyHeap`. -/
theorem outs_span_room (O rt0 rt' : BitVec 64) (L : List (List NestFieldKind × Handle)) (n : Nat)
    (hO : O = rt0) (hl : L.length = n) (h : rt0.toNat + 16 * n ≤ rt'.toNat) (Z : SepProp) :
    OutsCells O L ∗ RoomBytes (rt0 + BitVec.ofNat 64 (16 * n)) (rt'.toNat - (rt0.toNat + 16 * n)) ∗ Z ⊢
      RoomBytes rt0 (rt'.toNat - rt0.toNat) ∗ anyHeap ∗ Z := by
  subst hO hl
  have hc := rt'.isLt
  have e : ∀ A J S : SepProp, (A ∗ J) ∗ S ∗ Z = (A ∗ S) ∗ J ∗ Z := fun A J S => by ac_rfl
  refine SepProp.entails_trans (sepConj_mono_left (outs_room L O (by omega))) ?_
  rw [e]
  exact sepConj_mono_left (room_join O rt' (16 * L.length) h)

/-- **Uniform's span, the OUTS array and root's span as the room `[rt0, rt')`**: the array at
`O ≥ rt0`, the kinds arrays in `anyHeap`. -/
theorem outs_span_room3 (O rt0 rt' : BitVec 64) (L : List (List NestFieldKind × Handle)) (n : Nat)
    (hb : rt0.toNat ≤ O.toNat) (hl : L.length = n) (h : O.toNat + 16 * n ≤ rt'.toNat) (Z : SepProp) :
    OutsCells O L ∗ RoomBytes rt0 (O.toNat - rt0.toNat) ∗
        RoomBytes (O + BitVec.ofNat 64 (16 * n)) (rt'.toNat - (O.toNat + 16 * n)) ∗ Z ⊢
      RoomBytes rt0 (rt'.toNat - rt0.toNat) ∗ anyHeap ∗ Z := by
  have hc := rt'.isLt
  have e1 : ∀ A U B : SepProp, A ∗ U ∗ B ∗ Z = U ∗ (A ∗ B ∗ Z) := fun A U B => by ac_rfl
  rw [e1]
  refine SepProp.entails_trans (sepConj_mono_right (outs_span_room O O rt' L n rfl hl h Z)) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (Nest.roomSpan_join hb (by omega))

/-! ## The return -/

/-! ## The regions -/

end ConLecheX86.Prove.F11.NestN.Nctx
