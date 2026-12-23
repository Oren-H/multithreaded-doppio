import ConLecheX86.Prove.F1.Rn.RecView
import ConLecheX86.Prove.F1.Rn.Seg

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine

namespace ConLecheX86.Prove.F1.Rn

/-- The table of kind `k`: 1 the names, 2 the levels, 3 the expressions. -/
def tabOf (T : TabImg) (k : Nat) : List (BitVec 32) := if k = 1 then T.names else if k = 2 then T.levels else T.exprs

/-- The renumbering of kind `k`. -/
def renOf (m : RenMap) (k : Nat) : IdRen := if k = 1 then m.names else if k = 2 then m.levels else m.exprs

theorem TabsOK.of {m : RenMap} {T : TabImg} (h : TabsOK m T) (k : Nat) : TabOK (renOf m k) (tabOf T k) := by
  unfold renOf tabOf
  by_cases h1 : k = 1
  · rw [ite_eq_left h1, ite_eq_left h1]; exact h.names
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : k = 2
    · rw [ite_eq_left h2, ite_eq_left h2]; exact h.levels
    · rw [ite_eq_right h2, ite_eq_right h2]; exact h.exprs

def segImg (T : TabImg) (wi : LImg) (inList : Bool) (a n k : Nat) : LImg :=
  if inList then { wi with c := { wi.c with LA := { wi.c.LA with W := segOut (tabOf T k) wi.c.LA.W a n } } }
  else { wi with lr := segOut (tabOf T k) wi.lr a n }

/-- The words the part lies in. -/
def segWords (wi : LImg) (inList : Bool) : List (BitVec 64) := if inList then wi.c.LA.W else wi.lr

theorem segImg_reworded {T : TabImg} {wi wi1 : LImg} {inList : Bool} {a n k : Nat} (h : Reworded wi wi1)
    (hle : a + n ≤ (segWords wi1 inList).length) : Reworded wi (segImg T wi1 inList a n k) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  cases inList with
  | false =>
    refine ⟨?_, (segOut_length hle).trans h1, h2, h3, h4⟩
    conv => lhs; unfold segImg; rw [e]
    rfl
  | true =>
    refine ⟨?_, h1, (segOut_length hle).trans h2, h3, h4⟩
    conv => lhs; unfold segImg; rw [e]
    rfl

/-! ## The memory of a part and of one table -/

/-- The address of the array that holds the part. -/
def segBase (S : BitVec 64) (wi : LImg) (inList : Bool) : BitVec 64 := if inList then wi.c.LA.b else S + 1280#64

def recRest (S : BitVec 64) (wi : LImg) (inList : Bool) : SepProp :=
  if inList then ((S + 1280#64) ↦₆₄* wi.lr) ∗ (wi.c.IA.b ↦₆₄* wi.c.IA.W) ∗ (wi.c.RA.b ↦₆₄* wi.c.RA.W)
  else (wi.c.LA.b ↦₆₄* wi.c.LA.W) ∗ (wi.c.IA.b ↦₆₄* wi.c.IA.W) ∗ (wi.c.RA.b ↦₆₄* wi.c.RA.W)

theorem recCells_pick (S : BitVec 64) (wi : LImg) (inList : Bool) :
    RecCells S wi = (segBase S wi inList ↦₆₄* segWords wi inList) ∗ recRest S wi inList := by
  cases inList with
  | false => rfl
  | true =>
    show _ ∗ _ ∗ _ = _ ∗ _ ∗ _
    rw [← sepConj_assoc, sepConj_comm (((S + 1280#64) ↦₆₄* wi.lr)), sepConj_assoc]
    rfl

theorem recCells_seg (S : BitVec 64) (T : TabImg) (wi : LImg) (inList : Bool) (a n k : Nat) :
    RecCells S (segImg T wi inList a n k) =
      (segBase S wi inList ↦₆₄* segOut (tabOf T k) (segWords wi inList) a n) ∗ recRest S wi inList := by
  rw [recCells_pick S _ inList]
  cases inList <;> rfl

/-- The other two tables. -/
def tabRest (S : BitVec 64) (T : TabImg) (k : Nat) : SepProp :=
  if k = 1 then ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels ∗
      ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 3) T.exprs
  else if k = 2 then ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names ∗
      ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 3) T.exprs
  else ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names ∗
      ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels

theorem tabCells_pick (S : BitVec 64) (T : TabImg) {k : Nat} (h1 : 1 ≤ k) (h3 : k ≤ 3) :
    TabCells S T = ConLecheX86.Prove.Store.pointsToWords32 (tabAt S k) (tabOf T k) ∗ tabRest S T k := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rfl
  · show _ ∗ _ ∗ _ = _ ∗ _ ∗ _
    rw [← sepConj_assoc, sepConj_comm (ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names), sepConj_assoc]
    rfl
  · show _ ∗ _ ∗ _ = _ ∗ _ ∗ _
    rw [← sepConj_assoc, sepConj_comm (_ ∗ _)]
    rfl

theorem tabAcc_of [XHost] {S : BitVec 64} (h : TabAcc S) {k : Nat} (h1 : 1 ≤ k) (h3 : k ≤ 3) :
    WrOK (tabAt S k) (4 * tabLen) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- **A list of numbers in the list buffer, replaced.** -/
theorem natsAt_seg {m : IdRen} {T : List (BitVec 32)} (hT : TabOK m T) {wi wi' : LImg} {ptr : BitVec 64} {cnt o : Nat}
    {xs : List Nat} (h : NatsAt wi ptr cnt xs) (ho : ptr = wi.c.LA.b + BitVec.ofNat 64 (8 * o))
    (hon : o + cnt ≤ wi.c.LA.n) (hlen : wi.c.LA.n ≤ wi.c.LA.W.length)
    (hb : wi'.c.LA.b = wi.c.LA.b) (hn : wi'.c.LA.n = wi.c.LA.n) (hW : wi'.c.LA.W = segOut T wi.c.LA.W o cnt)
    (hwin : (wi.c.LA.W.drop o).take xs.length = xs.map (BitVec.ofNat 64)) :
    NatsAt wi' ptr cnt (xs.map m.word) := by
  obtain ⟨h1, h2, -⟩ := h
  have hword : ∀ v, m.word v < 2 ^ 64 := by
    intro v
    by_cases hv : v < 2 ^ 64
    · have := hT.word (BitVec.ofNat 64 v)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
      rw [← this]; exact (wordOf T _).isLt
    · unfold IdRen.word
      rw [hT.out v (by unfold tabLen; omega)]; decide
  refine ⟨by rw [List.length_map]; exact h1, ?_, o, by rw [hb]; exact ho, by rw [List.length_map, hn]; omega, ?_⟩
  · intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact hword u
  · rw [List.length_map, hW]
    have hta : (wi.c.LA.W.take o).length = o := by rw [List.length_take]; omega
    have hdl : (((wi.c.LA.W.drop o).take cnt).map (wordOf T)).length = cnt := by
      rw [List.length_map, List.length_take, List.length_drop]; omega
    unfold segOut
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (Nat.le_of_eq hta),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), h1, hwin,
      List.map_map, List.map_map]
    refine List.map_congr_left (fun v hv => ?_)
    refine BitVec.eq_of_toNat_eq ?_
    show (wordOf T (BitVec.ofNat 64 v)).toNat = (BitVec.ofNat 64 (m.word v)).toNat
    rw [hT.word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h2 v hv), Nat.mod_eq_of_lt (hword v)]

end ConLecheX86.Prove.F1.Rn
