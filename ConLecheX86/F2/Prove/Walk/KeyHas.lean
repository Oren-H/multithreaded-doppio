import ConLecheX86.F2.Prove.Walk.KeyMemo

open Kraken.X64

open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

namespace ConLecheX86.F2.Prove.Walk.Wn.Key

def Has (c : NumSt) (k : BitVec 64) (r : BitVec 32) : Prop :=
  (∃ j, j < wnSlots ∧ nKey c.wn j = k ∧ nRes c.wn j = r) ∨ ∃ p, IsSlot c.wk.tab p ∧ c.wk.cnt (aW c.wk.tab p) ∧ kW c.wk.tab p = k ∧ aRes (aW c.wk.tab p) = r

theorem first_has (c : NumSt) : First (Has c) c.wn := fun j hj => .inl ⟨j, hj, rfl, rfl⟩

theorem second_has (c : NumSt) : Second (Has c) c.wk := fun p hp hc => .inr ⟨p, hp, hc, rfl, rfl⟩

theorem has_of {Q : BitVec 64 → BitVec 32 → Prop} {c : NumSt} (h1 : First Q c.wn) (h2 : Second Q c.wk) {k : BitVec 64} {r : BitVec 32} (h : Has c k r) : Q k r := by
  rcases h with ⟨j, hj, rfl, rfl⟩ | ⟨p, hp, hc, rfl, rfl⟩
  · exact h1 j hj
  · exact h2 p hp hc

theorem has_put {c : NumSt} (h : NumOK c) {i : Place} (hi : IsPlace i) {k : BitVec 64} {r : BitVec 32} {k' : BitVec 64} {r' : BitVec 32} (hh : Has (putK c i k r) k' r') :
    (k' = k ∧ r' = r) ∨ Has c k' r' := by
  have h1 : First (fun k' r' => (k' = k ∧ r' = r) ∨ Has c k' r') c.wn := (first_has c).mono fun _ _ => .inr
  have h2 : Second (fun k' r' => (k' = k ∧ r' = r) ∨ Has c k' r') c.wk := (second_has c).mono fun _ _ => .inr
  refine has_of (Q := fun k' r' => (k' = k ∧ r' = r) ∨ Has c k' r') ?_ ?_ hh
  · cases i with
    | own j => exact h1.put h.len hi (.inl ⟨rfl, rfl⟩)
    | far p => exact h1
  · cases i with
    | own j => exact h2
    | far p => exact h2.put (WkPlace.slot hi h.wk) (.inl ⟨rfl, rfl⟩)

theorem has_look {c : NumSt} {w : WkSt} (h : Second (Has c) w) {k : BitVec 64} {r : BitVec 32} (hh : Has (setWk c w) k r) : Has c k r :=
  has_of (c := setWk c w) (first_has c) h hh

theorem has_at {c : NumSt} {j : Nat} (hj : j < wnSlots) {k : BitVec 64} (hk : nKey c.wn j = k) : Has c k (nRes c.wn j) := .inl ⟨j, hj, hk, rfl⟩

theorem memo_iff {Q : BitVec 64 → BitVec 32 → Prop} {N : Nat} {c : NumSt} : Memo Q N c ↔ NumOK c ∧ c.num = N ∧ 1 ≤ N ∧ ∀ k r, Has c k r → Q k r :=
  ⟨fun h => ⟨h.ok, h.num, h.pos, fun _ _ => has_of h.first h.second⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (first_has c).mono h4, (second_has c).mono h4⟩⟩

structure Same (c c' : NumSt) : Prop where
  num : c'.num = c.num
  old : c'.old = c.old
  mark : c'.wk.mark = c.wk.mark

theorem Same.refl (c : NumSt) : Same c c := ⟨rfl, rfl, rfl⟩

theorem Same.trans {a b c : NumSt} (h1 : Same a b) (h2 : Same b c) : Same a c := ⟨h2.num.trans h1.num, h2.old.trans h1.old, h2.mark.trans h1.mark⟩

theorem Same.put (c : NumSt) (i : Place) (k : BitVec 64) (r : BitVec 32) : Same c (putK c i k r) := ⟨putK_num .., putK_old .., putK_mark ..⟩

theorem Same.look (c : NumSt) {w : WkSt} (h : w.mark = c.wk.mark) : Same c (setWk c w) := ⟨rfl, rfl, h⟩

variable {D D' : Nat → Prop} {N : Nat} {c c0 c' : NumSt} {e p : Nat}

def SeenLE (D : Nat → Prop) (N : Nat) (c : NumSt) (e : Nat) : Prop := ∀ e' r, Has c (keyP e' 0 N) r → e' < 2 ^ 32 → e' ≤ e → D e'

def KeepA (N : Nat) (c c' : NumSt) (e : Nat) : Prop := ∀ e' r, Has c' (keyP e' 0 N) r → e' < 2 ^ 32 → e < e' → Has c (keyP e' 0 N) r

structure ParS (D : Nat → Prop) (N : Nat) (c0 : NumSt) (p : Nat) (c : NumSt) : Prop where
  below : ∀ e' r, Has c (keyP e' 0 N) r → e' < 2 ^ 32 → e' < p → D e'
  above : KeepA N c0 c p

theorem KeepA.refl (N : Nat) (c : NumSt) (e : Nat) : KeepA N c c e := fun _ _ h _ _ => h

theorem KeepA.trans {c1 c2 : NumSt} (h1 : KeepA N c c1 e) (h2 : KeepA N c1 c2 e) : KeepA N c c2 e := fun e' r h he hl => h1 e' r (h2 e' r h he hl) he hl

theorem SeenLE.hit (h : SeenLE D N c e) {r : BitVec 32} (hh : Has c (keyP e 0 N) r) (he : e < 2 ^ 32) : D e := h e r hh he (Nat.le_refl _)

theorem SeenLE.look (h : SeenLE D N c e) {w : WkSt} (hw : Second (Has c) w) : SeenLE D N (setWk c w) e := fun e' r hh => h e' r (has_look hw hh)

theorem KeepA.look {w : WkSt} (hw : Second (Has c) w) (e : Nat) : KeepA N c (setWk c w) e := fun _ _ hh _ _ => has_look hw hh

theorem ParS.put (h : SeenLE D N c p) (hok : NumOK c) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hp : p < 2 ^ 32) {i : Place} (hi : IsPlace i) (r : BitVec 32) :
    ParS D N c p (putK c i (keyP p 0 N) r) := by
  refine ⟨fun e' r' hh he hl => ?_, fun e' r' hh he hl => ?_⟩
  · rcases has_put hok hi hh with ⟨hk, -⟩ | hh
    · exact absurd (keyP_inj he (by decide) hN1 hN hp (by decide) hN1 hN hk).1 (Nat.ne_of_lt hl)
    · exact h e' r' hh he (Nat.le_of_lt hl)
  · rcases has_put hok hi hh with ⟨hk, -⟩ | hh
    · exact absurd (keyP_inj he (by decide) hN1 hN hp (by decide) hN1 hN hk).1 (Nat.ne_of_gt hl)
    · exact hh

theorem ParS.pre (h : ParS D N c0 p c) {q : Nat} (hq : q < p) : SeenLE D N c q := fun e' r hh he hl => h.below e' r hh he (Nat.lt_of_le_of_lt hl hq)

theorem ParS.step (h : ParS D N c0 p c) {q : Nat} (hqp : q < p) (hD : ∀ e', D e' → D' e') (hm : SeenLE D' N c' q) (hk : KeepA N c c' q) : ParS D' N c0 p c' := by
  refine ⟨fun e' r hh he hl => ?_, fun e' r hh he hl => h.above e' r (hk e' r hh he (Nat.lt_trans hqp hl)) he hl⟩
  rcases Nat.lt_or_ge q e' with hq | hq
  · exact hD _ (h.below e' r (hk e' r hh he hq) he hl)
  · exact hm e' r hh he hq

theorem ParS.grow (h : ParS D N c0 p c) (hD : ∀ e', D e' → D' e') : ParS D' N c0 p c := ⟨fun e' r hh he hl => hD _ (h.below e' r hh he hl), h.above⟩

theorem ParS.post (h : ParS D N c0 p c) (hd : D p) : SeenLE D N c p ∧ KeepA N c0 c p := by
  refine ⟨fun e' r hh he hl => ?_, h.above⟩
  rcases Nat.lt_or_eq_of_le hl with hl | rfl
  · exact h.below e' r hh he hl
  · exact hd

end ConLecheX86.F2.Prove.Walk.Wn.Key
