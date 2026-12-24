import ConLecheX86.F2.Prove.Walk.WnSlot
import ConLecheX86.Hand.Memo.WkLookCode
import ConLecheX86.F2.Prove.Walk.KeyDownTo
import ConLecheX86.F2.Prove.Walk.LeafCode

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.Hand.Kept (wnStep)
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk)

namespace ConLecheX86.F2.Prove.Walk.Wn.Key

def KeyOf (N : Nat) (k : BitVec 64) : Prop := KeyLe N k ∧ ¬ KeyLe (N - 1) k

/-! ## The laws -/

variable {Q Q' : BitVec 64 → BitVec 32 → Prop} {N : Nat}

def First (Q : BitVec 64 → BitVec 32 → Prop) (wn : List (BitVec 64)) : Prop := ∀ j, j < wnSlots → Q (nKey wn j) (nRes wn j)

def Second (Q : BitVec 64 → BitVec 32 → Prop) (w : WkSt) : Prop := ∀ p, IsSlot w.tab p → w.cnt (aW w.tab p) → Q (kW w.tab p) (aRes (aW w.tab p))

theorem First.mono {wn : List (BitVec 64)} (h : First Q wn) (hQ : ∀ k r, Q k r → Q' k r) : First Q' wn := fun j hj => hQ _ _ (h j hj)

theorem First.start {wn : List (BitVec 64)} (h : NFresh N wn) (hQ : ∀ k r, KeyLe N k → Q k r) : First Q wn := fun j hj => hQ _ _ (h j hj)

theorem First.put {wn : List (BitVec 64)} (h : First Q wn) (hl : wn.length = wnWords) {p : Nat} (hp : p < wnSlots) {k : BitVec 64} {r : BitVec 32} (hs : Q k r) : First Q (nPut wn p k r) := by
  intro j hj
  rw [nKey_put hl hp hj]
  by_cases hjs : j = p
  · subst hjs; rw [ite_eq_left rfl, nRes_put_self hl hj]; exact hs
  · rw [ite_eq_right hjs, nRes_put_ne hl hp hj hjs]; exact h j hj

theorem Second.mono {w : WkSt} (h : Second Q w) (hQ : ∀ k r, Q k r → Q' k r) : Second Q' w := fun p hp hc => hQ _ _ (h p hp hc)

theorem Second.start {w : WkSt} (h : WkOK N w) (hQ : ∀ k r, KeyLe N k → Q k r) : Second Q w := fun p hp hc => hQ _ _ (h.fresh p hp hc)

theorem Second.hint {w : WkSt} (h : Second Q w) (a b c : BitVec 32) (ns : List (BitVec 64)) (mk ac tk : BitVec 64) (kp : BitVec 32) : Second Q ⟨a, w.turn, b, c, w.tab, ns, mk, ac, tk, kp⟩ := h

theorem Second.take {w : WkSt} (h : Second Q w) {p : Nat} (hp : IsSlot w.tab p) (k : BitVec 64) : Second Q { w with tab := putKA w.tab p k (takenW w.turn) } := by
  intro i hi hc
  have hi' : IsSlot w.tab i := isSlot_putKA.mp hi
  change w.cnt (aW (putKA w.tab p k (takenW w.turn)) i) at hc
  show Q (kW (putKA w.tab p k (takenW w.turn)) i) (aRes (aW (putKA w.tab p k (takenW w.turn)) i))
  by_cases h1 : i = p
  · subst h1; rw [aW_put_self hp] at hc; exact absurd (aRes_takenW w.turn) hc.2
  · rw [aW_put_ne h1] at hc ⊢; rw [kW_put_ne h1]; exact h i hi' hc

theorem Second.put {w : WkSt} (h : Second Q w) {p : Nat} (hp : IsSlot w.tab p) {k : BitVec 64} {r : BitVec 32} (hs : Q k r) :
    Second Q { w with tab := putKA w.tab p k (ansW (aW w.tab p) r) } := by
  intro i hi hc
  have hi' : IsSlot w.tab i := isSlot_putKA.mp hi
  change w.cnt (aW (putKA w.tab p k (ansW (aW w.tab p) r)) i) at hc
  show Q (kW (putKA w.tab p k (ansW (aW w.tab p) r)) i) (aRes (aW (putKA w.tab p k (ansW (aW w.tab p) r)) i))
  by_cases h1 : i = p
  · subst h1; rw [aW_put_self hp, kW_put_self hp, aRes_ansW]; exact hs
  · rw [aW_put_ne h1] at hc ⊢; rw [kW_put_ne h1]; exact h i hi' hc

theorem wkOK_put {w : WkSt} (h : WkOK N w) {p : Nat} (hp : IsSlot w.tab p) {k : BitVec 64} (hk : KeyLe N k) {a : BitVec 64} (ha : (aMark a).toNat ≤ w.turn.toNat) :
    WkOK N { w with tab := putKA w.tab p k a } := by
  refine ⟨(length_putKA _ _ _ _).trans h.len, h.nlen, fun i hi => ?_, fun i hi hc => ?_⟩
  · have hi' : IsSlot w.tab i := isSlot_putKA.mp hi
    show (aMark (aW (putKA w.tab p k a) i)).toNat ≤ w.turn.toNat
    by_cases h1 : i = p
    · subst h1; rw [aW_put_self hp]; exact ha
    · rw [aW_put_ne h1]; exact h.turns i hi'
  · have hi' : IsSlot w.tab i := isSlot_putKA.mp hi
    change w.cnt (aW (putKA w.tab p k a) i) at hc
    show KeyLe N (kW (putKA w.tab p k a) i)
    by_cases h1 : i = p
    · subst h1; rw [kW_put_self hp]; exact hk
    · rw [aW_put_ne h1] at hc; rw [kW_put_ne h1]; exact h.fresh i hi' hc

theorem wkOK_take {w : WkSt} (h : WkOK N w) {p : Nat} (hp : IsSlot w.tab p) {k : BitVec 64} (hk : KeyLe N k) : WkOK N { w with tab := putKA w.tab p k (takenW w.turn) } :=
  wkOK_put h hp hk (by rw [aMark_takenW]; exact Nat.le_refl _)

def putK (c : NumSt) (i : Place) (k : BitVec 64) (res : BitVec 32) : NumSt :=
  match i with
  | .own j => { c with wn := nPut c.wn j k res }
  | .far p => { c with wk := { c.wk with tab := putKA c.wk.tab p k (ansW (aW c.wk.tab p) res) } }

@[simp] theorem putK_num (c : NumSt) (i : Place) (k : BitVec 64) (res : BitVec 32) : (putK c i k res).num = c.num := by cases i <;> rfl
@[simp] theorem putK_old (c : NumSt) (i : Place) (k : BitVec 64) (res : BitVec 32) : (putK c i k res).old = c.old := by cases i <;> rfl
@[simp] theorem putK_mark (c : NumSt) (i : Place) (k : BitVec 64) (res : BitVec 32) : (putK c i k res).wk.mark = c.wk.mark := by cases i <;> rfl

theorem numOK_putK {c : NumSt} (h : NumOK c) {i : Place} (hi : IsPlace i) {k : BitVec 64} (hk : KeyLe c.num k) (res : BitVec 32) : NumOK (putK c i k res) := by
  cases i with
  | own j =>
    refine ⟨h.num, h.old, (length_nPut _ _ _ _).trans h.len, fun i hi' => ?_, h.wk⟩
    show KeyLe c.num (nKey (nPut c.wn j k res) i)
    rw [nKey_put h.len hi hi']
    split
    · exact hk
    · exact h.fresh i hi'
  | far p =>
    have hs := WkPlace.slot hi h.wk
    exact ⟨h.num, h.old, h.len, h.fresh, wkOK_put h.wk hs hk (by rw [aMark_ansW]; exact h.wk.turns _ hs)⟩

structure Memo (Q : BitVec 64 → BitVec 32 → Prop) (N : Nat) (c : NumSt) : Prop where
  ok : NumOK c
  num : c.num = N
  pos : 1 ≤ N
  first : First Q c.wn
  second : Second Q c.wk

theorem Memo.lt {c : NumSt} (h : Memo Q N c) : N < 2 ^ 16 := h.num ▸ h.ok.num

theorem Memo.mono {c : NumSt} (h : Memo Q N c) (hQ : ∀ k r, Q k r → Q' k r) : Memo Q' N c := ⟨h.ok, h.num, h.pos, h.first.mono hQ, h.second.mono hQ⟩

theorem Memo.put {c : NumSt} (h : Memo Q N c) {i : Place} (hi : IsPlace i) {k : BitVec 64} (hk : KeyOf N k) {r : BitVec 32} (hs : Q k r) : Memo Q N (putK c i k r) := by
  refine ⟨numOK_putK h.ok hi (by rw [h.num]; exact hk.1) r, (putK_num ..).trans h.num, h.pos, ?_, ?_⟩
  · cases i with
    | own j => exact h.first.put h.ok.len hi hs
    | far p => exact h.first
  · cases i with
    | own j => exact h.second
    | far p => exact h.second.put (WkPlace.slot hi h.ok.wk) hs

theorem Memo.hit {c : NumSt} (h : Memo Q N c) {j : Nat} (hj : j < wnSlots) {k : BitVec 64} (hk : nKey c.wn j = k) : Q k (nRes c.wn j) := hk ▸ h.first j hj

theorem Memo.start {c : NumSt} (h : NumOK c) (hN : c.num + 1 < 2 ^ 16) (hQ : ∀ k r, KeyLe c.num k → Q k r) : Memo Q (c.num + 1) { c with num := c.num + 1 } :=
  ⟨h.next hN, rfl, Nat.le_add_left _ _, First.start h.fresh hQ, Second.start h.wk hQ⟩

theorem Memo.cleared {M : Nat} {c : NumSt} (h : WkOK M c.wk) (ht : c.wk.turn.toNat + 1 < 2 ^ 32) (hQ : ∀ k r, KeyLe 0 k → Q k r) : Memo Q 1 c.cleared :=
  ⟨NumOK.cleared h ht, rfl, Nat.le_refl _, First.start (NFresh.zero 0 _) hQ, Second.start (wk_cleared h ht 0) hQ⟩

theorem Memo.look {c : NumSt} (h : Memo Q N c) {w : WkSt} (hw : WkOK N w) (hs : Second Q w) : Memo Q N (setWk c w) :=
  ⟨⟨h.ok.num, h.ok.old, h.ok.len, h.ok.fresh, by show WkOK c.num w; rw [h.num]; exact hw⟩, h.num, h.pos, h.first, hs⟩

def Says (D B N : Nat) (P : Nat → Nat → BitVec 32 → Prop) (k : BitVec 64) (r : BitVec 32) : Prop := ∀ e d, k = keyD D e d N → e < 2 ^ 32 → d ≤ B → P e d r

variable {D B : Nat} {P P' : Nat → Nat → BitVec 32 → Prop}

theorem Says.get {e d : Nat} {r : BitVec 32} (h : Says D B N P (keyD D e d N) r) (he : e < 2 ^ 32) (hd : d ≤ B) : P e d r := h e d rfl he hd

theorem Says.mono (hP : ∀ e d r, P e d r → P' e d r) (k : BitVec 64) (r : BitVec 32) (h : Says D B N P k r) : Says D B N P' k r := fun e d hk he hd => hP _ _ _ (h e d hk he hd)

theorem Says.mkP {e d : Nat} {r : BitVec 32} (he : e < 2 ^ 32) (hd : d ≤ 65535) (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (h : P e d r) : Says (2 ^ 32) 65535 N P (keyP e d N) r := by
  intro e' d' hk he' hd'
  obtain ⟨rfl, rfl, -⟩ := keyP_inj he hd hN1 hN he' hd' hN1 hN hk
  exact h

theorem Says.oldP {M : Nat} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) (hM : M < N) (k : BitVec 64) (r : BitVec 32) (h : KeyLe M k) : Says (2 ^ 32) 65535 N P k r := by
  intro e d hk he hd
  exact absurd (h.mono (by omega : M ≤ N - 1)) (hk ▸ (keyP_of he hd hN1 hN).2)

theorem raise_lt {N : Nat} (hN : N < 2 ^ 16) (h : decide (4294967296 ≤ 65536 + (numW N).toNat) = false) : N + 1 < 2 ^ 16 := by
  rw [numW_toNat hN, decide_eq_false_iff_not] at h
  omega

theorem raise_ge {N : Nat} (hN : N < 2 ^ 16) (h : decide (4294967296 ≤ 65536 + (numW N).toNat) = true) : ¬ N + 1 < 2 ^ 16 := by
  rw [numW_toNat hN, decide_eq_true_eq] at h
  omega

structure KArgs where
  Q : BitVec 64 → BitVec 32 → Prop
  key : BitVec 64
  c : NumSt

structure KOut (x : KArgs) (t s : MachineData) (w : WkSt) : Prop where
  ok : WkOK x.c.num w
  inv : Second x.Q w
  hit : s.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, s.regs.rax.toBitVec = r.setWidth 64 ∧ x.Q x.key r
  mark : w.mark = x.c.wk.mark
  place : s.regs.rax.toBitVec = 0#64 → s.regs.rcx = t.regs.rcx ∨ ∃ j, WkPlace j ∧ s.regs.rcx.toBitVec = wkOff j

def lookKC [XHost] : Contract KArgs where
  pre x t := NumCells t.regs.r14.toBitVec x.c
  args x t := NumOK x.c ∧ 1 ≤ x.c.num ∧ Second x.Q x.c.wk ∧ KeyLe x.c.num x.key ∧ t.regs.rdx.toBitVec = x.key
  post x t s := ∃∗ w : WkSt, ⌜KOut x t s w⌝ ∗ NumCells t.regs.r14.toBitVec (setWk x.c w)
  res _ t s := s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx
  ends _ _ _ _ := False
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WkAcc t.regs.r14.toBitVec

def KLookOnly [XHost] : Prop :=
  ∀ (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData), lookKC.args x t.noMem → lookKC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! "wk_look") t (lookKC.Outcome 16 x R ra t)

def KLookRuns [XHost] : Prop := KLookOnly ∧ ∃ k, X86WP.XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode k

def askKC [XHost] : Contract KArgs :=
  { lookKC with
    post := fun x t _ => NumCells t.regs.r14.toBitVec x.c
    res := fun x t s => (s.regs.rax.toBitVec ≠ 0#64 → ∃ r : BitVec 32, s.regs.rax.toBitVec = r.setWidth 64 ∧ x.Q x.key r) ∧
      s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx }

def KAskRuns [XHost] : Prop :=
  ∀ (x : KArgs) (R : SepProp) (ra : Int64) (t : MachineData), askKC.args x t.noMem → askKC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! "wk_ask") t (askKC.Outcome 16 x R ra t)

end ConLecheX86.F2.Prove.Walk.Wn.Key
