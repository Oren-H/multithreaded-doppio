-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.M4b.GenRec
import ConLecheX86.Prove.F11.G4T.ASpec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.G4.P4.BlockModel

set_option linter.unusedSectionVars false

variable {σ : Type} [IndCtx σ]

/-- Every `.ok` answer of `m` satisfies `Q`. -/
def Ok {α : Type} (m : AM σ α) (Q : α → Prop) : Prop := ∀ s v s', m s = .ok (v, s') → Q v

theorem ok_bind {α β : Type} {m : AM σ α} {f : α → AM σ β} {P : α → Prop} {Q : β → Prop}
    (hm : Ok m P) (hf : ∀ a, P a → Ok (f a) Q) : Ok (m >>= f) Q := by
  intro s v s' h
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hms : m s with
  | error x => rw [hms] at h; cases h
  | ok p => rw [hms] at h; exact hf p.1 (hm s p.1 p.2 hms) p.2 v s' h

theorem ok_bind' {α β : Type} {m : AM σ α} {f : α → AM σ β} {Q : β → Prop}
    (hf : ∀ a, Ok (f a) Q) : Ok (m >>= f) Q :=
  ok_bind (P := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => hf a)

theorem ok_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Ok (pure a : AM σ α) Q := by
  intro s v s' hr
  have e : (pure a : AM σ α) s = .ok (a, s) := rfl
  rw [e] at hr
  cases hr
  exact h

theorem ok_fail {α : Type} {e : CheckError} {Q : α → Prop} : Ok (fail e : AM σ α) Q := by
  intro s v s' h; cases h

theorem ok_failDanglingE {α : Type} {Q : α → Prop} : Ok (failDanglingE : AM σ α) Q := ok_fail

theorem ok_mono {α : Type} {m : AM σ α} {P Q : α → Prop} (h : Ok m P) (hPQ : ∀ a, P a → Q a) : Ok m Q :=
  fun s v s' hr => hPQ v (h s v s' hr)

/-! ## The lists -/

theorem ok_mapM_length {α β : Type} (f : α → AM σ β) :
    ∀ l : List α, Ok (l.mapM f) (fun vs => vs.length = l.length)
  | [] => by rw [List.mapM_nil]; exact ok_pure rfl
  | a :: l => by
    rw [List.mapM_cons]
    refine ok_bind' fun _ => ok_bind (ok_mapM_length f l) fun vs hvs => ok_pure ?_
    simp [hvs]

theorem ok_filterMapM {α β : Type} (f : α → AM σ (Option β)) (P : β → Prop)
    (hf : ∀ a, Ok (f a) (fun o => ∀ b, o = some b → P b)) :
    ∀ l : List α, Ok (l.filterMapM f) (fun bs => ∀ b ∈ bs, P b)
  | [] => by rw [List.filterMapM_nil]; exact ok_pure (fun _ h => absurd h List.not_mem_nil)
  | a :: l => by
    rw [List.filterMapM_cons]
    refine ok_bind (hf a) fun o ho => ?_
    split
    · exact ok_filterMapM f P hf l
    · rename_i b
      refine ok_bind (ok_filterMapM f P hf l) fun bs hbs => ok_pure ?_
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho _ rfl
      · exact hbs x hx

/-! ## `classOfMotiveVar` -/

theorem classOfMotiveVar_lt {nP : Nat} {mp : List Nat} {p c : Nat} (h : classOfMotiveVar nP mp p = some c) :
    c < mp.length := by
  unfold classOfMotiveVar at h
  split at h
  · exact (List.findIdx?_eq_some_iff_getElem.1 h).1
  · cases h

/-! ## `classReadRecCls` -/

/-! ## `classReadMinor`, `classReadSlot` -/

/-- The prefix's facts: every ih pair's class is below the motives before the slots (`k`) and in them. -/
def SlotsOK (k : Nat) (sls : List ClassSlot) : Prop :=
  ∀ c C ihs, ClassSlot.minor c C ihs ∈ sls → ∀ q ∈ ihs, q.2 < k + (ClassRead.classes sls).length

theorem slotsOK_nil (k : Nat) : SlotsOK k [] := fun _ _ _ h => absurd h List.not_mem_nil

theorem slotsOK_motive {k : Nat} {key : ClassKey} {rest : List ClassSlot} (h : SlotsOK (k + 1) rest) :
    SlotsOK k (.motive key :: rest) := by
  intro c C ihs hm q hq
  have e : (ClassRead.classes (.motive key :: rest)).length = (ClassRead.classes rest).length + 1 := by
    simp [ClassRead.classes]
  rw [e]
  rcases List.mem_cons.1 hm with h1 | h1
  · cases h1
  · have := h c C ihs h1 q hq; omega

theorem slotsOK_minor {k : Nat} {c0 : Nat} {C0 : Handle} {ihs0 : List (Nat × Nat)} {rest : List ClassSlot}
    (h0 : ∀ q ∈ ihs0, q.2 < k) (h : SlotsOK k rest) : SlotsOK k (.minor c0 C0 ihs0 :: rest) := by
  intro c C ihs hm q hq
  have e : (ClassRead.classes (.minor c0 C0 ihs0 :: rest)).length = (ClassRead.classes rest).length := by
    simp [ClassRead.classes]
  rw [e]
  rcases List.mem_cons.1 hm with h1 | h1
  · cases h1; have := h0 q hq; omega
  · exact h c C ihs h1 q hq

/-! ## `classRead` -/

/-- The motive test of `classRead`'s `motPos`. -/
def isMot : Option ClassSlot → Bool
  | some (.motive _) => true
  | _ => false

theorem isMot_motive (k : ClassKey) : isMot (some (.motive k)) = true := rfl
theorem isMot_minor (c : Nat) (C : Handle) (ihs : List (Nat × Nat)) : isMot (some (.minor c C ihs)) = false := rfl

theorem motPos_length : ∀ l : List ClassSlot,
    ((List.range l.length).filter (fun s => isMot l[s]?)).length = (ClassRead.classes l).length
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have e : ((fun s => isMot (a :: l)[s]?) ∘ Nat.succ) = fun s => isMot l[s]? := by
      funext s; simp
    rw [e]
    have hc : ∀ a : ClassSlot, ClassRead.classes (a :: l) =
        (match a with | .motive k => [k] | .minor _ _ _ => []) ++ ClassRead.classes l := by
      intro a; cases a <;> rfl
    rw [hc]
    cases a with
    | motive k =>
      rw [List.getElem?_cons_zero, isMot_motive, if_pos rfl, List.length_cons, List.length_map, motPos_length l]
      rfl
    | minor c C ihs =>
      rw [List.getElem?_cons_zero, isMot_minor, if_neg (by decide), List.length_map, motPos_length l]
      rfl

/-- The pre-pass's facts: one class per recursor, each a motive's, every ih pair's class a motive's. -/
def RdFacts (recs : List RecShape) (rd : ClassRead) : Prop :=
  rd.recCls.length = recs.length ∧ (∀ c ∈ rd.recCls, c < (ClassRead.classes rd.slots).length) ∧
    G4T.ClassesCtors.IhRange rd (ClassRead.classes rd.slots).length

/-! ## `classMajors`, `checkBlockClasses` -/

end ConLecheX86.Prove.F11.G4.P4.BlockModel
