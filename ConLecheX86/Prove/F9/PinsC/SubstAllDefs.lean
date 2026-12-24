import ConLecheX86.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.Prove.F9.PinsC.SubstMemo
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Env.Step
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Vec
import X86WP.Heap.Extra
import X86WP.Attr
import X86WP.Rules.Gap.Stack
import X86WP.Rules.Gap.Norm
import X86WP.Heap.Words

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

/-! ## The contract proved -/

variable [XHost]

/-! ## The hypotheses -/

/-- The compound nodes (the walk's memoised arms). -/
def Comp : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True
  | _ => False

/-! ## The cut table -/

/-- The node at `e` is compound. -/
def IsComp (st : Store) (e : Handle) : Prop := ∃ v, st.viewE? e = some v ∧ Comp v

/-- The four words pushed by the compound arm (the caller's `rbx rbp r12 r13`). -/
def Pushed4 (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The 24-byte frame, unwritten: word 1's cell, word 3's cell, the two u32 results. -/
def FrM (t : MachineData) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 36#64) 4

/-- The frame with word 1 of the visited node written. -/
def FrW (t : MachineData) (w : BitVec 64) : SepProp :=
  ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 36#64) 4

/-! ## Shared facts -/

/-- `sat_open1`: the post of a call opened. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1` under a WP judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem cacheWordsQ_lt (v : Node) : ∀ w ∈ cacheWordsQ v, w < v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp [cacheWordsQ, Node.words] <;> (try split) <;> omega

end ConLecheX86.Prove.F9.PinsC.SCA
