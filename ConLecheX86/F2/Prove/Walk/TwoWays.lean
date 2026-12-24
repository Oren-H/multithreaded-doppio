import ConLecheX86.F2.Prove.Walk.WnC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk

def testP (X B A : String) : Program := ⸨prog|
❰X❱:
  testb $1, 96(%r14)
  jne ❰B❱
❰A❱:⸩

structure NoFlags {α : Type} (C : Contract α) : Prop where
  pre : ∀ x t f, C.pre x { t with status := f } = C.pre x t
  args : ∀ x t f, C.args x t → C.args x { t with status := f }
  acc : ∀ x t f, C.acc x t → C.acc x { t with status := f }
  post : ∀ x t f s, C.post x { t with status := f } s = C.post x t s
  res : ∀ x t f s, C.res x { t with status := f } s → C.res x t s
  ends : ∀ x t f a s, C.ends x { t with status := f } a s → C.ends x t a s

variable [XHost] {α : Type} {C : Contract α} {d : Nat}

theorem NoFlags.runs (hf : NoFlags C) {e : Int64} (h : C.Meets d e) {x : α} {R : SepProp} {ra : Int64} {t : MachineData} (hcall : Kraken.X64.SysV.Call d (C.pre x t.noMem ∗ R).Satisfies ra t)
    (hargs : C.args x t.noMem) (hacc : C.acc x t.noMem) (hstk : StackOK d t) (f : StatusFlags) : Runs e { t with status := f } (C.Outcome d x R ra t) := by
  have e : C.pre x ({ t with status := f } : MachineData).noMem = C.pre x t.noMem := hf.pre x t.noMem f
  refine h.use (x := x) (R := R) (ra := ra) (t := { t with status := f }) (by rw [e]; exact ⟨hcall.1, hcall.2.1, hcall.2.2⟩) (hf.args x t.noMem f hargs) (hf.acc x t.noMem f hacc) hstk
    fun st ho => Eventually.done _ ?_
  obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ | ⟨h1, h2⟩ := ho
  · refine Or.inl ⟨h1, ⟨h2, h3, h4, ?_⟩, Kept.intro, hf.res x t.noMem f _ h7⟩
    have e : C.post x ({ t with status := f } : MachineData).noMem st.data.noMem = C.post x t.noMem st.data.noMem := hf.post x t.noMem f st.data.noMem
    rw [← e]; exact h5
  · exact Or.inr ⟨hf.ends x t.noMem f _ _ h1, h2⟩

theorem wpS_label {l : String} {p : Program} {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → Runs (Kraken.Labels.label! l) { s with dmem := m } T) : wpS (.label l :: p) Q (fun a s' => Runs a s' T) s M := by
  intro m hm k hk
  refine Eventually.done _ (Or.inr ?_)
  have e := label_addr hk (j := 0) (l := l) rfl
  rw [Nat.add_zero] at e
  show Runs (Host.addrOf k) _ T
  rw [← e]; exact h m hm

theorem two_ways_of {X : String} {p : Program} {k : Nat} {a b : Int64} (hk : XInfixAt (.label X :: p) k) (hf : NoFlags C) (hA : C.Meets d a) (hB : C.Meets d b)
    (htest : ∀ (x : α) (R : SepProp) (t : MachineData) (Q : MachineData → Prop) (T : MachineState → Prop), t.dmem ⊨ C.pre x t.noMem ∗ R → C.args x t.noMem → C.acc x t.noMem →
      (∀ f, Runs a { t with status := f } T) → (∀ f, Runs b { t with status := f } T) → wpS (.label X :: p) Q (fun e s => Runs e s T) t (fun m => m = t.dmem)) :
    C.Meets d (Kraken.Labels.label! X) := by
  intro x R ra t hcall hargs hacc hstk
  have hsat : t.dmem ⊨ C.pre x t.noMem ∗ R := satisfies_of_sep_right (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => satisfies_of_sep_right h) hcall.2.2)
  have e := label_addr hk (j := 0) (l := X) rfl
  rw [Nat.add_zero] at e
  rw [e]
  exact runs_of_wpS_cont (s := t) (m := t.dmem) (M := fun m => m = t.dmem) hk rfl
    (htest x R t _ _ hsat hargs hacc (fun f => hf.runs hA hcall hargs hacc hstk f) fun f => hf.runs hB hcall hargs hacc hstk f)

omit [XHost] in
theorem rdLow_of {t : MachineData} {P R F : SepProp} {a v : BitVec 64} (hsat : t.dmem ⊨ P ∗ R) (hc : P ⊢ (a ↦₆₄ v) ∗ F) : MemRd (fun m => m = t.dmem) a .W8 (v.setWidth 8) := by
  intro m hm; subst hm
  exact MemRd.of_pts64_low (w := .W8) (P := P ∗ R) (F := F ∗ R) (entails_trans (sepConj_mono_left hc) (Entails.of_eq (sepConj_assoc _ _ _))) _ hsat

theorem two_ways {X A B : String} {k : Nat} (hk : XInfixAt (testP X B A) k) (hf : NoFlags C) (hcell : ∀ x t, C.args x t → ∃ (v : BitVec 64) (F : SepProp), C.pre x t ⊢ ((t.regs.r14.toBitVec + 96#64) ↦₆₄ v) ∗ F)
    (hrd : ∀ x t, C.args x t → C.acc x t → RdOK (t.regs.r14.toBitVec + 96#64) 8) (hA : C.Meets d (Kraken.Labels.label! A)) (hB : C.Meets d (Kraken.Labels.label! B)) : C.Meets d (Kraken.Labels.label! X) := by
  refine two_ways_of hk hf hA hB fun x R t Q T hsat hargs hacc ha hb => ?_
  obtain ⟨v, F, hc⟩ := hcell x t.noMem hargs
  have hr : RdOK (t.regs.r14.toBitVec + 96#64) 1 := (hrd x t.noMem hargs hacc).within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hmr : MemRd (fun m => m = t.dmem) (t.regs.r14.toBitVec + 96#64) .W8 (v.setWidth 8) := rdLow_of hsat hc
  xstep 3
  · exact fun m hm => by subst hm; exact hb _
  · exact wpS_label fun m hm => by subst hm; exact ha _

end ConLecheX86.F2.Prove.Walk
