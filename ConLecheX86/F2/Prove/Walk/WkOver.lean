import ConLecheX86.Hand.Memo.WkLookCode
import ConLecheX86.F2.Prove.Walk.WnGBase
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem wpS_call_any {l : String} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ F) (hw : WrOK (s.regs.rsp.toBitVec - 8#64) 8)
    (h : ∀ j, XInfixAt rest j → ∀ m, m ⊨ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ (Host.addrOf j).toBitVec) ∗ F → E (Kraken.Labels.label! l) { callEntry s 0 with dmem := m }) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest) Q E s (Satisfies P) := by
  intro m hm k hk
  have hrest : XInfixAt rest (k + 1) := XInfixAt.append_right (a := [_]) hk
  have h1 := sat_split_region (by decide) (Satisfies.mono hP hm)
  refine call_step (i := 0) (s := { s with dmem := m }) hk rfl (X86WP.tgt_label (M := fun _ => True) m trivial _) h1 hw ?_
  refine Eventually.done _ (Or.inr ?_)
  rw [Int64.ofBitVec_toBitVec]
  obtain ⟨bs, hbs, hm1⟩ := Kraken.Stack.Owned.elim h1
  exact h (k + 1) hrest _ (sat_join_retCell (Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ _))

omit [XHost] in
theorem sat_open_out {α : Type} {A F : SepProp} {φ : α → Prop} {B : α → SepProp} {m : DataMem} (h : m ⊨ A ∗ ((∃∗ v, ⌜φ v⌝ ∗ B v) ∗ F)) : ∃ v, φ v ∧ m ⊨ A ∗ (B v ∗ F) := by
  obtain ⟨g, hh, hk⟩ := h
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨v, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ v⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨v, hh.1, g, hh.2, hk⟩

def LookRunsAt (l : String) : Prop :=
  ∀ (x : Args) (R : SepProp) (ra : Int64) (t : MachineData), lookC.args x t.noMem → lookC.acc x t.noMem → t.df = false → StackOK 16 t →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (NumCells t.regs.r14.toBitVec x.c ∗ R)) →
      Runs (Kraken.Labels.label! l) t (lookC.Outcome 16 x R ra t)

theorem door_runs_at {w l : String} {rest : Program} {k : Nat}
    (hk : XInfixAt (.label w :: .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest) k)
    (look : LookRunsAt l) {x : Args} {s : MachineData} {F : SepProp} {post : MachineState → Prop} (hargs : lookC.args x s.noMem) (hacc : lookC.acc x s.noMem) (hdf : s.df = false)
    (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64)) (hm : s.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), Out x s s' v → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) → Runs (Host.addrOf j) s' post) :
    Runs (Kraken.Labels.label! w) s post := by
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk (label_addr (j := 0) hk rfl) hm ?_
  refine wpS_label ?_
  have hspl := memRegion_split_top (d := 24) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have e16 : s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_call_any (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 16 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F)) (Entails.of_eq (by rw [hspl, sepConj_assoc]))
    (StackAt.ret_below hst) fun j hj m hm' => ?_
  have hrs : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s 0
  refine runs_trans (look x F (Host.addrOf j) { callEntry s 0 with dmem := m } hargs hacc hdf
    (by show StackAt 16 (callEntry s 0).regs.rsp.toBitVec; rw [hrs]; exact hst)
    (by show m ⊨ ((callEntry s 0).regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion ((callEntry s 0).regs.rsp.toBitVec - _) 16 ∗ _; rw [hrs, ← e16]; exact hm')) fun st hst => ?_
  obtain ⟨s', pc⟩ := st
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5, h6⟩ | ⟨h1, -⟩ := hst
  · have hpc : pc = Host.addrOf j := hpc
    rw [hpc]
    have h7 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm1 => sat_join_owned (n := 16) (by decide) hm1) h4)
    rw [hrs, ← e16, ← sepConj_assoc, ← hspl] at h7
    obtain ⟨v, ho, h9⟩ := sat_open_out h7
    refine h j hj s' v ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩ ?_ h3 h2 h5 h6 h9
    apply UInt64.toBitVec_inj.mp
    rw [h1]
    show (callEntry s 0).regs.rsp.toBitVec + 8 = _
    rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact h1.elim

theorem door_runs {w : String} {rest : Program} {k : Nat}
    (hk : XInfixAt (.label w :: .instr (.regular .W64 .W64 (.call (.rel (.sub (.label "wk_look") .after_current_instruction)))) :: rest) k)
    (look : LookRuns) {x : Args} {s : MachineData} {F : SepProp} {post : MachineState → Prop} (hargs : lookC.args x s.noMem) (hacc : lookC.acc x s.noMem) (hdf : s.df = false)
    (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64)) (hm : s.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), Out x s s' v → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) → Runs (Host.addrOf j) s' post) :
    Runs (Kraken.Labels.label! w) s post := door_runs_at hk look hargs hacc hdf hst hm h

end ConLecheX86.F2.Prove.Walk.Wn.Look
