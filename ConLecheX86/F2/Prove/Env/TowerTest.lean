import ConLecheX86.F2.Prove.Env.FieldApp
import ConLecheX86.F2.Prove.Env.LitGroupTest

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (wpS_rd)
open ConLecheX86.F2.Prove.F11.G0.PiResult (node_facts tag_byte)

namespace ConLecheX86.F2.Prove.Env.Tests

variable [XHost]

open Tbl

/-! ## `byte_tower_ok` -/

/-- What the tower asks of the three structures' slots. -/
def StructAt (x : EX) (i : Nat) : Prop :=
  (∃ v, x.st.node? (sl x i) = some (.n v)) ∧ TypeOK x.st x.V (sl x i) ∧ BodyOK x.st x.V (sl x i)

def sigTower : ESig Unit where
  regs x _ _ := StructAt x 98 ∧ StructAt x 1701 ∧ StructAt x 1702
  need := 32

/-- **The contract of `byte_tower_ok`.** -/
def byteTowerEC : Contract (EArgs Unit) :=
  eC sigTower (fun x _ => byteTowerM x.st x.V (sl x 98) (sl x 1701) (sl x 1702) (sl x 69))

def bt0 : Program := ⸨prog|
byte_tower_ok:
    subq $8, %rsp
    movl 8584(%r14), %edi
    xorl %esi, %esi
    movl 14996(%r14), %edx
    movl $1, %ecx
    callq field0_ok
    testl %eax, %eax
    je byte_tower_ok__out
    movl 14996(%r14), %edi
    movl $1, %esi
    movl 15000(%r14), %edx
    movl $1, %ecx
    callq field0_ok
    testl %eax, %eax
    je byte_tower_ok__out
    movl 15000(%r14), %edi
    movl $1, %esi
    movl 8468(%r14), %edx
    xorl %ecx, %ecx
    callq field0_ok⸩

def bt1 : Program := ⸨prog|
byte_tower_ok__out:
    addq $8, %rsp
    retq⸩

def codeTower : Program := bt0 ++ bt1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_tower {k : Nat} (hk : XInfixAt codeTower k) (hf0 : fieldC.Meets 0 (Kraken.Labels.label! "field0_ok"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigTower x t) :
    (cuts1 "byte_tower_ok" byteTowerEC x R ra t).Region (byteTowerEC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨h1, h2, h3⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom32 : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8468 : RdOK (s.regs.r14.toBitVec + 8468#64) 4 := slot_rd hH 8468 (by decide) (by decide)
  have h8584 : RdOK (s.regs.r14.toBitVec + 8584#64) 4 := slot_rd hH 8584 (by decide) (by decide)
  have h14996 : RdOK (s.regs.r14.toBitVec + 14996#64) 4 := slot_rd hH 14996 (by decide) (by decide)
  have h15000 : RdOK (s.regs.r14.toBitVec + 15000#64) 4 := slot_rd hH 15000 (by decide) (by decide)
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "byte_tower_ok" byteTowerEC x R ra s).Tgt (byteTowerEC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  have fin : ∀ {st : MachineData} {b : Bool} {f' : Nat}, f' ≤ x.x.f → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 →
      st.df = false → Kraken.X64.SysV.SavedRegs s st →
      byteTowerM x.x.st x.x.V (sl x.x 98) (sl x.x 1701) (sl x.x 1702) (sl x.x 69) = b → resB b st →
      st.dmem ⊨ Body x.x R ra s f' → byteTowerEC.Outcome 0 x R ra s ⟨st, ra⟩ := by
    intro st b f' h1 h2 h3 h4 h5 h6 h7
    exact ret_eC (by omega) h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h1 (by
      show resB (byteTowerM x.x.st x.x.V (sl x.x 98) (sl x.x 1701) (sl x.x 1702) (sl x.x 69)) st
      rw [h5]; exact h6) h7
  refine wpS_wk (body_of_entry (sig := sigTower) (c := x) (t := s) (by omega)) ?_
  unfold Body ECells HCells
  xrun hk
  refine call_eC (sig := sigF0) (a := (⟨sl x.x 98, 0, sl x.x 1701, 1⟩ : FldA)) (f := x.x.f) hf0 X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _)
    hroom32 hacc harea ⟨slot_mod (x := x.x) 98, h1.1, rfl, slot_mod (x := x.x) 1701, rfl, h1.2.1, h1.2.2⟩ hE ?_
  intro s1 f1 hf1 hr1
  unfold Body ECells HCells
  xrun hk
  rotate_left
  ·
    obtain ⟨hz, hb⟩ := res_zero hr1 ‹_›
    refine exit_end fun m hm => ?_
    refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz (by unfold Body ECells HCells; exact hm)
    unfold byteTowerM; rw [show fieldM x.x.st x.x.V (sl x.x 98) 0 (sl x.x 1701) 1 = false from hb]; rfl
  have hb1 : fieldM x.x.st x.x.V (sl x.x 98) 0 (sl x.x 1701) 1 = true := (res_bool hr1).2 ‹_›
  refine call_eC (sig := sigF0) (a := (⟨sl x.x 1701, 1, sl x.x 1702, 1⟩ : FldA)) (f := f1) hf0 X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep hf1
    hroom32 hacc harea ⟨slot_mod (x := x.x) 1701, h2.1, rfl, slot_mod (x := x.x) 1702, rfl, h2.2.1, h2.2.2⟩ hE ?_
  intro s2 f2 hf2 hr2
  unfold Body ECells HCells
  xrun hk
  rotate_left
  ·
    obtain ⟨hz, hb⟩ := res_zero hr2 ‹_›
    refine exit_end fun m hm => ?_
    refine fin (Nat.le_trans hf2 hf1) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz
      (by unfold Body ECells HCells; exact hm)
    unfold byteTowerM; rw [hb1, show fieldM x.x.st x.x.V (sl x.x 1701) 1 (sl x.x 1702) 1 = false from hb]; rfl
  have hb2 : fieldM x.x.st x.x.V (sl x.x 1701) 1 (sl x.x 1702) 1 = true := (res_bool hr2).2 ‹_›
  refine call_eC (sig := sigF0) (a := (⟨sl x.x 1702, 1, sl x.x 69, 0⟩ : FldA)) (f := f2) hf0 X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep
    (Nat.le_trans hf2 hf1)
    hroom32 hacc harea ⟨slot_mod (x := x.x) 1702, h3.1, rfl, slot_mod (x := x.x) 69, rfl, h3.2.1, h3.2.2⟩ hE ?_
  intro s3 f3 hf3 hr3
  unfold Body
  xrun hk
  refine exit_end fun m hm => ?_
  refine fin (Nat.le_trans hf3 (Nat.le_trans hf2 hf1)) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ hr3 hm
  unfold byteTowerM; rw [hb1, hb2]; rfl

/-- **`byte_tower_ok` meets its contract**, given `field0_ok`'s. -/
theorem byte_tower_ok_test {k : Nat} (hk : XInfixAt codeTower k)
    (hf0 : fieldC.Meets 0 (Kraken.Labels.label! "field0_ok")) :
    byteTowerEC.Meets 0 (Kraken.Labels.label! "byte_tower_ok") :=
  meets1 fun x R ra t hx => r_tower hk hf0 x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
