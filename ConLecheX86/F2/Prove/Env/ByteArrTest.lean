import ConLecheX86.F2.Prove.Env.LitGroupTest
import ConLecheX86.F2.Prove.Env.LitNameTest

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- No argument: the names' slots hold name nodes, the fixed slots hold the pinned names and types, and the constants
that the view finds decode. -/
def sigByteArr : ESig Unit where
  regs x _ _ := NamesIn x [3, 4, 5, 94, 95, 96, 97, 98, 18, 19, 20] ∧ PinsOK x.st x.hs ∧ FoundDec x.st x.V
  need := 64

/-- Tests in turn answer 1 when each of them does. -/
theorem allM_getD : ∀ l : List (Option Bool), (allM l).getD false = l.all (·.getD false)
  | [] => rfl
  | some true :: l => by rw [List.all_cons]; exact allM_getD l
  | some false :: _ => rfl
  | none :: _ => rfl

variable [XHost]

/-- **The contract of `byte_arr_ok`.** -/
def byteArrC : Contract (EArgs Unit) := eC sigByteArr (fun x _ => (byteArrM x.st x.V x.hs).getD false)

def ba0 : Program := ⸨prog|
byte_arr_ok:
    subq $8, %rsp
    callq nat_lit_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8568(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8572(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8576(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8580(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8584(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8264(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8268(%r14), %edi
    callq lit_name_ok
    testl %eax, %eax
    je byte_arr_ok__out
    movl 8272(%r14), %edi
    callq lit_name_ok⸩

def ba1 : Program := ⸨prog|
byte_arr_ok__out:
    addq $8, %rsp
    retq⸩

def codeByteArr : Program := ba0 ++ ba1

open Tbl

set_option hygiene false in
/-- The test after a call and the next call: the answer 0 returns, the answer 1 goes on to `lit_name_ok` at slot `i`. -/
macro "name_call " i:num s':ident f:ident f':ident h:ident h':ident r:ident r':ident : tactic => `(tactic| (
  unfold Body ECells HCells
  xrun hk
  rotate_left
  · obtain ⟨hz, hb⟩ := res_zero $r ‹_›
    refine exit_end fun m hm => ?_
    refine fin $h rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz (by unfold Body ECells HCells; exact hm)
    rw [hval]; simp only [hb, Bool.false_and, Bool.and_false]
  replace $r := (res_bool $r).2 ‹_›
  refine call_eC (sig := sigName) (a := sl x.x $i) (f := $f) hnm X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep $h
    hroom48 hacc harea ⟨slot_mod (x := x.x) $i, hN $i (by decide), hpins, hdec⟩ hE ?_
  intro $s' $f' $h' $r'
  replace $h' := Nat.le_trans $h' $h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem r_byteArr {k : Nat} (hk : XInfixAt codeByteArr k)
    (hnat : natLitEC.Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hnm : litNameC.Meets 0 (Kraken.Labels.label! "lit_name_ok"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigByteArr x t) :
    (cuts1 "byte_arr_ok" byteArrC x R ra t).Region (byteArrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hN, hpins, hdec⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom64 : x.x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := hroom
  have hroom48 : x.x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8568 : RdOK (s.regs.r14.toBitVec + 8568#64) 4 := slot_rd hH 8568 (by decide) (by decide)
  have h8572 : RdOK (s.regs.r14.toBitVec + 8572#64) 4 := slot_rd hH 8572 (by decide) (by decide)
  have h8576 : RdOK (s.regs.r14.toBitVec + 8576#64) 4 := slot_rd hH 8576 (by decide) (by decide)
  have h8580 : RdOK (s.regs.r14.toBitVec + 8580#64) 4 := slot_rd hH 8580 (by decide) (by decide)
  have h8584 : RdOK (s.regs.r14.toBitVec + 8584#64) 4 := slot_rd hH 8584 (by decide) (by decide)
  have h8264 : RdOK (s.regs.r14.toBitVec + 8264#64) 4 := slot_rd hH 8264 (by decide) (by decide)
  have h8268 : RdOK (s.regs.r14.toBitVec + 8268#64) 4 := slot_rd hH 8268 (by decide) (by decide)
  have h8272 : RdOK (s.regs.r14.toBitVec + 8272#64) 4 := slot_rd hH 8272 (by decide) (by decide)
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "byte_arr_ok" byteArrC x R ra s).Tgt (byteArrC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  have hval := allM_getD [some (natLitM x.x.st x.x.V (sl x.x 3) (sl x.x 4) (sl x.x 5) (sl x.x 73) (sl x.x 69) (sl x.x 74)),
    nameOkM x.x.st x.x.V (sl x.x 94), nameOkM x.x.st x.x.V (sl x.x 95), nameOkM x.x.st x.x.V (sl x.x 96),
    nameOkM x.x.st x.x.V (sl x.x 97), nameOkM x.x.st x.x.V (sl x.x 98), nameOkM x.x.st x.x.V (sl x.x 18),
    nameOkM x.x.st x.x.V (sl x.x 19), nameOkM x.x.st x.x.V (sl x.x 20)]
  replace hval : (byteArrM x.x.st x.x.V x.x.hs).getD false = _ := hval
  simp only [List.all_cons, List.all_nil, Option.getD_some, Bool.and_true] at hval
  have fin : ∀ {st : MachineData} {b : Bool} {f' : Nat}, f' ≤ x.x.f → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 →
      st.df = false → Kraken.X64.SysV.SavedRegs s st → (byteArrM x.x.st x.x.V x.x.hs).getD false = b → resB b st →
      st.dmem ⊨ Body x.x R ra s f' → byteArrC.Outcome 0 x R ra s ⟨st, ra⟩ := by
    intro st b f' h1 h2 h3 h4 h5 h6 h7
    exact ret_eC (by omega) h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h1
      (by show resB ((byteArrM x.x.st x.x.V x.x.hs).getD false) st; rw [h5]; exact h6) h7
  refine wpS_wk (body_of_entry (sig := sigByteArr) (c := x) (t := s) (by omega)) ?_
  xrun hk
  refine call_eC (sig := sigNat) (a := ()) (f := x.x.f) hnat X86WP.tgt_label (Entails.refl _) rfl rfl rfl hdf
    ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) hroom64 hacc harea
    (fun i hi => hN i (List.mem_append_left [94, 95, 96, 97, 98, 18, 19, 20] hi)) hE ?_
  intro s1 f1 h1 r1
  name_call 94 s2 f1 f2 h1 h2 r1 r2
  name_call 95 s3 f2 f3 h2 h3 r2 r3
  name_call 96 s4 f3 f4 h3 h4 r3 r4
  name_call 97 s5 f4 f5 h4 h5 r4 r5
  name_call 98 s6 f5 f6 h5 h6 r5 r6
  name_call 18 s7 f6 f7 h6 h7 r6 r7
  name_call 19 s8 f7 f8 h7 h8 r7 r8
  name_call 20 s9 f8 f9 h8 h9 r8 r9
  unfold Body
  xrun hk
  refine exit_end fun m hm => ?_
  refine fin h9 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ r9 hm
  rw [hval]; simp only [r1, r2, r3, r4, r5, r6, r7, r8, Bool.true_and]

/-- **`byte_arr_ok` meets its contract**, given `nat_lit_ok`'s and `lit_name_ok`'s. -/
theorem byte_arr_ok_test {k : Nat} (hk : XInfixAt codeByteArr k)
    (hnat : natLitEC.Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hnm : litNameC.Meets 0 (Kraken.Labels.label! "lit_name_ok")) :
    byteArrC.Meets 0 (Kraken.Labels.label! "byte_arr_ok") :=
  meets1 fun x R ra t hx => r_byteArr hk hnat hnm x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
