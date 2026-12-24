import ConLecheX86.F2.Prove.Env.NatShapeTest
import ConLecheX86.F2.Prove.Env.LitTableTest

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.Prove.F9.PinsC (NSArgs)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- The slots of `sls` hold name nodes. -/
def NamesIn (x : EX) (sls : List Nat) : Prop := ∀ i ∈ sls, ∃ v, x.st.node? (sl x i) = some (.n v)

def sigNat : ESig Unit where
  regs x _ _ := NamesIn x [3, 4, 5]
  need := 48

def sigOfList : ESig Unit where
  regs x _ _ := NamesIn x [16, 100, 17, 22, 21]
  need := 48

/-- **What `of_list_on` answers**, from the slots of the names `String`, `String.ofByteArray`, `String.ofList`,
`Char.ofNat`, `Char` and of the types `List Char → String`, `Nat → Char`, `Type`. -/
def ofListM (st : Store) (V : EnvV) (s sba ofl con ch tl tc t1 : Handle) : Bool :=
  tableM st V s 1 sba 2 && shapeM st V ofl 2 tl 1 && shapeM st V con 2 tc 1 && shapeM st V ch 0 t1 1

variable [XHost]

/-- **The contract of `nat_lit_ok`.** -/
def natLitEC : Contract (EArgs Unit) :=
  eC sigNat (fun x _ => natLitM x.st x.V (sl x 3) (sl x 4) (sl x 5) (sl x 73) (sl x 69) (sl x 74))
/-- **The contract of `of_list_on`.** -/
def ofListC : Contract (EArgs Unit) :=
  eC sigOfList (fun x _ => ofListM x.st x.V (sl x 16) (sl x 100) (sl x 17) (sl x 22) (sl x 21) (sl x 76) (sl x 75) (sl x 73))

def nl0 : Program := ⸨prog|
nat_lit_ok:
    subq $8, %rsp
    movl 8204(%r14), %edi
    movl $4, %esi
    movl 8484(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je nat_lit_ok__out
    movl 8208(%r14), %edi
    movl $5, %esi
    movl 8468(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je nat_lit_ok__out
    movl 8212(%r14), %edi
    movl $5, %esi
    movl 8488(%r14), %edx
    movl $1, %ecx
    callq nat_shape⸩

def nl1 : Program := ⸨prog|
nat_lit_ok__out:
    addq $8, %rsp
    retq⸩

def codeNatLit : Program := nl0 ++ nl1

def ol0 : Program := ⸨prog|
of_list_on:
    subq $8, %rsp
    callq str_table_ok
    testl %eax, %eax
    je of_list_on__out
    movl 8260(%r14), %edi
    movl $2, %esi
    movl 8496(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je of_list_on__out
    movl 8280(%r14), %edi
    movl $2, %esi
    movl 8492(%r14), %edx
    movl $1, %ecx
    callq nat_shape
    testl %eax, %eax
    je of_list_on__out
    movl 8276(%r14), %edi
    xorl %esi, %esi
    movl 8484(%r14), %edx
    movl $1, %ecx
    callq nat_shape⸩

def ol1 : Program := ⸨prog|
of_list_on__out:
    addq $8, %rsp
    retq⸩

def codeOfList : Program := ol0 ++ ol1

open Tbl

omit [XHost] in
/-- A name's or a type's slot of the H area, read from the body's memory: a run between two calls reads no more than this and
carries `Body` as it is. Each load is given with it: the search would compare the displacements of two slots by unfolding
them. -/
theorem body_slot {x : EX} {R : SepProp} {ra : Int64} {t : MachineData} {f : Nat} (c i : Nat) (hi : i < x.hs.length)
    (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    X86WP.MemRd (SepProp.Satisfies (Body x R ra t f)) (t.regs.r14.toBitVec + BitVec.ofNat 64 c) .W32 (x.hs.getD i 0#32) := by
  have := X86WP.Heap.MemRd.of_words32_in (P := Body x R ra t f) (a := t.regs.r14.toBitVec + 8192#64) (vs := x.hs)
    (ea := t.regs.r14.toBitVec + BitVec.ofNat 64 c) (off := 4 * i) (by unfold Body ECells HCells; xent)
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at this

omit [XHost] in
/-- The return address, read from the body's memory. -/
theorem body_ra {x : EX} {R : SepProp} {ra : Int64} {t : MachineData} {f : Nat} :
    X86WP.MemRd (SepProp.Satisfies (Body x R ra t f)) t.regs.rsp.toBitVec .W64 ra.toBitVec :=
  X86WP.Heap.MemRd.of_pts64 (by unfold Body; xent)

omit [XHost] in
theorem lt32 {n : Nat} (h : Nat.blt n 4294967296 = true) : n < 2 ^ 32 := Nat.le_of_ble_eq_true h

omit [XHost] in
/-- An answer 0 of a test is 0 in the whole register. -/
theorem res_zero {b : Bool} {s s1 : MachineData} (h : resB b (afterCall s s1))
    (hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32) : s1.regs.rax.toBitVec = 0#64 ∧ b = false := by
  have hb := (res_bool h).1 hz
  simp only [resB, afterCall] at h
  rw [hb] at h
  exact ⟨h, hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_nat {k : Nat} (hk : XInfixAt codeNatLit k) (hns : shapeC.Meets 0 (Kraken.Labels.label! "nat_shape"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigNat x t) :
    (cuts1 "nat_lit_ok" natLitEC x R ra t).Region (natLitEC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, hN, hrep, hroom, hacc, harea⟩ := hx
  have hroom48 : x.x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8204 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := slot_rd hH 8204 (by decide) (by decide)
  have h8208 : RdOK (s.regs.r14.toBitVec + 8208#64) 4 := slot_rd hH 8208 (by decide) (by decide)
  have h8212 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := slot_rd hH 8212 (by decide) (by decide)
  have h8468 : RdOK (s.regs.r14.toBitVec + 8468#64) 4 := slot_rd hH 8468 (by decide) (by decide)
  have h8484 : RdOK (s.regs.r14.toBitVec + 8484#64) 4 := slot_rd hH 8484 (by decide) (by decide)
  have h8488 : RdOK (s.regs.r14.toBitVec + 8488#64) 4 := slot_rd hH 8488 (by decide) (by decide)
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "nat_lit_ok" natLitEC x R ra s).Tgt (natLitEC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  have fin : ∀ {st : MachineData} {b : Bool} {f' : Nat}, f' ≤ x.x.f → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 →
      st.df = false → Kraken.X64.SysV.SavedRegs s st →
      natLitM x.x.st x.x.V (sl x.x 3) (sl x.x 4) (sl x.x 5) (sl x.x 73) (sl x.x 69) (sl x.x 74) = b → resB b st →
      st.dmem ⊨ Body x.x R ra s f' → natLitEC.Outcome 0 x R ra s ⟨st, ra⟩ := by
    intro st b f' h1 h2 h3 h4 h5 h6 h7
    exact ret_eC (by omega) h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h1 (by
      show resB (natLitM x.x.st x.x.V (sl x.x 3) (sl x.x 4) (sl x.x 5) (sl x.x 73) (sl x.x 69) (sl x.x 74)) st
      rw [h5]; exact h6) h7
  refine wpS_wk (body_of_entry (sig := sigNat) (c := x) (t := s) (by omega)) ?_
  xstep 2
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8204 3 (by omega) rfl (by decide)) h8204)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8484 73 (by omega) rfl (by decide)) h8484)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 3, 4, sl x.x 73, 1⟩ : NSArgs)) (f := x.x.f) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _)
    hroom48 hacc harea ⟨sw_slot x.x.hs 3, hN 3 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s1 f1 hf1 hr1
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f1)
  xstep 2
  ·
    xrun hk
    obtain ⟨hz, hb⟩ := res_zero hr1 ‹_›
    refine exit_end fun m hm => ?_
    refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz (by unfold Body ECells HCells; exact hm)
    unfold natLitM; rw [show shapeM x.x.st x.x.V (sl x.x 3) 4 (sl x.x 73) 1 = false from hb]; rfl
  have hb1 : shapeM x.x.st x.x.V (sl x.x 3) 4 (sl x.x 73) 1 = true := (res_bool hr1).2 ‹_›
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8208 4 (by omega) rfl (by decide)) h8208)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8468 69 (by omega) rfl (by decide)) h8468)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 4, 5, sl x.x 69, 1⟩ : NSArgs)) (f := f1) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep hf1
    hroom48 hacc harea ⟨sw_slot x.x.hs 4, hN 4 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s2 f2 hf2 hr2
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f2)
  xstep 2
  ·
    xrun hk
    obtain ⟨hz, hb⟩ := res_zero hr2 ‹_›
    refine exit_end fun m hm => ?_
    refine fin (Nat.le_trans hf2 hf1) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz
      (by unfold Body ECells HCells; exact hm)
    unfold natLitM; rw [hb1, show shapeM x.x.st x.x.V (sl x.x 4) 5 (sl x.x 69) 1 = false from hb]; rfl
  have hb2 : shapeM x.x.st x.x.V (sl x.x 4) 5 (sl x.x 69) 1 = true := (res_bool hr2).2 ‹_›
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8212 5 (by omega) rfl (by decide)) h8212)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8488 74 (by omega) rfl (by decide)) h8488)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 5, 5, sl x.x 74, 1⟩ : NSArgs)) (f := f2) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep
    (Nat.le_trans hf2 hf1)
    hroom48 hacc harea ⟨sw_slot x.x.hs 5, hN 5 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s3 f3 hf3 hr3
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f3)
  xrun hk
  refine exit_end fun m hm => ?_
  refine fin (Nat.le_trans hf3 (Nat.le_trans hf2 hf1)) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ hr3 hm
  unfold natLitM; rw [hb1, hb2]; rfl

/-- **`nat_lit_ok` meets its contract**, given `nat_shape`'s. -/
theorem nat_lit_ok_test {k : Nat} (hk : XInfixAt codeNatLit k)
    (hns : shapeC.Meets 0 (Kraken.Labels.label! "nat_shape")) :
    natLitEC.Meets 0 (Kraken.Labels.label! "nat_lit_ok") :=
  meets1 fun x R ra t hx => r_nat hk hns x R ra t hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_ofl {k : Nat} (hk : XInfixAt codeOfList k) (hst : strTableC.Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hns : shapeC.Meets 0 (Kraken.Labels.label! "nat_shape"))
    (x : EArgs Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigOfList x t) :
    (cuts1 "of_list_on" ofListC x R ra t).Region (ofListC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, hN, hrep, hroom, hacc, harea⟩ := hx
  have hroom48 : x.x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hH := hacc.2.2
  have hlen : x.x.hs.length = 4096 := hrep.len
  have h8260 : RdOK (s.regs.r14.toBitVec + 8260#64) 4 := slot_rd hH 8260 (by decide) (by decide)
  have h8276 : RdOK (s.regs.r14.toBitVec + 8276#64) 4 := slot_rd hH 8276 (by decide) (by decide)
  have h8280 : RdOK (s.regs.r14.toBitVec + 8280#64) 4 := slot_rd hH 8280 (by decide) (by decide)
  have h8484 : RdOK (s.regs.r14.toBitVec + 8484#64) 4 := slot_rd hH 8484 (by decide) (by decide)
  have h8492 : RdOK (s.regs.r14.toBitVec + 8492#64) 4 := slot_rd hH 8492 (by decide) (by decide)
  have h8496 : RdOK (s.regs.r14.toBitVec + 8496#64) 4 := slot_rd hH 8496 (by decide) (by decide)
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "of_list_on" ofListC x R ra s).Tgt (ofListC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  have fin : ∀ {st : MachineData} {b : Bool} {f' : Nat}, f' ≤ x.x.f → st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 →
      st.df = false → Kraken.X64.SysV.SavedRegs s st →
      ofListM x.x.st x.x.V (sl x.x 16) (sl x.x 100) (sl x.x 17) (sl x.x 22) (sl x.x 21) (sl x.x 76) (sl x.x 75)
        (sl x.x 73) = b → resB b st →
      st.dmem ⊨ Body x.x R ra s f' → ofListC.Outcome 0 x R ra s ⟨st, ra⟩ := by
    intro st b f' h1 h2 h3 h4 h5 h6 h7
    exact ret_eC (by omega) h2 h3 h4 ⟨rfl, rfl, rfl, rfl⟩ h1 (by
      show resB (ofListM x.x.st x.x.V (sl x.x 16) (sl x.x 100) (sl x.x 17) (sl x.x 22) (sl x.x 21) (sl x.x 76)
        (sl x.x 75) (sl x.x 73)) st
      rw [h5]; exact h6) h7
  refine wpS_wk (body_of_entry (sig := sigOfList) (c := x) (t := s) (by omega)) ?_
  xrun hk
  refine call_eC (sig := sigTblAt 16 100) (a := ()) (f := x.x.f) hst X86WP.tgt_label (Entails.refl _) rfl rfl rfl hdf
    ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _) (by show _ + (16 + 16) ≤ _; omega) hacc harea
    ⟨hN 16 (by decide), hN 100 (by decide)⟩ hE ?_
  intro s1 f1 hf1 hr1
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f1)
  xstep 2
  · xrun hk
    obtain ⟨hz, hb⟩ := res_zero hr1 ‹_›
    refine exit_end fun m hm => ?_
    refine fin hf1 rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz (by unfold Body ECells HCells; exact hm)
    unfold ofListM; rw [show tableM x.x.st x.x.V (sl x.x 16) 1 (sl x.x 100) 2 = false from hb]; rfl
  have hb1 : tableM x.x.st x.x.V (sl x.x 16) 1 (sl x.x 100) 2 = true := (res_bool hr1).2 ‹_›
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8260 17 (by omega) rfl (by decide)) h8260)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8496 76 (by omega) rfl (by decide)) h8496)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 17, 2, sl x.x 76, 1⟩ : NSArgs)) (f := f1) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep hf1
    hroom48 hacc harea ⟨sw_slot x.x.hs 17, hN 17 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s2 f2 hf2 hr2
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f2)
  xstep 2
  · xrun hk
    obtain ⟨hz, hb⟩ := res_zero hr2 ‹_›
    refine exit_end fun m hm => ?_
    refine fin (Nat.le_trans hf2 hf1) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz
      (by unfold Body ECells HCells; exact hm)
    unfold ofListM; rw [hb1, show shapeM x.x.st x.x.V (sl x.x 17) 2 (sl x.x 76) 1 = false from hb]; rfl
  have hb2 : shapeM x.x.st x.x.V (sl x.x 17) 2 (sl x.x 76) 1 = true := (res_bool hr2).2 ‹_›
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8280 22 (by omega) rfl (by decide)) h8280)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8492 75 (by omega) rfl (by decide)) h8492)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 22, 2, sl x.x 75, 1⟩ : NSArgs)) (f := f2) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep
    (Nat.le_trans hf2 hf1)
    hroom48 hacc harea ⟨sw_slot x.x.hs 22, hN 22 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s3 f3 hf3 hr3
  have hf3' := Nat.le_trans hf3 (Nat.le_trans hf2 hf1)
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f3)
  xstep 2
  · xrun hk
    obtain ⟨hz, hb⟩ := res_zero hr3 ‹_›
    refine exit_end fun m hm => ?_
    refine fin hf3' rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (b := false) ?_ hz
      (by unfold Body ECells HCells; exact hm)
    unfold ofListM; rw [hb1, hb2, show shapeM x.x.st x.x.V (sl x.x 22) 2 (sl x.x 75) 1 = false from hb]; rfl
  have hb3 : shapeM x.x.st x.x.V (sl x.x 22) 2 (sl x.x 75) 1 = true := (res_bool hr3).2 ‹_›
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8276 21 (by omega) rfl (by decide)) h8276)) WrM.reg32 ?_
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (body_slot 8484 73 (by omega) rfl (by decide)) h8484)) WrM.reg32 ?_
  xstep 1
  refine call_eC (sig := sigShape) (a := (⟨sl x.x 21, 0, sl x.x 73, 1⟩ : NSArgs)) (f := f3) hns X86WP.tgt_label
    (by unfold Body ECells HCells; exact Entails.refl _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hal hrep hf3'
    hroom48 hacc harea ⟨sw_slot x.x.hs 21, hN 21 (by decide), rfl, lt32 rfl, sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    hE ?_
  intro s4 f4 hf4 hr4
  have q0 := body_ra (x := x.x) (R := R) (ra := ra) (t := s) (f := f4)
  xrun hk
  refine exit_end fun m hm => ?_
  refine fin (Nat.le_trans hf4 hf3') rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ hr4 hm
  unfold ofListM; rw [hb1, hb2, hb3]; rfl

/-- **`of_list_on` meets its contract**, given `str_table_ok`'s and `nat_shape`'s. -/
theorem of_list_on_test {k : Nat} (hk : XInfixAt codeOfList k)
    (hst : strTableC.Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hns : shapeC.Meets 0 (Kraken.Labels.label! "nat_shape")) :
    ofListC.Meets 0 (Kraken.Labels.label! "of_list_on") :=
  meets1 fun x R ra t hx => r_ofl hk hst hns x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
