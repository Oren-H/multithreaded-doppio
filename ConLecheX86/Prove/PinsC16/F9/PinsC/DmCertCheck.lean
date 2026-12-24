import ConLecheX86.Prove.PinsC16.F9.PinsC.DmCertCheckModel
import ConLecheX86.Prove.F9.ArmsBase
import ConLecheX86.Prove.Store.MkApp
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.LendContract
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck

/-! ## The code -/

def b0 : Program := ⸨prog|
dm_cert_check:
  pushq %rbx
  pushq %r12
  pushq %r13
  subq $16, %rsp
  movq %rsi, %rbx
  movl %edi, %r12d
  callq dm_cert_guard
  testl %eax, %eax
  je dm_cert_check__no
  xorl %edi, %edi
  movl 8468(%r14), %esi
  callq st_mk_fvar
  movl %eax, %r13d
  movl $1, %edi
  movl 8468(%r14), %esi
  callq st_mk_fvar
  movl %eax, (%rsp)
  movl %r12d, %edi
  movl %r13d, %esi
  callq st_mk_app
  movl %eax, %edi
  movl (%rsp), %esi
  callq st_mk_app
  movl %eax, %r13d
  movl (%rbx), %eax
  cmpl $1, %eax
  je dm_cert_check__one
  cmpl $2, %eax
  je dm_cert_check__two
  jmp dm_cert_check__applied⸩

def b1 : Program := ⸨prog|
dm_cert_check__one:
  movl $2, %edi
  movl 4(%rbx), %esi
  callq st_mk_fvar
  movl %r13d, %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %r13d
  jmp dm_cert_check__applied⸩

def b2 : Program := ⸨prog|
dm_cert_check__two:
  movl $2, %edi
  movl 4(%rbx), %esi
  callq st_mk_fvar
  movl %r13d, %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %r13d
  movl $3, %edi
  movl 8(%rbx), %esi
  callq st_mk_fvar
  movl %r13d, %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %r13d⸩

def b3 : Program := ⸨prog|
dm_cert_check__applied:
  movl %r13d, %edi
  xorl %esi, %esi
  movl $4, %edx
  callq infer
  movl %eax, %edi
  movl 12(%rbx), %esi
  movl $4, %edx
  callq defeq
  jmp dm_cert_check__out⸩

def b4 : Program := ⸨prog|
dm_cert_check__no:
  xorl %eax, %eax⸩

def b5 : Program := ⸨prog|
dm_cert_check__out:
  addq $16, %rsp
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-! ## Stack and small facts -/

/-- The stack below the entry `rsp` of `dm_cert_check`: the area below the callees' return cell, the return cell, the
16-byte frame (its first u32 the slot `y`), the three pushes. -/
theorem stack_layout (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - 48#64).toNat - lo.toNat) ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 4 ∗
        memRegion (r - 36#64) 12 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have hr := r.isLt
  rw [ConLecheX86.Prove.F9.Arms.stack_split lo r 48 h]
  congr 1
  rw [memRegion_split _ 8 40 (by lia), memRegion_split _ 4 36 (by lia), memRegion_split _ 12 24 (by lia),
    memRegion_split _ 8 16 (by lia), memRegion_split _ 8 8 (by lia)]
  have e1 : r - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + BitVec.ofNat 64 4 = r - 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 36#64 + BitVec.ofNat 64 12 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

theorem core_trans {C : CoreI} {σ0 σ σ' : DS C} (h1 : σ = { σ0 with core := σ.core })
    (h2 : σ' = { σ with core := σ'.core }) : σ' = { σ0 with core := σ'.core } := by
  rw [h2, h1]

/-- A handle below `2^32` survives `movl`. -/
theorem zext32 {w : BitVec 64} {h : Nat} (hw : w.toNat = h) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = h := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hw]
  have h1 : h % 2 ^ 32 = h := Nat.mod_eq_of_lt hh
  rw [h1]; exact Nat.mod_eq_of_lt (by lia)

/-! ## The ends of an `amXC` contract -/

variable [XHost] (A : ArmsI)

/-! ## Opening posts, and a swap of the view inside a WP judgement -/

theorem wpS_swap {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P V W Rest : SepProp} (h1 : P ⊢ V ∗ Rest) (hV : V ⊢ W) (k : wpS p Q E s (Satisfies (W ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono (entails_trans h1 (sepConj_mono_left hV)) hm)

/-- A 32-bit cell is an owned region of 4 bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- The H slot `BI_NAT` (slot 69, byte 8468 from `S`) out of the H area, at the address `r + 8468` (`r = S`). -/
theorem hcell69 (S r : BitVec 64) (hr : r = S) (hs : List (BitVec 32)) (hlen : hs.length = 4096) :
    PinsB.HCells S hs = ((r + 8468#64) ↦₃₂ hs.getD 69 0#32) ∗
      (X86WP.Heap.pointsToWords32 (S + 8192#64) (hs.take 69) ∗
        X86WP.Heap.pointsToWords32 (S + 8472#64) (hs.drop 70)) := by
  subst hr
  unfold PinsB.HCells
  rw [WordList.words32_cell _ hs 69 (by lia)]
  have e1 : r + 8192#64 + BitVec.ofNat 64 (4 * 69) = r + 8468#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 8468#64 + 4#64 = r + 8472#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]

omit [XHost] in
theorem storeWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

omit [XHost] in
theorem heapWords32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

omit [XHost] in
theorem envCells_noRO (S : BitVec 64) (e : EnvImg) : SepProp.NoRO (EnvCells S e) := by
  unfold EnvCells
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    apply SepProp.NoRO.sepConj)

omit [XHost] in
theorem walkArea_noRO (S : BitVec 64) (gen : BitVec 32) (wb : BitVec 64) (ws : List (BitVec 64)) :
    SepProp.NoRO (WalkArea S gen wb ws) := by
  unfold WalkArea
  exact (SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (SepProp.NoRO.pointsToWords64 _ _))

omit [XHost] in
theorem lends_words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (ConLecheX86.Prove.F9.pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih => exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

omit [XHost] in
/-- The owned record lends the read-only record `dm_cert_guard` asks. -/
theorem lends_dc (a : DCArgs) : Lends (DCOwn a) (DCCells a) :=
  Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (lends_words32 _ _) (Lends.pointsTo32 _ _))

/-! ## The view around a maker -/

section Views

variable {A} {T : Tables}

end Views

/-! ## The cut table -/

inductive Cut (St G : Type)
  | entry
  | one (σ : St) (g : G) (base : Handle)
  | two (σ : St) (g : G) (base : Handle)
  | applied (σ : St) (g : G) (ap : Handle)

/-! ## The regions -/

section Regions

variable {A} {T : Tables} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCI A T) (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi)) (hL : CoreLaws A.C) (hFL : FvLift A)
  (hTK : TablesKeep T) (hMQ : MkQ T) (hMF : MkFQ T)
  (hDG : (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard"))
  (hFV : MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
  (hM : MkApp.mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app"))
  (hI : (inferDC A).Meets 0 (Kraken.Labels.label! "infer"))
  (hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgs A DCArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (dmCertCheckC A).args x t.noMem)
  (hacc : (dmCertCheckC A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

end Regions

end ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck
