import ConLecheX86.F2.Prove.F11.Nest.Frame
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.Nest.Freeze
import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.NestN.Root
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Frame
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Frame

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

section Openers
variable [XHost]

/-! ## Openers of a `wpS` goal -/

theorem wpS_sepEx80 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ v, wpS p Q E s (P v).Satisfies) :
    wpS p Q E s (∃∗ v, P v).Satisfies :=
  fun m ⟨hh, ⟨v, hv⟩, hk⟩ => h v m ⟨hh, hv, hk⟩

theorem wpS_pureL80 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The same at an exit. -/
theorem exitS_pureL80 {φ : Prop} {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {P : SepProp}
    (h : φ → ExitS E a s P.Satisfies) : ExitS E a s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A factor brought to the front of the assertion; the rest found by `xent` (an implicit, so assignable). -/
theorem wpS_front80 {A P R : SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hP : P ⊢ A ∗ R) (h : wpS p Q E s (A ∗ R).Satisfies) : wpS p Q E s P.Satisfies :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent hP h

/-- A read-only factor brought to the front and doubled. -/
theorem wpS_dupRO80 {A P R : SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hA : ROPlain A) (hP : P ⊢ A ∗ R) (h : wpS p Q E s (A ∗ (A ∗ R)).Satisfies) :
    wpS p Q E s P.Satisfies := by
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent (entails_trans hP ?_) h
  refine entails_trans (sepConj_mono_left (dupRO hA)) ?_
  rw [sepConj_assoc]
  exact entails_refl _

/-- A view `∃∗ a, ⌜φ a⌝ ∗ X a` at the front, opened. -/
theorem wpS_openEx80 {α : Type} {φ : α → Prop} {X : α → SepProp} {F : SepProp} {p : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ a, φ a → wpS p Q E s (X a ∗ F).Satisfies) :
    wpS p Q E s ((∃∗ a, ⌜φ a⌝ ∗ X a) ∗ F).Satisfies := by
  rw [sepExists_sepConj]
  refine wpS_sepEx80 fun a => ?_
  rw [sepConj_assoc]
  exact wpS_pureL80 fun ha => h a ha

/-- A sub-assertion replaced inside the memory of a `wpS` goal. -/
theorem wpS_rw80 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h : wpS p Q E s (Satisfies (B ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono (entails_trans h1 (sepConj_mono_left h2)) hm) h

/-- Owned cells that nothing writes again, presented read-only (`Frame.sat_freeze'`, a one-way move). -/
theorem wpS_freeze80 {Own Lent P R : SepProp} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hl : Lends Own Lent) (hP : P ⊢ Own ∗ R)
    (h : wpS p Q E s (Lent ∗ R).Satisfies) : wpS p Q E s P.Satisfies :=
  wpS_conseq (fun _ hm => sat_freeze' hl (Satisfies.mono hP hm)) h

/-- A u32 list read-only closed into `HsRO`. -/
theorem hs_close80 {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (hf : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs := by
  unfold HsRO
  exact entails_trans (pure_intro (φ := vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) hf)
    (sepExists_intro (P := fun vs : List (BitVec 32) => ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗
      (L ↦₃₂ᵣ* vs)) vs)

theorem roPlain_CsRO80 (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem frame_mk80 (b C P hiw usw dsp ndsw nmp nnw hp fuelw : BitVec 64) (fr : NFrame)
    (hhi : hiw.toNat = fr.hi) (hus : usw.toNat = fr.us) (hnds : ndsw.toNat = fr.ds.length)
    (hnn : nnw.toNat = fr.names.length) (hhl : fr.holes.length = fr.names.length)
    (hfu : fuelw.toNat = fr.fuel) (hroot : fr.root = false) (hrd : RdOK (b + 72#64) 128) :
    ((b + 192#64) ↦₆₄ nnw) ∗ ((b + 184#64) ↦₆₄ hp) ∗ ((b + 176#64) ↦₆₄ ndsw) ∗ ((b + 168#64) ↦₆₄ dsp) ∗
      ((b + 160#64) ↦₆₄ 1#64) ∗ ((b + 152#64) ↦₆₄ 0#64) ∗ ((b + 144#64) ↦₆₄ fuelw) ∗
      ((b + 136#64) ↦₆₄ hp) ∗ ((b + 128#64) ↦₆₄ nnw) ∗ ((b + 120#64) ↦₆₄ nmp) ∗
      ((b + 112#64) ↦₆₄ ndsw) ∗ ((b + 104#64) ↦₆₄ dsp) ∗ ((b + 96#64) ↦₆₄ usw) ∗ ((b + 88#64) ↦₆₄ hiw) ∗
      ((b + 80#64) ↦₆₄ P) ∗ ((b + 72#64) ↦₆₄ C) ∗
      HsRO dsp fr.ds ∗ HsRO nmp fr.names ∗ HsRO hp fr.holes ∗ HsRO dsp fr.ds ∗ HsRO hp fr.holes ⊢
    FrameCells (b + 72#64) C P fr := by
  have hfm : RdOK (b + 72#64 + 88#64) 40 := hrd.sub 88 40 (by omega)
  unfold FrameCells Rfv.FvOwn
  refine Entails.sepExists_right [C, P, hiw, usw, dsp, ndsw, nmp, nnw, hp, fuelw, 0#64] ?_
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, rfl, hhi, hus, hnds, hnn, hhl, hfu, by rw [hroot]; rfl, hrd⟩)
  simp only [sepConj_sepExists]
  refine Entails.sepExists_right [1#64, dsp, ndsw, hp, nnw] ?_
  simp only [sepConj_pure_left_comm]
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, hnds, hnn.trans hhl.symm, hfm⟩)
  simp only [pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero]
  xnormt
  xent

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **The FRAME record written** (`movq %rax, 64(%rbp)` .. `movq 64(%rbp), %rcx`, 38 instructions): from the slots
`w0 .. w8`, the group's count `n`, the key's three words and the constructors' count `nc`, the sixteen words at
`rbp + 72` and the registers of the next call. The other cells `F` are not looked at. -/
theorem fill80 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {w0 w1 w2 w3 w4 w5 w6 w7 w8 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 n k0 k1 k2 nc :
      BitVec 64}
    (h : P ⊢
      (u.regs.rbp.toBitVec ↦₆₄ w0) ∗ ((u.regs.rbp.toBitVec + 8#64) ↦₆₄ w1) ∗
      ((u.regs.rbp.toBitVec + 16#64) ↦₆₄ w2) ∗ ((u.regs.rbp.toBitVec + 24#64) ↦₆₄ w3) ∗
      ((u.regs.rbp.toBitVec + 32#64) ↦₆₄ w4) ∗ ((u.regs.rbp.toBitVec + 40#64) ↦₆₄ w5) ∗
      ((u.regs.rbp.toBitVec + 48#64) ↦₆₄ w6) ∗ ((u.regs.rbp.toBitVec + 56#64) ↦₆₄ w7) ∗
      ((u.regs.rbp.toBitVec + 64#64) ↦₆₄ w8) ∗ ((u.regs.rbp.toBitVec + 72#64) ↦₆₄ f0) ∗
      ((u.regs.rbp.toBitVec + 80#64) ↦₆₄ f1) ∗ ((u.regs.rbp.toBitVec + 88#64) ↦₆₄ f2) ∗
      ((u.regs.rbp.toBitVec + 96#64) ↦₆₄ f3) ∗ ((u.regs.rbp.toBitVec + 104#64) ↦₆₄ f4) ∗
      ((u.regs.rbp.toBitVec + 112#64) ↦₆₄ f5) ∗ ((u.regs.rbp.toBitVec + 120#64) ↦₆₄ f6) ∗
      ((u.regs.rbp.toBitVec + 128#64) ↦₆₄ f7) ∗ ((u.regs.rbp.toBitVec + 136#64) ↦₆₄ f8) ∗
      ((u.regs.rbp.toBitVec + 144#64) ↦₆₄ f9) ∗ ((u.regs.rbp.toBitVec + 152#64) ↦₆₄ f10) ∗
      ((u.regs.rbp.toBitVec + 160#64) ↦₆₄ f11) ∗ ((u.regs.rbp.toBitVec + 168#64) ↦₆₄ f12) ∗
      ((u.regs.rbp.toBitVec + 176#64) ↦₆₄ f13) ∗ ((u.regs.rbp.toBitVec + 184#64) ↦₆₄ f14) ∗
      ((u.regs.rbp.toBitVec + 192#64) ↦₆₄ f15) ∗ (w3 ↦₆₄ᵣ n) ∗ (u.regs.r13.toBitVec ↦₆₄ᵣ k0) ∗
      ((u.regs.r13.toBitVec + 8#64) ↦₆₄ᵣ k1) ∗ ((u.regs.r13.toBitVec + 16#64) ↦₆₄ᵣ k2) ∗ (w6 ↦₆₄ᵣ nc) ∗ F)
    (hr : RdOK u.regs.rbp.toBitVec 232) (hw : WrOK u.regs.rbp.toBitVec 232) (h3 : RdOK w3 8) (h6 : RdOK w6 8)
    (hK4 : RdOK (u.regs.r13.toBitVec + 4#64) 4) (hK8 : RdOK (u.regs.r13.toBitVec + 8#64) 8) (hK16 : RdOK (u.regs.r13.toBitVec + 16#64) 4)
    (k : ∀ st, wpS rest Q E { u with
        regs := { u.regs with
          rax := .ofBitVec w6
          rcx := .ofBitVec u.regs.rax.toBitVec
          rdx := .ofBitVec nc
          rsi := .ofBitVec (w6 + 8#64)
          rdi := .ofBitVec (u.regs.rbp.toBitVec + 72#64)
          r12 := .ofBitVec (u.regs.rbp.toBitVec + 72#64) }
        status := st }
      (Satisfies (
        (u.regs.rbp.toBitVec ↦₆₄ w0) ∗ ((u.regs.rbp.toBitVec + 8#64) ↦₆₄ w1) ∗
        ((u.regs.rbp.toBitVec + 16#64) ↦₆₄ w2) ∗ ((u.regs.rbp.toBitVec + 24#64) ↦₆₄ w3) ∗
        ((u.regs.rbp.toBitVec + 32#64) ↦₆₄ w4) ∗ ((u.regs.rbp.toBitVec + 40#64) ↦₆₄ w5) ∗
        ((u.regs.rbp.toBitVec + 48#64) ↦₆₄ w6) ∗ ((u.regs.rbp.toBitVec + 56#64) ↦₆₄ w7) ∗
        ((u.regs.rbp.toBitVec + 64#64) ↦₆₄ u.regs.rax.toBitVec) ∗
        ((u.regs.rbp.toBitVec + 72#64) ↦₆₄ u.regs.rbx.toBitVec) ∗ ((u.regs.rbp.toBitVec + 80#64) ↦₆₄ w5) ∗
        ((u.regs.rbp.toBitVec + 88#64) ↦₆₄ (n + w2)) ∗
        ((u.regs.rbp.toBitVec + 96#64) ↦₆₄ (BitVec.setWidth 64 (BitVec.setWidth 32 (k0 >>> 32)))) ∗
        ((u.regs.rbp.toBitVec + 104#64) ↦₆₄ k1) ∗
        ((u.regs.rbp.toBitVec + 112#64) ↦₆₄ (BitVec.setWidth 64 (BitVec.setWidth 32 k2))) ∗
        ((u.regs.rbp.toBitVec + 120#64) ↦₆₄ w4) ∗ ((u.regs.rbp.toBitVec + 128#64) ↦₆₄ n) ∗
        ((u.regs.rbp.toBitVec + 136#64) ↦₆₄ w7) ∗ ((u.regs.rbp.toBitVec + 144#64) ↦₆₄ w0) ∗
        ((u.regs.rbp.toBitVec + 152#64) ↦₆₄ 0#64) ∗ ((u.regs.rbp.toBitVec + 160#64) ↦₆₄ 1#64) ∗
        ((u.regs.rbp.toBitVec + 168#64) ↦₆₄ k1) ∗
        ((u.regs.rbp.toBitVec + 176#64) ↦₆₄ (BitVec.setWidth 64 (BitVec.setWidth 32 k2))) ∗
        ((u.regs.rbp.toBitVec + 184#64) ↦₆₄ w7) ∗ ((u.regs.rbp.toBitVec + 192#64) ↦₆₄ n) ∗ (w3 ↦₆₄ᵣ n) ∗
        (u.regs.r13.toBitVec ↦₆₄ᵣ k0) ∗ ((u.regs.r13.toBitVec + 8#64) ↦₆₄ᵣ k1) ∗
        ((u.regs.r13.toBitVec + 16#64) ↦₆₄ᵣ k2) ∗ (w6 ↦₆₄ᵣ nc) ∗ F))) :
    wpS (⸨prog|
      movq %rax, 64(%rbp)
      leaq 72(%rbp), %r12
      movq %rbx, 0(%r12)
      movq 40(%rbp), %rax
      movq %rax, 8(%r12)
      movq 24(%rbp), %rax
      movq 0(%rax), %rcx
      movq 16(%rbp), %rax
      addq %rcx, %rax
      movq %rax, 16(%r12)
      movl 4(%r13), %eax
      movq %rax, 24(%r12)
      movq 8(%r13), %rax
      movq %rax, 32(%r12)
      movl 16(%r13), %eax
      movq %rax, 40(%r12)
      movq 32(%rbp), %rax
      movq %rax, 48(%r12)
      movq %rcx, 56(%r12)
      movq 56(%rbp), %rax
      movq %rax, 64(%r12)
      movq 0(%rbp), %rax
      movq %rax, 72(%r12)
      movq $0, 80(%r12)
      leaq 88(%r12), %rdx
      movq $1, 0(%rdx)
      movq 32(%r12), %rax
      movq %rax, 8(%rdx)
      movq 40(%r12), %rax
      movq %rax, 16(%rdx)
      movq 56(%rbp), %rax
      movq %rax, 24(%rdx)
      movq %rcx, 32(%rdx)
      movq %r12, %rdi
      movq 48(%rbp), %rax
      leaq 8(%rax), %rsi
      movq 0(%rax), %rdx
      movq 64(%rbp), %rcx⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 38
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

/-! ## The frame given back at the return -/

/-- An owned word list is owned bytes. -/
theorem words64_memRegion47 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), ws.length < 2 ^ 61 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, w :: ws, hl => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at hl; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _)
      (words64_memRegion47 _ ws (by simp only [List.length_cons] at hl; omega))

/-- The key map's five words are 40 owned bytes (its lists read-only, dropped). -/
theorem fvOwnKey_region47 (M : BitVec 64) (ds holes : List Handle) :
    Rfv.FvOwn M (.keyMap ds holes) ⊢ memRegion M 40 ∗ anyHeap := by
  unfold Rfv.FvOwn
  refine sepExists_elim fun mw => pure_elim fun hm => ?_
  have h := words64_memRegion47 M mw (by rw [hm.1]; decide)
  rw [hm.1] at h
  exact sepConj_mono h (entails_anyHeap _)

/-- **The FRAME record is 128 owned bytes** (its lists read-only, dropped). -/
theorem frameCells_region47 (F C P : BitVec 64) (fr : NFrame) :
    FrameCells F C P fr ⊢ memRegion F 128 ∗ anyHeap := by
  unfold FrameCells
  refine sepExists_elim fun fw => pure_elim fun hf => ?_
  have h1 : (F ↦₆₄* fw) ⊢ memRegion F 88 := by
    have h := words64_memRegion47 F fw (by rw [hf.1]; decide)
    rw [hf.1] at h
    exact h
  rw [show (128 : Nat) = 88 + 40 from rfl, memRegion_split F 88 40 (by omega), sepConj_assoc]
  refine sepConj_mono h1 ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (fvOwnKey_region47 _ _ _)))) ?_
  rw [sepConj_left_comm _ (memRegion (F + 88#64) 40), sepConj_left_comm _ (memRegion (F + 88#64) 40),
    sepConj_left_comm _ (memRegion (F + 88#64) 40)]
  exact sepConj_mono_right (entails_anyHeap _)

/-- **The nine slots and the FRAME record are the frame's 200 bytes** (`ib_nest_frame`'s `rbp`-relative cells, in
the forms the stores leave). -/
theorem frame_back47 (b w0 w1 w2 w3 w4 w5 w6 w7 w8 C P : BitVec 64) (fr : NFrame) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗
      ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗ ((b + 64#64) ↦₆₄ w8)) ∗
      FrameCells (b + 72#64) C P fr ⊢ memRegion b 200 ∗ anyHeap := by
  have hs : ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
      ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗
      ((b + 64#64) ↦₆₄ w8)) ⊢ memRegion b 72 := by
    have h : (b ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8]) ⊢ memRegion b 72 :=
      words64_memRegion47 b [w0, w1, w2, w3, w4, w5, w6, w7, w8] (by simp)
    refine entails_trans ?_ h
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xnormt
    xent
  rw [show (200 : Nat) = 72 + 128 from rfl, memRegion_split b 72 128 (by omega)]
  refine entails_trans (sepConj_mono hs (frameCells_region47 _ _ _ _)) ?_
  rw [sepConj_assoc]
  exact entails_refl _

/-- The GRP record closed again (`GrpRO`'s body, its facts `h`). -/
theorem grp_close47 {G : BitVec 64} {grp : List (Handle × Handle)} {gw : List (BitVec 64)}
    (h : gw.length = grp.length ∧
      (∀ i (hi : i < grp.length), (lo32 gw i).toNat = (grp[i]).1 ∧ (hi32 gw i).toNat = (grp[i]).2) ∧
      RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64) :
    ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) ⊢ GrpRO G grp := by
  unfold GrpRO
  exact entails_trans (pure_intro h) (Entails.sepExists_right gw (entails_refl _))

/-- The CTS record closed again. -/
theorem cts_close47 {X : BitVec 64} {cs : List (CValH × Nat)} (Loc : BitVec 64 → List Handle → Prop)
    (h : cs.length < 2 ^ 64 ∧ RdOK X 8 ∧ 24 * cs.length + 8 < 2 ^ 64) :
    ((X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗ CsRO (X + 8#64) cs Loc) ⊢ CtsRO X cs := by
  unfold CtsRO
  exact entails_trans (sepConj_mono_right (csRO_forget _ _ _)) (pure_intro h)

/-- A true pure fact on the right drops. -/
theorem sep_pure_of47 {φ : Prop} (hφ : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_comm, pure_sepConj]
  cases P
  congr
  funext h
  exact propext ⟨fun x => x.2, fun x => ⟨hφ, x⟩⟩

/-- The FRAME record closed again after a read (`FrameCells`' body, its facts `h`; the key map's address `M`). -/
theorem frame_close47 {F C P M : BitVec 64} {fr : NFrame} {fw : List (BitVec 64)} (hM : F + 88#64 = M)
    (h : fw.length = 11 ∧ fw.getD 0 0#64 = C ∧ fw.getD 1 0#64 = P ∧
      (fw.getD 2 0#64).toNat = fr.hi ∧ (fw.getD 3 0#64).toNat = fr.us ∧ (fw.getD 5 0#64).toNat = fr.ds.length ∧
      (fw.getD 7 0#64).toNat = fr.names.length ∧ fr.holes.length = fr.names.length ∧
      (fw.getD 9 0#64).toNat = fr.fuel ∧ fw.getD 10 0#64 = (if fr.root then 1#64 else 0#64) ∧ RdOK F 128) :
    ((F ↦₆₄* fw) ∗ HsRO (fw.getD 4 0#64) fr.ds ∗ HsRO (fw.getD 6 0#64) fr.names ∗ HsRO (fw.getD 8 0#64) fr.holes ∗
      Rfv.FvOwn M (.keyMap fr.ds fr.holes)) ⊢ FrameCells F C P fr := by
  subst hM
  unfold FrameCells
  exact entails_trans (pure_intro h) (Entails.sepExists_right fw (entails_refl _))

end Openers

theorem nestCtors_length_map80 {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns : NestState) (outs : List (List NestFieldKind × Handle)) :
    (fun r => r.1.length) <$>
        (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs : AM σ _) =
      (fun _ => outs.length + cs.length) <$>
        nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs := by
  induction cs generalizing ns outs with
  | nil => rw [nestCtorsF2]; simp
  | cons c cs ih =>
    obtain ⟨cv, nF⟩ := c
    rw [nestCtorsF2]
    simp only [ConLecheX86.Prove.F11.NestN.map_ite', map_bind, ConLecheX86.Prove.F11.NestN.map_fail']
    split
    · rfl
    · congr 1; funext cty; congr 1; funext o
      cases o with
      | none => rfl
      | some crest =>
        simp only [ih, ConLecheX86.Prove.F11.NestN.map_ite', ConLecheX86.Prove.F11.NestN.map_dite', map_bind,
          ConLecheX86.Prove.F11.NestN.map_fail', List.length_append,
          List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_comm 1]

theorem nestCtors_length80 {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns ns' : NestState) (o : List (List NestFieldKind × Handle)) (s s' : σ)
    (h : nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] s =
      .ok ((o, ns'), s')) :
    o.length = cs.length := by
  have h1 := ConLecheX86.Prove.F11.NestN.map_run_of_ok (g := fun r => r.1.length) h
  have h2 := ConLecheX86.Prove.F11.NestN.map_run_of_ok (g := fun _ => ([] : List (List NestFieldKind × Handle)).length +
    cs.length) h
  rw [nestCtors_length_map80] at h1
  rw [h1] at h2
  simpa using h2

/-! ## Store facts -/

theorem dec_of_live80 {st : Store} {h : Handle} (hwf : st.WF2) (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv

/-- **The hole map of `prog ++ nhs`** at a store where the entry's map of `prog` holds and the new holes' keys
are `⟨c, lvls, ds⟩` for a group name `c`, each name and the levels decoding, the ds live. -/
theorem fv_holeImg80 {st : Store} {ctx : NestCtx} {prog nhs : List NestHole} {grp : List (Handle × Handle)}
    {lvls : Handle} {ds : List Handle} (hwf : st.WF2)
    (hfv : Replace.FvMapOK st (.holeImg ctx prog prog.length))
    (hk : ∀ hl ∈ nhs, ∃ g ∈ grp, hl.key = ⟨g.1, lvls, ds⟩)
    (hgn : ∀ g ∈ grp, (st.decodeN g.1).isSome) (hlv : (st.decodeLs lvls).isSome) (hds : ∀ d ∈ ds, LiveE st d) :
    Replace.FvMapOK st (.holeImg ctx (prog ++ nhs) (prog ++ nhs).length) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := hfv
  refine ⟨Nat.le_refl _, h1, h2, h3, fun hl hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact h4 hl hm
  · obtain ⟨g, hg, hkey⟩ := hk hl hm
    rw [hkey]
    exact ⟨hgn g hg, hlv, fun d hd => dec_of_live80 hwf (hds d hd)⟩

/-! ## Small facts -/

theorem round8_ge80 (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem region_take4' (b : BitVec 64) (j n : Nat) (hj : 4 * j + 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (4 * j)) (n - 4 * j) =
      (memRegion (b + BitVec.ofNat 64 (4 * j)) 4 ∗
        memRegion (b + BitVec.ofNat 64 (4 * (j + 1))) (n - 4 * (j + 1))) := by
  have e : n - 4 * j = 4 + (n - 4 * (j + 1)) := by omega
  have ea : b + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
  rw [e, memRegion_split _ 4 _ (by omega), ea]

theorem getD_set_eq80 (l : List (BitVec 64)) (i : Nat) (v : BitVec 64) (h : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]

theorem getD_set_ne80 (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64) (h : j ≠ i) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    if_neg (show ¬ (i = j) from fun hh => h hh.symm)]

/-- What an image keeps of an earlier one, over two steps. -/
theorem IGeom.trans80 (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## The model, one fvar at a time -/

theorem am_bind_ok {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ' : RState} {b : β}
    (h : (y >>= g) σ = .ok (b, σ')) : ∃ a σ1, y σ = .ok (a, σ1) ∧ g a σ1 = .ok (b, σ') := by
  have e : (y >>= g) σ = (y σ) >>= (fun p => g p.1 p.2) := rfl
  rw [e] at h
  cases hy : y σ with
  | error e => rw [hy] at h; cases h
  | ok p => rw [hy] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_bind_run {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ1 : RState} {a : α}
    (h : y σ = .ok (a, σ1)) : (y >>= g) σ = g a σ1 := by
  have e : (y >>= g) σ = (y σ) >>= (fun p => g p.1 p.2) := rfl
  rw [e, h]; rfl

theorem am_pure_ok {α : Type} {a b : α} {σ σ' : RState} (h : (pure a : AM RState α) σ = .ok (b, σ')) :
    a = b ∧ σ = σ' := by
  have e : (pure a : AM RState α) σ = .ok (a, σ) := rfl
  rw [e] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem am_bind_intro {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ1 σ' : RState} {a : α} {b : β}
    (h1 : y σ = .ok (a, σ1)) (h2 : g a σ1 = .ok (b, σ')) : (y >>= g) σ = .ok (b, σ') := by
  rw [am_bind_run h1]; exact h2

/-- Every result of a `mapM` comes from an element of the list (through `fn`'s own fact). -/
theorem mapM_mem80 {α β : Type} (P : α → β → Prop) (fn : α → AM RState β)
    (hfn : ∀ a σ b σ', fn a σ = .ok (b, σ') → P a b) :
    ∀ (l : List α) (σ σ' : RState) (r : List β), l.mapM fn σ = .ok (r, σ') → ∀ b ∈ r, ∃ a ∈ l, P a b
  | [], σ, σ', r, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := am_pure_ok h
    intro b hb; cases hb
  | a :: l, σ, σ', r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b1, σ1, h1, h⟩ := am_bind_ok h
    obtain ⟨r2, σ2, h2, h⟩ := am_bind_ok h
    obtain ⟨rfl, -⟩ := am_pure_ok h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, hfn a σ b σ1 h1⟩
    · obtain ⟨a', ha', hp⟩ := mapM_mem80 P fn hfn l σ1 σ2 r2 h2 b hb
      exact ⟨a', by simp [ha'], hp⟩

section Spans
variable [XHost]

/-- `ret_mem_b232`'s cells with every other factor given up: an open `Rest` at the end, dropped. -/
theorem ret_drop47 {m : DataMem} {a1 a2 a3 a4 a5 M1 M2 A B C D N R Rest : SepProp}
    (h : m ⊨ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R ∗ Rest) :
    m ⊨ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R := by
  have e : (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R ∗ Rest) =
      (Rest ∗ (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R)) := by
    rw [sepConj_comm R Rest, sepConj_left_comm N Rest, sepConj_left_comm D Rest, sepConj_left_comm C Rest,
      sepConj_left_comm B Rest, sepConj_left_comm A Rest, sepConj_left_comm M2 Rest, sepConj_left_comm M1 Rest,
      sepConj_left_comm a5 Rest, sepConj_left_comm a4 Rest, sepConj_left_comm a3 Rest, sepConj_left_comm a2 Rest,
      sepConj_left_comm a1 Rest]
  rw [e] at h
  exact SepProp.Satisfies.drop_left h

theorem mid_ah47 {A B C : SepProp} : A ∗ ((B ∗ anyHeap) ∗ C) ⊢ (A ∗ B ∗ C) ∗ anyHeap := by
  rw [sepConj_assoc B anyHeap C, sepConj_comm anyHeap C, ← sepConj_assoc B C anyHeap,
    ← sepConj_assoc A (B ∗ C) anyHeap]
  try exact entails_refl _

/-- **A PROG segment's holes are their 32-byte records** (each hole's `ds` list given up). -/
theorem holesN_room47 : ∀ (H : BitVec 64) (hs : List NestHole), 32 * hs.length ≤ 2 ^ 64 →
    HolesNRO H hs ⊢ RoomBytes H (32 * hs.length) ∗ anyHeap
  | H, [], _ => by
    simp only [HolesNRO, List.length_nil, Nat.mul_zero, roomBytes_zero, emp_sepConj]
    exact entails_anyHeap _
  | H, hl :: hs, hlen => by
    simp only [List.length_cons] at hlen
    have h1 : HoleNRO H hl ⊢ RoomBytes H 32 ∗ anyHeap := by
      unfold HoleNRO
      refine sepExists_elim fun hw => pure_elim fun hp => ?_
      have h := roomBytes_of_words64RO H hw (by rw [hp.1.1]; decide)
      rw [hp.1.1] at h
      exact sepConj_mono h (entails_anyHeap _)
    have h2 := holesN_room47 (H + 32#64) hs (by omega)
    rw [show 32 * (hl :: hs).length = 32 + 32 * hs.length by simp only [List.length_cons]; omega,
      roomBytes_split H 32 (32 * hs.length) (by omega)]
    simp only [HolesNRO]
    refine entails_trans (sepConj_mono h1 h2) ?_
    rw [sepConj_assoc (RoomBytes H 32) anyHeap, sepConj_assoc (RoomBytes H 32)]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm anyHeap]
    exact sepConj_mono_right (entails_anyHeap _)

/-- **A PROG segment is its `8 + 32 |prog|` bytes** (the holes' `ds` lists given up). -/
theorem prog_room47 (P : BitVec 64) (prog : List NestHole) (h : 8 + 32 * prog.length ≤ 2 ^ 64) :
    ProgRO P prog ⊢ RoomBytes P (8 + 32 * prog.length) ∗ anyHeap := by
  unfold ProgRO
  refine sepExists_elim fun w => pure_elim fun _ => ?_
  rw [roomBytes_split P 8 (32 * prog.length) h]
  refine entails_trans (sepConj_mono (roomBytes_of_word64RO P w) (holesN_room47 (P + 8#64) prog (by omega))) ?_
  rw [sepConj_assoc (RoomBytes P 8)]
  try exact entails_refl _

/-- **OUTS is its 16 bytes per entry** (the kinds arrays given up). -/
theorem outs_room47 : ∀ (O : BitVec 64) (L : List (List NestFieldKind × Handle)), 16 * L.length ≤ 2 ^ 64 →
    OutsCells O L ⊢ RoomBytes O (16 * L.length) ∗ anyHeap
  | O, [], _ => by
    simp only [OutsCells, List.length_nil, Nat.mul_zero, roomBytes_zero, emp_sepConj]
    exact entails_anyHeap _
  | O, (ks, closed) :: rest, hlen => by
    simp only [List.length_cons] at hlen
    have h2 := outs_room47 (O + 16#64) rest (by omega)
    rw [show 16 * ((ks, closed) :: rest).length = 16 + 16 * rest.length by simp only [List.length_cons]; omega,
      roomBytes_split O 16 (16 * rest.length) (by omega)]
    simp only [OutsCells]
    refine sepExists_elim fun w0 => sepExists_elim fun kp => pure_elim fun _ => ?_
    have h1 : (O ↦₆₄* [w0, kp]) ⊢ RoomBytes O 16 :=
      entails_trans (words64_memRegion47 O [w0, kp] (by simp)) (memRegion_entails_roomBytes O 16)
    refine entails_trans (sepConj_mono h1 (sepConj_mono (entails_anyHeap _) h2)) ?_
    rw [sepConj_assoc (RoomBytes O 16)]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm anyHeap]
    exact sepConj_mono_right (entails_anyHeap _)

/-- **The room below OUTS at the return**: the span below the new PROG segment, the segment, the span between it
and the holes list, the holes list with its padding, and the span above it are the one span `[rt, rtj)`. -/
theorem span_lo47 {rt w5 w7 rtj : BitVec 64} {prog : List NestHole} {seg : Nat} {fvs : List Handle} {g : Nat}
    (h1 : rt.toNat ≤ w5.toNat) (hseg : 8 + 32 * prog.length = seg) (h2 : w5.toNat + seg ≤ w7.toNat)
    (hfg : fvs.length = g) (h3 : w7.toNat + round8 (4 * g) ≤ rtj.toNat) :
    RoomBytes rt (w5.toNat - rt.toNat) ∗ ProgRO w5 prog ∗
      RoomBytes (w5 + BitVec.ofNat 64 seg) (w7.toNat - (w5 + BitVec.ofNat 64 seg).toNat) ∗
      (HsRO w7 fvs ∗ memRegion (w7 + BitVec.ofNat 64 (4 * fvs.length)) (round8 (4 * g) - 4 * fvs.length)) ∗
      RoomBytes (w7 + BitVec.ofNat 64 (round8 (4 * g))) (rtj.toNat - (w7 + BitVec.ofNat 64 (round8 (4 * g))).toNat)
    ⊢ RoomBytes rt (rtj.toNat - rt.toNat) ∗ anyHeap := by
  subst hseg hfg
  have hw7 := w7.isLt
  have hrtj := rtj.isLt
  have hr8 := round8_ge80 (4 * fvs.length)
  have e5 : (w5 + BitVec.ofNat 64 (8 + 32 * prog.length)).toNat = w5.toNat + (8 + 32 * prog.length) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e7 : (w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))).toNat = w7.toNat + round8 (4 * fvs.length) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hP : ProgRO w5 prog ⊢
      RoomBytes w5 ((w5 + BitVec.ofNat 64 (8 + 32 * prog.length)).toNat - w5.toNat) ∗ anyHeap := by
    rw [e5, Nat.add_sub_cancel_left]
    exact prog_room47 w5 prog (by omega)
  have hH : HsRO w7 fvs ∗ memRegion (w7 + BitVec.ofNat 64 (4 * fvs.length)) (round8 (4 * fvs.length) - 4 * fvs.length)
      ⊢ RoomBytes w7 ((w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))).toNat - w7.toNat) := by
    refine entails_trans (sepConj_mono (NestN.NctxRet.roomBytes_of_hsRO w7 fvs (by omega))
      (memRegion_entails_roomBytes _ _)) ?_
    rw [← roomBytes_split w7 (4 * fvs.length) (round8 (4 * fvs.length) - 4 * fvs.length) (by omega), e7,
      Nat.add_sub_cancel_left, show 4 * fvs.length + (round8 (4 * fvs.length) - 4 * fvs.length) =
        round8 (4 * fvs.length) by omega]
    try exact entails_refl _
  refine entails_trans (sepConj_mono_right (sepConj_mono hP (sepConj_mono_right (sepConj_mono_left hH)))) ?_
  refine entails_trans mid_ah47 (sepConj_mono_left ?_)
  exact roomChain_span (bs := [w5, w5 + BitVec.ofNat 64 (8 + 32 * prog.length), w7,
    w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))])
    ⟨h1, by rw [e5]; omega, by rw [e5]; omega, by rw [e7]; omega, by simp only [AddrChain]; omega⟩

/-- **The room up to a callee's out**: the span below OUTS, OUTS, and the callee's span `[rtj + 16 n, rt')`. -/
theorem span_hi47 {rt rtj rt' : BitVec 64} {outs : List (List NestFieldKind × Handle)} {n : Nat}
    (h1 : rt.toNat ≤ rtj.toNat) (hn : outs.length = n) (h4 : rtj.toNat + 16 * n ≤ rt'.toNat) :
    RoomBytes rt (rtj.toNat - rt.toNat) ∗ OutsCells rtj outs ∗
      RoomBytes (rtj + BitVec.ofNat 64 (16 * n)) (rt'.toNat - (rtj + BitVec.ofNat 64 (16 * n)).toNat)
    ⊢ RoomBytes rt (rt'.toNat - rt.toNat) ∗ anyHeap := by
  subst hn
  have hr := rt'.isLt
  have e : (rtj + BitVec.ofNat 64 (16 * outs.length)).toNat = rtj.toNat + 16 * outs.length := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hO : OutsCells rtj outs ⊢
      RoomBytes rtj ((rtj + BitVec.ofNat 64 (16 * outs.length)).toNat - rtj.toNat) ∗ anyHeap := by
    rw [e, Nat.add_sub_cancel_left]
    exact outs_room47 rtj outs (by omega)
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hO)) ?_
  refine entails_trans mid_ah47 (sepConj_mono_left ?_)
  exact roomChain_span (bs := [rtj, rtj + BitVec.ofNat 64 (16 * outs.length)])
    ⟨h1, by rw [e]; omega, by simp only [AddrChain]; omega⟩

/-- **A callee's owned out after the span**: `ib_nest_frame_sorts`' `[rt', rt5)`. -/
theorem span_fs47 {rt r1 r2 : BitVec 64} (h1 : rt.toNat ≤ r1.toNat) (h2 : r1.toNat ≤ r2.toNat) :
    RoomBytes rt (r1.toNat - rt.toNat) ∗ memRegion r1 (r2.toNat - r1.toNat) ⊢ RoomBytes rt (r2.toNat - rt.toNat) :=
  entails_trans (sepConj_mono_right (memRegion_entails_roomBytes _ _)) (roomSpan_join h1 h2)

end Spans

end ConLecheX86.F2.Prove.F11.Nest.Frame
