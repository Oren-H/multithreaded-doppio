import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContKey
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (keyInC KIArgs dsClosedSig DCArgs resB01)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC dsClosedKC closedM)

/-! ## The code: the three blocks of `ib_nest_cont_key` inside the file -/

def keyCode : Program := b23 ++ b24 ++ b25

theorem keyCode_eq : keyCode = fnIbNestContKey := rfl

/-! ## The model's steps -/

/-- The key the contract hands the model is the ghost's key. -/
theorem key_eta (k : NestKey) : (⟨k.cname, k.lvls, k.ds⟩ : NestKey) = k := rfl

/-- `List.elem` as `any` (any `BEq`: `NestKey`'s derived one is not known lawful). -/
theorem elem_eq_any {α : Type} [BEq α] (k : α) : ∀ l : List α, List.elem k l = l.any (k == ·)
  | [] => rfl
  | b :: bs => by
      simp only [List.elem, List.any_cons, elem_eq_any k bs]
      cases h : k == b <;> simp

/-- A chain's keys in reverse hold the same keys (the `NC_KEYS` chain stands for `keys` reversed). -/
theorem contains_reverse {α : Type} [BEq α] (l : List α) (k : α) :
    l.reverse.contains k = l.contains k := by
  show List.elem k l.reverse = List.elem k l
  rw [elem_eq_any, elem_eq_any, List.any_reverse]

/-- The `NC_KEYS` chain's keys answer `Array.contains` of the model's key array. -/
theorem array_contains (a : Array NestKey) (k : NestKey) : a.toList.reverse.contains k = a.contains k := by
  rw [contains_reverse]
  show List.elem k a.toList = _
  rw [elem_eq_any]
  show _ = a.any (k == ·)
  rw [Array.any_toList]

/-! ## The frame: four saved registers and 40 slot bytes (72 bytes below the entry `rsp`) -/

variable [XHost]

/-- Weakening of a `wpS` precondition. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The 72 bytes of the frame, out of the stack area (`ROForms.frame4` at `m = 40`). -/
theorem frame72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64) 40 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 72#64).toNat - lo.toNat))))) :=
  frame4 (m := 40) (by lia)

theorem area_split72 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 72) 72 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 72) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- 8 bytes of the stack area below `r` (a callee's return cell). -/
theorem area_split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  congr 2
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The return slot a call carved out of the area, given back: the shape the stepper leaves (`r - 80`) folded into
the area up to the frame's `rsp` (`r - 72`). -/
theorem area_join80 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ (r - 72#64).toNat) :
    memRegion (r - 80#64) 8 ∗ memRegion lo ((r - 80#64).toNat - lo.toNat) =
      memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  rw [area_split8 (lo := lo) (r := r - 72#64) h,
    show r - 72#64 - BitVec.ofNat 64 8 = r - 80#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The 40 local bytes of the frame as five words. -/
theorem mr40 (b : BitVec 64) :
    memRegion b 40 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 := by
  have h1 : memRegion b 40 = memRegion b 8 ∗ memRegion (b + 8#64) 32 :=
    memRegion_split b 8 32 (by lia)
  have h2 : memRegion (b + 8#64) 32 = memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 24 := by
    have h := memRegion_split (b + 8#64) 8 24 (by lia)
    rwa [show b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have h3 : memRegion (b + 16#64) 24 = memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 16 := by
    have h := memRegion_split (b + 16#64) 8 16 (by lia)
    rwa [show b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have h4 : memRegion (b + 24#64) 16 = memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 := by
    have h := memRegion_split (b + 24#64) 8 8 (by lia)
    rwa [show b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  rw [h1, h2, h3, h4]

/-- The four written slots and the unused word back as the frame's 40 local bytes. -/
theorem slots_join {b w0 w1 w2 w3 : BitVec 64} :
    (b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
      memRegion (b + 32#64) 8 ⊢ memRegion b 40 := by
  rw [mr40 b]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.entails_refl _))))

/-- `slots_join` at the frame's own base `rsp - 72`. -/
theorem slots_join40 {r w0 w1 w2 w3 : BitVec 64} :
    ((r - 72#64) ↦₆₄ w0) ∗ ((r - 64#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w2) ∗ ((r - 48#64) ↦₆₄ w3) ∗
      memRegion (r - 40#64) 8 ⊢ memRegion (r - 72#64) 40 := by
  have h := @slots_join _ (r - 72#64) w0 w1 w2 w3
  rwa [show r - 72#64 + 8#64 = r - 64#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 72#64 + 16#64 = r - 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 72#64 + 24#64 = r - 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 72#64 + 32#64 = r - 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h

/-- The four state words and their three chains folded back into `NsCells`. -/
theorem nsCells_intro {C : BitVec 64} {ns : NestState} {kh ah nh nn : BitVec 64}
    (hnn : nn.toNat = ns.ctorNfs.size) :
    ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
      KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse ⊢
      NsCells C ns := by
  refine SepProp.entails_trans (Q := ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
    (((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
      KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse))
    ?_ ?_
  · rw [pure_sepConj_of_true hnn]
    exact SepProp.entails_refl _
  · refine SepProp.entails_trans (sepExists_intro (α := BitVec 64) (x := nn)
      (P := fun w => ⌜w.toNat = ns.ctorNfs.size⌝ ∗
        ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ w) ∗
        KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗
          NfsChain nh ns.ctorNfs.toList.reverse)) ?_
    refine SepProp.entails_trans (sepExists_intro (α := BitVec 64) (x := nh)
      (P := fun w => ∃∗ nn : BitVec 64, ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
        ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ w) ∗ ((C + 112#64) ↦₆₄ nn) ∗
        KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗
          NfsChain w ns.ctorNfs.toList.reverse)) ?_
    refine SepProp.entails_trans (sepExists_intro (α := BitVec 64) (x := ah)
      (P := fun w => ∃∗ nh : BitVec 64, ∃∗ nn : BitVec 64, ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
        ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ w) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
        KChain kh ns.keys.toList.reverse ∗ KChain w ns.active ∗
          NfsChain nh ns.ctorNfs.toList.reverse)) ?_
    exact sepExists_intro (α := BitVec 64) (x := kh)
      (P := fun w => ∃∗ ah : BitVec 64, ∃∗ nh : BitVec 64, ∃∗ nn : BitVec 64,
        ⌜nn.toNat = ns.ctorNfs.size⌝ ∗
        ((C + 88#64) ↦₆₄ w) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
        KChain w ns.keys.toList.reverse ∗ KChain ah ns.active ∗
          NfsChain nh ns.ctorNfs.toList.reverse)

/-- **The KEY lent to a callee**: the strong view `KeyPRO` (with `KEY_NPC`) is read-only, so a COPY of its
`KeyRO` part is handed to `ib_key_in` / `ib_nest_ds_closed` and the strong view stays with the function
(`ROForms.dupW`, `NestState.KeyPRO.weaken`). -/
theorem key_dup {P Q : SepProp} {A : BitVec 64} {k : NestKey} {n : Nat}
    (hx : P ⊢ KeyPRO A k n ∗ Q) : P ⊢ KeyRO A k ∗ KeyPRO A k n ∗ Q :=
  SepProp.entails_trans hx (SepProp.entails_trans
    (sepConj_mono_left (dupW (roPlain_KeyPRO A k n) (KeyPRO.weaken A k n)))
    (by rw [sepConj_assoc]; xent))

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (SepProp.Satisfies (C a b c d ∗ F))) :
    wpS p Q E s (SepProp.Satisfies ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) := by
  intro m hmm
  obtain ⟨hh, hh1, hh2⟩ := hmm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
  obtain ⟨a, b, c, d, hh1⟩ := hh1
  dsimp only at hh1
  rw [sepConj_assoc (⌜_⌝), pure_sepConj] at hh1
  exact h a b c d hh1.1 m ⟨hh, hh1.2, hh2⟩

/-- The return cell, the four saved words and the slot bytes (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 40

/-- The frame from its own base `b` (the slot base, `rbp` inside the function). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 72#64) ↦₆₄ ra.toBitVec) ∗ ((b + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 40

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 72#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h72 : lo.toNat + 72 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 72#64) 40 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame72 h72]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- `ret_mem` in the frame's `b`-relative form. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h72 : lo.toNat + 72 ≤ (b + 72#64).toNat)
    (hm : m ⊨ ((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion b 40 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 72#64 - 8#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 72#64 - 16#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 72#64 - 24#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 72#64 - 32#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 72#64 - 72#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h := @ret_mem _ m (b + 72#64) lo ra v1 v2 v3 v4 A B C D E R h72
  rw [e1, e2, e3, e4, e5] at h
  exact h hm

omit [XHost] in
/-- A give-up leaves any heap. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-! ## The cuts -/

variable (T : TierI)

omit [XHost] in
/-- A `do` step whose first part has run. -/
theorem bind_run {α β : Type} {y : RM α} {f : α → RM β} {σ σ₁ : RState} {a : α}
    (h : y σ = .ok (a, σ₁)) : (y >>= f) σ = f a σ₁ := by
  have e : (y >>= f) σ = (y σ) >>= (fun p => f p.1 p.2) := rfl
  rw [e, h]; rfl

omit [XHost] in
/-- **The model of `ib_nest_cont_key` at a KEY that is not being instantiated**: the closed test of the KEY's
parameters, then the cached answer (the KEY is already a frame's) or a new frame. The machine's three tests in
order: `ib_key_in` on `NC_ACTIVE`, `ib_nest_ds_closed`, `ib_key_in` on `NC_KEYS`. -/
theorem key_eq {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {fuel : Nat} {prog : List NestHole}
    {kb : Nat} {n us : Handle} {ds : List Handle} {nPc : Nat} {cty : Handle} {ns : NestState}
    {σ σ' : RState} {v : Bool}
    (hnot : ns.active.contains ⟨n, us, ds⟩ = false)
    (hc : closedM T (ctx.hiAt 0) ds σ = .ok (v, σ')) :
    @nestContKeyF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns σ =
      (if v && ns.keys.contains ⟨n, us, ds⟩ then .ok ((NestFieldKind.nested (kb != 0), ns), σ')
        else @nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns σ') := by
  rw [@nestContKeyF2.eq_def RState T.I]
  simp only [hnot, Bool.false_eq_true, if_false]
  refine Eq.trans (bind_run (y := closedM T (ctx.hiAt 0) ds)
    (f := fun closed =>
      if (closed && ns.keys.contains ({ cname := n, lvls := us, ds := ds } : NestKey)) = true then
        (pure (NestFieldKind.nested (kb != 0), ns) : RM (NestFieldKind × NestState))
      else @nestContNewF2 RState T.I mode fe ctx fuel prog kb n us ds nPc cty ns) hc) ?_
  exact apply_ite (fun m : RM (NestFieldKind × NestState) => m σ') _ _ _

theorem sepConj_pure_of_true {φ : Prop} (h : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_comm, pure_sepConj_of_true h]

inductive Cut
  | entry
  | new (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
  | ret (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)

/-- What the function keeps of its entry's facts. -/
structure Fix (nd : Nat) (x : IArgs T NKA) (t : MachineData) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  rep : KRep T.V x.fe x.x x.σ
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  room : IbRoomOK x.rb x.rt x.rl
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  nsacc : NsAcc x.a.C
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  /-- The stack guard was not taken: the limit word is at or below the entry `rsp`.  With `slack` this is the
  room for the frame, for EVERY `nd` (the signature's `need` is never used). -/
  guard : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat
  /-- The instantiation's type is a live expression node (`nkSig.regs`): `ib_nest_cont_new` asks it of its
  caller. -/
  cty : LiveE x.σ.store x.a.cty
  /-- Every parameter of the KEY is a live expression node (`nkSig.regs`): `ib_nest_ds_closed` and
  `ib_nest_cont_new` ask it of their caller. -/
  dsl : ∀ h ∈ x.a.key.ds, LiveE x.σ.store h
  /-- The five store facts of the KEY that `ib_nest_cont_new`'s own callees ask of it: the constant's name is a name node, the name and the type are below `2^32`, the level list
  is a level list of the store, and the context's top at the program's length is below `2^32`. -/
  kst : IsNameN x.σ.store x.a.key.cname ∧ x.a.key.cname < 2 ^ 32 ∧
    (x.σ.store.lsLen? x.a.key.lvls).isSome ∧ x.a.cty < 2 ^ 32 ∧
    x.a.ctx.hiAt x.a.prog.length < 2 ^ 64 ∧
    Replace.FvMapOK x.σ.store (.holeImg x.a.ctx x.a.prog x.a.prog.length) ∧ Leaf.LiveL x.σ.store x.a.ctx.sort
  /-- The contract's `wargs` (`nestW`): the room's base is not the null address, and the room bounds the NFS
  count at the entry's top. `ib_nest_cont_new` asks both of its caller. -/
  warg : 0 < x.rb.toNat ∧ NsRoomOK x.a.ns x.rt

/-- The model's answer and state at the jump to the epilogue. -/
structure RetOK (x : IArgs T NKA) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (rt' : BitVec 64) : Prop where
  run : @nestContKeyF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.key.cname x.a.key.lvls
    x.a.key.ds x.a.nPc x.a.cty x.a.ns x.σ = .ok (v, σ')
  rep : KRep T.V x.fe x' σ'
  geom : IGeom T x.x x'
  acc : KAcc T.V x.S x.B x'
  ext : x.σ.store.Ext σ'.store
  φle : φ' ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img
  rtle : x.rt.toNat ≤ rt'.toNat
  room : IbRoomOK x.rb rt' x.rl
  /-- The environment's image is the entry's. -/
  env : x'.env = x.x.env

/-- The registers at the epilogue's label. -/
def RetRegs (x : IArgs T NKA) (t s : MachineData) (v : NestFieldKind × NestState) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧
    s.regs.rax.toBitVec.toNat = nkCode v.1 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

/-- The memory at the epilogue's label: the state at the new image, the room at its new top, the records lent
back, the state words at the model's new state with the room bytes `[x.rt, rt')` this call took, the slot bytes, the four saved words, the area below the frame. The lent
read-only copy of the KEY the callees gave back is not here: it is dropped from the memory where the cut is
reached (`retMem_absorb`, `retMem_cached`). -/
def RetMem (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp)
    (v : NestFieldKind × NestState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) : SepProp :=
  FrameCells ra t ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
    ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      (nkSig nd).xcells x.a ∗ nsOutR x.a.C v.2 x.rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝) ∗ R)

/-- The model has reached the new frame: the KEY is not being instantiated, and either its parameters are not
closed or it is not a frame's KEY yet; what is left of `nestContKey` is `nestContNew` at the state the closed
test left. -/
structure NewOK (x : IArgs T NKA) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) : Prop where
  run : @nestContKeyF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.key.cname x.a.key.lvls
      x.a.key.ds x.a.nPc x.a.cty x.a.ns x.σ =
    @nestContNewF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.kb x.a.key.cname x.a.key.lvls
      x.a.key.ds x.a.nPc x.a.cty x.a.ns σ'
  rep : KRep T.V x.fe x' σ'
  geom : IGeom T x.x x'
  acc : KAcc T.V x.S x.B x'
  ext : x.σ.store.Ext σ'.store
  φle : φ' ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img
  rtle : x.rt.toNat ≤ rt'.toNat
  room : IbRoomOK x.rb rt' x.rl
  /-- The environment's image is the entry's. -/
  env : x'.env = x.x.env

def NewRegs (x : IArgs T NKA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧
    s.regs.rbx.toBitVec = x.a.C ∧ s.regs.r13.toBitVec = x.a.K ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def NewSlots (x : IArgs T NKA) (w0 w1 w2 w3 : BitVec 64) : Prop :=
  w0.toNat = x.a.fuel ∧ w1 = x.a.P ∧ w2.toNat = x.a.kb ∧ w3.toNat = x.a.cty

def NewFrame (ra : Int64) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 72#64) ↦₆₄ w0) ∗ ((t.regs.rsp.toBitVec - 64#64) ↦₆₄ w1) ∗
    ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w3) ∗
    memRegion (t.regs.rsp.toBitVec - 40#64) 8

def Spare (x : IArgs T NKA) (rt' : BitVec 64) : SepProp :=
  memRegion x.rt (rt'.toNat - x.rt.toNat) ∗ KeyRO x.a.K x.a.key

def NewMem (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp)
    (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  NewFrame ra t w0 w1 w2 w3 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
    ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
      (nkSig nd).xcells x.a ∗ NsCells x.a.C x.a.ns ∗ Spare T x rt') ∗ R)

theorem retMem_absorb (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp)
    (v : NestFieldKind × NestState) (x' : KImg T.V) (φ' : Nat) {r1 : BitVec 64} (rt' : BitVec 64) (J : SepProp)
    (h1 : x.rt.toNat ≤ r1.toNat) (h2 : r1.toNat ≤ rt'.toNat) :
    FrameCells ra t ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
      ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
        (nkSig nd).xcells x.a ∗ ((memRegion x.rt (r1.toNat - x.rt.toNat) ∗ nsOutR x.a.C v.2 r1 rt') ∗ J) ∗
        ⌜NsRoomOK v.2 rt'⌝) ∗ R) ⊢
      J ∗ RetMem T nd x t ra R v x' φ' rt' := by
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_left (SepProp.entails_trans (sepConj_mono_left (roomSpan_of_mem _ _))
        (nsOutR_join_left h1 h2))))))))))) ?_
  simp only [RetMem]
  xent

/-- **The four state words and their chains folded back** for `ib_nest_cont_new`, at the depth `NewMem` has. -/
theorem newMem_fold (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp)
    (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    {kh ah nh nn : BitVec 64} (hnn : nn.toNat = x.a.ns.ctorNfs.size) :
    NewFrame ra t w0 w1 w2 w3 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
      ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
        (nkSig nd).xcells x.a ∗
        (((x.a.C + 88#64) ↦₆₄ kh) ∗ ((x.a.C + 96#64) ↦₆₄ ah) ∗ ((x.a.C + 104#64) ↦₆₄ nh) ∗
          ((x.a.C + 112#64) ↦₆₄ nn) ∗ KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah x.a.ns.active ∗
          NfsChain nh x.a.ns.ctorNfs.toList.reverse) ∗ Spare T x rt') ∗ R) ⊢
      NewMem T nd x t ra R x' φ' rt' w0 w1 w2 w3 := by
  simp only [NewMem]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (nsCells_intro hnn))))))))

/-- The frame with its slots read back as the frame with 40 anonymous local bytes. -/
theorem newFrame_toFrameCells {ra : Int64} {t : MachineData} {w0 w1 w2 w3 : BitVec 64} :
    NewFrame ra t w0 w1 w2 w3 ⊢ FrameCells ra t := by
  simp only [NewFrame, FrameCells]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right slots_join40))))

theorem retMem_cached (nd : Nat) (x : IArgs T NKA) (t : MachineData) (ra : Int64) (R : SepProp)
    (v : NestFieldKind × NestState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    {kh ah nh nn w0 w1 w2 w3 : BitVec 64} (hnn : nn.toNat = v.2.ctorNfs.size)
    (hns : NsRoomOK v.2 rt') (J : SepProp) :
    NewFrame ra t w0 w1 w2 w3 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗
      ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
        (nkSig nd).xcells x.a ∗
        (((x.a.C + 88#64) ↦₆₄ kh) ∗ ((x.a.C + 96#64) ↦₆₄ ah) ∗ ((x.a.C + 104#64) ↦₆₄ nh) ∗
          ((x.a.C + 112#64) ↦₆₄ nn) ∗ KChain kh v.2.keys.toList.reverse ∗ KChain ah v.2.active ∗
          NfsChain nh v.2.ctorNfs.toList.reverse) ∗ (memRegion x.rt (rt'.toNat - x.rt.toNat) ∗ J)) ∗ R) ⊢
      J ∗ RetMem T nd x t ra R v x' φ' rt' := by
  refine SepProp.entails_trans (sepConj_mono newFrame_toFrameCells (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono (nsCells_intro hnn) (sepConj_mono_left (roomSpan_of_mem _ _)))))))))) ?_
  simp only [RetMem, nsOutR_def]
  rw [sepConj_pure_of_true hns]
  xent

def cuts2 (nd : Nat) (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_nest_cont_key"
    | .new .. => "ib_nest_cont_key__new"
    | .ret .. => "ib_nest_cont_key__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nckC T nd).args x s ∧ (nckC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .new σ' x' φ' rt' w0 w1 w2 w3 => fun s => NewRegs T x t s ∧ NewSlots T x w0 w1 w2 w3 ∧
        NewOK T x σ' x' φ' rt' ∧ Fix T nd x t
    | .ret v σ' x' φ' rt' => fun s => RetRegs T x t s v ∧ RetOK T x v σ' x' φ' rt' ∧ Fix T nd x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((nckC T nd).pre x t.noMem ∗ R))
    | .new _ x' φ' rt' w0 w1 w2 w3 => fun _ =>
        SepProp.Satisfies (NewMem T nd x t ra R x' φ' rt' w0 w1 w2 w3)
    | .ret v _ x' φ' rt' => fun _ => SepProp.Satisfies (RetMem T nd x t ra R v x' φ' rt')
  meas
    | .entry => fun _ => 2 ^ 64
    | .new .. => fun _ => 1
    | .ret .. => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_ret {k : Nat} (hk : XInfixAt keyCode k) (nd : Nat) (x : IArgs T NKA) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : NestFieldKind × NestState) (σ' : RState) (x' : KImg T.V) (φ' : Nat)
    (rt' : BitVec 64) :
    (cuts2 T nd x R ra t).Region ((nckC T nd).Outcome 0 x R ra t) (.ret v σ' x' φ' rt') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hax, h14, h15, hdf, hkept⟩,
    ⟨hrun, hrep, hgeo, hkacc, hext, hφle, hext_pk, hrtle, hroom, henv⟩, hfix⟩ := hpre
  have htl := t.regs.rsp.toBitVec.isLt
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfix.slack
  have hg : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := hfix.guard
  have h72 : x.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hslack; lia
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 72#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_ent (P' := ((s.regs.rbp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rbp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rbp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rbp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rbp.toBitVec 40 ∗
    memRegion x.lo (s.regs.rbp.toBitVec.toNat - x.lo.toNat) ∗
    KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
    (nkSig nd).xcells x.a ∗ nsOutR x.a.C v.2 x.rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝ ∗ R) ?_ ?_
  · simp only [RetMem]
    rw [frame_rel (b := s.regs.rbp.toBitVec) hb, ← hbp]
    simp only [FrameS]
    xent
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := hfix.area.guard h72
  rw [hb, show s.regs.rbp.toBitVec + 72#64 - BitVec.ofNat 64 72 = s.regs.rbp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret (T := T) (sig := nkSig nd) (a := x) (t := t)
    (m := fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
      y.key.ds y.nPc y.cty y.ns)
    v σ' x' φ' rt' ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hrun, ?_, hrep, hgeo, hkacc, hext, hφle, hext_pk, hrtle, hroom⟩ henv ?_
  · rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact hax
  · rw [hb]
    refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
      (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (by rw [← hb]; lia)
      (SepProp.Satisfies.mono (by simp only [nkSig]; xent) hm)

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt keyCode k) {nd ndN : Nat} (hnd : 72 ≤ nd)
    (hndN : ndN + 80 ≤ cStackSlack)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd x R ra t).Region ((nckC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hlive, hdsl, hkst⟩, hrep, htop,
    hslack, hneed, hroom⟩, hW⟩, ⟨hacc, hracc, hnsacc, harea⟩, hstk⟩ := hpre
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by
    have : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 s.regs.rsp.toBitVec := harea.guard h72
  have hSw : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hacc.1.1
  have hnsacc' : NsAcc x.a.C := hnsacc
  have hnsw : WrOK (s.regs.rdi.toBitVec + 88#64) 32 := by rw [hdi]; exact hnsacc'
  have hnsr : RdOK (s.regs.rdi.toBitVec + 88#64) 32 := RdOK.of_wr hnsw
  refine wpS_ent (P' := NsCells s.regs.rdi.toBitVec x.a.ns ∗
    ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ FuelCell x.S x.φ ∗ TowerCell x.S false ∗
      KCells T.V x.S x.B x.x ∗ IbRoom x.S x.rb x.rt x.rl ∗
      (NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗ R)) ?_ ?_
  · simp only [nckC, ibKWC, ibWC, ibC, nkSig, KnotWords, LimitCell, h14, hdi, hrt]
    rw [area_split72 h72]
    xent
  refine wpS_open4 (φ := fun _ _ _ nn => nn.toNat = x.a.ns.ctorNfs.size)
    (C := fun kh ah nh nn => ((s.regs.rdi.toBitVec + 88#64) ↦₆₄ kh) ∗
      ((s.regs.rdi.toBitVec + 96#64) ↦₆₄ ah) ∗
      ((s.regs.rdi.toBitVec + 104#64) ↦₆₄ nh) ∗ ((s.regs.rdi.toBitVec + 112#64) ↦₆₄ nn) ∗
      KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah x.a.ns.active ∗
      NfsChain nh x.a.ns.ctorNfs.toList.reverse) (fun kh ah nh nn hnn => ?_)
  refine wpS_ent (P' := KeyRO x.a.K x.a.key ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗
    NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗
    ((s.regs.rdi.toBitVec + 88#64) ↦₆₄ kh) ∗ ((s.regs.rdi.toBitVec + 96#64) ↦₆₄ ah) ∗
    ((s.regs.rdi.toBitVec + 104#64) ↦₆₄ nh) ∗ ((s.regs.rdi.toBitVec + 112#64) ↦₆₄ nn) ∗
    KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah x.a.ns.active ∗
    NfsChain nh x.a.ns.ctorNfs.toList.reverse ∗
    (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 72) 72 ∗
    ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ FuelCell x.S x.φ ∗ TowerCell x.S false ∗
    KCells T.V x.S x.B x.x ∗ IbRoom x.S x.rb x.rt x.rl ∗
    memRegion x.lo ((s.regs.rsp.toBitVec - 72#64).toNat - x.lo.toNat) ∗ R) ?_ ?_
  · refine key_dup ?_
    xent
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end (T := T) (sig := nkSig nd) (a := x) (t := t)
      (m := fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
        y.key.ds y.nPc y.cty y.ns)
      GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  have hlt : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hlt
  have hrl := s.regs.rsp.toBitVec.isLt
  have h80 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by
    unfold cStackSlack at hslack
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  xcallHe hki with (⟨ah, x.a.ns.active, x.a.K, x.a.key⟩ : KIArgs) (frame := F1)
  case hd => lia
  case hmem =>
    simp only [keyInC]
    rw [area_split8 h80]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => exact hdf
  case hargs => exact ⟨rfl, hr8⟩
  case hacc => trivial
  case hstk =>
    have hA : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
      harea.below (n := 80) (by unfold cStackSlack at hslack; lia)
    have hS0 : StackAt 0 (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
      hA.guard (by have := hA.1; lia)
    show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8#64)
    rwa [show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend => exact fun _ _ _ h _ => h.elim
  case hret =>
    intro s1 hres1
    simp only [keyInC] at hres1
    xrun hk
    ·
      xend
      refine ConLecheX86.F2.Prove.F11.ibKWC.out_end (T := T) (sig := nkSig nd) (a := x) (t := t)
        (m := fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
          y.key.ds y.nPc y.cty y.ns)
        GiveUp.reject ?_ ?_ ?_ ?_ (end_any hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · rfl
      · exact hkept
    have hnot : x.a.ns.active.contains x.a.key = false := by
      have hz1 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      cases hcc : x.a.ns.active.contains x.a.key with
      | false => rfl
      | true =>
        exfalso
        have h1 : (if x.a.ns.active.contains x.a.key = true then (1#64 : BitVec 64) else 0#64) = 1#64 :=
          if_pos (by rw [hcc])
        rw [h1] at hres1
        have h2 : s1.regs.rax.toBitVec = 1#64 := hres1
        rw [h2] at hz1
        exact absurd hz1 (by decide)
    have hfix : Fix T nd x t := by
      refine ⟨?_, ?_, hrep, htop, hslack, hroom, hacc, hracc, hnsacc', ?_, ?_, ?_, hlive, hdsl, hkst, hW⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [hrt]; exact harea
      · rw [hrt]; exact hal
      · rw [hrt]; exact hlt
    xcallIE hdc with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl,
        ⟨x.a.C, x.a.ctx, x.a.nh, x.a.K, x.a.key⟩⟩ : IArgs T DCArgs) (frame := F2)
    case hmem =>
      simp only [IAt, keyInC, KnotWords, LimitCell, dsClosedSig, DCArgs.cells, h14]
      rw [← area_join80 h80]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, hr8, hdsl⟩
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact htop
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat
      lia
    case hroom => exact hroom
    case hacc => exact hacc
    case hracc => exact hracc
    case hxacc => trivial
    case harea =>
      have hA : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
        harea.below (n := 80) (by unfold cStackSlack at hslack; lia)
      show StackArea x.lo (s.regs.rsp.toBitVec - 72#64 - 8#64)
      rwa [show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    case hal =>
      show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKWC.out_end_of (T := T) (sig := nkSig nd)
        (m := fun y fe => @nestContKeyF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.kb y.key.cname y.key.lvls
          y.key.ds y.nPc y.cty y.ns)
        (a := x) hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hmod2 hres2 hrep2 hgeo2 hacc2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      simp only [IAt, dsClosedSig, DCArgs.cells, resB01] at hres2 ⊢
      have hnewok : (v2 && x.a.ns.keys.contains x.a.key) = false → NewOK T x σ2 x2 φ2 rt2 := fun hff =>
        ⟨by
          rw [key_eq T (n := x.a.key.cname) (us := x.a.key.lvls) (ds := x.a.key.ds) hnot hmod2, key_eta]
          simp only [hff, Bool.false_eq_true, if_false], hrep2, hgeo2, hacc2, hext2, hφ2, hext2_pk, hrt2, hroom2,
          henv2⟩
      have hretok : (v2 && x.a.ns.keys.contains x.a.key) = true →
          RetOK T x (NestFieldKind.nested (x.a.kb != 0), x.a.ns) σ2 x2 φ2 rt2 := fun htt =>
        ⟨by
          rw [key_eq T (n := x.a.key.cname) (us := x.a.key.lvls) (ds := x.a.key.ds) hnot hmod2, key_eta]
          simp only [htt, if_true], hrep2, hgeo2, hacc2, hext2, hφ2, hext2_pk, hrt2, hroom2, henv2⟩
      have hval : s2.regs.rax.toBitVec = if v2 then (1#64 : BitVec 64) else 0#64 := hres2
      xrun hk
      ·
        have hz2 : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
        have hv2 : v2 = false := by
          cases hb : v2 with
          | false => rfl
          | true =>
            exfalso
            simp only [hb, reduceIte] at hval
            rw [hval] at hz2
            exact absurd hz2 (by decide)
        xcut (.new σ2 x2 φ2 rt2 s.regs.rsi.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec
          s.regs.r9.toBitVec)
        · exact ⟨⟨by rw [hrt], by rw [hrt], hdi, hr8, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩,
            ⟨hsi, hdx, hcx, hr9⟩, hnewok (by rw [hv2]; rfl), hfix⟩
        · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_
            (newMem_fold T nd x t ra R x2 φ2 rt2 _ _ _ _ (kh := kh) (ah := ah) (nh := nh) hnn)) hm
          simp only [NewFrame, Spare, nkSig, keyInC, hdi, hrt, hsaved.1, hsaved.2.1, hsaved.2.2.1,
            hsaved.2.2.2.1]
          xent
      have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv2 : v2 = true := by
        cases hb : v2 with
        | true => rfl
        | false =>
          exfalso
          simp only [hb, reduceIte] at hval
          rw [hval] at hz2
          exact absurd hz2 (by decide)
      xcallHe hki with (⟨kh, x.a.ns.keys.toList.reverse, x.a.K, x.a.key⟩ : KIArgs) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [keyInC]
        rw [area_split8 h80]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        lia
      case hdf => rfl
      case hargs => exact ⟨rfl, hr8⟩
      case hacc => trivial
      case hstk =>
        have hA : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
          harea.below (n := 80) (by unfold cStackSlack at hslack; lia)
        have hS0 : StackAt 0 (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) :=
          hA.guard (by have := hA.1; lia)
        show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8#64)
        rwa [show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      case hend => exact fun _ _ _ h _ => h.elim
      case hret =>
        intro s3 hres3
        simp only [keyInC] at hres3
        xrun hk
        ·
          have hz3 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
          have hkf : x.a.ns.keys.contains x.a.key = false := by
            rw [← array_contains]
            cases hcc : x.a.ns.keys.toList.reverse.contains x.a.key with
            | false => rfl
            | true =>
              exfalso
              have h1 : (if x.a.ns.keys.toList.reverse.contains x.a.key = true then (1#64 : BitVec 64)
                  else 0#64) = 1#64 := if_pos (by rw [hcc])
              rw [h1] at hres3
              have h2 : s3.regs.rax.toBitVec = 1#64 := hres3
              rw [h2] at hz3
              exact absurd hz3 (by decide)
          xcut (.new σ2 x2 φ2 rt2 s.regs.rsi.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec
            s.regs.r9.toBitVec)
          · exact ⟨⟨by rw [hrt], by rw [hrt], hdi, hr8, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩,
              ⟨hsi, hdx, hcx, hr9⟩, hnewok (by rw [hkf, Bool.and_false]), hfix⟩
          · refine SepProp.Satisfies.mono (SepProp.entails_trans ?_
              (newMem_fold T nd x t ra R x2 φ2 rt2 _ _ _ _ (kh := kh) (ah := ah) (nh := nh) hnn)) hm
            simp only [NewFrame, Spare, nkSig, keyInC, hdi, hrt, hsaved.1, hsaved.2.1, hsaved.2.2.1,
            hsaved.2.2.2.1]
            rw [← area_join80 h80]
            xent
        have hz3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
        have hkt : x.a.ns.keys.contains x.a.key = true := by
          rw [← array_contains]
          cases hcc : x.a.ns.keys.toList.reverse.contains x.a.key with
          | true => rfl
          | false =>
            exfalso
            have h1 : (if x.a.ns.keys.toList.reverse.contains x.a.key = true then (1#64 : BitVec 64)
                else 0#64) = 0#64 := if_neg (by simp [hcc])
            rw [h1] at hres3
            have h2 : s3.regs.rax.toBitVec = 0#64 := hres3
            rw [h2] at hz3
            exact absurd hz3 (by decide)
        xcut (.ret (NestFieldKind.nested (x.a.kb != 0), x.a.ns) σ2 x2 φ2 rt2)
        · refine ⟨⟨by rw [hrt], by rw [hrt], ?_, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept⟩,
            hretok (by rw [hv2, hkt]; rfl), hfix⟩
          rcases Nat.eq_zero_or_pos x.a.kb with hk0 | hk0
          · have h0 : s.regs.rcx.toBitVec = 0#64 := by rw [hk0] at hcx; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            simp only [h0, hk0]
            decide
          · have hne : s.regs.rcx.toBitVec.toNat ≠ 0 := by lia
            have h0 : (s.regs.rcx.toBitVec == 0#64) = false := by
              cases hb : s.regs.rcx.toBitVec == 0#64 with
              | false => rfl
              | true =>
                exfalso
                have he : s.regs.rcx.toBitVec = 0#64 := eq_of_beq hb
                rw [he] at hne
                exact hne (by decide)
            have hk1 : (x.a.kb != 0) = true := by
              cases hkk : x.a.kb with
              | zero => exact absurd hkk (by lia)
              | succ m => rfl
            simp only [h0, hk1]
            decide
        ·
          refine SepProp.Satisfies.drop_left (SepProp.Satisfies.mono (SepProp.entails_trans ?_
            (retMem_cached T nd x t ra R (NestFieldKind.nested (x.a.kb != 0), x.a.ns) x2 φ2 rt2
              (kh := kh) (ah := ah) (nh := nh) (nn := nn)
              (w0 := s.regs.rsi.toBitVec) (w1 := s.regs.rdx.toBitVec) (w2 := s.regs.rcx.toBitVec)
              (w3 := s.regs.r9.toBitVec) hnn (hfix.warg.2.mono hrt2)
              (KeyRO x.a.K x.a.key))) hm)
          simp only [NewFrame, nkSig, keyInC, hdi, hrt, hsaved.1, hsaved.2.1, hsaved.2.2.1,
            hsaved.2.2.2.1]
          rw [← area_join80 h80]
          xent

end ConLecheX86.F2.Prove.F11.Nest.ContKey
