import ConLecheX86.F2.Prove.F11.NestState.CtorNfCuts
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40 callEntry_regs_r14 callEntry_regs_rdi)

/-! ## Helpers -/

/-- The stack area of the entry `[lo, r)` is the frame's pieces (the FVMAP's 40 bytes, the unused slot, `closed`'s
slot, the four saved words) beside the area below the frame. -/
theorem frame88e {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 88#64) 40 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 88#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  have e88 : (r - 88#64).toNat = r.toNat - 88 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have s0 := memRegion_split (r - 88#64) 40 48 (by lia)
  have s1 := memRegion_split (r - 48#64) 8 40 (by lia)
  have s2 := memRegion_split (r - 40#64) 8 32 (by lia)
  have s3 := memRegion_split (r - 32#64) 8 24 (by lia)
  have s4 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s5 := memRegion_split (r - 16#64) 8 8 (by lia)
  have a0 : r - 88#64 + BitVec.ofNat 64 40 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4 s5
  rw [a0] at s0; rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [memRegion_split_below (n := 88) h, e88]
  show memRegion (r - 88#64) 88 ∗ _ = _
  rw [s0, s1, s2, s3, s4, s5]
  simp only [sepConj_assoc]

/-- The FRAME's 11 words as cells. -/
theorem words11 (F : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 11) :
    (F ↦₆₄* fw) = ((F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗ ((F + 16#64) ↦₆₄ fw.getD 2 0#64) ∗
      ((F + 24#64) ↦₆₄ fw.getD 3 0#64) ∗ ((F + 32#64) ↦₆₄ fw.getD 4 0#64) ∗ ((F + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
      ((F + 48#64) ↦₆₄ fw.getD 6 0#64) ∗ ((F + 56#64) ↦₆₄ fw.getD 7 0#64) ∗ ((F + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
      ((F + 72#64) ↦₆₄ fw.getD 9 0#64) ∗ ((F + 80#64) ↦₆₄ fw.getD 10 0#64)) := by
  rcases fw with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | ⟨f8, _ | ⟨f9,
    _ | ⟨f10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h <;> lia))
  simp [BitVec.add_assoc]

/-- The NFS cell's bytes: the header's pieces as the text writes them, the ds list, the padding. -/
theorem cell_split (a : BitVec 64) (n : Nat) (h : round8 (40 + 4 * n) ≤ 2 ^ 64) :
    memRegion a (round8 (40 + 4 * n)) = memRegion a 8 ∗ (memRegion (a + 8#64) 4 ∗ (memRegion (a + 12#64) 4 ∗
      (memRegion (a + 16#64) 8 ∗ (memRegion (a + 24#64) 8 ∗ (memRegion (a + 32#64) 8 ∗
      (memRegion (a + 40#64) (4 * n) ∗
        memRegion (a + BitVec.ofNat 64 (40 + 4 * n)) (round8 (40 + 4 * n) - (40 + 4 * n)))))))) := by
  have hr := le_round8 (40 + 4 * n)
  have e1 : memRegion a (round8 (40 + 4 * n)) = memRegion a ((40 + 4 * n) + (round8 (40 + 4 * n) - (40 + 4 * n))) := by
    congr 1; lia
  rw [e1, memRegion_split a _ _ (by lia)]
  have s1 := memRegion_split a 8 (32 + 4 * n) (by lia)
  have s2 := memRegion_split (a + 8#64) 4 (28 + 4 * n) (by lia)
  have s3 := memRegion_split (a + 12#64) 4 (24 + 4 * n) (by lia)
  have s4 := memRegion_split (a + 16#64) 8 (16 + 4 * n) (by lia)
  have s5 := memRegion_split (a + 24#64) 8 (8 + 4 * n) (by lia)
  have s6 := memRegion_split (a + 32#64) 8 (4 * n) (by lia)
  have a2 : a + 8#64 + BitVec.ofNat 64 4 = a + 12#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 12#64 + BitVec.ofNat 64 4 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6
  rw [show 40 + 4 * n = 8 + (32 + 4 * n) by lia, s1, show 32 + 4 * n = 4 + (28 + 4 * n) by lia, s2,
    show 28 + 4 * n = 4 + (24 + 4 * n) by lia, s3, show 24 + 4 * n = 8 + (16 + 4 * n) by lia, s4,
    show 16 + 4 * n = 8 + (8 + 4 * n) by lia, s5, show 8 + 4 * n = 8 + 4 * n by rfl, s6]
  simp only [sepConj_assoc]

/-- Every part of an assertion but the caller's frame goes into `anyHeap`. -/
theorem sat_any {P R : SepProp} {m : DataMem} (h : m ⊨ P ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (sepConj_mono (entails_anyHeap P) (Entails.refl R)) h

theorem ibList_nil' [XHost] (a : BitVec 64) : IbList a [] = emp := rfl

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : DataMem} (a : α) (h : m ⊨ P a) : m ⊨ ∃∗ y, P y :=
  SepProp.Satisfies.mono (Entails.sepExists_intro a) h

theorem sat_pure {φ : Prop} {P : SepProp} {m : DataMem} (hφ : φ) (h : m ⊨ P) : m ⊨ ⌜φ⌝ ∗ P :=
  SepProp.Satisfies.mono (pure_intro hφ) h

/-- An entailment on the goal's assertion. -/
theorem entry_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem roPlain_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem roPlain_hs [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roPlain_lps [XHost] (L : BitVec 64) (l : List Handle) : ROPlain (LpsRO L l) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_w32 _ _)

theorem roPlain_nctx [XHost] (C : BitVec 64) (ctx : NestCtx) (nh : List Handle) : ROPlain (NctxFix C ctx nh) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((roPlain_hs _ _).sepConj ((roPlain_lps _ _).sepConj ((roPlain_hs _ _).sepConj ((roPlain_hs _ _).sepConj
      ((roPlain_hs _ _).sepConj (roPlain_hs _ _)))))))

theorem roPlain_holes [XHost] : ∀ (H : BitVec 64) (prog : List NestHole), ROPlain (Nest.HolesNRO H prog)
  | _, [] => by simp only [Nest.HolesNRO]; exact ROPlain.emp
  | H, _ :: hs => by
    simp only [Nest.HolesNRO]
    exact (ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      (roPlain_hs _ _))).sepConj (roPlain_holes (H + 32#64) hs)

/-- The NCTX's fixed words give the replace walk's view of it, the rest dropped. -/
theorem nctx_weaken [XHost] (C : BitVec 64) (ctx : NestCtx) (nh : List Handle) :
    NctxFix C ctx nh ⊢ Rfv.NctxRO C ctx ∗ anyHeap := by
  unfold NctxFix Rfv.NctxRO
  refine Entails.sepExists_elim fun cw => Entails.pure_left fun ⟨h1, h2, h3, h4, _, _, _, _, _, h10, _, _, h13⟩ => ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right cw ?_
  rw [sepConj_assoc]
  refine Entails.pure_right ⟨h1, h2, h3, h4, h10, h13⟩ ?_
  rw [sepConj_left_comm (LpsRO _ _) (HsRO _ ctx.params), ← sepConj_assoc (HsRO _ ctx.names), ← sepConj_assoc]
  exact sepConj_mono (Entails.refl _) (entails_anyHeap _)

theorem nctx_copy [XHost] (C : BitVec 64) (ctx : NestCtx) (nh : List Handle) :
    NctxFix C ctx nh ⊢ NctxFix C ctx nh ∗ (Rfv.NctxRO C ctx ∗ anyHeap) :=
  Entails.trans (Lend.dup (roPlain_nctx C ctx nh)) (sepConj_mono (Entails.refl _) (nctx_weaken C ctx nh))

theorem holes_copy [XHost] (H : BitVec 64) (prog : List NestHole) :
    Nest.HolesNRO H prog ⊢ Nest.HolesNRO H prog ∗ Rfv.HolesRO H prog :=
  Entails.trans (Lend.dup (roPlain_holes H prog)) (sepConj_mono (Entails.refl _) (Nest.HolesNRO.weaken H prog))

variable (T : TierI) [XHost]

omit [XHost] in
theorem pre_eq [XHost] (nd : Nat) (x : IArgs T NfA) (t : MachineData) :
    (ctorNfC T nd).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ ((FrameCells x.a.F x.a.C x.a.P x.a.fr ∗ NctxFix x.a.C x.a.ctx x.a.nh ∗
        ProgRO x.a.P x.a.prog) ∗ NsCells x.a.C x.a.ns) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
