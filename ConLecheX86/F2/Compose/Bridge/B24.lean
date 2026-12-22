import ConLecheX86.Compose.Bridge.B24
import ConLecheX86.F2.Compose.Bridge.B22
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.CrestForms
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.SpineText2

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B24
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.Compose.Bridge.B24

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Compose.Bridge.B22 (numArgsS_eq)
open ConLecheX86.F2.Compose.Bridge.B22 (storeRestU kRestU kgeom_reflU pre_split post_join)
open ConLecheX86.F2.Prove.F11.G2 (spineFillG)
open ConLecheX86.Prove.F11.G2 (SfA)
open ConLecheX86.Prove.F11.Leaf (u32s)

/-! ## The model: M3a's argument list is the pure reading -/

variable [XHost]

/-! ## The form with the fit -/

def spineFillGF (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V SfA) :=
  ConLecheX86.F2.Prove.F11.rmCO T.V
    { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.e ∧ t.regs.rsi.toBitVec = x.buf ∧
               t.regs.rdx.toBitVec.toNat = x.args.length ∧ LiveE σ.store x.e ∧
               @getAppArgs RState T.I coreWalkFuel x.e σ = .ok (x.args, σ) ∧
               x.buf.toNat + 4 * x.args.length ≤ 2 ^ 64,
             res := fun _ _ _ => True, need := nd,
             inc := fun x => memRegion x.buf (4 * x.args.length),
             incAcc := fun x => WrOK x.buf (4 * x.args.length),
             outc := fun x _ _ => IbList x.buf (u32s x.args) }
    (fun _ _ _ => pure ()) fuelTop

/-! ## A refinement whose pre step reads the caller's memory -/

/-! ## The bridge -/

omit [XHost] in
/-- The cells besides the buffer: `KCells` with B22's split, then the frame. -/
theorem pre_shuffle {V : ConLecheX86.F2.Prove.F7.KView} {S B r15 : BitVec 64} (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (W Bf : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ W) ∗ Bf ⊢
      ((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ Bf) ∗ (storeRestU S x.img ∗ kRestU V S B x ∗ W) := by
  refine entails_trans (sepConj_mono_left (pre_split h15 x W)) ?_
  rw [sepConj_assoc, sepConj_comm (storeRestU S x.img ∗ kRestU V S B x ∗ W) Bf, ← sepConj_assoc]
  exact entails_refl _

omit [XHost] in
/-- The cells handed back: the arena words and the frame are `KCells`, the buffer beside them. -/
theorem post_shuffle {V : ConLecheX86.F2.Prove.F7.KView} {S B r15 : BitVec 64} (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (W Bf : SepProp) :
    ((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ Bf) ∗ (storeRestU S x.img ∗ kRestU V S B x ∗ W) ⊢
      (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ W) ∗ Bf := by
  rw [sepConj_assoc, sepConj_comm Bf, ← sepConj_assoc]
  exact sepConj_mono_left (post_join h15 x W)

theorem spineFillGF_of_spineFillC {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {e : Int64}
    (h : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets d e) : (spineFillGF T nd).Meets d e := by
  refine meets_refine_sat h ?_
  intro y t m R hargs hacc hm
  obtain ⟨_, h15, ⟨hrdi, hrsi, hrdx, hlive, hgs, hfit⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨⟨hka, -, -⟩, hwr⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hl : LiveX y.σ.store y.a.e := hlive
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hwf' : (@IndCtx.store RState T.I y.σ).WF := by rw [T.store_eq]; exact hwf
  have hl' : LiveX (@IndCtx.store RState T.I y.σ) y.a.e := by rw [T.store_eq]; exact hl
  have hrun := @getAppArgs_run RState T.I y.σ hwf' coreWalkFuel y.a.e hl' (lt_fuel h32)
  rw [T.store_eq] at hrun
  have eargs : y.a.args = appArgsP y.σ.store y.a.e := by
    have h2 := hgs.symm.trans hrun
    injection h2 with h3
    exact (Prod.mk.inj h3).1
  have hlen : y.a.args.length ≤ y.a.e := by rw [eargs]; exact appArgsP_length_le _ _
  have h4 : 4 * y.a.args.length ≤ 2 ^ 64 := by omega
  have hm1 : m ⊨ (ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ (KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗
        memRegion y.a.buf (4 * y.a.args.length) ∗ R := by
    rw [← sepConj_assoc]; exact hm
  rw [ConLecheX86.Prove.F11.Crest.memRegion_words32B _ _ h4, sepExists_sepConj, sepConj_sepExists] at hm1
  obtain ⟨bw, hm2⟩ := ConLecheX86.Prove.F11.Crest.sat_ex hm1
  refine ⟨⟨⟨y.σ.store, y.x.img, y.a.e⟩, y.a.buf, y.a.args.length, bw.1⟩,
    storeRestU y.S y.x.img ∗ kRestU T.V y.S y.B y.x ∗
      (KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [← sepConj_assoc] at hm2
    rw [← sepConj_assoc]
    exact SepProp.Satisfies.mono (sepConj_mono_left (pre_shuffle h15 y.x _ _)) hm2
  ·
    refine ⟨hrep.1, hlive, hrdi, hrsi, hrdx, ?_, bw.2, ?_⟩
    · have := numArgsS_eq hwf y.a.e 0 hl
      rw [Nat.zero_add, ← eargs] at this
      exact this
    · exact hfit
  ·
    refine ⟨?_, hwr⟩
    show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
    rw [h15]; exact RdOK.of_wr hka.1.2.1
  ·
    intro s _
    dsimp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2]
    rw [sepExists_sepConj]
    refine sepExists_elim fun as => ?_
    rw [sepConj_assoc]
    refine Entails.pure_left fun has => ?_
    have eas : as = y.a.args := by
      have := appArgsAccS_eq hwf y.a.e [] hl
      rw [has, List.append_nil, ← eargs] at this
      exact Option.some.inj this
    subst eas
    refine entails_trans (post_shuffle h15 y.x _ _) ?_
    exact Entails.sepExists_right () (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ (SepProp.pure_intro
        ⟨rfl, trivial, hrep, kgeom_reflU T.V y.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he.elim

theorem spine_fill_meetsGF {T : ConLecheX86.F2.Prove.F11.TierI} {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    (spineFillGF T nd).Meets 0 (Kraken.Labels.label! "spine_fill") :=
  spineFillGF_of_spineFillC (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hk)

theorem spineFillGF_eq (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) : spineFillGF T nd = spineFillG T nd := rfl

theorem spineFillG_of_spineFillC {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {e : Int64}
    (h : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets d e) : (spineFillG T nd).Meets d e :=
  spineFillGF_eq T nd ▸ spineFillGF_of_spineFillC h

theorem spine_fill_meetsG {T : ConLecheX86.F2.Prove.F11.TierI} {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill") :=
  spineFillGF_eq T nd ▸ spine_fill_meetsGF hk

end ConLecheX86.F2.Compose.Bridge.B24
