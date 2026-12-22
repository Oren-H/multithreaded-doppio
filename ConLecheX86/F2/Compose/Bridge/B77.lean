import ConLecheX86.F2.Compose.Bridge.B24
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.Compose.Bridge.B22
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.Extra
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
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
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B77
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.Compose.Bridge.B22 (numArgsS_eq)
open ConLecheX86.F2.Prove.F11.G2 (spineFillG)
open ConLecheX86.Prove.F11.Leaf (u32s)

variable [XHost]

/-- **B77: `spine_fill` in the F11 form `G4.spineFillIC` from the G2 form**: wherever the code at `f` meets
`spineFillG T nd` with reservation `d`, it meets `G4.spineFillIC T nd` there, at every tier `T` and need `nd`. -/
theorem spineFillIC_of_spineFillG {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {f : Int64}
    (h : (spineFillG T nd).Meets d f) : (G4.spineFillIC T nd).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hrdi, hrsi, hrdx, hlive, hnum, hfit⟩, hrep, htop, hslack, hneed, hroom⟩, -⟩ := hargs
  obtain ⟨hkacc, -, hwr, hsa⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hl : LiveX y.σ.store y.a.e := hlive
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hlive
  have hwf' : (@IndCtx.store RState T.I y.σ).WF := by rw [T.store_eq]; exact hwf
  have hl' : LiveX (@IndCtx.store RState T.I y.σ) y.a.e := by rw [T.store_eq]; exact hl
  have hrun := @getAppArgs_run RState T.I y.σ hwf' coreWalkFuel y.a.e hl' (lt_fuel h32)
  rw [T.store_eq] at hrun
  have hk : y.a.k = (appArgsP y.σ.store y.a.e).length := by
    have := numArgsS_eq hwf y.a.e 0 hl
    rw [Nat.zero_add] at this
    exact Option.some.inj (hnum.symm.trans this)
  refine ⟨ConLecheX86.F2.Prove.F11.IArgs.k (T := T) y (⟨y.a.e, y.a.buf, appArgsP y.σ.store y.a.e⟩ : G2.SfA), IbRoom y.S y.rb y.rt y.rl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show _ ∗ _ ∗ _ ∗ (_ ∗ memRegion y.a.buf (4 * y.a.k)) ∗ _ ⊢ _
    rw [hk]
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (emp ∗ memRegion y.a.buf (4 * (appArgsP y.σ.store y.a.e).length)) ∗ memRegion y.lo _ ⊢
      ((KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ emp ∗ memRegion y.lo _) ∗
        memRegion y.a.buf (4 * (appArgsP y.σ.store y.a.e).length)) ∗ IbRoom y.S y.rb y.rt y.rl
    simp only [SepProp.sepConj_emp, SepProp.emp_sepConj, SepProp.sepConj_assoc]
    exact Entails.of_eq (by ac_rfl)
  ·
    have hrdx' : t.noMem.regs.rdx.toBitVec.toNat = (appArgsP y.σ.store y.a.e).length := by rw [← hk]; exact hrdx
    have hfit' : y.a.buf.toNat + 4 * (appArgsP y.σ.store y.a.e).length ≤ 2 ^ 64 := by rw [← hk]; exact hfit
    exact ⟨h14, h15, ⟨hrdi, hrsi, hrdx', hlive, hrun, hfit'⟩, hrep, htop, htop, hslack, hneed⟩
  ·
    have hwr' : WrOK y.a.buf (4 * (appArgsP y.σ.store y.a.e).length) := by
      have hw : WrOK y.a.buf (4 * y.a.k) := hwr
      rw [← hk]; exact hw
    exact ⟨⟨hkacc, trivial, hsa⟩, hwr'⟩
  ·
    intro s
    show (∃∗ v, ∃∗ σ', ∃∗ x', ∃∗ φ', ⌜_⌝ ∗ ((_ ∗ _ ∗ _ ∗ _) ∗ _)) ∗ IbRoom y.S y.rb y.rt y.rl ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun v => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun σ' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun x' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun φ' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun hp => ?_
    obtain ⟨hm, -, hk', hg', hext, hφ', hext_pk⟩ := hp
    have hσ : σ' = y.σ := by
      injection hm with h1
      exact (Prod.mk.inj h1).2.symm
    subst hσ
    refine Entails.sepExists_right (appArgsP y.σ.store y.a.e) (Entails.sepExists_right y.σ
      (Entails.sepExists_right x' (Entails.sepExists_right φ' (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro
      ⟨hrun, trivial, hk', ConLecheX86.F2.Prove.F11.IGeom.of_kgeom (T := T) hg', ConLecheX86.F2.Prove.F7.KAcc.of_geom hkacc hg', hext, hφ', hext_pk, Nat.le_refl _, hroom⟩)
    show ((KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗ emp ∗ memRegion y.lo _) ∗
        IbList y.a.buf (u32s (appArgsP y.σ.store y.a.e))) ∗ IbRoom y.S y.rb y.rt y.rl ⊢
      KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' false ∗ IbRoom y.S y.rb y.rt y.rl ∗ emp ∗
        (⌜(appArgsP y.σ.store y.a.e).length = y.a.k⌝ ∗ (IbList y.a.buf (u32s (appArgsP y.σ.store y.a.e)) ∗
          memRegion y.rt (y.rt.toNat - y.rt.toNat))) ∗ memRegion y.lo _
    rw [pure_sepConj_of_true hk.symm, Nat.sub_self, memRegion_zero]
    simp only [SepProp.sepConj_emp, SepProp.emp_sepConj, SepProp.sepConj_assoc]
    exact Entails.of_eq (by ac_rfl)
  · intro _ _; trivial
  · intro _ _ he; exact he

theorem spine_fill_meetsIC {T : ConLecheX86.F2.Prove.F11.TierI} {nd k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.spine k) :
    (G4.spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill") :=
  spineFillIC_of_spineFillG (ConLecheX86.F2.Compose.Bridge.B24.spine_fill_meetsG hk)

end ConLecheX86.F2.Compose.Bridge.B77
