import ConLecheX86.Compose.Bridge.B14
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_append)

namespace ConLecheX86.F2.Compose.Bridge.B14
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.B14

/-! ## A read-only word list as its u32 halves -/

/-! ## The counted list's words and its u32 cells -/

variable [XHost]

/-! ## The bridge -/

/-- **The bridge for a from-form that asks the names to decode**: `allLPK_of_core`
with `(σ.store.decNs (lpsf x)).isSome` the last conjunct of the from-form's `regs`, passed
through from `allLPK`'s own last conjunct. -/
theorem allLPK_of_coreN {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {entry : Int64} {γ : Type}
    (Lf : γ → BitVec 64) (lpsf : γ → List Handle) (ef : γ → Handle) (mk : LpsE → γ)
    (hL : ∀ y, Lf (mk y) = y.L) (hlps : ∀ y, lpsf (mk y) = y.lps) (he : ∀ y, ef (mk y) = y.e)
    (h : (rmC T.V
        { regs := fun σ x t => t.regs.rdi.toBitVec = Lf x ∧ t.regs.rsi.toBitVec.toNat = ef x ∧
            LiveE σ.store (ef x) ∧ (σ.store.decNs (lpsf x)).isSome,
          res := resB, xcells := fun x => LpsRO (Lf x) (lpsf x), need := nd }
        (fun x _ _ => @ConLecheX86.Model.Ind.allLevelParamsDefined RState T.I (lpsf x) (ef x)) fuelTop).Meets d
          entry) :
    (allLPK T nd).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive, ⟨lw, hin, hl⟩, hdn⟩, hrep, hφ1, hφ2, hslack, hneed⟩ := hargs
  obtain ⟨hka, hroacc, harea⟩ := hacc
  have hrd := lps_rdok hroacc hin hl
  refine ⟨{ y with a := mk y.a }, ROCells y.a.R ∗ lpsRest y.a.L y.a.lps lw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ ROCells y.a.R ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ LpsRO (Lf (mk y.a)) (lpsf (mk y.a)) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ (ROCells y.a.R ∗ lpsRest y.a.L y.a.lps lw)
    rw [hL, hlps]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (chunks_take hin hl hrd)))) ?_
    xent
  ·
    refine ⟨h14, h15, ⟨?_, ?_, ?_, ?_⟩, hrep, hφ1, hφ2, hslack, hneed⟩
    · show t.noMem.regs.rdi.toBitVec = Lf (mk y.a)
      rw [hL]; exact hrdi
    · show t.noMem.regs.rsi.toBitVec.toNat = ef (mk y.a)
      rw [he]; exact hrsi
    · show LiveE y.σ.store (ef (mk y.a))
      rw [he]; exact hlive
    · show (y.σ.store.decNs (lpsf (mk y.a))).isSome
      rw [hlps]; exact hdn
  ·
    exact ⟨hka, trivial, harea⟩
  ·
    intro s
    show (∃∗ v : Bool, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜@ConLecheX86.Model.Ind.allLevelParamsDefined RState T.I (lpsf (mk y.a)) (ef (mk y.a)) y.σ = .ok (v, σ') ∧ resB v σ' s ∧
          KRep T.V y.fe x' σ' ∧ KGeom T.V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ LpsRO (Lf (mk y.a)) (lpsf (mk y.a)) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗
        (ROCells y.a.R ∗ lpsRest y.a.L y.a.lps lw) ⊢
      (∃∗ v : Bool, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat,
        ⌜@ConLecheX86.Model.Ind.allLevelParamsDefined RState T.I y.a.lps y.a.e y.σ = .ok (v, σ') ∧ resB v σ' s ∧
          KRep T.V y.fe x' σ' ∧ KGeom T.V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (KCells T.V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ ROCells y.a.R ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)))
    rw [hL, hlps, he]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    rw [sepConj_assoc]
    refine pure_elim fun hp => entails_trans ?_ (pure_intro hp)
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (chunks_give hin hl))))
    xent
  ·
    intro _ _; trivial
  ·
    intro _ _ hend; exact hend

theorem allLPK_of_allLPDN {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd).Meets d entry) : (allLPK T nd).Meets d entry :=
  allLPK_of_coreN ConLecheX86.Prove.F9.Resolve.LpsArg.L ConLecheX86.Prove.F9.Resolve.LpsArg.lps
    ConLecheX86.Prove.F9.Resolve.LpsArg.e (fun y => ⟨y.L, y.lps, y.e⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) h

end ConLecheX86.F2.Compose.Bridge.B14
