import ConLecheX86Text.Version14
import ConLecheX86.Compose.Views
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenChunkMk
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.MkLListLemmas
import AsmRead
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.BinLemmas
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.CalleesC
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ReduceProjC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.M3c.Defeq
import Kraken.X64.Parser
import ConLecheX86.Prove.F7.IotaBCallees
import ConLecheX86.Prove.F7.DefeqIface
import ConLecheX86.Prove.F7.DefeqArms
import ConLecheX86.Prove.F7.Binders
import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86Text.Checker2
import ConLecheX86.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F7.G7aEtaSpec
import ConLecheX86.Prove.F7.PropPwLsubSpec
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F11.ClassOfMotiveVar
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F11.DmatchSpec
import ConLecheX86.Prove.F11.DpinsSpec
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.Tbl.Contracts
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.G4T.MSpec
import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.G4.P5Spec
import ConLecheX86.Prove.F11.G4.P6Spec
import ConLecheX86.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11Tbl1
import ConLecheX86Text.F11G4T1
import ConLecheX86Text.IbTpd1
import ConLecheX86.Prove.F11.Blk.IndDeclForms
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.Prove.F11.StreamRecsCheckCode
import ConLecheX86.Prove.F11.StreamRulesShape
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.G2.BoundE
import ConLecheX86.Prove.F11.G2.IdxSortsE
import ConLecheX86.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Compose.Bridge.MakerKnot
import ConLecheX86.Compose.Bridge.KWofRm
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.HasLooseBVarModel
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Compose.Bridge.FreshT
import ConLecheX86.Compose.Bridge.WTg
import ConLecheX86.Compose.Bridge.DeclT
import ConLecheX86.Prove.F11.DabsArms
import ConLecheX86.Prove.F11.DabsSlot
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F11.DabsTac
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkProjHdr
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Compose.Bridge.LbvViewOf
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.F11Edges.Part271

variable [XHost]

/-- **`rmC_reindex` with the knot's `KRep` passed to the registers' obligation**. -/
theorem rmC_reindex_rep {V : ConLecheX86.F2.Prove.F7.KView} {α α' β : Type} (sig : KSig α β) (sig' : KSig α' β)
    (m : α → EnvV → Bool → RM β) (m' : α' → EnvV → Bool → RM β) {n d : Nat} {l : Int64} (f : α' → α)
    (hregs : ∀ σ fe x0 x t, ConLecheX86.F2.Prove.F7.KRep V fe x0 σ → sig'.regs σ x t → sig.regs σ (f x) t)
    (hres : ∀ v σ s, sig.res v σ s → sig'.res v σ s)
    (hxcells : ∀ x, sig'.xcells x = sig.xcells (f x))
    (hxacc : ∀ x, sig'.xacc x → sig.xacc (f x))
    (hneed : sig.need ≤ sig'.need)
    (hm : ∀ x fe e, m' x fe e = m (f x) fe e)
    (h : (ConLecheX86.F2.Prove.F7.rmC V sig m n).Meets d l) :
    (ConLecheX86.F2.Prove.F7.rmC V sig' m' n).Meets d l := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hregs', hrep, hn, htop, hslack, hneed'⟩ := hargs
  obtain ⟨hkacc, hxacc', hsa⟩ := hacc
  refine ⟨{ y with a := f y.a }, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig'.xcells y.a ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ _
    rw [hxcells]
    simp only [SepProp.sepConj_emp]
    exact entails_refl _
  · exact ⟨h14, h15, hregs _ _ _ _ _ hrep hregs', hrep, hn, htop, hslack, Nat.le_trans
      (Nat.add_le_add_left hneed _) hneed'⟩
  · exact ⟨hkacc, hxacc _ hxacc', hsa⟩
  · intro s
    show (∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : ConLecheX86.F2.Prove.F7.KImg V, ∃∗ φ' : Nat,
        ⌜m (f y.a) y.fe y.e y.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ ConLecheX86.F2.Prove.F7.KRep V y.fe x' σ' ∧
          ConLecheX86.F2.Prove.F7.KGeom V y.x x' ∧ y.σ.store.Ext σ'.store ∧ φ' ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img⌝ ∗
        (ConLecheX86.F2.Prove.F7.KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ sig.xcells (f y.a) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat))) ∗ emp ⊢ _
    rw [SepProp.sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine pure_elim fun ⟨hrun, hr, hk', hg', hext, hφ', hext_pk⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    rw [hxcells]
    exact SepProp.pure_intro ⟨by rw [hm]; exact hrun, hres _ _ _ hr, hk', hg', hext, hφ', hext_pk⟩
  · intro _ _; trivial
  · intro _ _ he; exact he

/-- **`hlbInK` from `hlbInKV`**: the two `rmC` terms differ only in the argument record
(F11's `HlbArgs`, whose registers ask `LiveE`, against F5's `HLB`, whose registers ask `decodeE … isSome`). -/
theorem hlbInK_of_hlbInKV (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) {l : Int64}
    (h : (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV T.V nd).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.hlbInK T nd).Meets 0 l := by
  unfold ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV at h
  unfold ConLecheX86.F2.Prove.F11.hlbInK
  refine rmC_reindex_rep _ _ _ _ (fun x : ConLecheX86.Prove.F11.HlbArgs => (⟨x.d, x.w, x.e⟩ :
    ConLecheX86.F2.Prove.F5.HasLooseBVar.HLB)) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro σ fe x0 x t hrep hr
    obtain ⟨hd, hw, he, hlive⟩ := hr
    refine ⟨hd, hw, he, ?_⟩
    have hlive' : (σ.store.viewE? x.e).isSome := hlive
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive'
    exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv
  · intro _ _ _ hs
    exact hs
  · intro _
    rfl
  · intro _ hx
    exact hx
  · exact Nat.le_refl _
  · intro _ _ _
    rfl

/-- **EDGE CLOSED: `ib_target_params_defeq` → `has_loose_bvar_in`**. -/
theorem edge_ib_target_params_defeq__has_loose_bvar_in
    (f_has_loose_bvar_in : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k →
      ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (T : ConLecheX86.F2.Prove.F11.TierI) {k_hl : Nat}
    (p_has_loose_bvar : XInfixAt ConLecheX86.Text.F2.fn.has_loose_bvar k_hl) (nh : Nat)
    (Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V) :
    (ConLecheX86.F2.Prove.F11.hlbInK T nh).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") :=
  hlbInK_of_hlbInKV T nh
    (ConLecheX86.F2.Prove.F5.HasLooseBVar.hlbInKV_of_readC Lb (f_has_loose_bvar_in p_has_loose_bvar))

end ConLecheX86.F2.Compose.F11Edges.Part271
