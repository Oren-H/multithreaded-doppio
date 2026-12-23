import ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun
import ConLecheX86.Prove.F11.ExtKeep.ClassWalk
import ConLecheX86.F2.Prove.F11.ExtKeep.ClassWalk
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.F2.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.ClassLive259
import ConLecheX86.Prove.F11.SlotLive259
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Replace
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.NestWalk
namespace ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun
open_if_ns ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.ExtKeep

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.F2.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open ConLecheX86.Prove.F11.ExtKeep.Shared
open ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk (dkx_allM)
open ConLecheX86.Prove.F11.ExtKeep.NestWalk
open ConLecheX86.Prove.F11.ExtKeep.NestAnchRead (liveE_ext)
open ConLecheX86.F2.Prove.F11.ExtKeep.NestAnchRead (internX_node)
open ConLecheX86.F2.Prove.F11.ExtKeep.ClassWalk (dkx_classRead dkx_classKeyCanon dkx_classKeyOf dkx_classMajors dkx_checkBlockClasses dkx_targetMajorOf dkx_targetMajorPins)
open ConLecheX86.Prove.F11.ClassLive259 (SpineRev viewE_of_node_w259 viewE_ext_w259 targetMajorOf_tmLiveG_shallow_w259)
open ConLecheX86.Prove.F11.SlotLive259 (classRead_slotLive_w259)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (emptyLaw_w90)
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## 1. The two anchors of one class key, without well-formedness -/

theorem internConstX_view {n us h : Handle} {σ σ' : RState} (hok : StOK σ.store)
    (hrun : (@internEF2 RState T.I (.const n us)) σ = .ok (h, σ')) :
    ExtTop σ.store σ'.store ∧ σ'.store.viewE? h = some (.const n us) := by
  obtain ⟨hx, hn⟩ := internX_node T hok hrun
  exact ⟨hx, viewE_of_node_w259 hn⟩

/-- **The spine anchor at `StOK`**: an accepting `mkAppN f args` answers a handle that is, as nodes, `f`
applied to `args`. By induction on the arguments; each step interns one application node. -/
theorem mkAppN_spineX : ∀ (as : List Handle) (f : Handle) {σ σ' : RState} {r : Handle},
    StOK σ.store → (@mkAppNF2 RState T.I f as) σ = .ok (r, σ') →
    ExtTop σ.store σ'.store ∧ SpineRev σ'.store f as.reverse r := by
  intro as
  induction as with
  | nil =>
    intro f σ σ' r hok hrun
    (first | rw [@mkAppNF2.eq_1 RState T.I] at hrun | rw [@mkAppNF2.eq_2 RState T.I] at hrun | rw [@mkAppNF2.eq_3 RState T.I] at hrun | rw [@mkAppNF2.eq_4 RState T.I] at hrun | rw [@mkAppNF2.eq_5 RState T.I] at hrun | rw [@mkAppNF2.eq_6 RState T.I] at hrun | rw [mkAppNF2] at hrun)
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok hrun
    exact ⟨ExtTop.refl _, rfl⟩
  | cons a as ih =>
    intro f σ σ' r hok hrun
    (first | rw [@mkAppNF2.eq_1 RState T.I] at hrun | rw [@mkAppNF2.eq_2 RState T.I] at hrun | rw [@mkAppNF2.eq_3 RState T.I] at hrun | rw [@mkAppNF2.eq_4 RState T.I] at hrun | rw [@mkAppNF2.eq_5 RState T.I] at hrun | rw [@mkAppNF2.eq_6 RState T.I] at hrun | rw [mkAppNF2] at hrun)
    obtain ⟨g, σ1, h1, h2⟩ := dkA_bind_ok hrun
    obtain ⟨hx1, hn1⟩ := internX_node T hok h1
    have hg1 := viewE_of_node_w259 hn1
    obtain ⟨hx2, hsp⟩ := ih g (hx1.stOK hok) h2
    obtain ⟨hok2, hext2⟩ := hx2 (hx1.stOK hok)
    refine ⟨hx1.trans hx2, ?_⟩
    rw [List.reverse_cons]
    exact SpineRev.snoc (viewE_ext_w259 hext2 hg1) hsp

/-- **Both anchors of one class key**, as `classMajors` makes them: the
head constant interned, then applied to the key's parameters. This is exactly the pair
`targetMajorOf_tmLiveG_shallow_w259` asks for, at the call's own entry state, with no well-formedness
anywhere. -/
theorem classKey_anchorsX {ind lvls hd mty : Handle} {ds : List Handle} {σ σ₁ σ₂ : RState}
    (hok : StOK σ.store)
    (h1 : (@internEF2 RState T.I (.const ind lvls)) σ = .ok (hd, σ₁))
    (h2 : (@mkAppNF2 RState T.I hd ds) σ₁ = .ok (mty, σ₂)) :
    ExtTop σ.store σ₂.store ∧ σ₂.store.viewE? hd = some (.const ind lvls)
      ∧ SpineRev σ₂.store hd ds.reverse mty := by
  obtain ⟨hx1, hv1⟩ := internConstX_view T hok h1
  obtain ⟨hx2, hsp⟩ := mkAppN_spineX T ds hd (hx1.stOK hok) h2
  obtain ⟨hok2, hext2⟩ := hx2 (hx1.stOK hok)
  exact ⟨hx1.trans hx2, viewE_ext_w259 hext2 hv1, hsp⟩

/-! ## 2. The canonical key's parameters are live, from the pass's own closedness test -/

/-- **`bvarB` views its argument first**: it reads the store and fails with
`failDanglingE` when the handle holds no expression node. So an accepting run proves the argument live at the
store it starts from, with no other hypothesis. -/
theorem bvarB_live {fuel : Nat} {e : Handle} {σ σ' : RState} {r : Nat}
    (hrun : (@bvarB RState T.I fuel e) σ = .ok (r, σ')) : LiveE σ.store e := by
  unfold bvarB at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := DKA.dkA_getStore_ok T h1
  rw [e1] at h2
  unfold LiveE
  cases hv : σ.store.viewE? e with
  | none =>
    first
      | (simp only [hv] at h2)
      | skip
    exact nomatch h2
  | some v => simp [hv]

theorem classKeyOf_live (hT : KeepsExtTop T) (nP : Nat) (params : List Handle) {k k2 : ClassKey}
    {σ σ' : RState} (hok : StOK σ.store) (hnm : Leaf.LiveNm σ.store k.ind)
    (hls : (σ.store.decodeLs k.lvls).isSome)
    (hrun : (@classKeyOfF2 RState T.I nP params k) σ = .ok (k2, σ')) :
    KeyLive σ'.store k2 := by
  unfold classKeyOfF2 at hrun
  obtain ⟨kc, σ1, h1, h2⟩ := dkA_bind_ok hrun
  have hx1 := dkx_classKeyCanon T params k _ _ _ h1
  obtain ⟨hok1, hext1⟩ := hx1 hok
  have hkc : kc.ind = k.ind ∧ kc.lvls = k.lvls := by
    unfold classKeyCanonF2 at h1
    obtain ⟨ds, σa, ha, hb⟩ := dkA_bind_ok h1
    obtain ⟨hb1, hb2⟩ := dkA_pure_ok hb
    rw [hb1]
    exact ⟨rfl, rfl⟩
  obtain ⟨c, σ2, h2a, h2b⟩ := dkA_bind_ok h2
  cases c with
  | false =>
    exfalso
    first
      | (dsimp only at h2b)
      | skip
    obtain ⟨u, σ3, hu, -⟩ := dkA_bind_ok h2b
    exact nomatch hu
  | true =>
    have hx2 := dkx_allM (fun x => by dkY) kc.ds _ _ _ h2a
    obtain ⟨hok2, hext2⟩ := hx2 hok1
    have hdsl : ∀ x ∈ kc.ds, LiveE σ2.store x := by
      refine allM_live_of_view ?hf ?hd kc.ds hok1 h2a rfl
      case hf =>
        intro x σa σb b hx
        obtain ⟨v, σc, hb1, -⟩ := dkA_bind_ok hx
        exact bvarB_live T hb1
      case hd => intro x; dkY
    have h2c : (Pure.pure kc : AM RState ClassKey) σ2 = .ok (k2, σ') := by simpa using h2b
    obtain ⟨e4, e5⟩ := dkA_pure_ok h2c
    rw [e4, e5]
    refine ⟨?_, ?_, hdsl⟩
    · rw [hkc.1]; exact Dgen.gm_LiveNm_ext (hext1.trans hext2) hnm
    · rw [hkc.2]; exact Dgen.gm_decodeLs_ext (hext1.trans hext2) hls

/-- **Every key the pass makes checkable is live**, by induction on the key list. -/
theorem classKeyOf_mapM_live (hT : KeepsExtTop T) (nP : Nat) (params : List Handle) :
    ∀ (ks : List ClassKey) {σ σ' : RState} {keys : List ClassKey}, StOK σ.store →
      (∀ k ∈ ks, Leaf.LiveNm σ.store k.ind ∧ (σ.store.decodeLs k.lvls).isSome) →
      (ks.mapM (@classKeyOfF2 RState T.I nP params)) σ = .ok (keys, σ') →
      ∀ k ∈ keys, KeyLive σ'.store k := by
  intro ks
  induction ks with
  | nil =>
    intro σ σ' keys hok hks hrun
    rw [List.mapM_nil] at hrun
    obtain ⟨e1, e2⟩ := dkA_pure_ok hrun
    rw [e1]
    exact fun k hk => absurd hk List.not_mem_nil
  | cons a ks ih =>
    intro σ σ' keys hok hks hrun
    rw [List.mapM_cons] at hrun
    obtain ⟨k2, σ1, h1, hr1⟩ := dkA_bind_ok hrun
    obtain ⟨ks2, σ2, h2, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨e1, e2⟩ := dkA_pure_ok hr2
    have ha := hks a List.mem_cons_self
    have hk2 := classKeyOf_live T hT nP params hok ha.1 ha.2 h1
    have hx1 := dkx_classKeyOf T nP params a _ _ _ h1
    obtain ⟨hok1, hext1⟩ := hx1 hok
    have hx2 := dkx_mapM (fun x => dkx_classKeyOf T nP params x) ks _ _ _ h2
    obtain ⟨hok2, hext2⟩ := hx2 hok1
    have htail : ∀ k ∈ ks2, KeyLive σ2.store k := by
      refine ih hok1 (fun k hk => ?_) h2
      exact ⟨Dgen.gm_LiveNm_ext hext1 (hks k (List.mem_cons_of_mem _ hk)).1,
        Dgen.gm_decodeLs_ext hext1 (hks k (List.mem_cons_of_mem _ hk)).2⟩
    rw [e1, e2]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact KeyLive.ext hext2 hk2
    · exact htail k hk

/-! ## 3. The loop: every resolved class is `TmLiveG` at the loop's exit -/

/-! ## 4. The pass -/

end ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun
