import ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun
import ConLecheX86.F2.Prove.F11.ClassLive259
import ConLecheX86.F2.Prove.F11.SlotLive259
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.F2.Gen.OpenIf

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
open ConLecheX86.F2.Prove.F11.ExtKeep.ClassWalk (dkx_classRead dkx_classKeyCanon dkx_classKeyOf dkx_classMajors dkx_targetMajorOf dkx_targetMajorPins)
open ConLeche (CheckMode)

open ConLecheX86.Prove.F11.ClassLive259 (SpineRev)
variable (T : TierI)

/-! ## 3. The loop: every resolved class is `TmLiveG` at the loop's exit -/

theorem classMajors_tmLiveG (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs : List Handle) :
    ∀ (keys : List ClassKey) {σ σ' : RState} {ms : List TargetMajor}, StOK σ.store →
      OvlDec σ.store fe → EnvDec σ.store fe → G2.ShapeLive σ.store p →
      (∀ h ∈ pfvs, LiveE σ.store h) → (∀ k ∈ keys, KeyLive σ.store k) →
      (@classMajorsF2 RState T.I mode fe p pfvs keys) σ = .ok (ms, σ') →
      ∀ M ∈ ms, Dgen.TmLiveG σ'.store M := by
  letI : IndCtx RState := T.I
  letI : IndLaw RState := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.emptyLaw_w90 T
  intro keys
  induction keys with
  | nil =>
    intro σ σ' ms hok hov hbd hsh hpf hks hrun
    (first | rw [@classMajorsF2.eq_1 RState T.I] at hrun | rw [@classMajorsF2.eq_2 RState T.I] at hrun | rw [@classMajorsF2.eq_3 RState T.I] at hrun | rw [@classMajorsF2.eq_4 RState T.I] at hrun)
    obtain ⟨e1, e2⟩ := dkA_pure_ok hrun
    rw [e1]
    exact fun M hM => absurd hM List.not_mem_nil
  | cons key keys ih =>
    intro σ σ' ms hok hov hbd hsh hpf hks hrun
    (first | rw [@classMajorsF2.eq_1 RState T.I] at hrun | rw [@classMajorsF2.eq_2 RState T.I] at hrun | rw [@classMajorsF2.eq_3 RState T.I] at hrun | rw [@classMajorsF2.eq_4 RState T.I] at hrun)
    obtain ⟨hd, σ1, h1, hr1⟩ := dkA_bind_ok hrun
    obtain ⟨mty, σ2, h2, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨m, σ3, h3, hr3⟩ := dkA_bind_ok hr2
    obtain ⟨u, σ4, h4, hr4⟩ := dkA_bind_ok hr3
    obtain ⟨ms2, σ5, h5, hr5⟩ := dkA_bind_ok hr4
    obtain ⟨e1, e2⟩ := dkA_pure_ok hr5
    have hkey := hks key List.mem_cons_self
    obtain ⟨hx12, hv, hsp⟩ := classKey_anchorsX T hok h1 h2
    obtain ⟨hok2, hext12⟩ := hx12 hok
    have hx23 := dkx_targetMajorOf T hT mode fe p pfvs pfvs mty _ _ _ h3
    obtain ⟨hok3, hext23⟩ := hx23 hok2
    have hx34 := dkx_targetMajorPins T hT mode fe p.nP m _ _ _ h4
    obtain ⟨hok4, hext34⟩ := hx34 hok3
    have hx45 := dkx_classMajors T hT mode fe p pfvs keys _ _ _ h5
    obtain ⟨hok5, hext45⟩ := hx45 hok4
    have hv' : (@IndCtx.store RState T.I σ2).viewE? hd = some (.const key.ind key.lvls) := by
      rw [T.store_eq]; exact hv
    have hsp' : SpineRev (@IndCtx.store RState T.I σ2) hd key.ds.reverse mty := by
      rw [T.store_eq]; exact hsp
    have hlive : Dgen.TmLiveG σ2.store m :=
      ConLecheX86.F2.Prove.F11.ClassLive259.targetMajorOf_tmLiveG_shallow_part259 (st := σ2.store) hv' hsp'
        (Dgen.gm_ShapeLive_ext hext12 hsh) (hov.of_ext hext12) (hbd.of_step hext12)
        (fun h hh => liveE_ext hext12 (hpf h hh)) (fun h hh => liveE_ext hext12 (hpf h hh))
        (fun d hd => liveE_ext hext12 (hkey.2.2 d hd))
        (Dgen.gm_LiveNm_ext hext12 hkey.1) (Dgen.gm_decodeLs_ext hext12 hkey.2.1) h3
    have hextall := hext12.trans (hext23.trans hext34)
    have htail : ∀ M ∈ ms2, Dgen.TmLiveG σ5.store M :=
      ih hok4 (hov.of_ext hextall) (hbd.of_step hextall)
        (Dgen.gm_ShapeLive_ext hextall hsh)
        (fun h hh => liveE_ext hextall (hpf h hh))
        (fun k hk => KeyLive.ext hextall (hks k (List.mem_cons_of_mem _ hk))) h5
    rw [e1, e2]
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact Dgen.gm_TmLiveG_ext (hext23.trans (hext34.trans hext45)) hlive
    · exact htail M hM

/-! ## 4. The pass -/

theorem checkBlockClasses_tmLiveG_part259 (hT : KeepsExtTop T) {mode : CheckMode} {fe : EnvV}
    {p : BlockShape} {params : List Handle} {σ σ' : RState} {rd : ClassRead}
    {ms : List TargetMajor}
    (hwf : σ.store.WF) (hctx : σ.store.ctx = []) (hov : OvlDec σ.store fe) (hbd : EnvDec σ.store fe)
    (hsh : G2.ShapeLive σ.store p) (hpa : ∀ h ∈ params, LiveE σ.store h)
    (hty : ∀ rc ∈ p.recs, LiveE σ.store rc.cvR.type)
    (hrun : (@checkBlockClassesF2 RState T.I mode fe p params) σ = .ok ((rd, ms), σ')) :
    ∀ M ∈ ms, Dgen.TmLiveG σ'.store M := by
  have hok : StOK σ.store := StOK.of_WF hwf
  unfold checkBlockClassesF2 at hrun
  obtain ⟨ord, σa, hcr, hr1⟩ := dkA_bind_ok hrun
  have hxa := dkx_classRead T p fe p.nP p.recs _ _ _ hcr
  obtain ⟨hoka, hexta⟩ := hxa hok
  revert hr1
  cases ord with
  | none =>
    intro hr1
    exact nomatch hr1
  | some rd0 =>
    intro hr1
    first
      | (dsimp only at hr1)
      | skip
    obtain ⟨keys, σb, hks, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨ms0, σc, hmj, hr3⟩ := dkA_bind_ok hr2
    have hslots := ConLecheX86.F2.Prove.F11.SlotLive259.classRead_slotLive_part259 T hwf hctx hty hcr
    have hkeys0 : ∀ k ∈ ClassRead.classes rd0.slots,
        Leaf.LiveNm σa.store k.ind ∧ (σa.store.decodeLs k.lvls).isSome := by
      intro k hk
      unfold ClassRead.classes at hk
      obtain ⟨sl, hsl, hmap⟩ := List.mem_filterMap.mp hk
      cases sl with
      | motive k' =>
        have hkk : k' = k := by simpa using hmap
        have := hslots _ hsl
        rw [hkk] at this
        exact ⟨this.1, this.2.1⟩
      | minor _ _ _ => simp at hmap
    have hkeys := classKeyOf_mapM_live T hT p.nP params _ hoka hkeys0 hks
    have hxb := dkx_mapM (fun x => dkx_classKeyOf T p.nP params x) _ _ _ _ hks
    obtain ⟨hokb, hextb⟩ := hxb hoka
    have hextab := hexta.trans hextb
    have hmaj := classMajors_tmLiveG T hT mode fe p params keys hokb (hov.of_ext hextab)
      (hbd.of_step hextab) (Dgen.gm_ShapeLive_ext hextab hsh)
      (fun h hh => liveE_ext hextab (hpa h hh)) hkeys hmj
    revert hr3
    split
    · intro hr3
      obtain ⟨e1, e2⟩ := dkA_pure_ok hr3
      have e3 : ms = ms0 := congrArg Prod.snd e1
      rw [e2, e3]
      exact hmaj
    · intro hr3
      exact nomatch hr3

theorem checkBlockClasses_slotLive_part259 (hT : KeepsExtTop T) {mode : CheckMode} {fe : EnvV}
    {p : BlockShape} {params : List Handle} {σ σ' : RState} {rd : ClassRead}
    {ms : List TargetMajor}
    (hwf : σ.store.WF) (hctx : σ.store.ctx = []) (hty : ∀ rc ∈ p.recs, LiveE σ.store rc.cvR.type)
    (hrun : (@checkBlockClassesF2 RState T.I mode fe p params) σ = .ok ((rd, ms), σ')) :
    ∀ sl ∈ rd.slots, Dgen.SlotLive σ'.store sl := by
  have hok : StOK σ.store := StOK.of_WF hwf
  unfold checkBlockClassesF2 at hrun
  obtain ⟨ord, σa, hcr, hr1⟩ := dkA_bind_ok hrun
  have hxa := dkx_classRead T p fe p.nP p.recs _ _ _ hcr
  obtain ⟨hoka, hexta⟩ := hxa hok
  revert hr1
  cases ord with
  | none =>
    intro hr1
    exact nomatch hr1
  | some rd0 =>
    intro hr1
    first
      | (dsimp only at hr1)
      | skip
    have hslots := ConLecheX86.F2.Prove.F11.SlotLive259.classRead_slotLive_part259 T hwf hctx hty hcr
    obtain ⟨keys, σb, hks, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨ms0, σc, hmj, hr3⟩ := dkA_bind_ok hr2
    have hxb := dkx_mapM (fun x => dkx_classKeyOf T p.nP params x) _ _ _ _ hks
    obtain ⟨hokb, hextb⟩ := hxb hoka
    have hxc := dkx_classMajors T hT mode fe p params keys _ _ _ hmj
    obtain ⟨hokc, hextc⟩ := hxc hokb
    revert hr3
    split
    · intro hr3
      obtain ⟨e1, e2⟩ := dkA_pure_ok hr3
      have e3 : rd = rd0 := congrArg Prod.fst e1
      rw [e2, e3]
      exact fun sl hsl => Dgen.slotLive_ext (hextb.trans hextc) (hslots sl hsl)
    · intro hr3
      exact nomatch hr3

end ConLecheX86.F2.Prove.F11.ExtKeep.ClassLiveRun
