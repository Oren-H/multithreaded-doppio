import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.ClassLive259
import ConLecheX86.Prove.F11.SlotLive259

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.NestWalk (dkx_allM)
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead (liveE_ext internX_node)
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk (dkx_classRead dkx_classKeyCanon dkx_classKeyOf
  dkx_classMajors dkx_checkBlockClasses dkx_targetMajorOf dkx_targetMajorPins)
open ConLecheX86.Prove.F11.ClassLive259 (SpineRev viewE_of_node_w259 viewE_ext_w259
  targetMajorOf_tmLiveG_shallow_w259)
open ConLecheX86.Prove.F11.SlotLive259 (classRead_slotLive_w259)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (emptyLaw_w90)
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## 1. The two anchors of one class key, without well-formedness -/

theorem internConstX_view {n us h : Handle} {σ σ' : RState} (hok : StOK σ.store)
    (hrun : (@internE RState T.I (.const n us)) σ = .ok (h, σ')) :
    ExtTop σ.store σ'.store ∧ σ'.store.viewE? h = some (.const n us) := by
  obtain ⟨hx, hn⟩ := internX_node T hok hrun
  exact ⟨hx, viewE_of_node_w259 hn⟩

/-- **The spine anchor at `StOK`**: an accepting `mkAppN f args` answers a handle that is, as nodes, `f`
applied to `args`. By induction on the arguments; each step interns one application node. -/
theorem mkAppN_spineX : ∀ (as : List Handle) (f : Handle) {σ σ' : RState} {r : Handle},
    StOK σ.store → (@mkAppN RState T.I f as) σ = .ok (r, σ') →
    ExtTop σ.store σ'.store ∧ SpineRev σ'.store f as.reverse r := by
  intro as
  induction as with
  | nil =>
    intro f σ σ' r hok hrun
    unfold mkAppN at hrun
    obtain ⟨rfl, rfl⟩ := dkA_pure_ok hrun
    exact ⟨ExtTop.refl _, rfl⟩
  | cons a as ih =>
    intro f σ σ' r hok hrun
    unfold mkAppN at hrun
    obtain ⟨g, σ1, h1, h2⟩ := dkA_bind_ok hrun
    obtain ⟨hx1, hn1⟩ := internX_node T hok h1
    have hg1 := viewE_of_node_w259 hn1
    obtain ⟨hx2, hsp⟩ := ih g (hx1.stOK hok) h2
    obtain ⟨hok2, hext2, -⟩ := hx2 (hx1.stOK hok)
    refine ⟨hx1.trans hx2, ?_⟩
    rw [List.reverse_cons]
    exact SpineRev.snoc (viewE_ext_w259 hext2 hg1) hsp

/-- **Both anchors of one class key**, as `classMajors` makes them: the
head constant interned, then applied to the key's parameters. This is exactly the pair
`targetMajorOf_tmLiveG_shallow_w259` asks for, at the call's own entry state, with no well-formedness
anywhere. -/
theorem classKey_anchorsX {ind lvls hd mty : Handle} {ds : List Handle} {σ σ₁ σ₂ : RState}
    (hok : StOK σ.store)
    (h1 : (@internE RState T.I (.const ind lvls)) σ = .ok (hd, σ₁))
    (h2 : (@mkAppN RState T.I hd ds) σ₁ = .ok (mty, σ₂)) :
    ExtTop σ.store σ₂.store ∧ σ₂.store.viewE? hd = some (.const ind lvls)
      ∧ SpineRev σ₂.store hd ds.reverse mty := by
  obtain ⟨hx1, hv1⟩ := internConstX_view T hok h1
  obtain ⟨hx2, hsp⟩ := mkAppN_spineX T ds hd (hx1.stOK hok) h2
  obtain ⟨hok2, hext2, -⟩ := hx2 (hx1.stOK hok)
  exact ⟨hx1.trans hx2, viewE_ext_w259 hext2 hv1, hsp⟩

/-! ## 2. The canonical key's parameters are live, from the pass's own closedness test -/

/-- **`bvarB` views its argument first**: it reads the store and fails with
`failDanglingE` when the handle holds no expression node. So an accepting run proves the argument live at the
store it starts from, with no other hypothesis. -/
theorem bvarB_live {fuel : Nat} {e : Handle} {σ σ' : RState} {r : Nat}
    (hrun : (@bvarB RState T.I fuel e) σ = .ok (r, σ')) : LiveE σ.store e := by
  unfold bvarB at hrun
  obtain ⟨st, σ1, h1, h2⟩ := dkA_bind_ok hrun
  obtain ⟨e1, e2⟩ := dkA_getStore_ok T h1
  rw [e1] at h2
  unfold LiveE
  cases hv : σ.store.viewE? e with
  | none =>
    first
      | (simp only [hv] at h2)
      | skip
    exact nomatch h2
  | some v => simp [hv]

theorem allM_live_of_view {f : Handle → AM RState Bool}
    (hf : ∀ (x : Handle) {σ σ' : RState} {b : Bool}, f x σ = .ok (b, σ') → LiveE σ.store x)
    (hd : ∀ x, DKX (f x)) :
    ∀ (l : List Handle) {σ σ' : RState} {b : Bool}, StOK σ.store →
      (l.allM f) σ = .ok (b, σ') → b = true → ∀ x ∈ l, LiveE σ'.store x := by
  intro l
  induction l with
  | nil => intro σ σ' b hok hrun hb x hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    intro σ σ' b hok hrun hb x hx
    unfold List.allM at hrun
    obtain ⟨c, σ1, h1, h2⟩ := dkA_bind_ok hrun
    have hxa := hf a h1
    have hx1 := hd a _ _ _ h1
    obtain ⟨hok1, hext1, -⟩ := hx1 hok
    cases c with
    | false =>
      exfalso
      first
        | (dsimp only at h2)
        | skip
      obtain ⟨hb1, -⟩ := dkA_pure_ok h2
      exact absurd (hb1 ▸ hb) (by simp)
    | true =>
      first
        | (dsimp only at h2)
        | skip
      have hx2 := dkx_allM hd l _ _ _ h2
      obtain ⟨hok2, hext2, -⟩ := hx2 hok1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveE_ext hext2 (liveE_ext hext1 hxa)
      · exact ih hok1 h2 hb x hx

/-- **A class key's three facts at a store**: its name decodes, its levels decode, its parameters are
expressions of the store. This is `Dgen.SlotLive` of the motive slot the key comes from, and the part of
`TmLiveG` the per-key lemma asks of its caller. -/
def KeyLive (st : Store) (k : ClassKey) : Prop :=
  Leaf.LiveNm st k.ind ∧ (st.decodeLs k.lvls).isSome ∧ ∀ d ∈ k.ds, LiveE st d

theorem KeyLive.ext {st st' : Store} (hx : Store.Ext st st') {k : ClassKey} (h : KeyLive st k) :
    KeyLive st' k :=
  ⟨Dgen.gm_LiveNm_ext hx h.1, Dgen.gm_decodeLs_ext hx h.2.1,
    fun d hd => liveE_ext hx (h.2.2 d hd)⟩

theorem classKeyOf_live (hT : KeepsExtTop T) (nP : Nat) (params : List Handle) {k k2 : ClassKey}
    {σ σ' : RState} (hok : StOK σ.store) (hnm : Leaf.LiveNm σ.store k.ind)
    (hls : (σ.store.decodeLs k.lvls).isSome)
    (hrun : (@classKeyOf RState T.I nP params k) σ = .ok (k2, σ')) :
    KeyLive σ'.store k2 := by
  unfold classKeyOf at hrun
  obtain ⟨kc, σ1, h1, h2⟩ := dkA_bind_ok hrun
  have hx1 := dkx_classKeyCanon T params k _ _ _ h1
  obtain ⟨hok1, hext1, -⟩ := hx1 hok
  have hkc : kc.ind = k.ind ∧ kc.lvls = k.lvls := by
    unfold classKeyCanon at h1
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
    obtain ⟨hok2, hext2, -⟩ := hx2 hok1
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
      (ks.mapM (@classKeyOf RState T.I nP params)) σ = .ok (keys, σ') →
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
    obtain ⟨hok1, hext1, -⟩ := hx1 hok
    have hx2 := dkx_mapM (fun x => dkx_classKeyOf T nP params x) ks _ _ _ h2
    obtain ⟨hok2, hext2, -⟩ := hx2 hok1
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

theorem classMajors_tmLiveG (hT : KeepsExtTop T) (mode : CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs : List Handle) :
    ∀ (keys : List ClassKey) {σ σ' : RState} {ms : List TargetMajor}, StOK σ.store →
      OvlDec σ.store fe → EnvDec σ.store fe → G2.ShapeLive σ.store p →
      (∀ h ∈ pfvs, LiveE σ.store h) → (∀ k ∈ keys, KeyLive σ.store k) →
      (@classMajors RState T.I mode fe p pfvs keys) σ = .ok (ms, σ') →
      ∀ M ∈ ms, Dgen.TmLiveG σ'.store M := by
  letI : IndCtx RState := T.I
  letI : IndLaw RState := emptyLaw_w90 T
  intro keys
  induction keys with
  | nil =>
    intro σ σ' ms hok hov hbd hsh hpf hks hrun
    unfold classMajors at hrun
    obtain ⟨e1, e2⟩ := dkA_pure_ok hrun
    rw [e1]
    exact fun M hM => absurd hM List.not_mem_nil
  | cons key keys ih =>
    intro σ σ' ms hok hov hbd hsh hpf hks hrun
    unfold classMajors at hrun
    obtain ⟨hd, σ1, h1, hr1⟩ := dkA_bind_ok hrun
    obtain ⟨mty, σ2, h2, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨m, σ3, h3, hr3⟩ := dkA_bind_ok hr2
    obtain ⟨u, σ4, h4, hr4⟩ := dkA_bind_ok hr3
    obtain ⟨ms2, σ5, h5, hr5⟩ := dkA_bind_ok hr4
    obtain ⟨e1, e2⟩ := dkA_pure_ok hr5
    have hkey := hks key List.mem_cons_self
    obtain ⟨hx12, hv, hsp⟩ := classKey_anchorsX T hok h1 h2
    obtain ⟨hok2, hext12, -⟩ := hx12 hok
    have hx23 := dkx_targetMajorOf T hT mode fe p pfvs pfvs mty _ _ _ h3
    obtain ⟨hok3, hext23, -⟩ := hx23 hok2
    have hx34 := dkx_targetMajorPins T hT mode fe p.nP m _ _ _ h4
    obtain ⟨hok4, hext34, -⟩ := hx34 hok3
    have hx45 := dkx_classMajors T hT mode fe p pfvs keys _ _ _ h5
    obtain ⟨hok5, hext45, -⟩ := hx45 hok4
    have hv' : (@IndCtx.store RState T.I σ2).viewE? hd = some (.const key.ind key.lvls) := by
      rw [T.store_eq]; exact hv
    have hsp' : SpineRev (@IndCtx.store RState T.I σ2) hd key.ds.reverse mty := by
      rw [T.store_eq]; exact hsp
    have hlive : Dgen.TmLiveG σ2.store m :=
      targetMajorOf_tmLiveG_shallow_w259 (st := σ2.store) hv' hsp'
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

theorem checkBlockClasses_tmLiveG_w259 (hT : KeepsExtTop T) {mode : CheckMode} {fe : EnvV}
    {p : BlockShape} {params : List Handle} {σ σ' : RState} {rd : ClassRead}
    {ms : List TargetMajor}
    (hwf : σ.store.WF) (hov : OvlDec σ.store fe) (hbd : EnvDec σ.store fe)
    (hsh : G2.ShapeLive σ.store p) (hpa : ∀ h ∈ params, LiveE σ.store h)
    (hty : ∀ rc ∈ p.recs, LiveE σ.store rc.cvR.type)
    (hrun : (@checkBlockClasses RState T.I mode fe p params) σ = .ok ((rd, ms), σ')) :
    ∀ M ∈ ms, Dgen.TmLiveG σ'.store M := by
  have hok : StOK σ.store := StOK.of_WF hwf
  unfold checkBlockClasses at hrun
  obtain ⟨ord, σa, hcr, hr1⟩ := dkA_bind_ok hrun
  have hxa := dkx_classRead T p fe p.nP p.recs _ _ _ hcr
  obtain ⟨hoka, hexta, -⟩ := hxa hok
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
    have hslots := classRead_slotLive_w259 T hwf hty hcr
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
    obtain ⟨hokb, hextb, -⟩ := hxb hoka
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

theorem checkBlockClasses_slotLive_w259 (hT : KeepsExtTop T) {mode : CheckMode} {fe : EnvV}
    {p : BlockShape} {params : List Handle} {σ σ' : RState} {rd : ClassRead}
    {ms : List TargetMajor}
    (hwf : σ.store.WF) (hty : ∀ rc ∈ p.recs, LiveE σ.store rc.cvR.type)
    (hrun : (@checkBlockClasses RState T.I mode fe p params) σ = .ok ((rd, ms), σ')) :
    ∀ sl ∈ rd.slots, Dgen.SlotLive σ'.store sl := by
  have hok : StOK σ.store := StOK.of_WF hwf
  unfold checkBlockClasses at hrun
  obtain ⟨ord, σa, hcr, hr1⟩ := dkA_bind_ok hrun
  have hxa := dkx_classRead T p fe p.nP p.recs _ _ _ hcr
  obtain ⟨hoka, hexta, -⟩ := hxa hok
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
    have hslots := classRead_slotLive_w259 T hwf hty hcr
    obtain ⟨keys, σb, hks, hr2⟩ := dkA_bind_ok hr1
    obtain ⟨ms0, σc, hmj, hr3⟩ := dkA_bind_ok hr2
    have hxb := dkx_mapM (fun x => dkx_classKeyOf T p.nP params x) _ _ _ _ hks
    obtain ⟨hokb, hextb, -⟩ := hxb hoka
    have hxc := dkx_classMajors T hT mode fe p params keys _ _ _ hmj
    obtain ⟨hokc, hextc, -⟩ := hxc hokb
    revert hr3
    split
    · intro hr3
      obtain ⟨e1, e2⟩ := dkA_pure_ok hr3
      have e3 : rd = rd0 := congrArg Prod.fst e1
      rw [e2, e3]
      exact fun sl hsl => Dgen.slotLive_ext (hextb.trans hextc) (hslots sl hsl)
    · intro hr3
      exact nomatch hr3

end ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
