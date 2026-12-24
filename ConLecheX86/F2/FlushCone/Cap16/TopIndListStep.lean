import ConLecheX86.FlushCone.Cap16.PartEnvGate
import ConLecheX86.F2.FlushCone.Cap16.PartEnvGate
import ConLecheX86.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.FlushCone.Cap16.PromoteRun
import ConLecheX86.F2.FlushCone.Cap16.PromoteRun
import ConLecheX86.FlushCone.Cap16.ListFrame
import ConLecheX86.F2.FlushCone.Cap16.TopIndOwn
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK
  listWords tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopIndCtors ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopIndCtors

variable [XHost]

def SKeep {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (val : CValH) (u : Handle) : Prop :=
  (∃ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c ∧ x.e.off[k]? = some o ∧
      o < gh.i ∧ u ∈ CInfoH.hs c) ∨ u ∈ val.hs

theorem promotedList_keeps {sb : Nat} {src st st' : Store} {l l' : List Handle}
    (hl : PromotedList sb src st st' l l') : KeepsBelow st st' sb := by
  induction hl with
  | nil => intro h _ _; rfl
  | @cons st0 st1 st2 hd hd' hs hs' hw _ ih =>
    intro h h1 hlt
    by_cases hlow : hd < sb
    · obtain ⟨_, hst⟩ := hw.1 hlow
      subst hst
      exact ih h h1 hlt
    · have hp := hw.2 (Nat.le_of_not_lt hlow)
      rw [ih h h1 (Nat.lt_of_lt_of_le hlt hp.ext.top), hp.keeps h h1 hlt]

theorem allStep_checkpoint (V : Tables2) : AllStep V := by
  intro x gh k0 v caps st' img' vi' hs' hP _hwfArg hb hinv hc ho hpost
  obtain ⟨hpl, himg, hvok, hgrow, hlit, hscr, hsrc, hdecl, hfresh, hlen, hcz, hpz⟩ := hpost
  have hwf0 : x.st.WF2 := hinv.scratch.1
  have hext : ConLecheX86.Model.Store.Ext gh.st st' := ConLecheX86.F2.Prove.Cap16.Run.PromotedList.ext hpl
  have hgrow2 : Grow2 (zoneImg x) img' := ConLecheX86.F2.Prove.Cap16.Run.grow_trans hinv.grow hgrow
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (CInfoH.indInfo (v.mapH gh.rho) caps) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hj : 2 * offAll gh + 1 + hs'.length ≤ 2 * gh.e.ews.length :=
    TopIndCtors.run_bound hinv hrow hgo (by lia) hlen
  have hrun : (listHs gh.e.ews (offAll gh)).map (·.toNat) = caps.all :=
    TopIndCtors.listHs_map
      (TopIndCtors.ind_listAt (hinv.rep.crec k0 _ gh.i hrow hgo).2.2.2.2 (by lia)) hinv.rep.et_le
  have hliveRow : ∀ u ∈ CInfoH.hs (CInfoH.indInfo v caps), x.sb ≤ u →
      u < x.st.top ∧ (x.st.node? u).isSome := hb.live k0 _ hc
  have hlive : ∀ u ∈ (listHs gh.e.ews (offAll gh)).map (·.toNat), x.sb ≤ u →
      (x.st.node? u).isSome := by
    intro u hu hsb
    rw [hrun] at hu
    exact (hliveRow u (List.mem_append_right _ (List.mem_append_left _ hu)) hsb).2
  have hmono : x.e.off.Pairwise (· < ·) := hb.rep.off_mono
  have hReady : ∀ u, SKeep x gh v u → TopCrec.Ready x gh u := by
    rintro u (⟨k, c, o, hck, hok, hlt, hu⟩ | hu)
    · exact ⟨hinv.renamed_below k c o hck hok hlt u hu, fun hsb => (hb.live k c hck u hu hsb).2⟩
    · refine ⟨hinv.renamed_cur k0 _ gh.i hc ho rfl u hu, fun hsb => ?_⟩
      exact (hliveRow u (List.mem_append_left _ hu) hsb).2
  have hren := TopCrec.ren_list hwf0 hpl gh rfl hinv.wf hlive (TopCrec.Ready x gh) (fun u hu => hu)
  obtain ⟨hwf', hext', hkeep, hRenOK, hIdx⟩ := hren
  have hbelow : ∀ k (c'' : CInfoH) (o u : Nat), x.fe.base.consts[k]? = some c'' →
      x.e.off[k]? = some o → o < gh.i → u ∈ CInfoH.hs c'' → TopCrec.Ready x gh u :=
    fun k c'' o u hc'' ho'' hlt hu => hReady u (Or.inl ⟨k, c'', o, hc'', ho'', hlt, hu⟩)
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hle : gh.e.et ≤ gh.e.ews.length := hinv.rep.et_le
  have hlenA : hs'.length = caps.all.length := by rw [hlen, ← hrun, List.length_map]
  have hw := own_write (m := 0) (by lia) hcrec htl hinv.word0 hle (off := offAll gh) rfl (hs' := hs') hlenA
  have hmapL : caps.all.map (rhoL gh (offAll gh) hs') = hs'.map (·.toNat) := by
    have h1 := TopCrec.map_rhoList (by simp [hlen]) hIdx
    have h2 : caps.all.map (rhoL gh (offAll gh) hs') =
        ((listHs gh.e.ews (offAll gh)).map (·.toNat)).map (rhoL gh (offAll gh) hs') := by rw [hrun]
    rw [h2]; exact h1
  have hv : v.mapH (rhoL gh (offAll gh) hs') = v.mapH gh.rho :=
    cv_congr (fun u hu => hkeep u (hReady u (Or.inr hu)))
  have hr' : curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps) =
      CInfoH.indInfo (v.mapH gh.rho) (setList caps 0 (hs'.map (·.toNat))) := by
    show CInfoH.indInfo (v.mapH (rhoL gh (offAll gh) hs'))
      { caps with all := caps.all.map (rhoL gh (offAll gh) hs') } = _
    rw [hv, hmapL]; rfl
  have hcrec1 : CRecOK (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.e.et gh.i
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)) := by rw [hr']; exact hw.crec
  have htl1 : TailsIn (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)) := by rw [hr']; exact hw.tails
  have hr1 : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl hgrow hfresh
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (gh.V.consts.setIfInBounds k0
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps))).size = gh.V.consts.size :=
    Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (gh.V.consts.setIfInBounds k0
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (gh.V.consts.setIfInBounds k0
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))[k0]? =
      some (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hcv : (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)).cv =
      (CInfoH.indInfo (v.mapH gh.rho) caps).cv := hv
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 →
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    cases (Option.some.inj h0)
    rw [hcv]
  have htk0 : tableOfK ⟨vSet gh k0 (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)), [], x.fe.wk⟩
      (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.e.off k0 =
        tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off k0 :=
    tableOfK_row (V := ⟨gh.V, [], x.fe.wk⟩)
      (V' := ⟨vSet gh k0 (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)), [], x.fe.wk⟩)
      hrow hc0' hgo hw.kind hw.c5 (fun h4 h5 => by rw [tableAt_frame (hw.tab h5)]; exact tableAt_cv hcv)
  have htabs := tables_of_write (B' := vSet gh k0 (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))
    hr1 hgo hw.w0 hw.out htails hsize hrowne rfl htk0
  have htin0 : kindOf (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i = 4 →
      c5Of (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i ≠ 0 →
      c5Of (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i +
        tableWords (fld ((setHalves gh.e.ews (2 * offAll gh + 1) hs').getD
          (c5Of (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i) 0) 32 32) ≤ gh.e.et := by
    intro h4 h5
    rw [hw.kind] at h4; rw [hw.c5] at h5 ⊢
    rw [hw.tab h5 (c5Of gh.e.ews gh.i) (Nat.le_refl _) (by unfold tableWords; lia)]
    exact hr1.tables_in k0 _ gh.i hrow hgo h4 h5
  have hkd4 : kindOf (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i = 4 := by
    rw [hw.kind]
    have h := hcrec.2.2.2.2
    simp only [KindAt] at h
    exact h.1
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i
      (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)) :=
    ⟨(ConLecheX86.Prove.Cap16.EnvGate.tailsIn_laid _ _ _).2 htl1,
      ConLecheX86.Prove.Env.Laid.fireAtW_of_kind (by rw [hkd4]; lia),
      ConLecheX86.Prove.Env.Laid.fireNamed_of_kind (by rw [hkd4]; lia)⟩
  have hthm00 : kindOf (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i = 3 →
      u32At (setHalves gh.e.ews (2 * offAll gh + 1) hs') (gh.i + 2) 1 = 0 := by
    intro h3
    rw [hkd4] at h3
    lia
  have hrep : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨vSet gh k0 (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)), [], x.fe.wk⟩
      img' { gh.e with ews := setHalves gh.e.ews (2 * offAll gh + 1) hs' } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 hw.len hgo hw.w0 hw.out htails hsize hrowne hc0' hcrec1 hlaid0 hthm00 hname0 hw.size
      htabs htin0
  have hk4 : kindOf gh.e.ews gh.i = 4 := by
    have h := hcrec.2.2.2.2; simp only [KindAt] at h; exact h.1
  have hkd' : kindOf (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i = 4 := by rw [hw.kind]; exact hk4
  have hother : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i →
      TileAgree gh.e.ews (setHalves gh.e.ews (2 * offAll gh + 1) hs') o := by
    intro k o hoff hne
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk : k ≠ k0 := fun e => hne (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
    exact tileAgree_of_apart hinv.rep hkk hoff' hgo hw.w0 hw.out
  have hrowof : ∀ (k o : Nat), x.e.off[k]? = some o → ∃ c'', gh.V.consts[k]? = some c'' := by
    intro k o hoff
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkz : k < gh.V.consts.size := by
      rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
    exact ⟨_, Array.getElem?_eq_getElem hkz⟩
  exact
    {
      scan_lo := hinv.scan_lo
      scan_hi := hinv.scan_hi
      boundary := hinv.boundary
      wf := himg.wf
      arena := himg.arena
      imgok := himg
      vok := hvok
      payload := hP hvok, pads := hpz
      litres := hlit
      src_agree := hsrc
      scratch := hscr
      src_is := hinv.src_is
      sc_old := hinv.sc_old
      img_top := himg.top
      grow := hgrow2
      packed := hpl.packed hinv.packed
      grows := hinv.grows.trans hpl.grows
      cache := GoLeafArms.cz_trans hinv.wf hinv.imgok hgrow himg.wf (promotedList_keeps hpl) hinv.cache hcz
      et := hinv.et
      off := hinv.off
      tapp := hgrow.tabs.1.trans hinv.tapp
      tlam := hgrow.tabs.2.2.1.trans hinv.tlam
      tpi := hgrow.tabs.2.2.2.2.1.trans hinv.tpi
      floor := hgrow.keep.1.trans hinv.floor
      older := hgrow.keep.2.trans hinv.older
      tapp_lg := hgrow.tabs.2.1.trans hinv.tapp_lg
      tlam_lg := hgrow.tabs.2.2.2.1.trans hinv.tlam_lg
      tpi_lg := hgrow.tabs.2.2.2.2.2.trans hinv.tpi_lg
      entries := himg.wf.span
      index := himg.wf.index
      img_limit := by
        show img'.limit = x.pl
        rw [himg.limit, hext.cap, ← hinv.imgok.limit]
        exact hinv.img_limit
      in_zone := by
        show st'.top ≤ x.pl
        have h1 := himg.wf.top_le
        rw [hext.cap, ← hinv.imgok.limit, hinv.img_limit] at h1
        exact h1
      keeps_low := by
        intro h h1 hP
        have hlt : h < gh.st.top :=
          Nat.lt_of_lt_of_le hP (by rw [← hinv.img_top]; exact hinv.grow.top)
        show st'.nodes[h]? = x.st.nodes[h]?
        rw [promotedList_keeps hpl h h1 hlt]
        exact hinv.keeps_low h h1 hP
      children := fun h w _ _ hn => TopValue.kids_live himg.wf hn
      thm_low := by
        intro k o hoff hk3
        show u32At (setHalves gh.e.ews (2 * offAll gh + 1) hs') (o + 2) 1 < x.sb
        by_cases hoi : o = gh.i
        · subst hoi
          exact absurd (hkd'.symm.trans hk3) (by decide)
        · obtain ⟨c'', hc''⟩ := hrowof k o hoff
          have h6 := (hinv.tails k c'' o hc'' hoff).1
          have hta := hother k o hoff hoi
          have hk3' : kindOf gh.e.ews o = 3 := by rw [← (kind_c5_frame hta h6).1]; exact hk3
          rw [u32At_hi, hta.hdr h6 2 (by lia), ← u32At_hi]
          exact hinv.thm_low k o hoff hk3'
      word0 := by
        show ConLecheX86.Prove.Env.u32At
          (EnvFrame.setHalves gh.e.ews (2 * offAll gh + 1) hs') 0 0 = 0
        rw [EnvFrame.u32At_zero_setHalves _ _ _ hj (by lia)]
        exact hinv.word0
      geom := EnvFrame.envGeom_trans_setHalves (2 * offAll gh + 1) hs' hinv.geom hj
      tails := by
        intro k c'' o hc'' hoff
        by_cases hkk : k = k0
        · subst hkk
          have hco : c'' = curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps) := by
            have h1 : (gh.V.consts.setIfInBounds k
              (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))[k]? = some c'' := hc''
            rw [hc0'] at h1; exact (Option.some.inj h1).symm
          have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
          subst hco; subst hoo
          exact htl1
        · have h1 : (gh.V.consts.setIfInBounds k0
            (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))[k]? = some c'' := hc''
          rw [hrowne k hkk] at h1
          have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
          exact TailsIn.frame (hinv.tails k c'' o h1 hoff)
            (tileAgree_of_apart hinv.rep hkk hoff' hgo hw.w0 hw.out)
      fire_at_cur := by
        intro k o hoff hle'
        show FireAtW (setHalves gh.e.ews (2 * offAll gh + 1) hs') o
        by_cases hoi : o = gh.i
        · subst hoi
          intro h6
          rw [hkd'] at h6
          exact absurd h6 (by decide)
        · obtain ⟨c'', hc''⟩ := hrowof k o hoff
          have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
          exact FireAtW.frame (hinv.fire_at_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
            (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
      fire_cur := by
        intro k o hoff hle'
        show FireLive (setHalves gh.e.ews (2 * offAll gh + 1) hs') x.sb x.st o
        by_cases hoi : o = gh.i
        · subst hoi
          intro h6
          rw [hkd'] at h6
          exact absurd h6 (by decide)
        · obtain ⟨c'', hc''⟩ := hrowof k o hoff
          have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
          exact FireLive.frame (hinv.fire_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
            (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
      tab_above := by
        intro k c'' o hc'' hoff hlt h4 h5
        have hlt' : gh.i < o := hlt
        have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
        have hoi : o ≠ gh.i := by lia
        have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
        show TabRow (setHalves gh.e.ews (2 * offAll gh + 1) hs') o c'' (entryTab x o c'')
        exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
          (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
      c5_eq := by
        intro k o hoff
        show c5Of (setHalves gh.e.ews (2 * offAll gh + 1) hs') o = c5Of x.e.ews o
        by_cases hoi : o = gh.i
        · subst hoi
          rw [hw.c5]; exact hinv.c5_eq k gh.i hoff
        · obtain ⟨c'', hc''⟩ := hrowof k o hoff
          rw [(kind_c5_frame (hother k o hoff hoi) (hinv.tails k c'' o hc'' hoff).1).2]
          exact hinv.c5_eq k o hoff
      renamed_below := fun k c o hck hok hlt u hu =>
        hRenOK u (Or.inl (hbelow k c o u hck hok hlt hu))
      renamed_cur := by
        intro k c o hck hok heq u hu
        have heq' : o = gh.i := heq
        subst heq'
        have hkk : k = k0 := TopValue.off_inj hmono hok ho
        subst hkk
        obtain rfl := Option.some.inj (hc.symm.trans hck)
        rcases List.mem_append.mp hu with hv | ha
        · exact hRenOK u (Or.inl (hReady u (Or.inr hv)))
        · exact hRenOK u (Or.inr (by rw [hrun]; exact ha))
      view_below := by
        intro k o hok hlt
        have hlt' : o < gh.i := hlt
        have hne : k ≠ k0 := fun e => by
          subst e; rw [ho] at hok; have := Option.some.inj hok; lia
        show (gh.V.consts.setIfInBounds k0 _)[k]? = _
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne), hinv.view_below k o hok hlt]
        cases hck : x.fe.base.consts[k]? with
        | none => rfl
        | some c'' =>
          exact congrArg some (TopValue.mapH_congr
            (fun u hu => hkeep u (hbelow k c'' o u hck hok hlt hu))).symm
      view_cur := by
        intro k o hok heq
        have heq' : o = gh.i := heq
        subst heq'
        have hkk : k = k0 := TopValue.off_inj hmono hok ho
        subst hkk
        obtain ⟨hlt0, -⟩ := Array.getElem?_eq_some_iff.mp
          (show gh.V.consts[k]? = some (mapCv gh.rho (CInfoH.indInfo v caps)) by
            rw [hinv.view_cur k gh.i hok rfl, hc]; rfl)
        show (gh.V.consts.setIfInBounds k _)[k]? = _
        rw [Array.getElem?_setIfInBounds_self_of_lt hlt0, hc]
        rfl
      view_above := by
        intro k o hok hlt
        have hlt' : gh.i < o := hlt
        have hne : k ≠ k0 := fun e => by
          subst e; rw [ho] at hok; have := Option.some.inj hok; lia
        show (gh.V.consts.setIfInBounds k0 _)[k]? = _
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
        exact hinv.view_above k o hok hlt
      rep := hrep
      tab_below := by
        intro k c'' o hc'' hoff hlt h4 h5
        have hlt' : o < gh.i := hlt
        have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
        have hoi : o ≠ gh.i := by lia
        have hrk : gh.V.consts[k]? = some (c''.mapH gh.rho) := by
          rw [hinv.view_below k o hoff hlt', hc'']; rfl
        have hT := TabRow.frame (hinv.tab_below k c'' o hc'' hoff hlt' h4 h5)
          (hinv.rep.crec k _ o hrk hoff') (hinv.tails k _ o hrk hoff) (hother k o hoff hoi)
          (hinv.tails k _ o hrk hoff).1
        show TabRow (setHalves gh.e.ews (2 * offAll gh + 1) hs') o
          (c''.mapH (rhoL gh (offAll gh) hs'))
          ((entryTab x o c'').mapH (rhoL gh (offAll gh) hs'))
        rw [TopValue.mapH_congr (fun u hu => hkeep u (hbelow k c'' o u hc'' hoff hlt' hu)),
          ptab_congr (fun u hu => hkeep u ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
            fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)]
        exact hT
      tab_cur := by
        intro k c'' o hc'' hoff heq h4 h5
        have heq' : o = gh.i := heq
        subst heq'
        have hkk : k = k0 := TopValue.off_inj hmono hoff ho
        subst hkk
        have hcc := Option.some.inj (hc.symm.trans hc'')
        subst hcc
        refine ⟨fun h => absurd h not_isMapH_curAll, fun _ => ?_⟩
        obtain ⟨t4, t5, tT⟩ := (hinv.tab_cur k _ gh.i hc ho rfl h4 h5).2 not_isMapH_mapCv
        show TabRow (setHalves gh.e.ews (2 * offAll gh + 1) hs') gh.i
          (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps))
          (entryTab x gh.i (curAll (rhoL gh (offAll gh) hs') (CInfoH.indInfo v caps)))
        refine ⟨by rw [hw.kind]; exact t4, by rw [hw.c5]; exact t5, ?_⟩
        unfold ConLecheX86.F2.Prove.Cap16.Top.entryTab
        rw [hw.c5, tableAt_frame (hw.tab t5)]
        exact tableAt_swap _ tT
      tab_ren := by
        intro k c'' o hc'' hoff hor h4 h5 u hu
        rcases hor with hlt | ⟨_, hmap⟩
        · have hlt' : o < gh.i := hlt
          exact hRenOK u (Or.inl ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
            fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)
        · exact absurd hmap not_isMapH_curAll }

/-- **`AllStep`**: the invariant after `cap_promote_list` on an
IND's `all` list. The name the region cites. -/
theorem allStep (V : Tables2) : AllStep V := allStep_checkpoint V

end ConLecheX86.F2.Prove.Cap16.TopInd
