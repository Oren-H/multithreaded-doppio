import ConLecheX86.FlushCone.Cap16.TopInductInv
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.ScratchCarry
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopValue

open ConLecheX86.Prove.Cap16.Top (mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.EnvFrame

theorem induct_kind {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} {c : CInfoH}
    (hcrec : CRecOK gh.e.ews gh.e.et gh.i (mapCv gh.rho c)) (hkind : kindOf gh.e.ews gh.i = 5) :
    ∃ cv np nf ind, c = .ctorInfo cv np nf ind ∧ ind = (valW gh).toNat := by
  have hk := hcrec.2.2.2.2
  unfold kindOf at hkind
  cases c with
  | axiomInfo cv => exfalso; simp only [mapCv, KindAt] at hk; lia
  | defnInfo cv v hi => exfalso; simp only [mapCv, KindAt] at hk; have := hk.1; lia
  | thmInfo cv => exfalso; simp only [mapCv, KindAt] at hk; lia
  | indInfo cv cs => exfalso; simp only [mapCv, KindAt] at hk; have := hk.1; lia
  | ctorInfo cv nP nF T =>
    refine ⟨cv, nP, nF, T, rfl, ?_⟩
    simp only [mapCv, KindAt] at hk
    rw [valW_eq]; exact hk.2.1.symm
  | recInfo cv mI rP isK rs => exfalso; simp only [mapCv, KindAt] at hk; have := hk.1; lia

variable [X86WP.XHost]

/-- **The constructor's inductive is live in the read store** when it is at or above the scratch base
(`EnvAtBoundary.live`). -/
theorem induct_live {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x)
    (hinv : AtArm x gh) {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c)
    (ho : x.e.off[k0]? = some gh.i) (hkind : kindOf gh.e.ews gh.i = 5) :
    x.sb ≤ (valW gh).toNat → (valW gh).toNat < x.st.top ∧ (x.st.node? (valW gh).toNat).isSome := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (mapCv gh.rho c) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  intro hge
  obtain ⟨cv, np, nf, ind, rfl, hv⟩ := induct_kind (x := x) hcrec hkind
  rw [← hv] at hge ⊢
  exact hb.live k0 _ hc ind (by simp [CInfoH.hs]) hge

set_option maxHeartbeats 4000000 in
theorem induct_inv {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hkind : kindOf gh.e.ews gh.i = 5)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {h' : BitVec 32}
    (hpw : PromotedW x.st gh.st st' x.sb (valW gh).toNat h'.toNat) (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us gh.sc.old) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtDone x (after gh k0 c st' img' vi' h') := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (mapCv gh.rho c) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hj : valJ gh.i + 1 ≤ 2 * gh.e.ews.length := by
    have := hcrec.1; have := hinv.rep.et_le; unfold valJ; lia
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hwf0 : x.st.WF2 := hinv.scratch.1
  have hlive := induct_live hb hinv hc ho hkind
  have hext : gh.st.Ext st' := by
    by_cases hlt : (valW gh).toNat < x.sb
    · rw [(hpw.1 hlt).2]; exact ConLecheX86.Model.Store.Ext.refl _
    · exact (hpw.2 (Nat.le_of_not_lt hlt)).ext
  have hlv : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → x.sb ≤ u →
      (x.st.node? u).isSome = true :=
    fun k c'' u hc'' hu hge => (hb.live k c'' hc'' u hu hge).2
  have hkeep : ∀ u, RenOK x gh u → rhoA gh h' u = gh.rho u :=
    fun u hu => rho_keep hwf0 (fun hge => (hlive hge).2) hpw hu
  have hstep : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → RenOK x gh u →
      RenOK x (after gh k0 c st' img' vi' h') u :=
    fun k c'' u hc'' hu hr => renOK_step hwf0 hinv.wf hext (hlv k c'' u hc'' hu) (hkeep u hr) hr
  have hnew : RenOK x (after gh k0 c st' img' vi' h') (valW gh).toNat := by
    have e : rhoA gh h' (valW gh).toNat = h'.toNat := by simp [rhoA, rhoAfter]
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · have hp := hpw.2 hge
      show rhoA gh h' (valW gh).toNat < st'.top ∧ denoteAgree x.st st' (valW gh).toNat (rhoA gh h' (valW gh).toNat)
      rw [e]; exact ⟨hp.live, hp.agree⟩
    · show rhoA gh h' (valW gh).toNat = (valW gh).toNat
      rw [e]; exact (hpw.1 hlt).1
  have hcvren : ∀ u ∈ c.cv.hs, RenOK x gh u := hinv.renamed_cur k0 c gh.i hc ho rfl
  have hcv : c.cv.mapH (rhoA gh h') = c.cv.mapH gh.rho := cv_congr (fun u hu => hkeep u (hcvren u hu))
  have hrow0 : (c.mapH (rhoA gh h')).cv = (mapCv gh.rho c).cv := by rw [cv_mapH, cv_mapCv, hcv]
  have hcase := induct_kind (x := x) hcrec hkind
  have hcur_hs : ∀ u ∈ c.hs, u = (valW gh).toNat ∨ u ∈ c.cv.hs := by
    obtain ⟨cv, np, nf, ind, rfl, hv⟩ := hcase
    intro u hu
    simp only [CInfoH.hs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Or.inl hv
    · exact Or.inr hu
  obtain ⟨hcrec0, htl0⟩ : CRecOK (setHalves gh.e.ews (valJ gh.i) [h']) gh.e.et gh.i (c.mapH (rhoA gh h')) ∧
      TailsIn (setHalves gh.e.ews (valJ gh.i) [h']) gh.i (c.mapH (rhoA gh h')) := by
    obtain ⟨cv, np, nf, ind, rfl, hv⟩ := hcase
    have hrv : rhoA gh h' ind = h'.toNat := by rw [hv]; simp [rhoA, rhoAfter]
    have hcv' : cv.mapH (rhoA gh h') = cv.mapH gh.rho := hcv
    have e : (CInfoH.ctorInfo cv np nf ind).mapH (rhoA gh h') = .ctorInfo (cv.mapH gh.rho) np nf h'.toNat := by
      show CInfoH.ctorInfo (cv.mapH (rhoA gh h')) np nf (rhoA gh h' ind) = _
      rw [hcv', hrv]
    rw [e]
    exact ⟨crec_ctor hj hcrec htl, tails_write hj htl rfl trivial (List.pairwise_singleton _ _)⟩
  have hr1 : EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  have hw0 : WAgree gh.e.ews (setHalves gh.e.ews (valJ gh.i) [h']) 0 1 :=
    fun q h1 h2 => w_out hj q (by lia)
  have hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q →
      (setHalves gh.e.ews (valJ gh.i) [h']).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => w_out hj q (by have := htl.1; lia)
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (vAfter gh k0 c h').consts.size = gh.V.consts.size := Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (vAfter gh k0 c h').consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (vAfter gh k0 c h').consts[k0]? = some (c.mapH (rhoA gh h')) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hname0 : ∀ c20, gh.V.consts[k0]? = some c20 → (c.mapH (rhoA gh h')).cv.name = c20.cv.name := by
    intro c20 h0
    rw [hrow] at h0
    have := Option.some.inj h0
    subst this
    rw [hrow0]
  have hsize0 : crecSize (setHalves gh.e.ews (valJ gh.i) [h']) gh.i = crecSize gh.e.ews gh.i :=
    w_size hj gh.i (by lia)
  have hk4 : ∀ ws : List (BitVec 64), kindOf ws gh.i = kindOf gh.e.ews gh.i →
      ¬ (kindOf ws gh.i = 4 ∧ ConLecheX86.Prove.Env.c5Of ws gh.i ≠ 0) :=
    fun ws e h => by have := h.1; rw [e] at this; lia
  have htk0 : tableOfK ⟨vAfter gh k0 c h', [], x.fe.wk⟩ (setHalves gh.e.ews (valJ gh.i) [h']) gh.e.off k0 =
      tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off k0 := by
    simp only [tableOfK, hc0', hrow, hgo, if_neg (hk4 _ (w_kind hj gh.i)), if_neg (hk4 _ rfl)]
  have htabs := tables_of_write hr1 hgo hw0 hout htails hsize hrowne rfl htk0
  have htin0 : kindOf (setHalves gh.e.ews (valJ gh.i) [h']) gh.i = 4 →
      ConLecheX86.Prove.Env.c5Of (setHalves gh.e.ews (valJ gh.i) [h']) gh.i ≠ 0 →
      ConLecheX86.Prove.Env.c5Of (setHalves gh.e.ews (valJ gh.i) [h']) gh.i +
        ConLecheX86.Prove.Env.tableWords (fld ((setHalves gh.e.ews (valJ gh.i) [h']).getD
          (ConLecheX86.Prove.Env.c5Of (setHalves gh.e.ews (valJ gh.i) [h']) gh.i) 0) 32 32) ≤ gh.e.et :=
    fun h4 _ => by rw [w_kind hj] at h4; lia
  have hne0 : ∀ q, q ≠ gh.i + 2 → (setHalves gh.e.ews (valJ gh.i) [h']).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => w_out hj q hq
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut (setHalves gh.e.ews (valJ gh.i) [h']) gh.i
      (c.mapH (rhoA gh h')) :=
    ((hr1.laid k0 _ gh.i hrow hgo).of_except hcrec hne0).rename (shape_mapCv_mapH gh.rho (rhoA gh h') c)
  have hthm00 : kindOf (setHalves gh.e.ews (valJ gh.i) [h']) gh.i = 3 →
      u32At (setHalves gh.e.ews (valJ gh.i) [h']) (gh.i + 2) 1 = 0 := by
    intro h3
    rw [w_kind hj] at h3
    lia
  have hrep : EnvRep st' ⟨vAfter gh k0 c h', [], x.fe.wk⟩ img'
      { gh.e with ews := setHalves gh.e.ews (valJ gh.i) [h'] } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 (w_len hj) hgo hw0 hout htails hsize hrowne hc0' hcrec0 hlaid0 hthm00 hname0 hsize0
      htabs htin0
  have hP0 : x.P ≤ gh.st.top := by
    have h := hinv.grow.top; rw [hinv.img_top] at h; exact h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  have hK : KeepsBelow gh.st st' x.sb := by
    by_cases hl : (valW gh).toNat < x.sb
    · rw [(hpw.1 hl).2]; intro _ _ _; rfl
    · exact (hpw.2 (Nat.le_of_not_lt hl)).keeps
  refine
    { scan_lo := hinv.scan_lo, scan_hi := hinv.scan_hi, boundary := hinv.boundary,
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_, view_cur := ?_, view_above := ?_,
      keeps_low := ?_, entries := hok'.wf.span, index := hok'.wf.index, wf := hok'.wf,
      children := fun h v _ _ hn => kids_live hok'.wf hn,
      grow := grow_trans hinv.grow hgr', imgok := hok', litres := hlr', thm_low := ?_,
      arena := hok'.arena, payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old,
      img_top := hok'.top, img_limit := ?_, in_zone := ?_, rep := hrep,
      geom := ⟨g1, (w_len hj).trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et, off := hinv.off,
      word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := hpw.packed hinv.packed,
      grows := hinv.grows.trans hpw.grows, c5_eq := ?_,
      cache := GoLeafArms.cz_trans hinv.wf hinv.imgok hgr' hok'.wf hK hinv.cache hcz' }
  ·
    intro k c'' o hc'' ho'' hlt u hu
    exact hstep k c'' u hc'' hu (hinv.renamed_below k c'' o hc'' ho'' hlt u hu)
  ·
    intro k c'' o hc'' ho'' heq u hu
    subst heq
    have hkk : k = k0 := off_inj hmono ho'' ho
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    rcases hcur_hs u hu with e | hu'
    · rw [e]; exact hnew
    · exact hstep k c u hc hu (hinv.renamed_cur k c gh.i hc ho rfl u hu')
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; simp at hlt; lia
    show (vAfter gh k0 c h').consts[k]? = _
    rw [hrowne k hne, hinv.view_below k o hoff hlt]
    cases hck : x.fe.base.consts[k]? with
    | none => rfl
    | some c'' =>
      exact congrArg some (mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hck hoff hlt u hu))).symm
  ·
    intro k o hoff heq
    subst heq
    have hkk : k = k0 := off_inj hmono hoff ho
    subst hkk
    show (vAfter gh k c h').consts[k]? = _
    rw [hc0', hc]; rfl
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; simp at hlt; lia
    show (vAfter gh k0 c h').consts[k]? = _
    rw [hrowne k hne]; exact hinv.view_above k o hoff hlt
  ·
    intro h h1 h2
    show st'.nodes[h]? = x.st.nodes[h]?
    rw [← hinv.keeps_low h h1 h2]
    by_cases hlt : (valW gh).toNat < x.sb
    · rw [(hpw.1 hlt).2]
    · have g := hinv.grow.top
      rw [hinv.img_top] at g
      exact (hpw.2 (Nat.le_of_not_lt hlt)).keeps h h1 (Nat.lt_of_lt_of_le h2 g)
  ·
    intro k o hoff hk3
    show u32At (setHalves gh.e.ews (valJ gh.i) [h']) (o + 2) 1 < x.sb
    have hk3' : kindOf gh.e.ews o = 3 := by rw [← w_kind hj o]; exact hk3
    by_cases hoi : o = gh.i
    · subst hoi
      exfalso; lia
    · rw [u32At_hi, w_out hj (o + 2) (by lia), ← u32At_hi]
      exact hinv.thm_low k o hoff hk3'
  ·
    show img'.limit = x.pl
    rw [hok'.limit, hext.cap, ← hinv.imgok.limit, hinv.img_limit]
  ·
    show st'.top ≤ x.pl
    have := hok'.wf.top_le
    rw [hext.cap, ← hinv.imgok.limit, hinv.img_limit] at this
    exact this
  ·
    show u32At (setHalves gh.e.ews (valJ gh.i) [h']) 0 0 = 0
    rw [u32At_00, w_out hj 0 (by lia), ← u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk : k = k0
    · subst hkk
      have hco : c'' = c.mapH (rhoA gh h') := by
        have h1 : (vAfter gh k c h').consts[k]? = some c'' := hc''
        rw [hc0'] at h1; exact (Option.some.inj h1).symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco; subst hoo
      exact htl0
    · have h1 : (vAfter gh k0 c h').consts[k]? = some c'' := hc''
      rw [hrowne k hkk] at h1
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout)

  ·
    intro k o hoff hle
    have hle' : gh.i ≤ o := hle
    show FireAtW (setHalves gh.e.ews (valJ gh.i) [h']) o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6; rw [w_kind hj] at h6; exfalso; lia
    · have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      have hkk : k ≠ k0 := fun e => hoi (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
      have hkz : k < gh.V.consts.size := by
        rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
      obtain ⟨c'', hc''⟩ : ∃ c'', gh.V.consts[k]? = some c'' := ⟨_, Array.getElem?_eq_getElem hkz⟩
      exact FireAtW.frame (hinv.fire_at_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout)
  ·
    intro k o hoff hle
    have hle' : gh.i ≤ o := hle
    show FireLive (setHalves gh.e.ews (valJ gh.i) [h']) x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6; rw [w_kind hj] at h6; exfalso; lia
    · have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      have hkk : k ≠ k0 := fun e => hoi (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
      have hkz : k < gh.V.consts.size := by
        rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
      obtain ⟨c'', hc''⟩ : ∃ c'', gh.V.consts[k]? = some c'' := ⟨_, Array.getElem?_eq_getElem hkz⟩
      exact FireLive.frame (hinv.fire_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout)
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : o < gh.i := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    have hrk : gh.V.consts[k]? = some (c''.mapH gh.rho) := by rw [hinv.view_below k o hoff hlt', hc'']; rfl
    have hT := TabRow.frame (hinv.tab_below k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout) (hinv.tails k _ o hrk hoff).1
    show TabRow (setHalves gh.e.ews (valJ gh.i) [h']) o (c''.mapH (rhoA gh h')) ((entryTab x o c'').mapH (rhoA gh h'))
    rw [mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hc'' hoff hlt' u hu)),
      ptab_congr (fun u hu => hkeep u (hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu))]
    exact hT
  ·
    intro k c'' o hc'' hoff heq h4 h5
    have heq' : o = gh.i := heq
    exfalso
    have hk4 := ((hinv.tab_cur k c'' o hc'' hoff heq' h4 h5).2 not_isMapH_mapCv).1
    rw [heq'] at hk4
    lia
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : gh.i < o := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow (setHalves gh.e.ews (valJ gh.i) [h']) o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨heq, _⟩
    · have hlt' : o < gh.i := hlt
      have hr := hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu
      exact renOK_step hwf0 hinv.wf hext (fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2) (hkeep u hr) hr
    · exfalso
      have heq' : o = gh.i := heq
      have hk4 := ((hinv.tab_cur k c'' o hc'' hoff heq' h4 h5).2 not_isMapH_mapCv).1
      rw [heq'] at hk4
      lia
  ·
    intro k o hoff
    show ConLecheX86.Prove.Env.c5Of (setHalves gh.e.ews (valJ gh.i) [h']) o = _
    by_cases hoi : o = gh.i
    · subst hoi
      rw [c5Of_setHalves_out hj gh.i (Or.inr (by simp only [valJ, List.length_singleton]; lia))]
      exact hinv.c5_eq k gh.i hoff
    · have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      have hkk : k ≠ k0 := fun e => hoi (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
      have hkz : k < gh.V.consts.size := by
        rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
      obtain ⟨c'', hc''⟩ : ∃ c'', gh.V.consts[k]? = some c'' := ⟨_, Array.getElem?_eq_getElem hkz⟩
      rw [(kind_c5_frame (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.TopValue
