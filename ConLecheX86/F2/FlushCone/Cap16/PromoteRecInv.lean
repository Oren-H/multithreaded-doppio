import ConLecheX86.F2.FlushCone.Cap16.PartEnvGate
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecRho
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho

variable [X86WP.XHost]

abbrev rhoR {V : Tables2} (gh : Ghost V) (hs hs' : List Handle) : Handle → Handle := rhoList gh.rho hs hs'

def vAfterR {V : Tables2} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (hs hs' : List Handle) : EnvT :=
  ⟨gh.V.consts.setIfInBounds k0 (c.mapH (rhoR gh hs hs')), gh.V.tables⟩

def afterR {V : Tables2} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (hs hs' : List Handle) (ws' : List (BitVec 64)) : Ghost V :=
  { st := st', img := img', vi := vi', e := { gh.e with ews := ws' }, V := vAfterR gh k0 c hs hs',
    rho := rhoR gh hs hs', i := gh.i, sc := gh.sc }

/-- Two records at one offset are one record (as `TopValue.off_inj`). -/
theorem kk_of_off {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k k0 o : Nat}
    (hk : x.e.off[k]? = some o) (hk0 : x.e.off[k0]? = some gh.i) (ho : o = gh.i) : k = k0 := by
  subst ho
  exact off_inj (hinv.off ▸ hinv.rep.off_mono) hk hk0

set_option maxHeartbeats 4000000 in
theorem rec_inv_core {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (h6 : kindOf gh.e.ews gh.i = 6)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {hs hs' : List Handle}
    (hl : PromotedList x.sb x.st gh.st st' hs hs')
    (hlive : ∀ u ∈ hs, x.sb ≤ u → (x.st.node? u).isSome)
    (hcov : ∀ u ∈ c.hs, u ∈ c.cv.hs ∨ u ∈ hs)
    (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us gh.sc.old) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img'.us hh = 0)
    {ws' : List (BitVec 64)} (hlen' : ws'.length = gh.e.ews.length)
    (hw0 : WAgree gh.e.ews ws' 0 1)
    (hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q → ws'.getD q 0 = gh.e.ews.getD q 0)
    (hcrec0 : CRecOK ws' gh.e.et gh.i (c.mapH (rhoR gh hs hs')))
    (htl0 : TailsIn ws' gh.i (c.mapH (rhoR gh hs hs')))
    (hsize0 : crecSize ws' gh.i = crecSize gh.e.ews gh.i)
    (hkind0 : kindOf ws' gh.i = 6)
    (hc50 : ConLecheX86.Prove.Env.c5Of ws' gh.i = ConLecheX86.Prove.Env.c5Of gh.e.ews gh.i)
    (hfa0 : FireAtW ws' gh.i)
    (hfn0 : ConLecheX86.Prove.Env.Laid.FireNamed ws' gh.i)
    (hfl0 : FireLive ws' x.sb x.st gh.i)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtDone x (afterR gh k0 c st' img' vi' hs hs' ws') := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (mapCv gh.rho c) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hwf02 : x.st.WF2 := hinv.scratch.1
  have hwf0 : x.st.WF := hwf02.toWF
  have hwf : gh.st.WF := hinv.wf
  have hwfg2 : gh.st.WF2 := hinv.imgok.wf2
  have hext : gh.st.Ext st' := PromotedList.ext' hl
  have hlv : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → x.sb ≤ u →
      (x.st.node? u).isSome = true :=
    fun k c'' u hc'' hu hge => (hb.live k c'' hc'' u hu hge).2
  have hkeep : ∀ u, RenOK x gh u → rhoR gh hs hs' u = gh.rho u :=
    fun u hu => PromotedList.rho_keep hwf02 hl hwfg2 hlive (fun hge => (hu.1 hge).2) hu.2
  have hstep : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → RenOK x gh u →
      RenOK x (afterR gh k0 c st' img' vi' hs hs' ws') u :=
    fun k c'' u hc'' hu hr => renOK_step hwf02 hwf hext (hlv k c'' u hc'' hu) (hkeep u hr) hr
  have hnew : ∀ u ∈ hs, RenOK x (afterR gh k0 c st' img' vi' hs hs' ws') u :=
    fun u hu => PromotedList.ren_new hwf02 hl hwfg2 hlive gh.rho hu
  have hcvren : ∀ u ∈ c.cv.hs, RenOK x gh u := hinv.renamed_cur k0 c gh.i hc ho rfl
  have hcv : c.cv.mapH (rhoR gh hs hs') = c.cv.mapH gh.rho := cv_congr (fun u hu => hkeep u (hcvren u hu))
  have hrow0 : (c.mapH (rhoR gh hs hs')).cv = (mapCv gh.rho c).cv := by rw [cv_mapH, cv_mapCv, hcv]
  have hr1 : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (vAfterR gh k0 c hs hs').consts.size = gh.V.consts.size := Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (vAfterR gh k0 c hs hs').consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (vAfterR gh k0 c hs hs').consts[k0]? = some (c.mapH (rhoR gh hs hs')) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 → (c.mapH (rhoR gh hs hs')).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    have := Option.some.inj h0
    subst this
    rw [hrow0]
  have hk4 : ∀ us : List (BitVec 64), kindOf us gh.i = 6 →
      ¬ (kindOf us gh.i = 4 ∧ ConLecheX86.Prove.Env.c5Of us gh.i ≠ 0) :=
    fun us e h => by have := h.1; rw [e] at this; lia
  have htk0 : tableOfK ⟨vAfterR gh k0 c hs hs', [], x.fe.wk⟩ ws' gh.e.off k0 =
      tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off k0 := by
    simp only [tableOfK, hc0', hrow, hgo, if_neg (hk4 _ hkind0), if_neg (hk4 _ h6)]
  have htabs := tables_of_write hr1 hgo hw0 hout htails hsize hrowne rfl htk0
  have htin0 : kindOf ws' gh.i = 4 → ConLecheX86.Prove.Env.c5Of ws' gh.i ≠ 0 →
      ConLecheX86.Prove.Env.c5Of ws' gh.i +
        ConLecheX86.Prove.Env.tableWords (fld (ws'.getD (ConLecheX86.Prove.Env.c5Of ws' gh.i) 0) 32 32) ≤
          gh.e.et :=
    fun h4 _ => by rw [hkind0] at h4; lia
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut ws' gh.i (c.mapH (rhoR gh hs hs')) :=
    ⟨(ConLecheX86.Prove.Cap16.EnvGate.tailsIn_laid _ _ _).2 htl0,
      (ConLecheX86.Prove.Cap16.EnvGate.fireAtW_laid _ _).2 hfa0, hfn0⟩
  have hthm00 : kindOf ws' gh.i = 3 → ConLecheX86.Prove.Env.u32At ws' (gh.i + 2) 1 = 0 := by
    intro h3
    rw [hkind0] at h3
    lia
  have hrep : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨vAfterR gh k0 c hs hs', [], x.fe.wk⟩ img' { gh.e with ews := ws' } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 hlen' hgo hw0 hout htails hsize hrowne hc0' hcrec0 hlaid0 hthm00 hname0 hsize0 htabs
      htin0
  have hTA : ∀ (k o : Nat), x.e.off[k]? = some o → k ≠ k0 → TileAgree gh.e.ews ws' o := fun k o hoff hkk =>
    tileAgree_of_apart hinv.rep hkk (by rw [hinv.off]; exact hoff) hgo hw0 hout
  have hrowOf : ∀ (k o : Nat), x.e.off[k]? = some o → ∃ c'', gh.V.consts[k]? = some c'' := fun k o hoff => by
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkz : k < gh.V.consts.size := by
      rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
    exact ⟨_, Array.getElem?_eq_getElem hkz⟩
  have hne0 : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i → k ≠ k0 := fun k o hoff hoi e => by
    subst e; rw [ho] at hoff; exact hoi (Option.some.inj hoff).symm
  have hP0 : x.P ≤ gh.st.top := by
    have h := hinv.grow.top; rw [hinv.img_top] at h; exact h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  refine
    { scan_lo := hinv.scan_lo, scan_hi := hinv.scan_hi, boundary := hinv.boundary,
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_, view_cur := ?_, view_above := ?_,
      keeps_low := ?_, entries := hok'.wf.span, index := hok'.wf.index, wf := hok'.wf,
      children := fun h v _ _ hn => kids_live hok'.wf hn,
      grow := grow_trans hinv.grow hgr', imgok := hok', litres := hlr', thm_low := ?_,
      arena := hok'.arena, payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old,
      img_top := hok'.top, img_limit := ?_, in_zone := ?_, rep := hrep,
      geom := ⟨g1, hlen'.trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et, off := hinv.off,
      word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := ConLecheX86.F2.Prove.Cap16.PromotedList.packed hl hinv.packed,
      grows := hinv.grows.trans (ConLecheX86.F2.Prove.Cap16.PromotedList.grows hl), c5_eq := ?_,
      cache := ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf hinv.imgok hgr' hok'.wf
        (PromotedList.keeps' hl) hinv.cache hcz' }
  ·
    intro k c'' o hc'' ho'' hlt u hu
    exact hstep k c'' u hc'' hu (hinv.renamed_below k c'' o hc'' ho'' hlt u hu)
  ·
    intro k c'' o hc'' ho'' heq u hu
    have hkk : k = k0 := kk_of_off hinv ho'' ho heq
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    rcases hcov u hu with hu' | hu'
    · exact hstep k c u hc hu (hcvren u hu')
    · exact hnew u hu'
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := hne0 k o hoff (by have : o < gh.i := hlt; lia)
    show (vAfterR gh k0 c hs hs').consts[k]? = _
    rw [hrowne k hne, hinv.view_below k o hoff hlt]
    cases hck : x.fe.base.consts[k]? with
    | none => rfl
    | some c'' =>
      exact congrArg some (mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hck hoff hlt u hu))).symm
  ·
    intro k o hoff heq
    have hkk : k = k0 := kk_of_off hinv hoff ho heq
    subst hkk
    show (vAfterR gh k c hs hs').consts[k]? = _
    rw [hc0', hc]; rfl
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := hne0 k o hoff (by have : gh.i < o := hlt; lia)
    show (vAfterR gh k0 c hs hs').consts[k]? = _
    rw [hrowne k hne]; exact hinv.view_above k o hoff hlt
  ·
    intro h h1 h2
    show st'.nodes[h]? = x.st.nodes[h]?
    rw [← hinv.keeps_low h h1 h2]
    exact PromotedList.keeps' hl h h1 (Nat.lt_of_lt_of_le h2 hP0)
  ·
    intro k o hoff hk3
    show u32At ws' (o + 2) 1 < x.sb
    by_cases hoi : o = gh.i
    · exfalso; subst hoi; have : kindOf ws' gh.i = 3 := hk3; lia
    · have hkk := hne0 k o hoff hoi
      obtain ⟨c'', hc''⟩ := hrowOf k o hoff
      have hta := hTA k o hoff hkk
      have h6o := (hinv.tails k c'' o hc'' hoff).1
      have w2 := hta.hdr h6o 2 (by lia)
      have hk3' : kindOf gh.e.ews o = 3 := by rw [← (kind_c5_frame hta h6o).1]; exact hk3
      rw [u32At_hi, w2, ← u32At_hi]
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
    show u32At ws' 0 0 = 0
    rw [u32At_00, hw0 0 (by lia) (by lia), ← u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk : k = k0
    · subst hkk
      have hco : c'' = c.mapH (rhoR gh hs hs') := by
        have h1 : (vAfterR gh k c hs hs').consts[k]? = some c'' := hc''
        rw [hc0'] at h1; exact (Option.some.inj h1).symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco; subst hoo
      exact htl0
    · have h1 : (vAfterR gh k0 c hs hs').consts[k]? = some c'' := hc''
      rw [hrowne k hkk] at h1
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (hTA k o hoff hkk)
  ·
    intro k o hoff hle
    have hle' : gh.i ≤ o := hle
    show FireAtW ws' o
    by_cases hoi : o = gh.i
    · subst hoi; exact hfa0
    · have hkk := hne0 k o hoff hoi
      obtain ⟨c'', hc''⟩ := hrowOf k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireAtW.frame (hinv.fire_at_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hTA k o hoff hkk)
  ·
    intro k o hoff hle
    have hle' : gh.i ≤ o := hle
    show FireLive ws' x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi; exact hfl0
    · have hkk := hne0 k o hoff hoi
      obtain ⟨c'', hc''⟩ := hrowOf k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireLive.frame (hinv.fire_cur k o hoff hle') (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hTA k o hoff hkk)
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : o < gh.i := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk : k ≠ k0 := hne0 k o hoff (by lia)
    have hrk : gh.V.consts[k]? = some (c''.mapH gh.rho) := by rw [hinv.view_below k o hoff hlt', hc'']; rfl
    have hT := TabRow.frame (hinv.tab_below k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hTA k o hoff hkk) (hinv.tails k _ o hrk hoff).1
    show TabRow ws' o (c''.mapH (rhoR gh hs hs')) ((entryTab x o c'').mapH (rhoR gh hs hs'))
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
    have hkk : k ≠ k0 := hne0 k o hoff (by lia)
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow ws' o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hTA k o hoff hkk) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨heq, _⟩
    · have hlt' : o < gh.i := hlt
      have hr := hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu
      exact renOK_step hwf02 hwf hext (fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2) (hkeep u hr) hr
    · exfalso
      have heq' : o = gh.i := heq
      have hk4 := ((hinv.tab_cur k c'' o hc'' hoff heq' h4 h5).2 not_isMapH_mapCv).1
      rw [heq'] at hk4
      lia
  ·
    intro k o hoff
    show ConLecheX86.Prove.Env.c5Of ws' o = _
    by_cases hoi : o = gh.i
    · subst hoi
      rw [hc50]; exact hinv.c5_eq k gh.i hoff
    · have hkk := hne0 k o hoff hoi
      obtain ⟨c'', hc''⟩ := hrowOf k o hoff
      rw [(kind_c5_frame (hTA k o hoff hkk) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.RecInv
