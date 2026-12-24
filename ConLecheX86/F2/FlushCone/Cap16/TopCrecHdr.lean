import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.TopCrecHdr

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopCrec

open ConLecheX86.Prove.Cap16.Top (code Cut mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopValue

/-! ## Part A. A record with another `CValH` -/

/-! ## Part B. The low half of a header word -/

def hdrW {V : Tables2} (gh : Ghost V) (d : Nat) : BitVec 32 := (halves gh.e.ews).getD (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i d) 0

theorem hdrW_eq {V : Tables2} (gh : Ghost V) (d : Nat) :
    (hdrW gh d).toNat = fld (gh.e.ews.getD (gh.i + d) 0) 0 32 := by
  rw [getD_halves gh.e.ews (gh.i + d), fld_lo]; rfl

section Lo

variable {ws : List (BitVec 64)} {o d : Nat} {w : BitVec 32}
variable (hj : loJ o d + 1 ≤ 2 * ws.length)
include hj

end Lo

variable [X86WP.XHost]

/-! ## Part C. The name -/

/-- The phase after the name: the row is the entry's, its name is spoken for. -/
abbrev AtName {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  Inv x gh (fun _ c => c) (fun c => [c.cv.name])

/-- **The ghost after the name**: the callee's store and images, the bytes as they were (the name is below the
scratch base, so it comes back unchanged), the renaming sent to itself at the name. -/
def gName {V : Tables2} (gh : Ghost V) (st' : Store) (img' : StoreImg2) (vi' : V.Img) : Ghost V :=
  { gh with
    st := st', img := img', vi := vi', rho := rhoAfter gh.rho (hdrW gh 1).toNat (hdrW gh 1).toNat }

theorem name_word {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle} (hinv : Inv x gh cur hsCur)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hname : (cur gh.rho c).cv.name = c.cv.name) :
    (hdrW gh 1).toNat = c.cv.name := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (cur gh.rho c) := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  rw [hdrW_eq, ← hname]; exact hcrec.2.1

set_option maxHeartbeats 4000000 in
/-- **The invariant after the name.** The word comes back as it was (`h' = hdrW gh 1`) and the store does not
move; the images, the other tables and the renaming at the name are the callee's. -/
theorem name_inv {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtHead x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {h' : BitVec 32}
    (hpw : PromotedW x.st gh.st st' x.sb (hdrW gh 1).toNat h'.toNat) (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us gh.sc.old) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    h' = hdrW gh 1 ∧ st' = gh.st ∧ AtName x (gName gh st' img' vi') := by
  have hn : (hdrW gh 1).toNat = c.cv.name := name_word hinv hc ho rfl
  have hlow : (hdrW gh 1).toNat < x.sb := by rw [hn]; exact hb.name_low k0 c hc
  obtain ⟨hh', hst⟩ := hpw.1 hlow
  have heq : h' = hdrW gh 1 := BitVec.eq_of_toNat_eq hh'
  refine ⟨heq, hst, ?_⟩
  subst hst
  subst heq
  have hwf0 : x.st.WF2 := hinv.scratch.1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hext : gh.st.Ext gh.st := ConLecheX86.Model.Store.Ext.refl _
  have hkeep : ∀ u, RenOK x gh u → (gName gh gh.st img' vi').rho u = gh.rho u :=
    fun u hu => rho_keep hwf0 (fun hge => absurd hge (Nat.not_le.mpr hlow)) hpw hu
  have hlv : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → x.sb ≤ u →
      (x.st.node? u).isSome = true :=
    fun k c'' u hc'' hu hge => (hb.live k c'' hc'' u hu hge).2
  have hstep : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → RenOK x gh u →
      RenOK x (gName gh gh.st img' vi') u :=
    fun k c'' u hc'' hu hr => renOK_step hwf0 hinv.wf hext (hlv k c'' u hc'' hu) (hkeep u hr) hr
  have hr1 : EnvRep gh.st ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  refine
    { hinv with
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_,
      grow := ConLecheX86.F2.Prove.Cap16.TopValue.grow_trans hinv.grow hgr', imgok := hok', litres := hlr', arena := hok'.arena,
      payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old, img_top := hok'.top,
      img_limit := ?_, rep := hr1,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      tab_below := ?_, tab_cur := ?_, tab_ren := ?_,
      cache := ConLecheX86.F2.Prove.Cap16.TopValue.cz_old hinv.wf hinv.imgok hgr' hinv.cache }
  ·
    intro k c'' o hc'' ho'' hlt u hu
    exact hstep k c'' u hc'' hu (hinv.renamed_below k c'' o hc'' ho'' hlt u hu)
  ·
    intro k c'' o hc'' ho'' heq' u hu
    subst heq'
    have hkk : k = k0 := off_inj hmono ho'' ho
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    simp only [List.mem_singleton] at hu
    subst hu
    refine ⟨fun hge => absurd hge (by rw [← hn]; exact Nat.not_le.mpr hlow), fun _ => ?_⟩
    show (if c.cv.name = (hdrW gh 1).toNat then (hdrW gh 1).toNat else gh.rho c.cv.name) = c.cv.name
    rw [if_pos hn.symm, hn]
  ·
    intro k o hoff hlt
    show gh.V.consts[k]? = _
    rw [hinv.view_below k o hoff hlt]
    cases hck : x.fe.base.consts[k]? with
    | none => rfl
    | some c'' =>
      exact congrArg some (mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hck hoff hlt u hu))).symm
  ·
    show img'.limit = x.pl
    rw [hok'.limit, hext.cap, ← hinv.imgok.limit, hinv.img_limit]
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : o < gh.i := hlt
    show TabRow gh.e.ews o (c''.mapH (gName gh gh.st img' vi').rho)
      ((entryTab x o c'').mapH (gName gh gh.st img' vi').rho)
    rw [mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hc'' hoff hlt' u hu)),
      ptab_congr (fun u hu => hkeep u (hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu))]
    exact hinv.tab_below k c'' o hc'' hoff hlt' h4 h5
  ·
    intro k c'' o hc'' hoff heq' h4 h5
    exact ⟨fun h => absurd h not_isMapH_id, (hinv.tab_cur k c'' o hc'' hoff heq' h4 h5).2⟩
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨_, hmap⟩
    · have hlt' : o < gh.i := hlt
      have hr := hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu
      exact renOK_step hwf0 hinv.wf hext (fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2)
        (hkeep u hr) hr
    · exact absurd hmap not_isMapH_id

/-! ## Part D. The type -/

/-- The phase after the type. -/
abbrev AtType {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  Inv x gh ConLecheX86.Prove.Cap16.TopCrec.rowT (fun c => [c.cv.name, c.cv.type])

/-- The renaming after the type. -/
abbrev rhoT {V : Tables2} (gh : Ghost V) (h' : BitVec 32) : Handle → Handle :=
  rhoAfter gh.rho (hdrW gh 2).toNat h'.toNat

def gType {V : Tables2} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (h' : BitVec 32) : Ghost V :=
  { st := st', img := img', vi := vi', e := gh.e.setHalves (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h'],
    V := ⟨gh.V.consts.setIfInBounds k0 (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c), gh.V.tables⟩, rho := rhoT gh h', i := gh.i, sc := gh.sc }

theorem type_word {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtName x gh) {k0 : Nat} {c : CInfoH}
    (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i) :
    (hdrW gh 2).toNat = c.cv.type := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some c := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  rw [hdrW_eq]; exact hcrec.2.2.2.1

theorem type_hj {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtName x gh) {k0 : Nat} {c : CInfoH}
    (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i) :
    ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2 + 1 ≤ 2 * gh.e.ews.length := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some c := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have := hcrec.1; have := hinv.rep.et_le; unfold ConLecheX86.Prove.Cap16.TopCrec.loJ; lia

/-- The type's handle is live in the read store when it is at or above the scratch base. -/
theorem type_live {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtName x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i) :
    x.sb ≤ (hdrW gh 2).toNat → (hdrW gh 2).toNat < x.st.top ∧ (x.st.node? (hdrW gh 2).toNat).isSome := by
  rw [type_word hinv hc ho]
  exact hb.live k0 c hc c.cv.type (by cases c <;> simp [CInfoH.hs, CValH.hs, CInfoH.cv])

set_option maxHeartbeats 8000000 in
/-- **The invariant after the type**, for the ghost `gType`. -/
theorem type_inv {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtName x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {h' : BitVec 32}
    (hpw : PromotedW x.st gh.st st' x.sb (hdrW gh 2).toNat h'.toNat) (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us gh.sc.old) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtType x (gType gh k0 c st' img' vi' h') := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some c := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hj : ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2 + 1 ≤ 2 * gh.e.ews.length := type_hj hinv hc ho
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hwf0 : x.st.WF2 := hinv.scratch.1
  have hlive := type_live hb hinv hc ho
  have hty : (hdrW gh 2).toNat = c.cv.type := type_word hinv hc ho
  have hext : gh.st.Ext st' := by
    by_cases hlt : (hdrW gh 2).toNat < x.sb
    · rw [(hpw.1 hlt).2]; exact ConLecheX86.Model.Store.Ext.refl _
    · exact (hpw.2 (Nat.le_of_not_lt hlt)).ext
  have hlv : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → x.sb ≤ u →
      (x.st.node? u).isSome = true :=
    fun k c'' u hc'' hu hge => (hb.live k c'' hc'' u hu hge).2
  have hkeep : ∀ u, RenOK x gh u → rhoT gh h' u = gh.rho u :=
    fun u hu => rho_keep hwf0 (fun hge => (hlive hge).2) hpw hu
  have hstep : ∀ k (c'' : CInfoH) u, x.fe.base.consts[k]? = some c'' → u ∈ c''.hs → RenOK x gh u →
      RenOK x (gType gh k0 c st' img' vi' h') u :=
    fun k c'' u hc'' hu hr => renOK_step hwf0 hinv.wf hext (hlv k c'' u hc'' hu) (hkeep u hr) hr
  have hnew : RenOK x (gType gh k0 c st' img' vi' h') (hdrW gh 2).toNat := by
    have e : rhoT gh h' (hdrW gh 2).toNat = h'.toNat := by simp [rhoT, rhoAfter]
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · have hp := hpw.2 hge
      show rhoT gh h' (hdrW gh 2).toNat < st'.top ∧
        denoteAgree x.st st' (hdrW gh 2).toNat (rhoT gh h' (hdrW gh 2).toNat)
      rw [e]; exact ⟨hp.live, hp.agree⟩
    · show rhoT gh h' (hdrW gh 2).toNat = (hdrW gh 2).toNat
      rw [e]; exact (hpw.1 hlt).1
  have hnmren : RenOK x gh c.cv.name := hinv.renamed_cur k0 c gh.i hc ho rfl c.cv.name (by simp)
  have ka : KAgree gh.e.ews (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i c := ConLecheX86.Prove.Cap16.TopCrec.lo_kAgree hj htl (Or.inr rfl)
  have hw1 : (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (gh.i + 1) 0 = gh.e.ews.getD (gh.i + 1) 0 :=
    ConLecheX86.Prove.Cap16.TopCrec.lo_out hj (gh.i + 1) (by lia)
  have hrT : rhoT gh h' c.cv.type = h'.toNat := by rw [← hty]; simp [rhoT, rhoAfter]
  have hcrec0 : CRecOK (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.e.et gh.i (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hcrec
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · show fld ((setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (gh.i + 1) 0) 0 32 = (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.name
      rw [hw1]; simpa [ConLecheX86.Prove.Cap16.TopCrec.rowT] using h1
    · show ListAt (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.e.et
        (fld ((setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (gh.i + 1) 0) 32 32) (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.lps
      rw [hw1]
      have e : (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.lps = c.cv.lps := by simp [ConLecheX86.Prove.Cap16.TopCrec.rowT]
      rw [e]
      exact EnvFrame.ListAt.frame h2 (ConLecheX86.Prove.Cap16.TopCrec.lo_run hj htl.2.1 (Or.inr rfl))
    · show fld ((setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (gh.i + 2) 0) 0 32 = (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.type
      rw [ConLecheX86.Prove.Cap16.TopCrec.lo_lo hj]; simp [ConLecheX86.Prove.Cap16.TopCrec.rowT, hrT]
    · show KindAt (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.e.et gh.i (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c)
      unfold ConLecheX86.Prove.Cap16.TopCrec.rowT; rw [ConLecheX86.Prove.Cap16.TopCrec.kindAt_withCv]
      exact KindAt.kframe h4 ka
  have htl0 : TailsIn (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c) := by
    refine ⟨by rw [ka.size_eq]; exact htl.1, ?_, ?_, ?_⟩
    · rw [hw1]
      have e : (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.lps = c.cv.lps := by simp [ConLecheX86.Prove.Cap16.TopCrec.rowT]
      rw [e]
      have h2 := htl.2.1
      unfold InTile at h2 ⊢; rw [ka.size_eq]; exact h2
    · unfold ConLecheX86.Prove.Cap16.TopCrec.rowT; rw [ConLecheX86.Prove.Cap16.TopCrec.kTails_withCv]; exact KTails.kframe htl.2.2.1 ka
    · unfold TailsApart
      rw [ConLecheX86.Prove.Cap16.TopCrec.tailRuns_rowT, tailRuns_kframe ka (by rw [hw1])]
      exact htl.2.2.2
  have hr1 : EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  have hw0 : WAgree gh.e.ews (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) 0 1 := ConLecheX86.Prove.Cap16.TopCrec.lo_w0 hj (Or.inr rfl)
  have hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q →
      (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => ConLecheX86.Prove.Cap16.TopCrec.lo_outside hj htl.1 (Or.inr rfl) q hq
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (gType gh k0 c st' img' vi' h').V.consts.size = gh.V.consts.size := Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (gType gh k0 c st' img' vi' h').V.consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (gType gh k0 c st' img' vi' h').V.consts[k0]? = some (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 → (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    have := Option.some.inj h0
    subst this
    simp [ConLecheX86.Prove.Cap16.TopCrec.rowT]
  have hsize0 : crecSize (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i = crecSize gh.e.ews gh.i := ka.size_eq
  have htk0 : tableOfK ⟨(gType gh k0 c st' img' vi' h').V, [], x.fe.wk⟩ (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h'])
      gh.e.off k0 = tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off k0 := by
    simp only [tableOfK, hc0', hrow, hgo, ka.kind_eq, ka.c5_eq]
    by_cases hif : kindOf gh.e.ews gh.i = 4 ∧ c5Of gh.e.ews gh.i ≠ 0
    · rw [if_pos hif, if_pos hif]
      obtain ⟨v, capsF2, rfl⟩ := ind_of_kind hcrec.2.2.2.2 hif.1
      have hrun : WAgree gh.e.ews (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) (c5Of gh.e.ews gh.i)
          (c5Of gh.e.ews gh.i + tableWords (fld (gh.e.ews.getD (c5Of gh.e.ews gh.i) 0) 32 32)) :=
        ka.run (fun q hq => Or.inr (Or.inr ⟨hif.2, hq⟩))
      rw [tableAt_frame hrun, ConLecheX86.Prove.Cap16.TopCrec.tableAt_rowT]
    · rw [if_neg hif, if_neg hif]
  have htabs := tables_of_write hr1 hgo hw0 hout htails hsize hrowne rfl htk0
  have htin0 : kindOf (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i = 4 →
      c5Of (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i ≠ 0 →
      c5Of (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i +
        tableWords (fld ((setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD
          (c5Of (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i) 0) 32 32) ≤ gh.e.et := by
    intro h4 h5
    rw [ka.kind_eq] at h4; rw [ka.c5_eq] at h5 ⊢
    obtain ⟨v, capsF2, rfl⟩ := ind_of_kind hcrec.2.2.2.2 h4
    have wc : (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (c5Of gh.e.ews gh.i) 0 =
        gh.e.ews.getD (c5Of gh.e.ews gh.i) 0 :=
      ka.runs _ (Or.inr (Or.inr ⟨h5, Nat.le_refl _, by unfold tableWords; lia⟩))
    rw [wc]
    exact hr1.tables_in k0 _ gh.i hrow hgo h4 h5
  have hne0 : ∀ q, q ≠ gh.i + 2 → (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => ConLecheX86.Prove.Cap16.TopCrec.lo_out hj q hq
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i
      (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c) :=
    ((hr1.laid k0 _ gh.i hrow hgo).of_except hcrec hne0).rename (ConLecheX86.Prove.Cap16.TopCrec.shape_rowT (rhoT gh h') c)
  have hthm00 : kindOf (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i = 3 →
      u32At (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) (gh.i + 2) 1 = 0 := by
    intro h3
    rw [ka.kind_eq] at h3
    show fld ((setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']).getD (gh.i + 2) 0) 32 32 = 0
    rw [ka.w2hi]
    exact hr1.thm0 k0 gh.i hgo h3
  have hrep : EnvRep st' ⟨(gType gh k0 c st' img' vi' h').V, [], x.fe.wk⟩ img'
      { gh.e with ews := setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h'] } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 (ConLecheX86.Prove.Cap16.TopCrec.lo_len hj) hgo hw0 hout htails hsize hrowne hc0' hcrec0 hlaid0 hthm00 hname0 hsize0
      htabs htin0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  have hother : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i →
      TileAgree gh.e.ews (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) o := by
    intro k o hoff hne
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk : k ≠ k0 := fun e => hne (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
    exact tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout
  have hrowof : ∀ (k o : Nat), x.e.off[k]? = some o → ∃ c'', gh.V.consts[k]? = some c'' := by
    intro k o hoff
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkz : k < gh.V.consts.size := by
      rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
    exact ⟨_, Array.getElem?_eq_getElem hkz⟩
  refine
    { scan_lo := hinv.scan_lo, scan_hi := hinv.scan_hi, boundary := hinv.boundary,
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_, view_cur := ?_, view_above := ?_,
      keeps_low := ?_, entries := hok'.wf.span, index := hok'.wf.index, wf := hok'.wf,
      children := fun h v _ _ hn => kids_live hok'.wf hn,
      grow := ConLecheX86.F2.Prove.Cap16.TopValue.grow_trans hinv.grow hgr', imgok := hok', litres := hlr', thm_low := ?_,
      arena := hok'.arena, payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old,
      img_top := hok'.top, img_limit := ?_, in_zone := ?_, rep := hrep,
      geom := ⟨g1, (ConLecheX86.Prove.Cap16.TopCrec.lo_len hj).trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et, off := hinv.off,
      word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := hpw.packed hinv.packed,
      grows := hinv.grows.trans hpw.grows, c5_eq := ?_,
      cache := ConLecheX86.F2.Prove.Cap16.TopValue.cz_carry hinv.wf hinv.imgok hgr' hok'.wf (ConLecheX86.F2.Prove.Cap16.TopValue.cz_keepsW hpw).1 hinv.cache hcz' }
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
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hstep k c _ hc (by cases c <;> simp [CInfoH.hs, CValH.hs, CInfoH.cv]) hnmren
    · rw [← hty]; exact hnew
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; have hlt' : o < gh.i := hlt; lia
    show (gType gh k0 c st' img' vi' h').V.consts[k]? = _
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
    show (gType gh k c st' img' vi' h').V.consts[k]? = _
    rw [hc0', hc]; rfl
  ·
    intro k o hoff hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; have hlt' : gh.i < o := hlt; lia
    show (gType gh k0 c st' img' vi' h').V.consts[k]? = _
    rw [hrowne k hne]; exact hinv.view_above k o hoff hlt
  ·
    intro h h1 h2
    show st'.nodes[h]? = x.st.nodes[h]?
    rw [← hinv.keeps_low h h1 h2]
    by_cases hlt : (hdrW gh 2).toNat < x.sb
    · rw [(hpw.1 hlt).2]
    · have g := hinv.grow.top
      rw [hinv.img_top] at g
      exact (hpw.2 (Nat.le_of_not_lt hlt)).keeps h h1 (Nat.lt_of_lt_of_le h2 g)
  ·
    intro k o hoff hk3
    show u32At (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) (o + 2) 1 < x.sb
    have hk3' : kindOf gh.e.ews o = 3 := by
      by_cases hoi : o = gh.i
      · subst hoi; rw [← ka.kind_eq]; exact hk3
      · have := (kind_c5_frame (hother k o hoff hoi) (by
          obtain ⟨c'', hc''⟩ := hrowof k o hoff
          exact (hinv.tails k c'' o hc'' hoff).1)).1
        rw [← this]; exact hk3
    rw [u32At_hi]
    by_cases hoi : o = gh.i
    · subst hoi
      rw [ConLecheX86.Prove.Cap16.TopCrec.lo_hi hj, ← u32At_hi]
      exact hinv.thm_low k gh.i hoff hk3'
    · rw [ConLecheX86.Prove.Cap16.TopCrec.lo_out hj (o + 2) (by lia), ← u32At_hi]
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
    show u32At (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) 0 0 = 0
    rw [u32At_00, ConLecheX86.Prove.Cap16.TopCrec.lo_out hj 0 (by lia), ← u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk : k = k0
    · subst hkk
      have hco : c'' = ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') c := by
        have h1 : (gType gh k c st' img' vi' h').V.consts[k]? = some c'' := hc''
        rw [hc0'] at h1; exact (Option.some.inj h1).symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco; subst hoo
      exact htl0
    · have h1 : (gType gh k0 c st' img' vi' h').V.consts[k]? = some c'' := hc''
      rw [hrowne k hkk] at h1
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout)
  ·
    intro k o hoff hle
    show FireAtW (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) o
    by_cases hoi : o = gh.i
    · subst hoi
      have hkk : k = k0 := off_inj hmono hoff ho
      subst hkk
      exact FireAtW.kframe (hinv.fire_at_cur k gh.i hoff hle) hcrec ka
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireAtW.frame (hinv.fire_at_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k o hoff hle
    show FireLive (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi
      have hkk : k = k0 := off_inj hmono hoff ho
      subst hkk
      exact FireLive.kframe (hinv.fire_cur k gh.i hoff hle) hcrec ka
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireLive.frame (hinv.fire_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : o < gh.i := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some (c''.mapH gh.rho) := by rw [hinv.view_below k o hoff hlt', hc'']; rfl
    have hT := TabRow.frame (hinv.tab_below k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
    show TabRow (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) o (c''.mapH (rhoT gh h'))
      ((entryTab x o c'').mapH (rhoT gh h'))
    rw [mapH_congr (fun u hu => hkeep u (hinv.renamed_below k c'' o hc'' hoff hlt' u hu)),
      ptab_congr (fun u hu => hkeep u (hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu))]
    exact hT
  ·
    intro k c'' o hc'' hoff heq h4 h5
    have heq' : o = gh.i := heq
    subst heq'
    have hkk : k = k0 := off_inj hmono hoff ho
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    refine ⟨fun h => absurd h ConLecheX86.Prove.Cap16.TopCrec.not_isMapH_rowT, fun _ => ?_⟩
    obtain ⟨t4, t5, tT⟩ := (hinv.tab_cur k c gh.i hc ho rfl h4 h5).2 not_isMapH_id
    obtain ⟨v, capsF2, rfl⟩ := ind_of_kind hcrec.2.2.2.2 t4
    have hrun : WAgree gh.e.ews (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) (c5Of gh.e.ews gh.i)
        (c5Of gh.e.ews gh.i + tableWords (fld (gh.e.ews.getD (c5Of gh.e.ews gh.i) 0) 32 32)) :=
      ka.run (fun q hq => Or.inr (Or.inr ⟨t5, hq⟩))
    show TabRow (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) gh.i (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') (.indInfo v capsF2))
      (entryTab x gh.i (ConLecheX86.Prove.Cap16.TopCrec.rowT (rhoT gh h') (.indInfo v capsF2)))
    refine ⟨by rw [ka.kind_eq]; exact t4, by rw [ka.c5_eq]; exact t5, ?_⟩
    unfold entryTab
    rw [ka.c5_eq, tableAt_frame hrun, ConLecheX86.Prove.Cap16.TopCrec.tableAt_rowT, ConLecheX86.Prove.Cap16.TopCrec.tableAt_rowT]
    exact tT
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : gh.i < o := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨_, hmap⟩
    · have hlt' : o < gh.i := hlt
      have hr := hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu
      exact renOK_step hwf0 hinv.wf hext (fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2)
        (hkeep u hr) hr
    · exact absurd hmap ConLecheX86.Prove.Cap16.TopCrec.not_isMapH_rowT

  ·
    intro k o hoff
    show c5Of (setHalves gh.e.ews (ConLecheX86.Prove.Cap16.TopCrec.loJ gh.i 2) [h']) o = c5Of x.e.ews o
    by_cases hoi : o = gh.i
    · subst hoi
      rw [ka.c5_eq]; exact hinv.c5_eq k gh.i hoff
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      rw [(kind_c5_frame (hother k o hoff hoi) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.TopCrec
