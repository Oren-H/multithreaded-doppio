import ConLecheX86.F2.FlushCone.Cap16.TopCrecHdr
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.FlushCone.Cap16.PartLaidRun
import ConLecheX86.FlushCone.Cap16.RecFrame
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.TopCanon
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.TopCrecList

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopCrec

variable [X86WP.XHost]

open ConLecheX86.Prove.Cap16.Top (mapCv TabRow not_isMapH_mapCv frame)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopValue

/-! ## Part A. The store along a run; the words of a run -/

theorem pw_keeps {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; intro _ _ _; rfl
  · exact (hw.2 (Nat.le_of_not_lt hl)).keeps

theorem pl_keeps {sb : Nat} {src st st' : Store} {L L' : List Handle} (hl : PromotedList sb src st st' L L') :
    KeepsBelow st st' sb := by
  induction hl with
  | nil => intro _ _ _; rfl
  | cons hw _ ih =>
    intro h h1 h2
    rw [ih h h1 (Nat.lt_of_lt_of_le h2 (pw_ext hw).top), pw_keeps hw h h1 h2]

/-! ## Part B. The level list's run is apart from the kind runs -/

/-! ## Part C. Rows -/

/-! ## Part D. The ghost after the list -/

def lpsOff {V : Tables2} (gh : Ghost V) : Nat := fld (gh.e.ews.getD (gh.i + 1) 0) 32 32

/-- The first half the list call writes: the one after the count. -/
def lpsJ {V : Tables2} (gh : Ghost V) : Nat := 2 * lpsOff gh + 1

/-- The renaming after the list. -/
abbrev rhoL {V : Tables2} (gh : Ghost V) (c : CInfoH) (vs : List (BitVec 32)) : Handle → Handle :=
  rhoList gh.rho c.cv.lps (vs.map (·.toNat))

def vList {V : Tables2} (gh : Ghost V) (k0 : Nat) (c : CInfoH) (vs : List (BitVec 32)) : Array CInfoH :=
  gh.V.consts.setIfInBounds k0 (mapCv (rhoL gh c vs) c)

def gList {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (c : CInfoH) (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (vs : List (BitVec 32)) : Ghost V :=
  { st := st', img := img', vi := vi', e := gh.e.setHalves (lpsJ gh) vs,
    V := ⟨vList gh k0 c vs, ((List.range (vList gh k0 c vs).size).filterMap
      (tableOfK ⟨⟨vList gh k0 c vs, gh.V.tables⟩, [], x.fe.wk⟩ (setHalves gh.e.ews (lpsJ gh) vs) gh.e.off)).toArray⟩,
    rho := rhoL gh c vs, i := gh.i, sc := gh.sc }

set_option maxHeartbeats 8000000 in
/-- **The invariant after the level list**, for the ghost `gList`: from the invariant after the type, the
entry's boundary facts, a list offset that is 0 only for the empty list, and the list call's post. -/
theorem list_inv {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtType x gh)
    {k0 : Nat} {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hp0 : lpsOff gh = 0 → c.cv.lps = [])
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {vs : List (BitVec 32)}
    (hpl : PromotedList x.sb x.st gh.st st' c.cv.lps (vs.map (·.toNat))) (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us gh.sc.old) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtArm x (gList x gh k0 c st' img' vi' vs) := by
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (rowT gh.rho c) := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hwf0 : x.st.WF2 := hinv.scratch.1
  have hlenL : vs.length = c.cv.lps.length := by have := hpl.length_eq; simp at this; lia
  have hlps : (rowT gh.rho c).cv.lps = c.cv.lps := by simp [rowT]
  have hnmT : (rowT gh.rho c).cv.name = c.cv.name := by simp [rowT]
  have htyT : (rowT gh.rho c).cv.type = gh.rho c.cv.type := by simp [rowT]
  have hLA : ListAt gh.e.ews gh.e.et (lpsOff gh) c.cv.lps := by
    have := hcrec.2.2.1; rw [hlps] at this; exact this
  have hIT : InTile gh.e.ews gh.i (lpsOff gh) (listWords c.cv.lps.length) := by
    have := htl.2.1; rw [hlps] at this; exact this
  have hne0 : c.cv.lps ≠ [] → lpsOff gh ≠ 0 := fun hne h0 => hne (hp0 h0)
  have h6p : c.cv.lps ≠ [] →
      gh.i + 6 ≤ lpsOff gh ∧ lpsOff gh + listWords c.cv.lps.length ≤ gh.i + crecSize gh.e.ews gh.i := by
    intro hne
    rcases hIT with h | ⟨h, _⟩ | h
    · unfold listWords at h; lia
    · exact absurd h (hne0 hne)
    · exact h
  have hj : lpsJ gh + vs.length ≤ 2 * gh.e.ews.length := by
    have h1 := hLA.1; have h2 := hinv.rep.et_le
    simp only [lpsJ, listWords] at h1 ⊢; lia
  have hwo : ∀ q, q < lpsOff gh ∨ lpsOff gh + listWords c.cv.lps.length ≤ q →
      (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 := by
    intro q hq
    refine getD_setHalves_out _ _ _ hj q ?_
    simp only [lpsJ, listWords] at hq ⊢; lia
  have hall : c.cv.lps = [] → ∀ q, (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 := by
    intro he q
    have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlenL, he])
    subst hv0
    exact ConLecheX86.Prove.Cap16.TopCrec.setHalves_nil_getD _ _ (by simpa using hj) q
  have hwo' : ∀ q, (c.cv.lps ≠ [] → q < lpsOff gh ∨ lpsOff gh + listWords c.cv.lps.length ≤ q) →
      (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 := by
    intro q hq
    by_cases he : c.cv.lps = []
    · exact hall he q
    · exact hwo q (hq he)
  have hhdr : ∀ d, d < 6 → (setHalves gh.e.ews (lpsJ gh) vs).getD (gh.i + d) 0 = gh.e.ews.getD (gh.i + d) 0 :=
    fun d hd => hwo' _ (fun hne => Or.inl (by have := h6p hne; lia))
  have hkr : ∀ q, KRuns gh.e.ews gh.i (rowT gh.rho c) q →
      (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 := by
    intro q hq
    by_cases hL0 : c.cv.lps.length = 0
    · have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (by lia)
      subst hv0
      exact ConLecheX86.Prove.Cap16.TopCrec.setHalves_nil_getD _ _ (by simpa using hj) q
    · have hne : c.cv.lps ≠ [] := fun he => hL0 (by simp [he])
      have := ConLecheX86.Prove.Cap16.TopCrec.lps_apart hcrec htl (hinv.fire_at_cur k0 gh.i ho (Nat.le_refl _)) (by rw [hlps]; exact hL0)
        (hne0 hne) q hq
      rw [hlps] at this
      exact hwo q this
  have ka : KAgree gh.e.ews (setHalves gh.e.ews (lpsJ gh) vs) gh.i (rowT gh.rho c) := by
    have w0 := hhdr 0 (by lia)
    simp only [Nat.add_zero] at w0
    exact ConLecheX86.Prove.Cap16.EnvFrame.KAgree.of_out w0 (by rw [hhdr 2 (by lia)]) (hhdr 3 (by lia)) (hhdr 4 (by lia)) (hhdr 5 (by lia))
      hkr
  have hlvc : ∀ h ∈ c.cv.lps, x.sb ≤ h → (x.st.node? h).isSome :=
    fun h hh hge => (hb.live k0 c hc h (ConLecheX86.Prove.Cap16.TopCrec.lps_mem_hs c hh) hge).2
  obtain ⟨hwf', hext, hkeepR, hren, hidx⟩ := ren_list hwf0 hpl gh rfl hinv.wf hlvc (Ready x gh) (fun u hu => hu)
  have hrenG : ∀ u, Ready x gh u ∨ u ∈ c.cv.lps → RenOK x (gList x gh k0 c st' img' vi' vs) u := hren
  have hkeepG : ∀ u, Ready x gh u → rhoL gh c vs u = gh.rho u := hkeepR
  have hmapL : c.cv.lps.map (rhoL gh c vs) = vs.map (·.toNat) :=
    map_rhoList (by simp [hlenL]) hidx
  have hnmR : Ready x gh c.cv.name :=
    ⟨hinv.renamed_cur k0 c gh.i hc ho rfl c.cv.name (by simp),
      fun hge => (hb.live k0 c hc _ (ConLecheX86.Prove.Cap16.TopCrec.name_mem_hs c) hge).2⟩
  have htyR : Ready x gh c.cv.type :=
    ⟨hinv.renamed_cur k0 c gh.i hc ho rfl c.cv.type (by simp),
      fun hge => (hb.live k0 c hc _ (ConLecheX86.Prove.Cap16.TopCrec.type_mem_hs c) hge).2⟩
  have hnm : rhoL gh c vs c.cv.name = c.cv.name :=
    (hrenG c.cv.name (Or.inl hnmR)).2 (hb.name_low k0 c hc)
  have hty : rhoL gh c vs c.cv.type = gh.rho c.cv.type := hkeepG _ htyR
  have hbelow : ∀ k (c'' : CInfoH) o u, x.fe.base.consts[k]? = some c'' → x.e.off[k]? = some o → o < gh.i →
      u ∈ c''.hs → Ready x gh u :=
    fun k c'' o u hc'' ho'' hlt hu =>
      ⟨hinv.renamed_below k c'' o hc'' ho'' hlt u hu, fun hge => (hb.live k c'' hc'' u hu hge).2⟩
  have hcrec0 : CRecOK (setHalves gh.e.ews (lpsJ gh) vs) gh.e.et gh.i (mapCv (rhoL gh c vs) c) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hcrec
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · show fld ((setHalves gh.e.ews (lpsJ gh) vs).getD (gh.i + 1) 0) 0 32 = (mapCv (rhoL gh c vs) c).cv.name
      rw [hhdr 1 (by lia), cv_mapCv]
      simp only [CValH.mapH]
      rw [hnm, ← hnmT]; exact h1
    · show ListAt (setHalves gh.e.ews (lpsJ gh) vs) gh.e.et
        (fld ((setHalves gh.e.ews (lpsJ gh) vs).getD (gh.i + 1) 0) 32 32) (mapCv (rhoL gh c vs) c).cv.lps
      rw [hhdr 1 (by lia), cv_mapCv]
      show ListAt (setHalves gh.e.ews (lpsJ gh) vs) gh.e.et (lpsOff gh) (c.cv.lps.map (rhoL gh c vs))
      rw [hmapL]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_map, hlenL]; exact hLA.1
      · rw [List.length_map, hlenL, ConLecheX86.Prove.Cap16.TopCrec.u32At_halves,
          halves_getD_out _ _ _ hj _ (by simp only [lpsJ]; lia), ← ConLecheX86.Prove.Cap16.TopCrec.u32At_halves]
        exact hLA.2.1
      · intro i hi
        have hi' : i < vs.length := by simpa using hi
        rw [ConLecheX86.Prove.Cap16.TopCrec.u32At_halves, show 2 * lpsOff gh + (i + 1) = lpsJ gh + i by simp only [lpsJ]; lia,
          halves_getD_in _ _ _ hj i hi', List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    · show fld ((setHalves gh.e.ews (lpsJ gh) vs).getD (gh.i + 2) 0) 0 32 = (mapCv (rhoL gh c vs) c).cv.type
      rw [hhdr 2 (by lia), cv_mapCv]
      simp only [CValH.mapH]
      rw [hty, ← htyT]; exact h3
    · show KindAt (setHalves gh.e.ews (lpsJ gh) vs) gh.e.et gh.i (mapCv (rhoL gh c vs) c)
      rw [ConLecheX86.Prove.Cap16.TopCrec.kindAt_mapCv]
      have := ConLecheX86.Prove.Cap16.EnvFrame.KindAt.kframe h4 ka
      rw [ConLecheX86.Prove.Cap16.TopCrec.kindAt_rowT] at this; exact this
  have htl0 : TailsIn (setHalves gh.e.ews (lpsJ gh) vs) gh.i (mapCv (rhoL gh c vs) c) := by
    refine ⟨by rw [ka.size_eq]; exact htl.1, ?_, ?_, ?_⟩
    · rw [hhdr 1 (by lia), cv_mapCv]
      show InTile (setHalves gh.e.ews (lpsJ gh) vs) gh.i (lpsOff gh) (listWords (c.cv.lps.map (rhoL gh c vs)).length)
      rw [List.length_map]
      unfold InTile; rw [ka.size_eq]; exact hIT
    · rw [ConLecheX86.Prove.Cap16.TopCrec.kTails_mapCv]
      have := ConLecheX86.Prove.Cap16.EnvFrame.KTails.kframe htl.2.2.1 ka
      rw [ConLecheX86.Prove.Cap16.TopCrec.kTails_rowT] at this; exact this
    · unfold TailsApart
      rw [ConLecheX86.Prove.Cap16.TopCrec.tailRuns_mapCv, ← tailRuns_rowT _ _ gh.rho c, tailRuns_kframe ka (by rw [hhdr 1 (by lia)])]
      exact htl.2.2.2
  have hr1 : EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  have hw0 : WAgree gh.e.ews (setHalves gh.e.ews (lpsJ gh) vs) 0 1 :=
    fun q h1 h2 => hwo' q (fun hne => Or.inl (by have := h6p hne; lia))
  have hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q →
      (setHalves gh.e.ews (lpsJ gh) vs).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => hwo' q (fun hne => by have := h6p hne; lia)
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (gList x gh k0 c st' img' vi' vs).V.consts.size = gh.V.consts.size := Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (gList x gh k0 c st' img' vi' vs).V.consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (gList x gh k0 c st' img' vi' vs).V.consts[k0]? = some (mapCv (rhoL gh c vs) c) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 → (mapCv (rhoL gh c vs) c).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    have := Option.some.inj h0
    subst this
    rw [cv_mapCv, hnmT]
    exact hnm
  have hsize0 : crecSize (setHalves gh.e.ews (lpsJ gh) vs) gh.i = crecSize gh.e.ews gh.i := ka.size_eq
  have htabs : (gList x gh k0 c st' img' vi' vs).V.tables.toList =
      (List.range (gList x gh k0 c st' img' vi' vs).V.consts.size).filterMap
        (tableOfK ⟨(gList x gh k0 c st' img' vi' vs).V, [], x.fe.wk⟩ (setHalves gh.e.ews (lpsJ gh) vs) gh.e.off) := by
    have hf : tableOfK ⟨⟨vList gh k0 c vs, gh.V.tables⟩, [], x.fe.wk⟩ (setHalves gh.e.ews (lpsJ gh) vs) gh.e.off =
        tableOfK ⟨(gList x gh k0 c st' img' vi' vs).V, [], x.fe.wk⟩ (setHalves gh.e.ews (lpsJ gh) vs) gh.e.off :=
      funext fun k => rfl
    show ((List.range (vList gh k0 c vs).size).filterMap
      (tableOfK ⟨⟨vList gh k0 c vs, gh.V.tables⟩, [], x.fe.wk⟩ (setHalves gh.e.ews (lpsJ gh) vs) gh.e.off)).toArray.toList
      = _
    rw [List.toList_toArray, hf]
    rfl
  have htin0 : kindOf (setHalves gh.e.ews (lpsJ gh) vs) gh.i = 4 →
      c5Of (setHalves gh.e.ews (lpsJ gh) vs) gh.i ≠ 0 →
      c5Of (setHalves gh.e.ews (lpsJ gh) vs) gh.i +
        tableWords (fld ((setHalves gh.e.ews (lpsJ gh) vs).getD
          (c5Of (setHalves gh.e.ews (lpsJ gh) vs) gh.i) 0) 32 32) ≤ gh.e.et := by
    intro h4 h5
    rw [ka.kind_eq] at h4; rw [ka.c5_eq] at h5 ⊢
    have hk4 := hcrec.2.2.2.2
    rw [ConLecheX86.Prove.Cap16.TopCrec.kindAt_rowT] at hk4
    obtain ⟨v, capsF2, rfl⟩ := ind_of_kind hk4 h4
    have wc : (setHalves gh.e.ews (lpsJ gh) vs).getD (c5Of gh.e.ews gh.i) 0 =
        gh.e.ews.getD (c5Of gh.e.ews gh.i) 0 := by
      apply ka.runs
      rw [ConLecheX86.Prove.Cap16.TopCrec.kRuns_rowT]
      exact Or.inr (Or.inr ⟨h5, Nat.le_refl _, by unfold tableWords; lia⟩)
    rw [wc]
    exact hr1.tables_in k0 _ gh.i hrow hgo h4 h5
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut (setHalves gh.e.ews (lpsJ gh) vs) gh.i
      (mapCv (rhoL gh c vs) c) :=
    ConLecheX86.Prove.Cap16.LaidRun.laidOut_mk_of_laid htl0 (hr1.laid k0 _ gh.i hrow hgo) hcrec ka
  have hthm0 : kindOf (setHalves gh.e.ews (lpsJ gh) vs) gh.i = 3 →
      u32At (setHalves gh.e.ews (lpsJ gh) vs) (gh.i + 2) 1 = 0 :=
    ConLecheX86.Prove.Cap16.LaidRun.thm0_kframe ka (hr1.thm0 k0 gh.i hgo)
  have hrep : EnvRep st' ⟨(gList x gh k0 c st' img' vi' vs).V, [], x.fe.wk⟩ img'
      { gh.e with ews := setHalves gh.e.ews (lpsJ gh) vs } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 (length_setHalves _ _ _ hj) hgo hw0 hout htails hsize hrowne hc0' hcrec0 hlaid0 hthm0
      hname0 hsize0 htabs htin0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  have hother : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i →
      TileAgree gh.e.ews (setHalves gh.e.ews (lpsJ gh) vs) o := by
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
      geom := ⟨g1, (length_setHalves _ _ _ hj).trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et,
      off := hinv.off, word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := hpl.packed hinv.packed,
      grows := hinv.grows.trans hpl.grows, c5_eq := ?_,
      cache := ConLecheX86.F2.Prove.Cap16.TopValue.cz_carry hinv.wf hinv.imgok hgr' hok'.wf (ConLecheX86.F2.Prove.Cap16.TopValue.cz_keepsL hpl).1 hinv.cache hcz' }
  ·
    intro k c'' o hc'' ho'' hlt u hu
    exact hrenG u (Or.inl (hbelow k c'' o u hc'' ho'' hlt hu))
  ·
    intro k c'' o hc'' ho'' heq u hu
    subst heq
    have hkk : k = k0 := off_inj hmono ho'' ho
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    simp only [CValH.hs, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact hrenG _ (Or.inl hnmR)
    · exact hrenG _ (Or.inl htyR)
    · exact hrenG u (Or.inr hu)
  ·
    intro k o hoff hlt
    have hlt' : o < gh.i := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (gList x gh k0 c st' img' vi' vs).V.consts[k]? = _
    rw [hrowne k hne, hinv.view_below k o hoff hlt']
    cases hck : x.fe.base.consts[k]? with
    | none => rfl
    | some c'' =>
      exact congrArg some (mapH_congr (fun u hu => hkeepG u (hbelow k c'' o u hck hoff hlt' hu))).symm
  ·
    intro k o hoff heq
    subst heq
    have hkk : k = k0 := off_inj hmono hoff ho
    subst hkk
    show (gList x gh k c st' img' vi' vs).V.consts[k]? = _
    rw [hc0', hc]; rfl
  ·
    intro k o hoff hlt
    have hlt' : gh.i < o := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (gList x gh k0 c st' img' vi' vs).V.consts[k]? = _
    rw [hrowne k hne]; exact hinv.view_above k o hoff hlt'
  ·
    intro h h1 h2
    show st'.nodes[h]? = x.st.nodes[h]?
    rw [← hinv.keeps_low h h1 h2]
    have g := hinv.grow.top
    rw [hinv.img_top] at g
    exact pl_keeps hpl h h1 (Nat.lt_of_lt_of_le h2 g)
  ·
    intro k o hoff hk3
    show u32At (setHalves gh.e.ews (lpsJ gh) vs) (o + 2) 1 < x.sb
    by_cases hoi : o = gh.i
    · subst hoi
      have hk3' : kindOf gh.e.ews gh.i = 3 := by rw [← ka.kind_eq]; exact hk3
      rw [u32At_hi, hhdr 2 (by lia), ← u32At_hi]
      exact hinv.thm_low k gh.i hoff hk3'
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have h6 := (hinv.tails k c'' o hc'' hoff).1
      have hta := hother k o hoff hoi
      have hk3' : kindOf gh.e.ews o = 3 := by rw [← (kind_c5_frame hta h6).1]; exact hk3
      rw [u32At_hi, hta.hdr h6 2 (by lia), ← u32At_hi]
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
    show u32At (setHalves gh.e.ews (lpsJ gh) vs) 0 0 = 0
    rw [u32At_00, hwo' 0 (fun hne => Or.inl (by have := h6p hne; lia)), ← u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk : k = k0
    · subst hkk
      have hco : c'' = mapCv (rhoL gh c vs) c := by
        have h1 : (gList x gh k c st' img' vi' vs).V.consts[k]? = some c'' := hc''
        rw [hc0'] at h1; exact (Option.some.inj h1).symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco; subst hoo
      exact htl0
    · have h1 : (gList x gh k0 c st' img' vi' vs).V.consts[k]? = some c'' := hc''
      rw [hrowne k hkk] at h1
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw0 hout)
  ·
    intro k o hoff hle
    show FireAtW (setHalves gh.e.ews (lpsJ gh) vs) o
    by_cases hoi : o = gh.i
    · subst hoi
      have hkk : k = k0 := off_inj hmono hoff ho
      subst hkk
      exact ConLecheX86.Prove.Cap16.EnvFrame.FireAtW.kframe (hinv.fire_at_cur k gh.i hoff hle) hcrec ka
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireAtW.frame (hinv.fire_at_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k o hoff hle
    show FireLive (setHalves gh.e.ews (lpsJ gh) vs) x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi
      have hkk : k = k0 := off_inj hmono hoff ho
      subst hkk
      exact ConLecheX86.Prove.Cap16.EnvFrame.FireLive.kframe (hinv.fire_cur k gh.i hoff hle) hcrec ka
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
    show TabRow (setHalves gh.e.ews (lpsJ gh) vs) o (c''.mapH (rhoL gh c vs))
      ((entryTab x o c'').mapH (rhoL gh c vs))
    rw [mapH_congr (fun u hu => hkeepG u (hbelow k c'' o u hc'' hoff hlt' hu)),
      ptab_congr (fun u hu => hkeepG u ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
        fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)]
    exact hT
  ·
    intro k c'' o hc'' hoff heq h4 h5
    have heq' : o = gh.i := heq
    subst heq'
    have hkk : k = k0 := off_inj hmono hoff ho
    subst hkk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    refine ⟨fun h => absurd h not_isMapH_mapCv, fun _ => ?_⟩
    obtain ⟨t4, t5, tT⟩ := (hinv.tab_cur k c gh.i hc ho rfl h4 h5).2 not_isMapH_rowT
    have hk4 := hcrec.2.2.2.2
    rw [ConLecheX86.Prove.Cap16.TopCrec.kindAt_rowT] at hk4
    obtain ⟨v, capsF2, rfl⟩ := ind_of_kind hk4 t4
    have hrun : WAgree gh.e.ews (setHalves gh.e.ews (lpsJ gh) vs) (c5Of gh.e.ews gh.i)
        (c5Of gh.e.ews gh.i + tableWords (fld (gh.e.ews.getD (c5Of gh.e.ews gh.i) 0) 32 32)) :=
      ka.run (fun q hq => by rw [ConLecheX86.Prove.Cap16.TopCrec.kRuns_rowT]; exact Or.inr (Or.inr ⟨t5, hq⟩))
    show TabRow (setHalves gh.e.ews (lpsJ gh) vs) gh.i (mapCv (rhoL gh (.indInfo v capsF2) vs) (.indInfo v capsF2))
      (entryTab x gh.i (mapCv (rhoL gh (.indInfo v capsF2) vs) (.indInfo v capsF2)))
    refine ⟨by rw [ka.kind_eq]; exact t4, by rw [ka.c5_eq]; exact t5, ?_⟩
    unfold entryTab
    rw [ka.c5_eq, tableAt_frame hrun]
    exact ConLecheX86.Prove.Cap16.TopCrec.tableAt_swap _ tT
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : gh.i < o := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow (setHalves gh.e.ews (lpsJ gh) vs) o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨_, hmap⟩
    · have hlt' : o < gh.i := hlt
      exact hrenG u (Or.inl ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
        fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)
    · exact absurd hmap not_isMapH_mapCv

  ·
    intro k o hoff
    show c5Of (setHalves gh.e.ews (lpsJ gh) vs) o = c5Of x.e.ews o
    by_cases hoi : o = gh.i
    · subst hoi
      rw [ka.c5_eq]; exact hinv.c5_eq k gh.i hoff
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      rw [(kind_c5_frame (hother k o hoff hoi) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.TopCrec
