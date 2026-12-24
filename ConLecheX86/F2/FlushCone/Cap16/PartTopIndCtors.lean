import ConLecheX86.FlushCone.Cap16.PartEnvGate
import ConLecheX86.FlushCone.Cap16.TopIndOwn
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PartEnvGate
import ConLecheX86.F2.FlushCone.Cap16.TopIndOwn
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords ListAt FireAt RuleAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopIndCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopIndCtors
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopInd ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopInd ConLecheX86.F2.Prove.Cap16.TopIndCtors ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho

variable [X86WP.XHost]
/-- The ghost after the constructor list. -/
abbrev gC {V : Tables2} (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH) (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (hs' : List (BitVec 32)) : Ghost V :=
  afterList gh k0 (fun ρ => curCtors ρ (.indInfo v caps)) (offCtors gh) st' img' vi' hs'

/-- **`CtorsStep`**: the invariant after `cap_promote_list` on the
IND's constructor list. -/
theorem ctors_step (V : Tables2) : CtorsStep V := by
  intro x gh k0 v caps st' img' vi' hs' hP hwf0 hb hinv hc ho hpost
  obtain ⟨hpl, hok', hvok', hgr', hlr', hsc', hsa', hdecl', hnw', hlenP, hcz', hpz'⟩ := hpost
  show Inv x (gC gh k0 v caps st' img' vi' hs') curCtors CInfoH.hs
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) { caps with all := caps.all.map gh.rho }) := by
    rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have htl := hinv.tails k0 _ gh.i hrow ho
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hle : gh.e.et ≤ gh.e.ews.length := hinv.rep.et_le
  have hLA : ListAt gh.e.ews gh.e.et (offCtors gh) caps.ctors :=
    ind_listAt hcrec.2.2.2.2 (m := 1) (by lia)
  have hmapC : (listHs gh.e.ews (offCtors gh)).map (·.toNat) = caps.ctors := listHs_map hLA hle
  have hlenC : hs'.length = caps.ctors.length := by rw [hlenP, ← hmapC, List.length_map]
  have hw := own_write (m := 1) (by lia) hcrec htl hinv.word0 hle (off := offCtors gh) rfl (hs' := hs') hlenC
  have hlvc : ∀ h ∈ (listHs gh.e.ews (offCtors gh)).map (·.toNat), x.sb ≤ h → (x.st.node? h).isSome := by
    rw [hmapC]
    exact fun h hh hge => (hb.live k0 _ hc h (by simp [CInfoH.hs, IndCapsH.hs, hh]) hge).2
  obtain ⟨hwf', hext, hkeepR, hren, hidx⟩ :=
    TopCrec.ren_list hwf0 hpl gh rfl hinv.wf hlvc (TopCrec.Ready x gh) (fun u hu => hu)
  have hrenG : ∀ u, TopCrec.Ready x gh u ∨ u ∈ (listHs gh.e.ews (offCtors gh)).map (·.toNat) →
      RenOK x (gC gh k0 v caps st' img' vi' hs') u := hren
  have hkeepG : ∀ u, TopCrec.Ready x gh u → rhoL gh (offCtors gh) hs' u = gh.rho u := hkeepR
  have hmapL : caps.ctors.map (rhoL gh (offCtors gh) hs') = hs'.map (·.toNat) := by
    have h1 := TopCrec.map_rhoList (by simp [hlenP]) hidx
    have h2 : caps.ctors.map (rhoL gh (offCtors gh) hs') =
        ((listHs gh.e.ews (offCtors gh)).map (·.toNat)).map (rhoL gh (offCtors gh) hs') := by rw [hmapC]
    rw [h2]; exact h1
  have hready : ∀ u, u ∈ v.hs ∨ u ∈ caps.all → TopCrec.Ready x gh u := fun u hu =>
    ⟨hinv.renamed_cur k0 _ gh.i hc ho rfl u (by simp only [hsAll, List.mem_append]; exact hu),
      fun hge => (hb.live k0 _ hc u (by
        simp only [CInfoH.hs, IndCapsH.hs, List.mem_append]
        exact hu.elim Or.inl (fun h => Or.inr (Or.inl h))) hge).2⟩
  have hv : v.mapH (rhoL gh (offCtors gh) hs') = v.mapH gh.rho :=
    cv_congr (fun u hu => hkeepG u (hready u (Or.inl hu)))
  have hall : caps.all.map (rhoL gh (offCtors gh) hs') = caps.all.map gh.rho :=
    List.map_congr_left (fun u hu => hkeepG u (hready u (Or.inr hu)))
  have hr' : curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps) =
      .indInfo (v.mapH gh.rho) (setList { caps with all := caps.all.map gh.rho } 1 (hs'.map (·.toNat))) := by
    show CInfoH.indInfo (v.mapH (rhoL gh (offCtors gh) hs')) (caps.mapH (rhoL gh (offCtors gh) hs')) = _
    simp only [IndCapsH.mapH]
    rw [hv, hall, hmapL]
    rfl
  have hcrec1 : CRecOK (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.e.et gh.i
      (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)) := by rw [hr']; exact hw.crec
  have htl1 : TailsIn (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i
      (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)) := by rw [hr']; exact hw.tails
  have hbelow : ∀ k (c'' : CInfoH) o u, x.fe.base.consts[k]? = some c'' → x.e.off[k]? = some o → o < gh.i →
      u ∈ c''.hs → TopCrec.Ready x gh u :=
    fun k c'' o u hc'' ho'' hlt hu =>
      ⟨hinv.renamed_below k c'' o hc'' ho'' hlt u hu, fun hge => (hb.live k c'' hc'' u hu hge).2⟩
  have hr1 : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep hext hdecl' hgr' hnw'
  have htails : ∀ k c'' o, gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o → k ≠ k0 →
      TailsIn gh.e.ews o c'' :=
    fun k c'' o hc'' ho'' _ => hinv.tails k c'' o hc'' (by rw [← hinv.off]; exact ho'')
  have hsize : (gC gh k0 v caps st' img' vi' hs').V.consts.size = gh.V.consts.size := Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 → (gC gh k0 v caps st' img' vi' hs').V.consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (gC gh k0 v caps st' img' vi' hs').V.consts[k0]? =
      some (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hcv : (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)).cv =
      (CInfoH.indInfo (v.mapH gh.rho) { caps with all := caps.all.map gh.rho }).cv := hv
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 →
      (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    cases (Option.some.inj h0)
    rw [hcv]
  have htk0 : tableOfK ⟨(gC gh k0 v caps st' img' vi' hs').V, [], x.fe.wk⟩
      (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.e.off k0 =
        tableOfK ⟨gh.V, [], x.fe.wk⟩ gh.e.ews gh.e.off k0 :=
    tableOfK_row (V := ⟨gh.V, [], x.fe.wk⟩) (V' := ⟨(gC gh k0 v caps st' img' vi' hs').V, [], x.fe.wk⟩)
      hrow hc0' hgo hw.kind hw.c5 (fun h4 h5 => by rw [tableAt_frame (hw.tab h5)]; exact tableAt_cv hcv)
  have htabs := tables_of_write hr1 hgo hw.w0 hw.out htails hsize hrowne rfl htk0
  have htin0 : kindOf (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i = 4 →
      c5Of (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i ≠ 0 →
      c5Of (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i +
        tableWords (fld ((setHalves gh.e.ews (2 * offCtors gh + 1) hs').getD
          (c5Of (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i) 0) 32 32) ≤ gh.e.et := by
    intro h4 h5
    rw [hw.kind] at h4; rw [hw.c5] at h5 ⊢
    rw [hw.tab h5 (c5Of gh.e.ews gh.i) (Nat.le_refl _) (by unfold tableWords; lia)]
    exact hr1.tables_in k0 _ gh.i hrow hgo h4 h5
  have hkd4 : kindOf (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i = 4 := by
    rw [hw.kind]
    have h := hcrec.2.2.2.2
    simp only [KindAt] at h
    exact h.1
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i
      (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)) :=
    ⟨(ConLecheX86.Prove.Cap16.EnvGate.tailsIn_laid _ _ _).2 htl1,
      ConLecheX86.Prove.Env.Laid.fireAtW_of_kind (by rw [hkd4]; lia),
      ConLecheX86.Prove.Env.Laid.fireNamed_of_kind (by rw [hkd4]; lia)⟩
  have hthm00 : kindOf (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i = 3 →
      u32At (setHalves gh.e.ews (2 * offCtors gh + 1) hs') (gh.i + 2) 1 = 0 := by
    intro h3
    rw [hkd4] at h3
    lia
  have hrep : ConLecheX86.F2.Prove.Env.EnvRep st' ⟨(gC gh k0 v caps st' img' vi' hs').V, [], x.fe.wk⟩ img'
      { gh.e with ews := setHalves gh.e.ews (2 * offCtors gh + 1) hs' } :=
    ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 hw.len hgo hw.w0 hw.out htails hsize hrowne hc0' hcrec1 hlaid0 hthm00 hname0 hw.size
      htabs htin0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  have hk4 : kindOf gh.e.ews gh.i = 4 := by
    have h := hcrec.2.2.2.2; simp only [KindAt] at h; exact h.1
  have hkd' : kindOf (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i = 4 := by rw [hw.kind]; exact hk4
  have hother : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i →
      TileAgree gh.e.ews (setHalves gh.e.ews (2 * offCtors gh + 1) hs') o := by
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
  refine
    { scan_lo := hinv.scan_lo, scan_hi := hinv.scan_hi, boundary := hinv.boundary,
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_, view_cur := ?_, view_above := ?_,
      keeps_low := ?_, entries := hok'.wf.span, index := hok'.wf.index, wf := hok'.wf,
      children := fun h w _ _ hn => kids_live hok'.wf hn,
      grow := TopValue.grow_trans hinv.grow hgr', imgok := hok', litres := hlr', thm_low := ?_,
      arena := hok'.arena, payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old,
      img_top := hok'.top, img_limit := ?_, in_zone := ?_, rep := hrep,
      geom := ⟨g1, hw.len.trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et,
      off := hinv.off, word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := hpl.packed hinv.packed, grows := hinv.grows.trans hpl.grows, c5_eq := ?_,
      cache := GoLeafArms.cz_trans hinv.wf hinv.imgok hgr' hok'.wf (pl_keeps hpl) hinv.cache hcz' }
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
    simp only [CInfoH.hs, IndCapsH.hs, List.mem_append] at hu
    rcases hu with hu | hu | hu
    · exact hrenG u (Or.inl (hready u (Or.inl hu)))
    · exact hrenG u (Or.inl (hready u (Or.inr hu)))
    · exact hrenG u (Or.inr (by rw [hmapC]; exact hu))
  ·
    intro k o hoff hlt
    have hlt' : o < gh.i := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (gC gh k0 v caps st' img' vi' hs').V.consts[k]? = _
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
    show (gC gh k v caps st' img' vi' hs').V.consts[k]? = _
    rw [hc0', hc]; rfl
  ·
    intro k o hoff hlt
    have hlt' : gh.i < o := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (gC gh k0 v caps st' img' vi' hs').V.consts[k]? = _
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
    show u32At (setHalves gh.e.ews (2 * offCtors gh + 1) hs') (o + 2) 1 < x.sb
    by_cases hoi : o = gh.i
    · subst hoi
      exact absurd (hkd'.symm.trans hk3) (by decide)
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
    show u32At (setHalves gh.e.ews (2 * offCtors gh + 1) hs') 0 0 = 0
    rw [u32At_00, hw.w0 0 (Nat.le_refl _) (by lia), ← u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk : k = k0
    · subst hkk
      have hco : c'' = curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps) := by
        have h1 : (gC gh k v caps st' img' vi' hs').V.consts[k]? = some c'' := hc''
        rw [hc0'] at h1; exact (Option.some.inj h1).symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco; subst hoo
      exact htl1
    · have h1 : (gC gh k0 v caps st' img' vi' hs').V.consts[k]? = some c'' := hc''
      rw [hrowne k hkk] at h1
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (tileAgree_of_apart hinv.rep hkk hoff' hgo hw.w0 hw.out)
  ·
    intro k o hoff hle
    show FireAtW (setHalves gh.e.ews (2 * offCtors gh + 1) hs') o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6
      rw [hkd'] at h6
      exact absurd h6 (by decide)
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact FireAtW.frame (hinv.fire_at_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k o hoff hle
    show FireLive (setHalves gh.e.ews (2 * offCtors gh + 1) hs') x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6
      rw [hkd'] at h6
      exact absurd h6 (by decide)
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
    show TabRow (setHalves gh.e.ews (2 * offCtors gh + 1) hs') o (c''.mapH (rhoL gh (offCtors gh) hs'))
      ((entryTab x o c'').mapH (rhoL gh (offCtors gh) hs'))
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
    refine ⟨fun h => absurd h not_isMapH_curCtors, fun _ => ?_⟩
    obtain ⟨t4, t5, tT⟩ := (hinv.tab_cur k _ gh.i hc ho rfl h4 h5).2 not_isMapH_curAll
    show TabRow (setHalves gh.e.ews (2 * offCtors gh + 1) hs') gh.i
      (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps))
      (entryTab x gh.i (curCtors (rhoL gh (offCtors gh) hs') (.indInfo v caps)))
    refine ⟨by rw [hw.kind]; exact t4, by rw [hw.c5]; exact t5, ?_⟩
    unfold ConLecheX86.F2.Prove.Cap16.Top.entryTab
    rw [hw.c5, tableAt_frame (hw.tab t5)]
    exact tableAt_swap _ tT
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : gh.i < o := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow (setHalves gh.e.ews (2 * offCtors gh + 1) hs') o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨_, hmap⟩
    · have hlt' : o < gh.i := hlt
      exact hrenG u (Or.inl ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
        fun hge => (entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)
    · exact absurd hmap not_isMapH_curCtors
  ·
    intro k o hoff
    show c5Of (setHalves gh.e.ews (2 * offCtors gh + 1) hs') o = c5Of x.e.ews o
    by_cases hoi : o = gh.i
    · subst hoi
      rw [hw.c5]; exact hinv.c5_eq k gh.i hoff
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      rw [(kind_c5_frame (hother k o hoff hoi) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.TopIndCtors
