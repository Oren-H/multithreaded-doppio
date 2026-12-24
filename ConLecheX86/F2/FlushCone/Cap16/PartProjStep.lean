import ConLecheX86.F2.FlushCone.Cap16.PartProjRep
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.FlushCone.Cap16.PartProjStep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableAt c5Of tableWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (curAll hsAll curCtors mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv
  not_isMapH_id c5Of_setHalves_out)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

/-! ## The store along the table's run -/

private theorem pw_keeps' {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; intro _ _ _; rfl
  · exact (hw.2 (Nat.le_of_not_lt hl)).keeps

private theorem pl_keeps' {sb : Nat} {src st st' : Store} {L L' : List Handle}
    (hl : PromotedList sb src st st' L L') : KeepsBelow st st' sb := by
  induction hl with
  | nil => intro _ _ _; rfl
  | cons hw _ ih =>
    intro h h1 h2
    rw [ih h h1 (Nat.lt_of_lt_of_le h2 (ConLecheX86.F2.Prove.Cap16.TopCrec.pw_ext hw).top), pw_keeps' hw h h1 h2]

/-! ## The step -/

theorem projStep_of_rep (V : Tables2) (hR : ProjRep V) : ProjStep V := by
  intro x gh k0 v caps st' img' vi' tab' hP hwf hb hinv hc ho hz hpost
  obtain ⟨hpl, hnp, hw3, hbl, hok', hvok', hgr', hlr', hsc', hsa', hdecl', hnw', hcz', hpz'⟩ := id hpost
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrowI : gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) := row_ctors hinv hc ho
  have hk0 : k0 < gh.V.consts.size := by
    rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hgo).1
  have hmono : x.e.off.Pairwise (· < ·) := hinv.off ▸ hinv.rep.off_mono
  have hkk : ∀ k o, x.e.off[k]? = some o → o = gh.i → k = k0 := by
    intro k o h1 h2; subst h2; exact TopValue.off_inj hmono h1 ho
  have hk4 : kindOf x.e.ews gh.i = 4 := (hb.rep.crec k0 _ gh.i hc ho).2.2.2.2.1
  have hz0 : c5Of x.e.ews gh.i ≠ 0 := by rw [← hinv.c5_eq k0 gh.i ho]; exact hz
  obtain ⟨t4, t5, tT⟩ := (hinv.tab_cur k0 _ gh.i hc ho rfl hk4 hz0).2 not_isMapH_curCtors
  have hent : entryTab x gh.i (.indInfo v caps) = tableAt gh.e.ews (offTab gh) (.indInfo v caps) := by
    unfold entryTab
    exact (TopCrec.tableAt_swap _ tT).symm
  have htl := hinv.tails k0 _ gh.i hrowI ho
  have hIT : InTile gh.e.ews gh.i (offTab gh) (tableWords (tabNF gh.e.ews (offTab gh))) :=
    htl.2.2.1.2.2 t5
  have h6p : gh.i + 6 ≤ offTab gh ∧
      offTab gh + tableWords (tabNF gh.e.ews (offTab gh)) ≤ gh.i + crecSize gh.e.ews gh.i := by
    rcases hIT with h | ⟨h, _⟩ | h
    · unfold tableWords at h; lia
    · exact absurd h hz
    · exact h
  have hfit := tab_fit hinv hc ho t4 hz
  have hlenT : (tabOf gh.e.ews (offTab gh)).bodies.length = tabNF gh.e.ews (offTab gh) := tabOf_length _ _ hfit
  have hlenV : (projHalves tab').length = 4 + tabNF gh.e.ews (offTab gh) := by
    rw [projHalves_length, hbl, hlenT]
  have hj : 2 * offTab gh + (projHalves tab').length ≤ 2 * gh.e.ews.length := by rw [hlenV]; lia
  have hwo : ∀ q, q < offTab gh ∨ offTab gh + tableWords (tabNF gh.e.ews (offTab gh)) ≤ q →
      (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')).getD q 0 = gh.e.ews.getD q 0 := by
    intro q hq
    refine getD_setHalves_out _ _ _ hj q ?_
    rw [hlenV]
    unfold tableWords at hq
    lia
  have hhdr : ∀ d, d < 6 → (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')).getD (gh.i + d) 0 =
      gh.e.ews.getD (gh.i + d) 0 := fun d hd => hwo _ (Or.inl (by lia))
  have hw0 : WAgree gh.e.ews (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) 0 1 :=
    fun q h1 h2 => hwo q (Or.inl (by lia))
  have hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q →
      (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')).getD q 0 = gh.e.ews.getD q 0 :=
    fun q hq => hwo q (by lia)
  have hkind' : kindOf (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) gh.i = 4 := by
    have w0 := hhdr 0 (by lia)
    simp only [Nat.add_zero] at w0
    unfold kindOf
    rw [w0]
    exact t4
  have hc5' : c5Of (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) gh.i = c5Of gh.e.ews gh.i := by
    unfold c5Of
    rw [hhdr 5 (by lia)]
  have hlvc : ∀ h ∈ (tabOf gh.e.ews (offTab gh)).hs, x.sb ≤ h → (x.st.node? h).isSome :=
    fun h hh hge => (tab_live hb hinv hc ho hz h hh hge).2
  obtain ⟨hwf', hext, hkeepR, hren, hidx⟩ :=
    ConLecheX86.F2.Prove.Cap16.TopCrec.ren_list hwf hpl gh rfl hinv.wf hlvc (ConLecheX86.F2.Prove.Cap16.TopCrec.Ready x gh) (fun u hu => hu)
  have hrenG : ∀ u, ConLecheX86.F2.Prove.Cap16.TopCrec.Ready x gh u ∨ u ∈ (tabOf gh.e.ews (offTab gh)).hs →
      RenOK x (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab') u := hren
  have hkeepG : ∀ u, ConLecheX86.F2.Prove.Cap16.TopCrec.Ready x gh u → rhoP gh (offTab gh) tab' u = gh.rho u := hkeepR
  have hrowR : ∀ u ∈ CInfoH.hs (.indInfo v caps), ConLecheX86.F2.Prove.Cap16.TopCrec.Ready x gh u :=
    fun u hu => ⟨hinv.renamed_cur k0 _ gh.i hc ho rfl u hu, fun hge => (hb.live k0 _ hc u hu hge).2⟩
  have hmapEq : CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps) =
      CInfoH.mapH gh.rho (.indInfo v caps) :=
    TopValue.mapH_congr (fun u hu => hkeepG u (hrowR u hu))
  have hbelow : ∀ k (c'' : CInfoH) o u, x.fe.base.consts[k]? = some c'' → x.e.off[k]? = some o → o < gh.i →
      u ∈ c''.hs → ConLecheX86.F2.Prove.Cap16.TopCrec.Ready x gh u :=
    fun k c'' o u hc'' ho'' hlt hu =>
      ⟨hinv.renamed_below k c'' o hc'' ho'' hlt u hu, fun hge => (hb.live k c'' hc'' u hu hge).2⟩
  have hwrite : tableAt (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) (offTab gh)
      (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)) =
      (tableAt gh.e.ews (offTab gh) (.indInfo v caps)).mapH (rhoP gh (offTab gh) tab') := by
    refine tableAt_written gh.e.ews (offTab gh) tab' _ _ (by rw [hbl, hlenT]; lia) ?_ ?_ ?_ ?_
    · have h0 : rhoP gh (offTab gh) tab' (tabOf gh.e.ews (offTab gh)).ctor.toNat = tab'.ctor.toNat :=
        hidx 0 (by simp [ProjTab.hs]) (by simp [ProjTab.hs])
      rw [← h0, tabOf_ctor]
    · rw [hnp, tabOf_nparams]
    · exact hbl.trans hlenT
    · intro i hi
      have hi' : i < (tabOf gh.e.ews (offTab gh)).bodies.length := by rw [← hbl]; exact hi
      have h1 : rhoP gh (offTab gh) tab'
            (((tabOf gh.e.ews (offTab gh)).bodies.map (·.toNat))[i]'(by simp; lia)) =
          (tab'.bodies.map (·.toNat))[i]'(by simp; lia) :=
        hidx (i + 1) (by simp [ProjTab.hs]; lia) (by simp [ProjTab.hs]; lia)
      simp only [List.getElem_map] at h1
      rw [← h1, tabOf_body _ _ hfit i hi']
  have hR' := hR x gh k0 v caps st' img' vi' tab' hwf.toWF hb hinv hc ho hz hpost hmapEq
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hinv.geom
  have hother : ∀ (k o : Nat), x.e.off[k]? = some o → o ≠ gh.i →
      TileAgree gh.e.ews (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) o := by
    intro k o hoff hne
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkk' : k ≠ k0 := fun e => hne (by subst e; rw [ho] at hoff; exact (Option.some.inj hoff).symm)
    exact tileAgree_of_apart hinv.rep hkk' hoff' hgo hw0 hout
  have hrowof : ∀ (k o : Nat), x.e.off[k]? = some o → ∃ c'', gh.V.consts[k]? = some c'' := by
    intro k o hoff
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hkz : k < gh.V.consts.size := by
      rw [← hinv.rep.off_len]; exact (List.getElem?_eq_some_iff.mp hoff').1
    exact ⟨_, Array.getElem?_eq_getElem hkz⟩
  have hrowne : ∀ k, k ≠ k0 →
      (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.consts[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.consts[k0]? =
      some (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  refine
    { scan_lo := hinv.scan_lo, scan_hi := hinv.scan_hi, boundary := hinv.boundary,
      renamed_below := ?_, renamed_cur := ?_, view_below := ?_, view_cur := ?_, view_above := ?_,
      keeps_low := ?_, entries := hok'.wf.span, index := hok'.wf.index, wf := hok'.wf,
      children := fun h w _ _ hn => TopValue.kids_live hok'.wf hn,
      grow := ConLecheX86.F2.Prove.Cap16.TopValue.grow_trans hinv.grow hgr', imgok := hok', litres := hlr', thm_low := ?_,
      arena := hok'.arena, payload := hP hvok', pads := hpz', vok := hvok', src_agree := hsa', scratch := hsc', src_is := hinv.src_is, sc_old := hinv.sc_old,
      img_top := hok'.top, img_limit := ?_, in_zone := ?_, rep := hR'.1,
      geom := ⟨g1, (length_setHalves _ _ _ hj).trans g2, g3, g4, g5, g6, g7, g8⟩, et := hinv.et,
      off := hinv.off, word0 := ?_, tails := ?_,
      tapp := hgr'.tabs.1.trans hinv.tapp, tlam := hgr'.tabs.2.2.1.trans hinv.tlam,
      tpi := hgr'.tabs.2.2.2.2.1.trans hinv.tpi, tapp_lg := hgr'.tabs.2.1.trans hinv.tapp_lg,
      tlam_lg := hgr'.tabs.2.2.2.1.trans hinv.tlam_lg, tpi_lg := hgr'.tabs.2.2.2.2.2.trans hinv.tpi_lg,
      floor := hgr'.keep.1.trans hinv.floor, older := hgr'.keep.2.trans hinv.older,
      fire_at_cur := ?_, fire_cur := ?_, tab_below := ?_, tab_cur := ?_, tab_above := ?_,
      tab_ren := ?_, packed := hpl.packed hinv.packed, grows := hinv.grows.trans (PromotedList.grows hpl),
      c5_eq := ?_,
      cache := ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hinv.wf hinv.imgok hgr' hok'.wf
        (pl_keeps' hpl) hinv.cache hcz' }
  ·
    intro k c'' o hc'' ho'' hlt u hu
    exact hrenG u (Or.inl (hbelow k c'' o u hc'' ho'' hlt hu))
  ·
    intro k c'' o hc'' ho'' heq u hu
    have heq' : o = gh.i := heq
    subst heq'
    have hk := hkk k gh.i ho'' rfl
    subst hk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    exact hrenG u (Or.inl (hrowR u hu))
  ·
    intro k o hoff hlt
    have hlt' : o < gh.i := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.consts[k]? = _
    rw [hrowne k hne, hinv.view_below k o hoff hlt']
    cases hck : x.fe.base.consts[k]? with
    | none => rfl
    | some c'' =>
      exact congrArg some (TopValue.mapH_congr (fun u hu => hkeepG u (hbelow k c'' o u hck hoff hlt' hu))).symm
  ·
    intro k o hoff heq
    have heq' : o = gh.i := heq
    show (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.consts[k]? = _
    rw [hkk k o hoff heq', hc0', hc]
    all_goals rfl
  ·
    intro k o hoff hlt
    have hlt' : gh.i < o := hlt
    have hne : k ≠ k0 := fun e => by subst e; rw [ho] at hoff; have := Option.some.inj hoff; lia
    show (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.consts[k]? = _
    rw [hrowne k hne]
    exact hinv.view_above k o hoff hlt'
  ·
    intro h h1 h2
    show st'.nodes[h]? = x.st.nodes[h]?
    rw [← hinv.keeps_low h h1 h2]
    have g := hinv.grow.top
    rw [hinv.img_top] at g
    exact pl_keeps' hpl h h1 (Nat.lt_of_lt_of_le h2 g)
  ·
    intro k o hoff hk3
    show u32At (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) (o + 2) 1 < x.sb
    by_cases hoi : o = gh.i
    · subst hoi
      exact absurd (hk3.symm.trans hkind') (by decide)
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have h6 := (hinv.tails k c'' o hc'' hoff).1
      have hta := hother k o hoff hoi
      have hk3' : kindOf gh.e.ews o = 3 := by rw [← (kind_c5_frame hta h6).1]; exact hk3
      rw [TopValue.u32At_hi, hta.hdr h6 2 (by lia), ← TopValue.u32At_hi]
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
    show u32At (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) 0 0 = 0
    rw [TopValue.u32At_00, hwo 0 (Or.inl (by lia)), ← TopValue.u32At_00]
    exact hinv.word0
  ·
    intro k c'' o hc'' hoff
    by_cases hkk0 : k = k0
    · rw [hkk0] at hc'' hoff
      rw [hc0'] at hc''
      have hco : c'' = CInfoH.mapH gh.rho (.indInfo v caps) := by
        rw [← hmapEq]; exact (Option.some.inj hc'').symm
      have hoo : o = gh.i := by rw [ho] at hoff; exact (Option.some.inj hoff).symm
      subst hco
      subst hoo
      exact hR'.2
    · have h1 : gh.V.consts[k]? = some c'' := by rw [← hrowne k hkk0]; exact hc''
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TailsIn.frame (hinv.tails k c'' o h1 hoff) (tileAgree_of_apart hinv.rep hkk0 hoff' hgo hw0 hout)
  ·
    intro k o hoff hle
    show FireAtW (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6
      exact absurd (h6.symm.trans hkind') (by decide)
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TopValue.FireAtW.frame (hinv.fire_at_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k o hoff hle
    show FireLive (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) x.sb x.st o
    by_cases hoi : o = gh.i
    · subst hoi
      intro h6
      exact absurd (h6.symm.trans hkind') (by decide)
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
      exact TopValue.FireLive.frame (hinv.fire_cur k o hoff hle) (hinv.rep.crec k c'' o hc'' hoff')
        (hinv.tails k c'' o hc'' hoff) (hother k o hoff hoi)
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : o < gh.i := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some (c''.mapH gh.rho) := by rw [hinv.view_below k o hoff hlt', hc'']; rfl
    have hT := TabRow.frame (hinv.tab_below k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
    show TabRow (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) o (c''.mapH (rhoP gh (offTab gh) tab'))
      ((entryTab x o c'').mapH (rhoP gh (offTab gh) tab'))
    rw [TopValue.mapH_congr (fun u hu => hkeepG u (hbelow k c'' o u hc'' hoff hlt' hu)),
      TopValue.ptab_congr (fun u hu => hkeepG u ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
        fun hge => (ConLecheX86.F2.Prove.Cap16.TopValue.entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)]
    exact hT
  ·
    intro k c'' o hc'' hoff heq h4 h5
    have heq' : o = gh.i := heq
    subst heq'
    have hk := hkk k gh.i hoff rfl
    subst hk
    have := Option.some.inj (hc.symm.trans hc'')
    subst this
    refine ⟨fun _ => ?_, fun h => absurd isMapH_mapH h⟩
    show TabRow (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) gh.i
      (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps))
      ((entryTab x gh.i (.indInfo v caps)).mapH (rhoP gh (offTab gh) tab'))
    refine ⟨hkind', by rw [hc5']; exact t5, ?_⟩
    rw [hc5', hent]
    exact hwrite
  ·
    intro k c'' o hc'' hoff hlt h4 h5
    have hlt' : gh.i < o := hlt
    have hoff' : gh.e.off[k]? = some o := by rw [hinv.off]; exact hoff
    have hoi : o ≠ gh.i := by lia
    have hrk : gh.V.consts[k]? = some c'' := by rw [hinv.view_above k o hoff hlt', hc'']
    show TabRow (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) o c'' (entryTab x o c'')
    exact TabRow.frame (hinv.tab_above k c'' o hc'' hoff hlt' h4 h5) (hinv.rep.crec k _ o hrk hoff')
      (hinv.tails k _ o hrk hoff) (hother k o hoff hoi) (hinv.tails k _ o hrk hoff).1
  ·
    intro k c'' o hc'' hoff hor h4 h5 u hu
    rcases hor with hlt | ⟨heq, -⟩
    · have hlt' : o < gh.i := hlt
      exact hrenG u (Or.inl ⟨hinv.tab_ren k c'' o hc'' hoff (Or.inl hlt') h4 h5 u hu,
        fun hge => (ConLecheX86.F2.Prove.Cap16.TopValue.entryTab_live hb hc'' hoff h4 h5 u hu hge).2⟩)
    · have heq' : o = gh.i := heq
      subst heq'
      have hk := hkk k gh.i hoff rfl
      subst hk
      have := Option.some.inj (hc.symm.trans hc'')
      subst this
      rw [hent] at hu
      rcases tableAt_hs_mem gh.e.ews (offTab gh) (.indInfo v caps) hfit u hu with h1 | h2 | h3
      · exact hrenG u (Or.inl (hrowR u (by rw [h1]; exact TopCrec.name_mem_hs _)))
      · exact hrenG u (Or.inl (hrowR u (TopCrec.lps_mem_hs _ h2)))
      · exact hrenG u (Or.inr h3)
  ·
    intro k o hoff
    show c5Of (setHalves gh.e.ews (2 * offTab gh) (projHalves tab')) o = c5Of x.e.ews o
    by_cases hoi : o = gh.i
    · subst hoi
      rw [hc5']
      exact hinv.c5_eq k gh.i hoff
    · obtain ⟨c'', hc''⟩ := hrowof k o hoff
      rw [(kind_c5_frame (hother k o hoff hoi) (hinv.tails k c'' o hc'' hoff).1).2]
      exact hinv.c5_eq k o hoff

end ConLecheX86.F2.Prove.Cap16.TopInd
