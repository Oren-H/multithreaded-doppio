import ConLecheX86.FlushCone.Cap16.PromoteRecFireMain
import ConLecheX86.FlushCone.Cap16.PromoteRecFire
import ConLecheX86.FlushCone.Cap16.RecFireKind
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecFireStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecFire
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  ListAt c5Of RuleAt FireAt)
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecInv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecInv
open ConLecheX86.F2.Flush.Promote

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.RecRho ConLecheX86.F2.Prove.Cap16.RecRho ConLecheX86.Prove.Cap16.RecMem

variable [X86WP.XHost]

set_option maxHeartbeats 4000000 in
theorem rec_inv_fire' {V : Tables2} (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi →
      PayloadOK2 st img.us)
    {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hz : x.pl ≤ x.sb) (hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {mI rP : Nat} {isK : Bool} {rs : List RecRuleH}
    (hc : x.fe.base.consts[k0]? = some (.recInfo v mI rP isK rs)) (ho : x.e.off[k0]? = some gh.i)
    (hwk : FireWalked gh.e.ews gh.i)
    {rs' : List Rule} {fi' : Fire} (hn : rs'.length = nOf gh.e.ews gh.i)
    (hkd : fi'.kind = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.kind)
    (hlv : fi'.lev.length = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)
    (hpn : fi'.pins.length = (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.pins.length)
    (hnf : rs'.map Rule.nfields =
      (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.nfields)
    (hfo : rs'.map Rule.fire = (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).map Rule.fire)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hl : PromotedList x.sb x.st gh.st st' (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs))
    (hok' : StoreImgOK2 st' img')
    (hvok' : V.ok st' img' vi') (hgr' : Grow2 gh.img img') (hlr' : LitResOK st' x.lr)
    (hsc' : ScratchOK x.st img'.us (scrW x)) (hsa' : SrcAgree x.st st' x.sb)
    (hdecl' : st'.decl = gh.st.decl)
    (hnw' : ∀ (hh : Handle) (v : NodeN), st'.node? hh = some (.n v) → gh.st.node? hh = none →
      ConLecheX86.F2.Prove.Env.nw img'.us hh = 0)
    (hcz' : F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top)
    (hpz' : ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    AtDone x (afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
      (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs)
      (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
        (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi'))) := by
  have ep : pOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 := rfl
  have en : nOf gh.e.ews gh.i = fld (gh.e.ews.getD (gh.i + 4) 0) 0 32 := rfl
  obtain ⟨hcrec, htl, hfa, hfl, hT⟩ := arm_rec hinv hc ho
  have h6 : kindOf gh.e.ews gh.i = 6 := hcrec.2.2.2.2.1
  have hk : KindAt gh.e.ews gh.e.et gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs) := hcrec.2.2.2.2
  have k4 : nOf gh.e.ews gh.i = rs.length := hk.2.2.2.2.1
  obtain ⟨ho6, h2, hlen0, hfw⟩ := walked_geom hcrec htl hT hwk
  have hlen : 2 * pOf gh.e.ews gh.i + recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) ≤
      2 * gh.e.ews.length := by omega
  have h : 2 * pOf gh.e.ews gh.i + 4 * nOf gh.e.ews gh.i ≤ 2 * gh.e.ews.length := by omega
  have hrl : (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi').length =
      recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) :=
    length_recRun gh.e.ews _ _ h2 hlen rs' fi' hn hlv hpn hkd
  have hr : RunIn gh.e.ews gh.i (pOf gh.e.ews gh.i)
      (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi') :=
    ⟨by rw [hrl]; exact hlen, ho6, by rw [hrl]; omega⟩
  have hH := length_halves gh.e.ews
  have hrl0 : recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) =
      4 * nOf gh.e.ews gh.i + (fireAt gh.e.ews (pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i)).2.2 := rfl
  have hA : 2 * (pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i) + 2 ≤ (halves gh.e.ews).length := by
    rw [hH]; omega
  have hX : 2 * (pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i) +
      (fireAt gh.e.ews (pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i)).2.2 ≤ (halves gh.e.ews).length := by
    rw [hH]; omega
  have hlive : ∀ u ∈ fireHs gh.e.ews gh.i, x.sb ≤ u → (x.st.node? u).isSome := by
    intro u hu hge
    rcases List.mem_append.mp hu with hu | hu
    · exact rules_live hb hinv hc ho h u hu hge
    · exact fire_live_old h6 hwk hfl hA hX u hu hge
  obtain ⟨-, hn0, -⟩ := run_eq gh.e.ews _ _ h2 hlen
  have hnr : rs'.length = (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length := by
    rw [hn, hn0]
  have hg0 := PromotedList.map_rhoList hinv.scratch.1 hl hinv.imgok.wf2 hlive gh.rho
  obtain ⟨hg, hfh⟩ := split_run (g := rhoR gh (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs)) hg0 hnr
  have hfa1 : ∀ i, i < nOf gh.e.ews gh.i →
      u32At gh.e.ews (pOf gh.e.ews gh.i + 2 * i + 1) 1 = 0 ∨
      u32At gh.e.ews (pOf gh.e.ews gh.i + 2 * i + 1) 1 = pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i := by
    intro i hi
    have hA' := hfa h6 i (by simp only [rulesExtent]; omega)
    have e1 : (fireExtent gh.e.ews gh.i).1 = pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i :=
      (fireExt_eq _ _).1
    have e2 : (rulesExtent gh.e.ews gh.i).1 = pOf gh.e.ews gh.i := rfl
    rw [e1, e2, RecMem.fld_hi] at hA'
    exact hA'
  have hkn := kind_rec_new gh.e.ews gh.e.et gh.i (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi' h2 hlen hn hkd
    hlv hpn hfh hg hnf hfo (by omega) (by rw [← RecMem.fld_hi])
    (v' := v.mapH (rhoR gh (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs))) hk k4.symm hfa1
  have hcv := arm_cv hinv hc ho hl hlive
  have hfo1 : ∀ i, i < rs.length →
      fld ((setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
        (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi')).getD (pOf gh.e.ews gh.i + 2 * i + 1) 0)
        32 32 = fld (gh.e.ews.getD (pOf gh.e.ews gh.i + 2 * i + 1) 0) 32 32 := by
    intro i hi
    rw [RecMem.fld_hi, RecMem.fld_hi]
    exact fire_word_new gh.e.ews _ _ rs' fi' h2 hlen hn hlv hpn hkd hfo i (by omega)
  have hlenL : (v.mapH gh.rho).lps.length = v.lps.length := by simp [CValH.mapH]
  have hTl : InTile gh.e.ews gh.i (fld (gh.e.ews.getD (gh.i + 1) 0) 32 32) (listWords v.lps.length) := by
    have := htl.2.1
    rw [← hlenL]
    exact this
  have ta : (tailRuns gh.e.ews gh.i (.recInfo (v.mapH gh.rho) mI rP isK rs)).Pairwise RunsApart := htl.2.2.2
  obtain ⟨hL, -⟩ := List.pairwise_cons.mp ta
  have hLR : (decide ((v.mapH gh.rho).lps.length ≠ 0) = false ∧ decide (rs.length ≠ 0) = false) ∨
      listWords (v.mapH gh.rho).lps.length = 0 ∨ 2 * rs.length = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 = 0 ∨ fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 + listWords (v.mapH gh.rho).lps.length ≤
        fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 ∨
      fld (gh.e.ews.getD (gh.i + 4) 0) 32 32 + 2 * rs.length ≤ fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 :=
    hL _ (List.Mem.head _)
  have hLF : (decide ((v.mapH gh.rho).lps.length ≠ 0) = false ∧ true = false) ∨
      listWords (v.mapH gh.rho).lps.length = 0 ∨ (fireExtent gh.e.ews gh.i).2 = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 = 0 ∨ (fireExtent gh.e.ews gh.i).1 = 0 ∨
      fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 + listWords (v.mapH gh.rho).lps.length ≤
        (fireExtent gh.e.ews gh.i).1 ∨
      (fireExtent gh.e.ews gh.i).1 + (fireExtent gh.e.ews gh.i).2 ≤ fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 := by
    have := hL _ (List.Mem.tail _ (List.Mem.head _))
    rw [if_pos hwk] at this
    exact this
  have hlps : ∀ q, fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 ≤ q →
      q < fld (gh.e.ews.getD (gh.i + 1) 0) 32 32 + listWords v.lps.length →
      q = 0 ∨ q + 1 ≤ pOf gh.e.ews gh.i ∨
        2 * pOf gh.e.ews gh.i + (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi').length ≤
          2 * q := by
    intro q q1 q2
    rw [hrl]
    obtain ⟨hf1, hf2⟩ := fireExt_eq gh.e.ews gh.i
    unfold InTile at hTl
    unfold listWords at hTl hLR hLF q2
    rcases hLF with ⟨-, hd2⟩ | hLF
    · exact absurd hd2 (by decide)
    rcases hLR with ⟨-, hd⟩ | hLR
    · have hd' := of_decide_eq_false hd
      omega
    · omega
  obtain ⟨hcrec0, htl0⟩ := new_row hcrec htl hr rfl hcv hlps hkn hfo1
    (fun _ => fire_ext_new gh.e.ews gh.i rs' fi' h2 hlen hn hlv hpn hkd hr)
  have hfo2 : ∀ i, i < fld (gh.e.ews.getD (gh.i + 4) 0) 0 32 →
      fld ((setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
        (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi')).getD (pOf gh.e.ews gh.i + 2 * i + 1) 0)
        32 32 = fld (gh.e.ews.getD (pOf gh.e.ews gh.i + 2 * i + 1) 0) 32 32 :=
    fun i hi => hfo1 i (by omega)
  have hext := PromotedList.ext' hl
  have htop : st'.top ≤ x.sb := by
    have := hok'.wf.top_le
    rw [hext.cap, ← hinv.imgok.limit, hinv.img_limit] at this
    omega
  have hfi : ∀ u ∈ fi'.hs, u < x.sb := by
    intro u hu
    rw [hfh] at hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact ren_lt_sb hinv.scratch.1 hl hinv.imgok.wf2 hlive gh.rho htop (List.mem_append_right _ hw)
  have hfl0 := fire_live_new gh.e.ews gh.i x.sb x.st rs' fi' h2 hlen hn hlv hpn hkd hr hfi
  have hfn0 := new_fire_named hr rfl hfo2
    (fun _ => fire_kind_new gh.e.ews gh.i rs' fi' h2 hlen hn hkd hlv hpn hr) (arm_named hinv hc ho)
  refine rec_inv_core hP hb hinv hc ho h6 hl hlive ?_ hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hr.len hr.w0
    hr.out hcrec0 htl0 hr.size_eq (hr.kind_eq.trans h6) hr.c5_eq (new_fire_at hr rfl hfo2 hfa) hfn0 hfl0
    hcz' hpz'
  intro u hu
  simp only [CInfoH.hs, List.mem_append] at hu
  rcases hu with hu | hu
  · left; exact hu
  · right
    obtain ⟨i, hi, hu'⟩ := mem_recHs.mp hu
    have hi2 : i < (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length := by omega
    obtain ⟨e0, e2⟩ := rule_hs_old hcrec h i hi _ (List.getElem?_eq_getElem hi2)
    show u ∈ ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ++
      (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.hs
    rw [List.mem_append]
    rcases hu' with e | e | e
    · left; exact mem_ruleHs.mpr ⟨i, hi2, Or.inl (by rw [e, e0])⟩
    · left; exact mem_ruleHs.mpr ⟨i, hi2, Or.inr (by rw [e, e2])⟩
    · right; exact rule_fire_hs hcrec hfa hA hX i hi u e

/-- **Case C, proved.** -/
theorem rec_inv_fire : RecInvFire := by
  unfold RecInvFire
  intro V hP x gh hb hz hinv k0 v mI rP isK rs hc ho hwk rs' fi' hn hkd hlv hpn hnf hfo st' img' vi' hl hok'
    hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hcz' hpz'
  exact rec_inv_fire' hP hb hz hinv hc ho hwk hn hkd hlv hpn hnf hfo hl hok' hvok' hgr' hlr' hsc' hsa' hdecl'
    hnw' hcz' hpz'

end ConLecheX86.F2.Prove.Cap16.RecInv
