import ConLecheX86.FlushCone.Cap16.EnvLegB
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.FlushCone.Cap16.PartZavEnv
import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.FlushCone.Cap16.PromoLawsCM
import ConLecheX86.F2.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.F2.FlushCone.Cap16.EnvLegBFields
import ConLecheX86.F2.FlushCone.Cap16.EnvLegBAcc
import ConLecheX86.F2.FlushCone.Cap16.EnvLegBFlags
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.EnvLegB
open_if_ns ConLecheX86.Prove.Cap16.EnvLegB

section Live

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg)

variable {st : Store} {fe : EnvV} {img : StoreImg2} {ei : EnvImg}

/-- **A constant of the table is found by its own name** (`EnvRep.own_decl`), at a view with no overlay. This
is what lets the four field hypotheses below, which all speak of `fe.findV st n = some c`, be applied to EVERY
constant of the table and not only to a looked-up one. -/
theorem findV_own (hrep : ConLecheX86.F2.Prove.Env.EnvRep st fe img ei) (hov : fe.ovl = []) {k : Nat} {c : CInfoH}
    (hc : fe.base.consts[k]? = some c) : fe.findV st c.cv.name = some c := by
  have hd : st.declOf c.cv.name = k + 1 := hrep.own_decl k c hc
  simp only [EnvV.findV, hov, List.find?_nil, EnvT.findH, hd]
  exact hc

/-- **Every handle field of a constant of the table is live.** The four hypotheses are four of part 1's own
nine fields at the ENTRY state: `names` for the handles that must be name nodes (a constructor's type name,
a recursor rule's constructor, an inductive's capabilities), `types` for the type, `lives` for the name, the
level parameters and a rule's fire data, and `decs` for the two that nothing else covers - a definition's
value and a rule's right-hand side. -/
theorem const_root_live (hrep : ConLecheX86.F2.Prove.Env.EnvRep st fe img ei) (hov : fe.ovl = [])
    (hnm : NamesOK st fe) (hty : FoundTypes st fe) (hlv : FoundLives st fe) (hdc : FoundDecs st fe)
    {k : Nat} {c : CInfoH} (hc : fe.base.consts[k]? = some c) {h : Handle} (hh : h ∈ CInfoH.hs c) :
    st.nodes[h]? ≠ none := by
  have hf := findV_own hrep hov hc
  have hN : CNames st c := hnm _ c hf
  have hT : (st.decodeE c.cv.type).isSome = true := hty _ c hf
  have hL : ConstLive st c := hlv _ c hf
  have hD : ConstDecs st c := hdc _ c hf
  have hbase : ∀ x ∈ CValH.hs c.cv, st.nodes[x]? ≠ none := by
    intro x hx
    simp only [CValH.hs, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact entry_of_isNameN hL.1
    · exact entry_of_decodeE hT
    · exact entry_of_isNameN (hL.2.1 x hx)
  cases c with
  | axiomInfo v =>
    simp only [CInfoH.hs] at hh
    exact hbase h hh
  | thmInfo v =>
    simp only [CInfoH.hs] at hh
    exact hbase h hh
  | defnInfo v x hint =>
    simp only [CInfoH.hs, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact entry_of_decodeE (hD.2.2.1 v h hint rfl)
    · exact hbase h hh
  | ctorInfo v nP nF T =>
    simp only [CInfoH.hs, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact entry_of_isNameN hN
    · exact hbase h hh
  | indInfo v caps =>
    simp only [CInfoH.hs, IndCapsH.hs, List.mem_append] at hh
    rcases hh with hh | hh | hh
    · exact hbase h hh
    · exact entry_of_isNameN (hN.2 h hh)
    · exact entry_of_isNameN (hN.1 h hh)
  | recInfo v mI rP isK rules =>
    simp only [CInfoH.hs, List.mem_append, List.mem_flatMap] at hh
    rcases hh with hh | ⟨rl, hr, hh⟩
    · exact hbase h hh
    · simp only [RecRuleH.hs, List.mem_cons] at hh
      rcases hh with rfl | rfl | hh
      · exact entry_of_isNameN (hN rl hr)
      · exact entry_of_decodeE (hD.2.2.2 v mI rP isK rules rfl rl hr)
      ·
        have hFi := hL.2.2 rl hr
        cases hfire : rl.fire with
        | plain => rw [hfire] at hh; simp [RecRuleFireH.hs] at hh
        | nested lvls pins =>
          rw [hfire] at hh hFi
          simp only [RecRuleFireH.hs, List.mem_append] at hh
          rcases hh with hh | hh
          · exact entry_of_decodeL (hFi.1 h hh)
          · exact entry_of_decodeE (hFi.2 h hh)
        | levels lvls =>
          rw [hfire] at hh hFi
          simp only [RecRuleFireH.hs] at hh
          exact entry_of_decodeL (hFi h hh)

end Live

section Fields

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg tableOfK tableAt c5Of)
open ConLecheX86.Link.Kept (RenAt DecKept)

variable {st st2 : Store} {rho : Handle → Handle} {E : EnvT} {wk : Wk} {sb P : Nat}
  {img : StoreImg2} {ei : EnvImg}

theorem namesOK_promoted (hwf : st.WF)
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (hnm : NamesOK st (EnvV.ofT E wk)) :
    NamesOK st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro n c' hf
  obtain ⟨k, c, -, hc, rfl⟩ := findV_inv hf
  have hren := ren_of_const hden hkept hzemp hlive hc
  have hN : CNames st c := hnm _ c (findV_own hrep rfl hc)
  cases c with
  | axiomInfo v => trivial
  | defnInfo v y hint => trivial
  | thmInfo v => trivial
  | ctorInfo v nP nF T =>
    exact isNameN_ren hwf (hren T (List.mem_cons_self ..)) hN
  | indInfo v caps =>
    refine ⟨?_, ?_⟩
    · intro h hh
      simp only [IndCapsH.mapH, List.mem_map] at hh
      obtain ⟨y, hy, rfl⟩ := hh
      exact isNameN_ren hwf
        (hren y (List.mem_append_right _ (List.mem_append_right _ hy))) (hN.1 y hy)
    · intro h hh
      simp only [IndCapsH.mapH, List.mem_map] at hh
      obtain ⟨y, hy, rfl⟩ := hh
      exact isNameN_ren hwf
        (hren y (List.mem_append_right _ (List.mem_append_left _ hy))) (hN.2 y hy)
  | recInfo v mI rP isK rules =>
    intro rl hr
    simp only [List.mem_map] at hr
    obtain ⟨rl0, hr0, rfl⟩ := hr
    exact isNameN_ren hwf
      (hren rl0.ctor (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨rl0, hr0, List.mem_cons_self ..⟩))) (hN rl0 hr0)

theorem foundTypes_promoted
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (hty : FoundTypes st (EnvV.ofT E wk)) :
    FoundTypes st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro n c' hf
  obtain ⟨k, c, -, hc, rfl⟩ := findV_inv hf
  have hren := ren_of_const hden hkept hzemp hlive hc
  have he : (c.mapH rho).cv.type = rho c.cv.type := by rw [cv_mapH]; rfl
  rw [he]
  exact decodeE_ren (hren _ (cv_hs_mem (by simp [CValH.hs]))) (hty _ c (findV_own hrep rfl hc))

theorem foundDecs_promoted
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (hdc : FoundDecs st (EnvV.ofT E wk)) :
    FoundDecs st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro n c' hf
  obtain ⟨k, c, -, hc, rfl⟩ := findV_inv hf
  have hren := ren_of_const hden hkept hzemp hlive hc
  have hD : ConstDecs st c := hdc _ c (findV_own hrep rfl hc)
  have hcv : (c.mapH rho).cv = c.cv.mapH rho := cv_mapH c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcv]
    exact decodeN_ren (hren _ (cv_hs_mem (List.mem_cons_self ..))) hD.1
  · intro p hp
    rw [hcv] at hp
    simp only [CValH.mapH, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact decodeN_ren (hren q (cv_hs_mem (by simp [CValH.hs, hq]))) (hD.2.1 q hq)
  · intro cv y hint hcd
    cases c with
    | defnInfo v y0 h0 =>
      simp only [CInfoH.mapH, CInfoH.defnInfo.injEq] at hcd
      obtain ⟨-, rfl, -⟩ := hcd
      exact decodeE_ren (hren y0 (List.mem_cons_self ..)) (hD.2.2.1 v y0 h0 rfl)
    | axiomInfo v => simp [CInfoH.mapH] at hcd
    | thmInfo v => simp [CInfoH.mapH] at hcd
    | ctorInfo v nP nF T => simp [CInfoH.mapH] at hcd
    | indInfo v caps => simp [CInfoH.mapH] at hcd
    | recInfo v mI rP isK rules => simp [CInfoH.mapH] at hcd
  · intro cv mI rP isK rules hcd rl hr
    cases c with
    | recInfo v0 mI0 rP0 isK0 rules0 =>
      simp only [CInfoH.mapH, CInfoH.recInfo.injEq] at hcd
      obtain ⟨-, -, -, -, rfl⟩ := hcd
      simp only [List.mem_map] at hr
      obtain ⟨rl0, hr0, rfl⟩ := hr
      exact decodeE_ren
        (hren rl0.rhs (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨rl0, hr0, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)))
        (hD.2.2.2 v0 mI0 rP0 isK0 rules0 rfl rl0 hr0)
    | axiomInfo v => simp [CInfoH.mapH] at hcd
    | thmInfo v => simp [CInfoH.mapH] at hcd
    | defnInfo v y h0 => simp [CInfoH.mapH] at hcd
    | ctorInfo v nP nF T => simp [CInfoH.mapH] at hcd
    | indInfo v caps => simp [CInfoH.mapH] at hcd

theorem foundLives_promoted (hwf : st.WF)
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (hlv : FoundLives st (EnvV.ofT E wk)) :
    FoundLives st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro n c' hf
  obtain ⟨k, c, -, hc, rfl⟩ := findV_inv hf
  have hren := ren_of_const hden hkept hzemp hlive hc
  have hL : ConstLive st c := hlv _ c (findV_own hrep rfl hc)
  have hcv : (c.mapH rho).cv = c.cv.mapH rho := cv_mapH c
  refine ⟨?_, ?_, ?_⟩
  · rw [hcv]
    exact isNameN_ren hwf (hren _ (cv_hs_mem (List.mem_cons_self ..))) hL.1
  · intro p hp
    rw [hcv] at hp
    simp only [CValH.mapH, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact isNameN_ren hwf (hren q (cv_hs_mem (by simp [CValH.hs, hq]))) (hL.2.1 q hq)
  · cases c with
    | axiomInfo v => trivial
    | thmInfo v => trivial
    | defnInfo v y h0 => trivial
    | ctorInfo v nP nF T => trivial
    | indInfo v caps => trivial
    | recInfo v mI rP isK rules =>
      intro rl hr
      simp only [List.mem_map] at hr
      obtain ⟨rl0, hr0, rfl⟩ := hr
      have hFi := hL.2.2 rl0 hr0
      have hsub : ∀ x ∈ RecRuleFireH.hs rl0.fire, x ∈ CInfoH.hs (CInfoH.recInfo v mI rP isK rules) :=
        fun x hx => List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨rl0, hr0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩)
      have hmf : (RecRuleH.mapH rho rl0).fire = RecRuleFireH.mapH rho rl0.fire := rfl
      rw [hmf]
      cases hfire : rl0.fire with
      | plain => trivial
      | nested lvls pins =>
        rw [hfire] at hFi hsub
        simp only [RecRuleFireH.hs, List.mem_append] at hsub
        simp only [RecRuleFireH.mapH]
        refine ⟨?_, ?_⟩
        · intro l hl
          simp only [List.mem_map] at hl
          obtain ⟨l0, hl0, rfl⟩ := hl
          exact decodeL_ren (hren l0 (hsub l0 (Or.inl hl0))) (hFi.1 l0 hl0)
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨p0, hp0, rfl⟩ := hp
          exact decodeE_ren (hren p0 (hsub p0 (Or.inr hp0))) (hFi.2 p0 hp0)
      | levels lvls =>
        rw [hfire] at hFi hsub
        simp only [RecRuleFireH.hs] at hsub
        simp only [RecRuleFireH.mapH]
        intro l hl
        simp only [List.mem_map] at hl
        obtain ⟨l0, hl0, rfl⟩ := hl
        exact decodeL_ren (hren l0 (hsub l0 hl0)) (hFi l0 hl0)

/-- **A table of the view is the table of one of its constants** (`EnvRep.tables`: the table list IS the
constants' tables, read off the arena words by `tableOfK`). -/
theorem table_of_const (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) {t : ProjTableH}
    (htm : t ∈ E.tables.toList) :
    ∃ (k o : Nat) (c : CInfoH), E.consts[k]? = some c ∧ ei.off[k]? = some o ∧
      t = tableAt ei.ews (c5Of ei.ews o) c := by
  have ht : E.tables.toList =
      (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) ei.ews ei.off) := hrep.tables
  rw [ht] at htm
  simp only [List.mem_filterMap, List.mem_range] at htm
  obtain ⟨k, -, hkt⟩ := htm
  simp only [tableOfK, EnvV.ofT] at hkt
  cases hc : E.consts[k]? with
  | none => simp only [hc] at hkt; exact absurd hkt (by simp)
  | some c =>
    cases ho : ei.off[k]? with
    | none => simp only [hc, ho] at hkt; exact absurd hkt (by simp)
    | some o =>
      simp only [hc, ho] at hkt
      split at hkt
      · exact ⟨k, o, c, hc, ho, (Option.some_inj.mp hkt).symm⟩
      · exact absurd hkt (by simp)

/-- **Two tables of the view with one structure name are one table.** This is the step `findTableV_self`
needs an argument for: `findTableV` returns the LAST table of the name, so it must be the one we hold. Each
table is a constant's own (`tableAt`'s `structName := c.cv.name`), and `EnvRep.own_decl` gives distinct
constants distinct name handles. -/
theorem table_name_inj (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) {t t' : ProjTableH}
    (htm : t ∈ E.tables.toList) (htm' : t' ∈ E.tables.toList)
    (hn : t'.structName = t.structName) : t' = t := by
  obtain ⟨k, o, c, hc, ho, hteq⟩ := table_of_const hrep htm
  obtain ⟨k', o', c', hc', ho', hteq'⟩ := table_of_const hrep htm'
  have h1 : t.structName = c.cv.name := by simp [hteq, tableAt]
  have h2 : t'.structName = c'.cv.name := by simp [hteq', tableAt]
  have hcn : c'.cv.name = c.cv.name := by rw [← h2, hn, h1]
  have hkk : k' = k := by
    have e1 := hrep.own_decl k' c' hc'
    have e2 := hrep.own_decl k c hc
    rw [hcn, e2] at e1
    omega
  subst hkk
  have hcc : c' = c := Option.some_inj.mp (hc'.symm.trans hc)
  subst hcc
  have hoo : o' = o := Option.some_inj.mp (ho'.symm.trans ho)
  subst hoo
  rw [hteq, hteq']

theorem findTableV_self (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) {t : ProjTableH}
    (htm : t ∈ E.tables.toList) : (EnvV.ofT E wk).findTableV st t.structName = some t := by
  obtain ⟨k, o, c, hc, ho, hteq⟩ := table_of_const hrep htm
  have hname : t.structName = c.cv.name := by simp [hteq, tableAt]
  have hfv : (EnvV.ofT E wk).findV st t.structName = some c := by
    rw [hname]; exact findV_own hrep rfl hc
  have hgate : ((EnvV.ofT E wk).findV st t.structName).isSome = true := by rw [hfv]; rfl
  simp only [EnvV.findTableV]
  rw [if_pos hgate]
  show (E.tables.toList.reverse.find? fun x => x.structName == t.structName) = some t
  cases hfind : E.tables.toList.reverse.find? (fun x => x.structName == t.structName) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind t (List.mem_reverse.mpr htm)) (by simp)
  | some t' =>
    have hmem' : t' ∈ E.tables.toList := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    have hname' : t'.structName = t.structName := by
      have h0 := List.find?_some hfind
      simpa using h0
    rw [table_name_inj hrep htm hmem' hname']

/-- **Every handle field of a table of the view is live at the entry state.** `structName` and
`levelParams` are the structure constant's OWN name and level parameters (`tableAt`), so they go back to
`const_root_live`; `ctor` and the bodies are the two fields `tctors` and `tbodies` speak of. -/
theorem table_root_live (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei)
    (hnm : NamesOK st (EnvV.ofT E wk)) (hty : FoundTypes st (EnvV.ofT E wk))
    (hlv : FoundLives st (EnvV.ofT E wk)) (hdc : FoundDecs st (EnvV.ofT E wk))
    (htc : TableCtors st (EnvV.ofT E wk)) (htb : TableBodies st (EnvV.ofT E wk))
    {t : ProjTableH} (htm : t ∈ E.tables.toList) {h : Handle} (hh : h ∈ ProjTableH.hs t) :
    st.nodes[h]? ≠ none := by
  obtain ⟨k, o, c, hc, ho, hteq⟩ := table_of_const hrep htm
  have hft := findTableV_self hrep htm
  simp only [ProjTableH.hs, List.mem_cons, List.mem_append] at hh
  rcases hh with rfl | rfl | hh | hh
  · have hname : t.structName = c.cv.name := by simp [hteq, tableAt]
    rw [hname]
    exact const_root_live hrep rfl hnm hty hlv hdc hc (cv_hs_mem (List.mem_cons_self ..))
  · exact entry_of_isNameN (htc _ t hft)
  · have hlp : t.levelParams = c.cv.lps := by simp [hteq, tableAt]
    rw [hlp] at hh
    exact const_root_live hrep rfl hnm hty hlv hdc hc
      (cv_hs_mem (by simp [CValH.hs, hh]))
  · exact entry_of_decodeE (htb _ t hft h hh)

/-- **Every root of the promotion is live at the entry state**, the premise `renAt_of_root` asks for. -/
theorem root_live (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei)
    (hnm : NamesOK st (EnvV.ofT E wk)) (hty : FoundTypes st (EnvV.ofT E wk))
    (hlv : FoundLives st (EnvV.ofT E wk)) (hdc : FoundDecs st (EnvV.ofT E wk))
    (htc : TableCtors st (EnvV.ofT E wk)) (htb : TableBodies st (EnvV.ofT E wk)) :
    ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none := by
  intro r hr
  rcases hr with ⟨c, hcm, hx⟩ | ⟨t, htm, hx⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcm
    exact const_root_live hrep rfl hnm hty hlv hdc (by rwa [Array.getElem?_toList] at hk) hx
  · exact table_root_live hrep hnm hty hlv hdc htc htb htm hx

theorem tableCtors_promoted (hwf : st.WF)
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (htc : TableCtors st (EnvV.ofT E wk)) :
    TableCtors st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro T tb hf
  have hmem := findTableV_mem hf
  simp only [EnvV.ofT, EnvT.mapH, Array.toList_map, List.mem_map] at hmem
  obtain ⟨t, htm, rfl⟩ := hmem
  have hct : (t.mapH rho).ctor = rho t.ctor := rfl
  rw [hct]
  exact isNameN_ren hwf
    (ren_of_table hden hkept hzemp hlive htm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (htc _ t (findTableV_self hrep htm))

theorem tableBodies_promoted
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei) (htb : TableBodies st (EnvV.ofT E wk)) :
    TableBodies st2 (EnvV.ofT (E.mapH rho) wk) := by
  intro T tb hf b hb
  have hmem := findTableV_mem hf
  simp only [EnvV.ofT, EnvT.mapH, Array.toList_map, List.mem_map] at hmem
  obtain ⟨t, htm, rfl⟩ := hmem
  have hbd : (t.mapH rho).bodies = t.bodies.map rho := rfl
  rw [hbd, Array.toList_map, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  exact decodeE_ren
    (ren_of_table hden hkept hzemp hlive htm b0
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb0))))
    (htb _ t (findTableV_self hrep htm) b0 hb0)

theorem nine_promoted (hwf : st.WF)
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st (EnvV.ofT E wk) img ei)
    (hnm : NamesOK st (EnvV.ofT E wk)) (hty : FoundTypes st (EnvV.ofT E wk))
    (htc : TableCtors st (EnvV.ofT E wk)) (hlv : FoundLives st (EnvV.ofT E wk))
    (htb : TableBodies st (EnvV.ofT E wk)) (hdc : FoundDecs st (EnvV.ofT E wk))
    (hwkN : WkNames st2 (EnvV.ofT (E.mapH rho) wk).wk)
    (hed : EnvDec st2 (EnvV.ofT (E.mapH rho) wk)) :
    NamesOK st2 (EnvV.ofT (E.mapH rho) wk) ∧ FoundTypes st2 (EnvV.ofT (E.mapH rho) wk) ∧
      TableCtors st2 (EnvV.ofT (E.mapH rho) wk) ∧ FoundLives st2 (EnvV.ofT (E.mapH rho) wk) ∧
      TableBodies st2 (EnvV.ofT (E.mapH rho) wk) ∧ FoundDecs st2 (EnvV.ofT (E.mapH rho) wk) ∧
      WkNames st2 (EnvV.ofT (E.mapH rho) wk).wk ∧ EnvDec st2 (EnvV.ofT (E.mapH rho) wk) ∧
      OvlDec st2 (EnvV.ofT (E.mapH rho) wk) := by
  have hlive := root_live hrep hnm hty hlv hdc htc htb
  exact ⟨namesOK_promoted hwf hden hkept hzemp hlive hrep hnm,
    foundTypes_promoted hden hkept hzemp hlive hrep hty,
    tableCtors_promoted hwf hden hkept hzemp hlive hrep htc,
    foundLives_promoted hwf hden hkept hzemp hlive hrep hlv,
    tableBodies_promoted hden hkept hzemp hlive hrep htb,
    foundDecs_promoted hden hkept hzemp hlive hrep hdc,
    hwkN, hed, OvlDec.ofT⟩

end Fields

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZavEnv (EnvAtPromoted zavEnv)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

def Supplied (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  EnvAtPromoted M F11 Front Lw L W DF (RV := RV) (promote := promote) scan

def StoreOnly (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    ConLecheX86.Prove.F7.NamesOK s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.FoundTypes s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.TableCtors s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.FoundLives s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.TableBodies s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.FoundDecs s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.WkNames s'.core.store (fvW s').wk ∧
      ConLecheX86.Prove.F7.EnvDec s'.core.store (fvW s') ∧
      ConLecheX86.Prove.F7.OvlDec s'.core.store (fvW s') ∧
      ConLecheX86.Prove.View.hOKW (fvW s') s'.core.store g'.w.hs

def WordFields (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    ConLecheX86.F2.Prove.F7.NameFlagsOK s'.core.store (fvW s').wk w.img2.us ∧
      ConLecheX86.F2.Prove.F7.NameFlagsX s'.core.store (fvW s') w.img2.us

/-- **The post's `rep` at the promoted view**. -/
def RepLeg (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    ConLecheX86.F2.Prove.Env.EnvRep s'.core.store (fvW s') w.img2 g'.w.env

def AccLeg (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw)) (w : M3W (ICM M F11 Front Lw L)),
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w →
    (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.wEnvAcc S B g'.w.env)

theorem supplied_of_parts
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (h1 : StoreOnly M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (h2 : WordFields M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (h3 : AccLeg M F11 Front Lw L W DF (RV := RV) (promote := promote) scan)
    (hrep : RepLeg M F11 Front Lw L W DF (RV := RV) (promote := promote) scan) :
    Supplied M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B s' g' w hp
  obtain ⟨hnames, htypes, htctors, hlives, htbodies, hdecs, hwkN, henvDec, hovlDec, hH⟩ :=
    h1 S B s' g' w hp
  obtain ⟨hflags, hflagsX⟩ := h2 S B s' g' w hp
  have hr := hrep S B s' g' w hp
  have henv : ConLecheX86.F2.Prove.F7.EnvOKW (fvW s') s'.core.store w.img2 g'.w.env :=
    { rep := hr, names := hnames, types := htypes, tctors := htctors, lives := hlives,
      tbodies := htbodies, decs := hdecs, flags := hflags, wkN := hwkN, envDec := henvDec,
      decls := ConLecheX86.F2.Prove.F11.Blk.IPfx.DeclWordOK.of_rep hr,
      flagsX := hflagsX, ovlDec := hovlDec }
  exact ⟨henv, hH, h3 S B s' g' w hp⟩

/-- **`rep` IS the post's own third conjunct**, so the assembly's fourth input needs no hand. -/
theorem repLeg_of_post (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    RepLeg M F11 Front Lw L W DF (RV := RV) (promote := promote) scan := by
  intro S B s' g' w hp
  obtain ⟨-, hafter, -, -, -, hPost, -⟩ := hp
  have hs' := congrArg Prod.fst hafter
  have hg' := congrArg Prod.snd hafter
  simp only at hs' hg'
  subst hs'
  subst hg'
  exact hPost.2.2.1

end

section Inst

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Link.Kept (DecKept)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW capViewCM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.PartStep (promoteCM)
open ConLecheX86.F2.Prove.Cap16.PartLaws (rvC PadsCM)

variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) (bvarViewCM M F11 Front Lw L)}

theorem storeOnly_cm (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    StoreOnly M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF (RV := RV)
      (promote := promoteCM M F11 Front Lw) scan := by
  intro S B s' g' w hp
  obtain ⟨hpr, hafter, hTiled, hInv, -, hPost, -⟩ := hp
  have hs' := congrArg Prod.fst hafter
  have hg' := congrArg Prod.snd hafter
  simp only at hs' hg'
  subst hs'
  subst hg'
  obtain ⟨⟨hSI, -, hEnv, hHe, -⟩, -⟩ := hInv
  have hk := hpr.1
  have hkept : DecKept w.s.core.store w.st2
      (fun h => decide (h < (capViewCM F11 Front M Lw).pt w.g.o)) := hk.2.1
  have hnode : ∀ h, h < (capViewCM F11 Front M Lw).pt w.g.o →
      w.st2.node? h = w.s.core.store.node? h := hk.2.2.1
  have hwkb : ∀ k : ConLecheX86.Model.WkN,
      w.s.wk.get k < (capViewCM F11 Front M Lw).pt w.g.o := hTiled.wkinl.1
  have hlive := root_live hEnv.rep hEnv.names hEnv.types hEnv.lives hEnv.decs hEnv.tctors hEnv.tbodies
  have hwkN : WkNames w.st2 w.s.wk :=
    ConLecheX86.F2.Prove.Cap16.EnvFields.wkNames_of_keep hEnv.wkN hwkb hnode
  have hwkOK : WkOK w.st2 w.s.wk :=
    ConLecheX86.F2.Prove.Cap16.EnvFields.wkOK_of_decKept hHe.wkOK hkept
      (fun k => decide_eq_true (hwkb k))
  have hed : EnvDec w.st2 (EnvV.ofT (w.s.env.mapH w.rho) w.s.wk) :=
    ConLecheX86.F2.Prove.Cap16.EnvFields.envDec_mapH
      (fun c hcm x hx => Or.inl ⟨c, hcm, hx⟩) (fun t htm x hx => Or.inr ⟨t, htm, hx⟩)
      hPost.1 hkept (low_of_zempty hTiled.z_empty hlive) hEnv.envDec
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9⟩ :=
    nine_promoted (st := w.s.core.store) (st2 := w.st2) (rho := w.rho) (E := w.s.env) (wk := w.s.wk)
      (sb := (capViewCM F11 Front M Lw).sb w.g.o) (P := (capViewCM F11 Front M Lw).pt w.g.o)
      (img := w.g.w.img) (ei := w.g.w.env)
      (ConLecheX86.Model.Store.WF2.toWF hSI.wf2) hPost.1 hkept hTiled.z_empty hEnv.rep hEnv.names
      hEnv.types hEnv.tctors hEnv.lives hEnv.tbodies hEnv.decs hwkN hed
  exact ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9,
    { wk := hHe.wk, wkOK := hwkOK, bi := pinsOK_promoted hkept hnode hTiled.pins_low hHe.bi }⟩

theorem storeOnly_at (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    StoreOnly M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF (RV := rvC M F11 Front Lw L DF hpads)
      (promote := promoteCM M F11 Front Lw) scan :=
  storeOnly_cm M F11 Front Lw L DF scan

theorem envAtPromoted_at (hpads : PadsCM M F11 Front Lw L DF)
    (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) :
    EnvAtPromoted M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF (RV := rvC M F11 Front Lw L DF hpads)
      (promote := promoteCM M F11 Front Lw) scan :=
  supplied_of_parts M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF scan
    (storeOnly_at M F11 Front Lw L DF hpads scan)
    (fun S B s' g' w hp =>
      ConLecheX86.F2.Prove.Cap16.EnvLegBFlags.flags_at_promoted M F11 Front Lw L
        (W := bvarViewCM M F11 Front Lw L) DF (RV := rvC M F11 Front Lw L DF hpads)
        (promote := promoteCM M F11 Front Lw) scan (fun _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) S B s' g' w hp)
    (fun S B s' g' w hp =>
      ConLecheX86.F2.Prove.Cap16.EnvLegBAcc.acc_at_promoted M F11 Front Lw L
        (W := bvarViewCM M F11 Front Lw L) DF (RV := rvC M F11 Front Lw L DF hpads)
        (promote := promoteCM M F11 Front Lw) scan S B s' g' w hp)
    (repLeg_of_post M F11 Front Lw L (bvarViewCM M F11 Front Lw L) DF scan)

end Inst

end ConLecheX86.F2.Prove.Cap16.EnvLegB
