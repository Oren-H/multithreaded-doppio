import ConLecheX86.F2.FlushCone.Cap16.PartProjRep
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecRho
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.FlushCone.Cap16.TopIndProjRep
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK crecSize kindOf KindAt u32At tableOfK listWords
  tableWords tableAt c5Of ListAt)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

theorem projRep (V : Tables2) : ProjRep V := by
  intro x gh k0 v caps st' img' vi' tab' hwf hb hinv hc ho hz hpost hmap
  obtain ⟨hpl, hnp, hw3, hbl0, hok', hvok', hgr', hlr', hsc', hsa', hdecl', hnw', -, -⟩ := hpost
  have hrow : gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) := row_ctors hinv hc ho
  have hcrec : CRecOK gh.e.ews gh.e.et gh.i (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) :=
    crec_at hinv hrow ho
  have htin : TailsIn gh.e.ews gh.i (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) :=
    hinv.tails k0 _ gh.i hrow ho
  have hk4 : kindOf gh.e.ews gh.i = 4 := hcrec.2.2.2.2.1
  have hzc : c5Of gh.e.ews gh.i ≠ 0 := hz
  have ho0 : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hk0 : k0 < gh.V.consts.size := (Array.getElem?_eq_some_iff.mp hrow).1
  have hfit := tab_fit hinv hc ho hk4 hz
  have hbl : tab'.bodies.length = ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh) := by
    rw [hbl0]; exact ConLecheX86.Prove.Cap16.TopInd.tabOf_length _ _ hfit
  have hvlen : (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length =
      4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh) := by
    rw [ConLecheX86.Prove.Cap16.TopInd.projHalves_length, hbl]
  have hj : 2 * offTab gh + (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length ≤
      2 * gh.e.ews.length := by rw [hvlen]; omega
  have hv2 : (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length ≤
      2 * tableWords (ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh)) := by
    rw [hvlen]; unfold tableWords; omega
  have hnfeq : ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh) =
      fld (gh.e.ews.getD (offTab gh) 0) 32 32 := rfl
  have hagree : ∀ q, q < offTab gh ∨
      offTab gh + tableWords (ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh)) ≤ q →
      (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')).getD q 0 =
        gh.e.ews.getD q 0 :=
    fun q hq => ConLecheX86.Prove.Cap16.TopInd.tab_out hj hv2 q hq
  have hIT : InTile gh.e.ews gh.i (offTab gh)
      (tableWords (ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh))) := by
    have := htin.2.2.1.2.2 hzc
    rw [← offTab_c5 gh, ← hnfeq] at this
    exact this
  have h2 : 0 < tableWords (ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh)) := by
    unfold tableWords; omega
  have h6 : gh.i + 6 ≤ offTab gh ∧
      offTab gh + tableWords (ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews (offTab gh)) ≤
        gh.i + crecSize gh.e.ews gh.i := by
    rcases hIT with h | ⟨hp0, _⟩ | h
    · omega
    · exact absurd hp0 hz
    · exact h
  have hr1 : EnvRep st' ⟨gh.V, [], x.fe.wk⟩ img' gh.e :=
    ConLecheX86.F2.Prove.Env.EnvRep.of_step hinv.imgok hinv.rep
      (ConLecheX86.F2.Prove.Cap16.RecRho.PromotedList.ext' hpl) hdecl' hgr' hnw'
  have hlen := length_setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab') hj
  have hw0 : WAgree gh.e.ews
      (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) 0 1 :=
    fun q h1 h2 => hagree q (Or.inl (by omega))
  have hout : ∀ q, q < gh.i ∨ gh.i + crecSize gh.e.ews gh.i ≤ q →
      (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')).getD q 0 =
        gh.e.ews.getD q 0 :=
    fun q hq => hagree q (by omega)
  have htails : ∀ k c'' o', gh.V.consts[k]? = some c'' → gh.e.off[k]? = some o' → k ≠ k0 →
      TailsIn gh.e.ews o' c'' :=
    fun k c'' o' h1 h2 _ => hinv.tails k c'' o' h1 (by rw [← hinv.off]; exact h2)
  have hsize : (pConsts gh k0 (.indInfo v caps) (offTab gh) tab').size = gh.V.consts.size :=
    Array.size_setIfInBounds
  have hrowne : ∀ k, k ≠ k0 →
      (pConsts gh k0 (.indInfo v caps) (offTab gh) tab')[k]? = gh.V.consts[k]? :=
    fun k hk => Array.getElem?_setIfInBounds_ne (Ne.symm hk)
  have hc0' : (pConsts gh k0 (.indInfo v caps) (offTab gh) tab')[k0]? =
      some (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)) :=
    Array.getElem?_setIfInBounds_self_of_lt hk0
  have hname0 : ∀ c0, gh.V.consts[k0]? = some c0 →
      (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)).cv.name = c0.cv.name := by
    intro c0 h0
    rw [hrow] at h0
    rw [← Option.some.inj h0]
    exact congrArg (fun c => (CInfoH.cv c).name) hmap
  have hsize0 : crecSize (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.i = crecSize gh.e.ews gh.i := by
    unfold crecSize; rw [hagree gh.i (Or.inl (by omega))]
  have hcrec0 : CRecOK (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.e.et gh.i (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)) := by
    rw [hmap]
    exact ConLecheX86.Prove.Cap16.TopInd.crecOK_tab hj hv2 hz (offTab_c5 gh) hnfeq hcrec htin
  have hhi : u32At (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      (offTab gh) 1 = u32At gh.e.ews (offTab gh) 1 := by
    have hm : (1 : Nat) < (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length := by rw [hvlen]; omega
    rw [ConLecheX86.Prove.Cap16.TopCrec.u32At_halves, ConLecheX86.Prove.Cap16.TopCrec.u32At_halves,
      halves_getD_in _ _ _ hj 1 hm]
    have h1 : (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').getD 1 0 =
        BitVec.ofNat 32 tab'.bodies.length := rfl
    rw [h1, BitVec.toNat_ofNat, hbl, ← ConLecheX86.Prove.Cap16.TopCrec.u32At_halves]
    exact Nat.mod_eq_of_lt (ConLecheX86.Prove.Cap16.TopInd.u32At_lt _ _ _)
  have hhi' : fld ((setHalves gh.e.ews (2 * offTab gh)
      (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')).getD (offTab gh) 0) 32 32 =
      fld (gh.e.ews.getD (offTab gh) 0) 32 32 := hhi
  have hc5 : c5Of (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i =
      offTab gh := by
    unfold c5Of; rw [hagree (gh.i + 5) (Or.inl (by omega))]; exact (offTab_c5 gh).symm
  have hkind : kindOf (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.i = kindOf gh.e.ews gh.i := by
    unfold kindOf; rw [hagree gh.i (Or.inl (by omega))]
  have htabs : (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V.tables.toList =
      (List.range (pConsts gh k0 (.indInfo v caps) (offTab gh) tab').size).filterMap
        (tableOfK ⟨(afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V, [], x.fe.wk⟩
          (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.e.off) := by
    have hf : tableOfK ⟨⟨pConsts gh k0 (.indInfo v caps) (offTab gh) tab', gh.V.tables⟩, [], x.fe.wk⟩
          (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.e.off =
        tableOfK ⟨(afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab').V, [], x.fe.wk⟩
          (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.e.off :=
      funext fun k => rfl
    show ((List.range (pConsts gh k0 (.indInfo v caps) (offTab gh) tab').size).filterMap
      (tableOfK ⟨⟨pConsts gh k0 (.indInfo v caps) (offTab gh) tab', gh.V.tables⟩, [], x.fe.wk⟩
        (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
          gh.e.off)).toArray.toList = _
    rw [List.toList_toArray, hf]
  have htin0 : kindOf (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
        gh.i = 4 →
      c5Of (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i ≠ 0 →
      c5Of (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i +
        tableWords (fld ((setHalves gh.e.ews (2 * offTab gh)
          (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')).getD
          (c5Of (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i)
            0) 32 32) ≤ gh.e.et := by
    intro h4 h5
    rw [hc5, hhi']
    exact hr1.tables_in k0 _ gh.i hrow ho0 hk4 hzc
  have hInTileF : ∀ q n, InTile gh.e.ews gh.i q n →
      InTile (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i q n := by
    intro q n h
    simp only [InTile] at h ⊢
    rw [hsize0]
    exact h
  have hconc : TailsIn (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.i (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) := by
    refine ⟨by rw [hsize0]; exact htin.1, ?_, ?_, ?_⟩
    · rw [hagree (gh.i + 1) (Or.inl (by omega))]; exact hInTileF _ _ htin.2.1
    · have kt := htin.2.2.1
      simp only [KTails] at kt ⊢
      rw [hagree (gh.i + 4) (Or.inl (by omega)), hc5, hhi']
      exact ⟨hInTileF _ _ kt.1, hInTileF _ _ kt.2.1, fun h => hInTileF _ _ (kt.2.2 h)⟩
    · have ha := htin.2.2.2
      simp only [TailsApart, tailRuns] at ha ⊢
      rw [hagree (gh.i + 1) (Or.inl (by omega)), hagree (gh.i + 4) (Or.inl (by omega)), hc5, hhi']
      exact ha
  have hkd4 : kindOf (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.i = 4 := by
    rw [hkind]; exact hk4
  have hlaid0 : ConLecheX86.Prove.Env.Laid.LaidOut
      (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.i
      (CInfoH.mapH (rhoP gh (offTab gh) tab') (.indInfo v caps)) := by
    refine ⟨?_, ConLecheX86.Prove.Env.Laid.fireAtW_of_kind (by rw [hkd4]; omega),
      ConLecheX86.Prove.Env.Laid.fireNamed_of_kind (by rw [hkd4]; omega)⟩
    rw [hmap]
    exact (ConLecheX86.Prove.Cap16.EnvGate.tailsIn_laid _ _ _).2 hconc
  have hthm00 : kindOf (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
      gh.i = 3 →
      u32At (setHalves gh.e.ews (2 * offTab gh) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'))
        (gh.i + 2) 1 = 0 := by
    intro h3
    rw [hkd4] at h3
    omega
  exact ⟨ConLecheX86.F2.Prove.Cap16.EnvFrame.EnvRep.of_write hr1 hlen ho0 hw0 hout htails hsize hrowne hc0'
      hcrec0 hlaid0 hthm00 hname0 hsize0 htabs htin0,
    hconc⟩

end ConLecheX86.F2.Prove.Cap16.TopInd
