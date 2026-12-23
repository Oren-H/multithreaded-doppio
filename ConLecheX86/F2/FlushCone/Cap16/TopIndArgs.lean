import ConLecheX86.F2.FlushCone.Cap16.TopIndZero
import ConLecheX86.FlushCone.Cap16.TopCrecList
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.FlushCone.Cap16.TopIndArgs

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
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (curAll hsAll curCtors mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [X86WP.XHost]

/-! ## Counts and halves -/

/-- The handles of a list at the IND at `k0` are live in the read store. -/
theorem list_live {V : Tables2} {x : PromoArgs2 V} (hb : EnvAtBoundary2 x) {k0 : Nat} {v : CValH}
    {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps)) {hs : List (BitVec 32)}
    {L : List Nat} (hm : ∀ h ∈ hs, h.toNat ∈ L) (hL : ∀ h ∈ L, h ∈ CInfoH.hs (.indInfo v caps)) :
    ∀ h ∈ hs, x.sb ≤ h.toNat → h.toNat < x.st.top ∧ (x.st.node? h.toNat).isSome :=
  fun h hh hge => hb.live k0 _ hc h.toNat (hL _ (hm h hh)) hge

theorem row_arm {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat} {v : CValH}
    {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps)) (ho : x.e.off[k0]? = some gh.i) :
    gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) caps) := by
  rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl

theorem row_all {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtAll x gh) {k0 : Nat} {v : CValH}
    {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps)) (ho : x.e.off[k0]? = some gh.i) :
    gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) { caps with all := caps.all.map gh.rho }) := by
  rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl

theorem row_ctors {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtCtors x gh) {k0 : Nat} {v : CValH}
    {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps)) (ho : x.e.off[k0]? = some gh.i) :
    gh.V.consts[k0]? = some (.indInfo (v.mapH gh.rho) (caps.mapH gh.rho)) := by
  rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl

/-- The record at `r12` stands for its row, in the current words. -/
theorem crec_at {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} {cur : (Handle → Handle) → CInfoH → CInfoH}
    {hsc : CInfoH → List Handle} (hinv : Inv x gh cur hsc) {k0 : Nat} {r : CInfoH}
    (hrow : gh.V.consts[k0]? = some r) (ho : x.e.off[k0]? = some gh.i) : CRecOK gh.e.ews gh.e.et gh.i r :=
  hinv.rep.crec k0 r gh.i hrow (by rw [hinv.off]; exact ho)

/-- **The `all` list's call, at the arm**: the bounds, the empty list at offset 0, live handles, the count. -/
theorem all_ok {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtArm x gh)
    {k0 : Nat} {v : CValH} {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps))
    (ho : x.e.off[k0]? = some gh.i) :
    2 * offAll gh + 1 + u32At gh.e.ews (offAll gh) 0 ≤ 2 * gh.e.ews.length ∧
      (offAll gh = 0 → listHs gh.e.ews (offAll gh) = []) ∧
      (∀ h ∈ listHs gh.e.ews (offAll gh), x.sb ≤ h.toNat → h.toNat < x.st.top ∧ (x.st.node? h.toNat).isSome) ∧
      (listHs gh.e.ews (offAll gh)).length < 2 ^ 32 ∧ offAll gh < 2 ^ 32 := by
  have hcr := crec_at hinv (row_arm hinv hc ho) ho
  have hLA : ListAt gh.e.ews gh.e.et (offAll gh) caps.all := hcr.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.Cap16.TopInd.list_ok hLA hinv.rep.et_le hinv.word0
  exact ⟨h1, h2, list_live hb hc h3 (ConLecheX86.Prove.Cap16.TopInd.all_sub v caps), h4, ConLecheX86.Prove.Cap16.TopInd.u32At_lt _ _ _⟩

/-- **The constructors' call, after `all`.** -/
theorem ctors_ok {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtAll x gh)
    {k0 : Nat} {v : CValH} {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps))
    (ho : x.e.off[k0]? = some gh.i) :
    2 * offCtors gh + 1 + u32At gh.e.ews (offCtors gh) 0 ≤ 2 * gh.e.ews.length ∧
      (offCtors gh = 0 → listHs gh.e.ews (offCtors gh) = []) ∧
      (∀ h ∈ listHs gh.e.ews (offCtors gh), x.sb ≤ h.toNat →
        h.toNat < x.st.top ∧ (x.st.node? h.toNat).isSome) ∧
      (listHs gh.e.ews (offCtors gh)).length < 2 ^ 32 ∧ offCtors gh < 2 ^ 32 := by
  have hcr := crec_at hinv (row_all hinv hc ho) ho
  have hLA : ListAt gh.e.ews gh.e.et (offCtors gh) caps.ctors := hcr.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.Cap16.TopInd.list_ok hLA hinv.rep.et_le hinv.word0
  exact ⟨h1, h2, list_live hb hc h3 (ConLecheX86.Prove.Cap16.TopInd.ctors_sub v caps), h4, ConLecheX86.Prove.Cap16.TopInd.u32At_lt _ _ _⟩

/-! ## The table's call -/

/-- The table offset is `c5`. -/
theorem offTab_c5 {V : Tables2} (gh : Ghost V) : offTab gh = c5Of gh.e.ews gh.i := rfl

/-- **The table's run fits in ENV.** -/
theorem tab_fit {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtCtors x gh) {k0 : Nat}
    {v : CValH} {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps))
    (ho : x.e.off[k0]? = some gh.i) (hk : kindOf gh.e.ews gh.i = 4) (hz : offTab gh ≠ 0) :
    2 * offTab gh + 4 + tabNF gh.e.ews (offTab gh) ≤ 2 * gh.e.ews.length := by
  have hti := hinv.rep.tables_in k0 _ gh.i (row_ctors hinv hc ho) (by rw [hinv.off]; exact ho) hk hz
  have hle := hinv.rep.et_le
  have e : tabNF gh.e.ews (offTab gh) = fld (gh.e.ews.getD (c5Of gh.e.ews gh.i) 0) 32 32 := rfl
  rw [e]
  unfold tableWords at hti
  rw [offTab_c5]
  omega

/-- **The table's handles are live in the read store.** The table in the current words is the entry's (the
phase before the table, `tab_cur`), which is one of the view's tables (`EnvRep.tables` at the entry), whose
handles `EnvAtBoundary.tables_live` makes live. -/
theorem tab_live {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hb : EnvAtBoundary2 x) (hinv : AtCtors x gh)
    {k0 : Nat} {v : CValH} {caps : IndCapsH} (hc : x.fe.base.consts[k0]? = some (.indInfo v caps))
    (ho : x.e.off[k0]? = some gh.i) (hz : offTab gh ≠ 0) :
    ∀ h ∈ (tabOf gh.e.ews (offTab gh)).hs, x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome := by
  have hk0 : kindOf x.e.ews gh.i = 4 := (hb.rep.crec k0 _ gh.i hc ho).2.2.2.2.1
  have hz0 : c5Of x.e.ews gh.i ≠ 0 := by rw [← hinv.c5_eq k0 gh.i ho]; exact hz
  have hrow := (hinv.tab_cur k0 _ gh.i hc ho rfl hk0 hz0).2 ConLecheX86.Prove.Cap16.TopInd.not_isMapH_curCtors
  obtain ⟨-, -, htab⟩ := hrow
  rw [hinv.c5_eq k0 gh.i ho] at htab
  have hmem : tableAt x.e.ews (c5Of x.e.ews gh.i) (.indInfo v caps) ∈ x.fe.base.tables.toList := by
    rw [hb.rep.tables, List.mem_filterMap]
    refine ⟨k0, List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hc).1, ?_⟩
    simp [tableOfK, hc, ho, hk0, hz0]
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  rw [Array.getElem?_toList] at hj
  have hlv := hb.tables_live j _ hj
  have hct : (tableAt gh.e.ews (c5Of x.e.ews gh.i) (curCtors gh.rho (.indInfo v caps))).ctor =
      (tableAt x.e.ews (c5Of x.e.ews gh.i) (.indInfo v caps)).ctor := by rw [htab]; all_goals rfl
  have hbd : (tableAt gh.e.ews (c5Of x.e.ews gh.i) (curCtors gh.rho (.indInfo v caps))).bodies =
      (tableAt x.e.ews (c5Of x.e.ews gh.i) (.indInfo v caps)).bodies := by rw [htab]; all_goals rfl
  have hc5 : offTab gh = c5Of x.e.ews gh.i := by rw [offTab_c5, hinv.c5_eq k0 gh.i ho]
  intro h hh hge
  refine hlv h ?_ hge
  simp only [ProjTab.hs, List.mem_cons, List.mem_map] at hh
  simp only [ProjTableH.hs, List.mem_cons, List.mem_append]
  have hl := length_halves gh.e.ews
  rcases hh with rfl | ⟨w, hw, rfl⟩
  · refine Or.inr (Or.inl ?_)
    rw [← hct]
    show ((halves gh.e.ews).getD (2 * offTab gh) 0).toNat = fld (gh.e.ews.getD (c5Of x.e.ews gh.i) 0) 0 32
    rw [← u32_lo, hc5]
    rfl
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [← hbd]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hlen : (tabOf gh.e.ews (offTab gh)).bodies.length =
        min (2 * offTab gh + 4 + tabNF gh.e.ews (offTab gh)) (2 * gh.e.ews.length) - (2 * offTab gh + 4) := by
      simp only [tabOf]
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop, length_halves]
      omega
    have e2 : (tabOf gh.e.ews (offTab gh)).bodies[i] = (halves gh.e.ews)[2 * offTab gh + 4 + i]'(by omega) := by
      simp only [tabOf, List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    rw [e2]
    simp only [tableAt, Array.toList_ofFn, List.mem_ofFn]
    refine ⟨⟨i, ?_⟩, ?_⟩
    · show i < u32At gh.e.ews (c5Of x.e.ews gh.i) 1
      rw [← hc5]
      have : i < tabNF gh.e.ews (offTab gh) := by omega
      exact this
    · show u32At gh.e.ews (c5Of x.e.ews gh.i + 2) i = ((halves gh.e.ews)[2 * offTab gh + 4 + i]'(by omega)).toNat
      rw [TopCrec.u32At_halves, ← hc5, show 2 * (offTab gh + 2) + i = 2 * offTab gh + 4 + i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

end ConLecheX86.F2.Prove.Cap16.TopInd
