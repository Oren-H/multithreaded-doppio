import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Gen.OpenIf

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK crecSize kindOf)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.TopNext

open ConLecheX86.Prove.Cap16.Top (code Cut isMapH_mapH not_isMapH_id)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote

variable [XHost]

/-! ## Part 1. The records tile ENV -/

section Tile

variable {st : Store} {V : ConLecheX86.Model.EnvV} {img : StoreImg2} {e : EnvImg}

/-- A ghost offset names a constant of the view. -/
theorem consts_of_off (hr : EnvRep st V img e) {k o : Nat} (h : e.off[k]? = some o) :
    ∃ c, V.base.consts[k]? = some c := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [hr.off_len] at hl
  exact ⟨V.base.consts[k], getElem?_pos V.base.consts k hl⟩

/-- **The record at `i` has a positive size and ends inside ENV.** -/
theorem size_bounds (hr : EnvRep st V img e) {k i : Nat} (hk : e.off[k]? = some i) :
    0 < crecSize e.ews i ∧ i + crecSize e.ews i ≤ e.et := by
  have ht := hr.tile k i hk
  obtain ⟨hkl, hki⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨c, hc⟩ := consts_of_off hr hk
  have h6 := (hr.crec k c i hc hk).1
  by_cases hk1 : k + 1 < e.off.length
  · have h1 : e.off[k + 1]? = some (e.off[k + 1]'hk1) := List.getElem?_eq_getElem hk1
    rw [h1, Option.getD_some] at ht
    have hm := List.pairwise_iff_getElem.mp hr.off_mono k (k + 1) hkl hk1 (Nat.lt_succ_self k)
    obtain ⟨c1, hc1⟩ := consts_of_off hr h1
    have h61 := (hr.crec (k + 1) c1 _ hc1 h1).1
    omega
  · have h1 : e.off[k + 1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [h1, Option.getD_none] at ht
    omega

theorem off_after (hr : EnvRep st V img e) {k k' i o : Nat} (hk : e.off[k]? = some i)
    (hk' : e.off[k']? = some o) (hlt : i < o) : i + crecSize e.ews i ≤ o := by
  have hm := List.pairwise_iff_getElem.mp hr.off_mono
  obtain ⟨hkl, hki⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hkl', hko⟩ := List.getElem?_eq_some_iff.mp hk'
  have hkk : k < k' := by
    rcases Nat.lt_trichotomy k k' with h | h | h
    · exact h
    · subst h
      rw [hk] at hk'
      cases hk'
      omega
    · have := hm k' k hkl' hkl h
      omega
  have hk1 : k + 1 < e.off.length := by omega
  have ht := hr.tile k i hk
  have h1 : e.off[k + 1]? = some (e.off[k + 1]'hk1) := List.getElem?_eq_getElem hk1
  rw [h1, Option.getD_some] at ht
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hkk) with h | h
  · have h2 : e.off[k + 1]? = some o := by rw [show k + 1 = k' from h]; exact hk'
    rw [h1] at h2
    cases h2
    omega
  · have := hm (k + 1) k' hk1 hkl' h
    omega

/-- **The next record starts where this one ends**, when that is still inside ENV. -/
theorem next_off (hr : EnvRep st V img e) {k i : Nat} (hk : e.off[k]? = some i)
    (hlt : i + crecSize e.ews i < e.et) : e.off[k + 1]? = some (i + crecSize e.ews i) := by
  have ht := hr.tile k i hk
  by_cases hk1 : k + 1 < e.off.length
  · have h1 : e.off[k + 1]? = some (e.off[k + 1]'hk1) := List.getElem?_eq_getElem hk1
    rw [h1, Option.getD_some] at ht
    rw [h1, ht]
  · have h1 : e.off[k + 1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    rw [h1, Option.getD_none] at ht
    omega

end Tile

/-! ## Part 2. The invariant moves from the DONE phase at `i` to the HEAD phase at `i + size` -/

section Step

variable {V : Tables2}

def stepGhost (gh : Ghost V) : Ghost V := { gh with i := gh.i + crecSize gh.e.ews gh.i }

/-- **The step of the invariant.** -/
theorem next_inv {x : PromoArgs2 V} {gh : Ghost V} (h : AtDone x gh) {k : Nat} (hk : x.e.off[k]? = some gh.i) :
    AtHead x (stepGhost gh) ∧ 0 < crecSize gh.e.ews gh.i ∧ gh.i + crecSize gh.e.ews gh.i ≤ x.e.et := by
  have hk' : gh.e.off[k]? = some gh.i := by rw [h.off]; exact hk
  obtain ⟨hpos, hle⟩ := size_bounds h.rep hk'
  rw [h.et] at hle
  have hbtw : ∀ (k' o : Nat), x.e.off[k']? = some o → gh.i < o → gh.i + crecSize gh.e.ews gh.i ≤ o :=
    fun k' o ho hlt => off_after h.rep hk' (by rw [h.off]; exact ho) hlt
  refine ⟨{ h with
    scan_lo := Nat.le_trans h.scan_lo (Nat.le_add_right _ _)
    scan_hi := hle
    boundary := fun hlt => ⟨k + 1, by
      rw [← h.off]
      exact next_off h.rep hk' (by rw [h.et]; exact hlt)⟩
    fire_at_cur := fun k' o ho hio => h.fire_at_cur k' o ho (by simp only [stepGhost] at hio; omega)
    fire_cur := fun k' o ho hio => h.fire_cur k' o ho (by simp only [stepGhost] at hio; omega)
    tab_below := fun k' c o hc ho hlt hk4 hc5 => by
      rcases Nat.lt_or_ge o gh.i with h1 | h1
      · exact h.tab_below k' c o hc ho h1 hk4 hc5
      · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · exact (h.tab_cur k' c o hc ho h2.symm hk4 hc5).1 isMapH_mapH
        · have := hbtw k' o ho h2
          simp only [stepGhost] at hlt
          omega
    tab_cur := fun k' c o hc ho he hk4 hc5 =>
      ⟨fun hm => absurd hm not_isMapH_id,
       fun _ => h.tab_above k' c o hc ho (by simp only [stepGhost] at he; omega) hk4 hc5⟩
    tab_above := fun k' c o hc ho hlt hk4 hc5 =>
      h.tab_above k' c o hc ho (by simp only [stepGhost] at hlt; omega) hk4 hc5
    tab_ren := fun k' c o hc ho hor hk4 hc5 => by
      rcases hor with hlt | ⟨-, hm⟩
      · rcases Nat.lt_or_ge o gh.i with h1 | h1
        · exact h.tab_ren k' c o hc ho (Or.inl h1) hk4 hc5
        · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
          · exact h.tab_ren k' c o hc ho (Or.inr ⟨h2.symm, isMapH_mapH⟩) hk4 hc5
          · have := hbtw k' o ho h2
            simp only [stepGhost] at hlt
            omega
      · exact absurd hm not_isMapH_id
    renamed_below := ?_
    renamed_cur := ?_
    view_below := ?_
    view_cur := ?_
    view_above := ?_ }, hpos, hle⟩
  · intro k' c o hc ho hlt hh hmem
    rcases Nat.lt_or_ge o gh.i with h1 | h1
    · exact h.renamed_below k' c o hc ho h1 hh hmem
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · exact h.renamed_cur k' c o hc ho h2.symm hh hmem
      · have := hbtw k' o ho h2
        simp only [stepGhost] at hlt
        omega
  · intro k' c o hc ho he hh hmem
    simp at hmem
  · intro k' o ho hlt
    rcases Nat.lt_or_ge o gh.i with h1 | h1
    · exact h.view_below k' o ho h1
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · exact h.view_cur k' o ho h2.symm
      · have := hbtw k' o ho h2
        simp only [stepGhost] at hlt
        omega
  · intro k' o ho he
    simp only [stepGhost] at he
    show gh.V.consts[k']? = Option.map (fun c => c) x.fe.base.consts[k']?
    rw [h.view_above k' o ho (by omega)]
    cases x.fe.base.consts[k']? <;> rfl
  · intro k' o ho hlt
    simp only [stepGhost] at hlt
    exact h.view_above k' o ho (by omega)

/-! ## Part 3. The memory at `crec` -/

/-- **The memory moves with the ghost**: only the pure part names the state, and the step changes only the
record offset, which no cell reads. -/
theorem next_mem {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t s s' : MachineData} {kinds : List Nat}
    (hr12 : ∀ gh : Ghost V, ArmPure x kinds gh s → ScanAt gh s → ScanAt (stepGhost gh) s') :
    BodyMem x R ra t s CInfoH.mapH CInfoH.hs (ArmPure x kinds) ⊢
      BodyMem x R ra t s' (fun _ c => c) (fun _ => []) (fun _ _ => True) := by
  intro hp hb
  obtain ⟨gh, hgh⟩ := hb
  simp only [] at hgh
  rw [pure_sepConj] at hgh
  obtain ⟨⟨hinv, hscan, harm, hacc⟩, hsp⟩ := hgh
  obtain ⟨k, c, -, hk⟩ := harm.2.2.2.2
  refine ⟨stepGhost gh, ?_⟩
  simp only []
  rw [pure_sepConj]
  exact ⟨⟨(next_inv hinv hk).1, hr12 gh harm hscan, trivial, hacc⟩, hsp⟩

theorem next_facts {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t s : MachineData} {kinds : List Nat}
    {m : DataMem} (hm : m ⊨ BodyMem x R ra t s CInfoH.mapH CInfoH.hs (ArmPure x kinds)) :
    ∃ gh : Ghost V, ScanAt gh s ∧ ArmPure x kinds gh s ∧ gh.e.eb = x.e.eb ∧
      0 < crecSize gh.e.ews gh.i ∧ gh.i + crecSize gh.e.ews gh.i ≤ x.e.et := by
  obtain ⟨hh, hb, -⟩ := hm
  obtain ⟨gh, hgh⟩ := hb
  simp only [] at hgh
  rw [pure_sepConj] at hgh
  obtain ⟨⟨hinv, hscan, harm, -⟩, -⟩ := hgh
  obtain ⟨k, c, -, hk⟩ := harm.2.2.2.2
  obtain ⟨-, hpos, hle⟩ := next_inv hinv hk
  exact ⟨gh, hscan, harm, hinv.geom.1, hpos, hle⟩

end Step

/-! ## Part 4. The region -/

set_option maxHeartbeats 4000000 in
/-- **The region of `cap_promote__next`**, for every table family `V` and every placement of the text. -/
theorem next_region {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : NextRegion V := by
  intro x _ R ra t
  xenter hk
  xrun hk
  xcut ConLecheX86.Prove.Cap16.Top.Cut.crec
  · exact ⟨hpre.r14, hpre.r15, hpre.rsp, hpre.df, hpre.align, hpre.kept, hpre.args, hpre.acc⟩
  · refine Satisfies.mono (next_mem (fun gh harm hscan => ?_)) hm
    show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) <<< 3 + s.regs.r12.toBitVec =
      gh.e.eb + BitVec.ofNat 64 (8 * (gh.i + crecSize gh.e.ews gh.i))
    have hbp := harm.2.1
    have hsz : crecSize gh.e.ews gh.i < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hscan' : s.regs.r12.toBitVec = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) := hscan
    rw [hscan']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, hbp]
    omega
  · obtain ⟨gh, hscan, harm, heb, hpos, hle⟩ := next_facts hm
    have hw : x.e.eb.toNat + 8 * x.e.et < 2 ^ 64 := hpre.args.2.2.2.1.env_fits
    have hbp := harm.2.1
    have hsz : crecSize gh.e.ews gh.i < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hscan' : s.regs.r12.toBitVec = gh.e.eb + BitVec.ofNat 64 (8 * gh.i) := hscan
    have h12 : s.regs.r12.toBitVec.toNat = x.e.eb.toNat + 8 * gh.i := by
      rw [hscan', heb, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) <<< 3 +
        s.regs.r12.toBitVec).toNat = x.e.eb.toNat + 8 * (gh.i + crecSize gh.e.ews gh.i) := by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, hbp, h12]
      omega
    show 4 * (x.e.eb.toNat + 8 * x.e.et - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) <<< 3 +
        s.regs.r12.toBitVec).toNat) + 3 < 4 * (x.e.eb.toNat + 8 * x.e.et - s.regs.r12.toBitVec.toNat) + 1
    rw [h12', h12]
    omega

end ConLecheX86.F2.Prove.Cap16.TopNext
