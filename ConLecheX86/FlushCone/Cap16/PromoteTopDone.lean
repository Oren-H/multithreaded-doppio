import ConLecheX86.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.FlushCone.Cap16.PromoteEnvOK

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK KindAt kindOf c5Of tableAt
  tableOfK)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Model.Cap16 (promoteRoots Spec spec_of_denote denoteAgree_low NodesAgree
  nodesAgree_of_pos)

namespace ConLecheX86.Link.Kept

open ConLeche ConLecheX86.Model ConLecheX86.Link

theorem EnvOK.ren_new_declOf {st st' : Store} {E : EnvT} {env : Env} {K : Handle → Bool}
    {ρ : Handle → Handle}
    (h : EnvOK st E env) (hwf : st.WF) (hwf' : st'.WF)
    (hN : ∀ n, K n = true → st'.decodeN n = st.decodeN n)
    (hd : ∀ n, st'.declOf n = st.declOf n)
    (hown : ∀ c ∈ E.consts.toList, K c.cv.name = true)
    (hnat : st'.natRes = st.natRes) (hstr : st'.strRes = st.strRes)
    (hρ : ∀ c ∈ E.consts.toList, ∀ x ∈ c.hs, RenAt st st' ρ x)
    (hρt : ∀ t ∈ E.tables.toList, ∀ x ∈ t.hs, RenAt st st' ρ x) : EnvOK st' (E.mapH ρ) env := by
  have hall : ∀ c ∈ E.consts.toList, ∃ v, st.decCI c = some v := by
    have hd := h.decode
    unfold EnvT.decode at hd
    cases h1 : E.consts.toList.mapM st.decCI with
    | none => simp [h1] at hd
    | some cs => exact mapM_some_mem h1
  have hdK : ∀ n, st.declOf n ≠ 0 → K n = true := fun n hn => by
    obtain ⟨c, hcm, -, hname⟩ := EnvOK.declared_own h hwf hn
    rw [← hname]
    exact hown c hcm
  refine ⟨EnvT.decode_ren hρ hρt h.decode, fun n N hN' => ?_, fun n hn => ?_, ?_, ?_⟩
  · cases hK : K n with
    | true =>
      have hN0 : st.decodeN n = some N := by rw [← hN n hK]; exact hN'
      rw [findH_mapH (hd n)]
      have hf := h.find n N hN0
      cases hc : E.findH st n with
      | none => simpa [hc] using hf
      | some c =>
        rw [hc] at hf
        obtain ⟨v, hv⟩ := hall c (findH_mem hc)
        simp only [Option.map_some, Option.bind_some] at hf ⊢
        rw [decCI_ren (hρ c (findH_mem hc)) hv, ← hf, hv]
    | false =>
      have h0 : st.declOf n = 0 := by
        cases hz : st.declOf n with
        | zero => rfl
        | succ i =>
          have hk1 := hdK n (by rw [hz]; exact Nat.succ_ne_zero i)
          rw [hk1] at hK
          cases hK
      have hL : (E.mapH ρ).findH st' n = none := by
        rw [findH_mapH (hd n)]
        unfold EnvT.findH
        rw [h0]
        rfl
      rw [hL]
      cases hf : env.find? N with
      | none => rfl
      | some ci =>
        exfalso
        obtain ⟨hmem, hname⟩ := EnvGrow.find?_name hf
        obtain ⟨c, hcm, hci⟩ := EnvT.decode_mem h.decode hmem
        have hm : st.decodeN c.cv.name = some N := by rw [EnvGrow.decCI_name hci, hname]
        have hm' : st'.decodeN c.cv.name = some N := by rw [hN _ (hown c hcm)]; exact hm
        have heq : n = c.cv.name := decodeN_inj hwf' hN' hm'
        rw [heq, hown c hcm] at hK
        cases hK
  · have hn0 : st.declOf n ≠ 0 := by rwa [← hd n]
    have hK := hdK n hn0
    obtain ⟨N, c, h1, h2, h3⟩ := h.word n hn0
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h3
    refine ⟨N, c.mapH ρ, by rw [hN n hK]; exact h1, by rw [findH_mapH (hd n), h2]; rfl, ?_⟩
    rw [decCI_ren (hρ c (findH_mem h2)) hv]
    rfl
  · intro hb; rw [hnat] at hb; exact h.natRes hb
  · rw [hstr]; exact h.strRes

end ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.Cap16.Top.Done115

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top

variable [XHost]

/-! ## The two premises -/

/-! ## What the post asks, at five witnesses -/

/-! ## The model side: the records and the tables at the done cut -/

/-- The kind byte each record kind has. -/
def ckind : CInfoH → Nat
  | .axiomInfo _ => 1
  | .defnInfo _ _ _ => 2
  | .thmInfo _ => 3
  | .indInfo _ _ => 4
  | .ctorInfo _ _ _ _ => 5
  | .recInfo _ _ _ _ _ => 6

omit [XHost] in
/-- `KindAt` pins the kind byte. -/
theorem kindOf_of_kindAt {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : KindAt ws lim o c) :
    kindOf ws o = ckind c := by
  cases c with
  | axiomInfo v => exact h
  | defnInfo v y hh => exact h.1
  | thmInfo v => exact h
  | indInfo v caps => exact h.1
  | ctorInfo v a b T => exact h.1
  | recInfo v a b cc rs => exact h.1

omit [XHost] in
theorem ckind_mapH (ρ : Handle → Handle) (c : CInfoH) : ckind (CInfoH.mapH ρ c) = ckind c := by
  cases c <;> rfl

omit [XHost] in
theorem filterMap_congr' {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

omit [XHost] in
theorem envT_ext : ∀ {A B : EnvT}, A.consts = B.consts → A.tables = B.tables → A = B
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

theorem resOK_cut {st z : Store} {P : Nat} {env : ConLeche.Env} (hwf : st.WF)
    (hnb : ∀ h : Handle, h < P → z.nodes[h]? = st.nodes[h]?)
    (hrb : ∀ h : Handle, h < P → z.resBit h = st.resBit h)
    (hra : ∀ h : Handle, P ≤ h → z.resBit h = false) (hR : ConLecheX86.Model.Store.ResOK env st) :
    ConLecheX86.Model.Store.ResOK env z := by
  unfold ConLecheX86.Model.Store.ResOK at hR ⊢
  intro h hb
  by_cases hh : h < P
  · rw [hrb h hh] at hb
    obtain ⟨e, he, hres⟩ := hR h hb
    exact ⟨e, by rw [ConLecheX86.Model.Cap16.decodeE_below hwf hnb hh]; exact he, hres⟩
  · rw [hra h (Nat.le_of_not_lt hh)] at hb
    cases hb

/-- The name words' clause moves the same way (`CutAt.declOf_below`, `declOf_above`, the decodes below `P`). -/
theorem declRes_cut {st z : Store} {P : Nat} {env : ConLeche.Env} (hwf : st.WF)
    (hnb : ∀ h : Handle, h < P → z.nodes[h]? = st.nodes[h]?)
    (hdb : ∀ h : Handle, h < P → z.declOf h = st.declOf h)
    (hda : ∀ h : Handle, P ≤ h → z.declOf h = 0)
    (hD : ConLecheX86.Link.Kept.DeclRes st env) : ConLecheX86.Link.Kept.DeclRes z env := by
  intro n hn
  by_cases hh : n < P
  · rw [hdb n hh] at hn
    obtain ⟨N, hN, hf⟩ := hD n hn
    exact ⟨N, by rw [ConLecheX86.Model.Cap16.decodeN_below hwf hnb hh]; exact hN, hf⟩
  · exact absurd (hda n (Nat.le_of_not_lt hh)) hn

/-- The literal bits' clause (`CutAt.natRes`, `strRes`). -/
theorem litRes_cut {st z : Store} {env : ConLeche.Env} (hn : z.natRes = st.natRes) (hs : z.strRes = st.strRes)
    (hL : ConLecheX86.Link.Kept.LitRes st env) : ConLecheX86.Link.Kept.LitRes z env :=
  ⟨fun h => hL.nat (by rw [hn] at h; exact h), by rw [hs]; exact hL.str⟩

theorem name_mem_hs (c : CInfoH) : c.cv.name ∈ CInfoH.hs c := by
  cases c <;> simp [CInfoH.cv, CInfoH.hs, CValH.hs]

/-- Agreement of the five decodes is a renaming with its decodes. -/
theorem renAt_of_agree {st st' : Store} {ρ : Handle → Handle} {h : Handle}
    (hag : ConLecheX86.Cap16.denoteAgree st st' h (ρ h)) : ConLecheX86.Link.Kept.RenAt st st' ρ h :=
  ⟨fun y hy => by rw [hag.1]; exact hy, fun y hy => by rw [hag.2.2.2.1]; exact hy,
   fun y hy => by rw [hag.2.1]; exact hy⟩

/-! ## The memory side -/

/-- **A memory holds what a part of its assertion says.** -/
theorem sat_drop {P Q : SepProp} {m : DataMem} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨_, ⟨h1, h2, _, rfl, hp, _⟩, hk⟩ := h
  refine ⟨h1, hp, fun a c hc => hk a c ?_⟩
  show (h1.phys a).or (h2.phys a) = some c
  rw [hc]; rfl

section Body

variable {V : Tables} {x : PromoArgs V} {R : SepProp} {ra : Int64} {t s0 : MachineData}
  {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
  {extra : Ghost V → MachineData → Prop}

end Body

/-- **The frame of the entry, merged back**: the five words the entry's pushes and `subq` took, and the area
below them, are the caller's stack area again. -/
theorem stack_frame40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    StackCells lo r =
      memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗ StackCells lo (r - 40#64) := by
  have hr := r.isLt
  have a1 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have a2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have a3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have a4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have s40 : memRegion (r - 40#64) 40 =
      memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗
        memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    have q1 : memRegion (r - 40#64) 40 = memRegion (r - 40#64) (8 + 32) := rfl
    have q2 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) (8 + 24) := rfl
    have q3 : memRegion (r - 24#64) 24 = memRegion (r - 24#64) (8 + 16) := rfl
    have q4 : memRegion (r - 16#64) 16 = memRegion (r - 16#64) (8 + 8) := rfl
    rw [q1, memRegion_split _ 8 32 (by omega), a1, q2, memRegion_split _ 8 24 (by omega), a2, q3,
      memRegion_split _ 8 16 (by omega), a3, q4, memRegion_split _ 8 8 (by omega), a4]
  have e2 : memRegion lo (r.toNat - 40 - lo.toNat) = StackCells lo (r - 40#64) := by
    show _ = memRegion lo ((r - 40#64).toNat - lo.toNat)
    have e40 : (r - 40#64).toNat = r.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [e40]
  show memRegion lo (r.toNat - lo.toNat) = _
  rw [memRegion_split_below (n := 40) h, s40, e2]
  ac_rfl

/-- `stack_frame40` at `r + 40`, in the offsets the pops leave. -/
theorem stack_frame40' {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    StackCells lo (r + 40#64) =
      memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
        memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ StackCells lo r := by
  have hr := r.isLt
  have b0 : r + 40#64 - 40#64 = r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have b1 : r + 40#64 - 32#64 = r + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have b2 : r + 40#64 - 24#64 = r + 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have b3 : r + 40#64 - 16#64 = r + 24#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have b4 : r + 40#64 - 8#64 = r + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [stack_frame40 h, b0, b1, b2, b3, b4]

/-! ## The region -/

end ConLecheX86.Prove.Cap16.Top.Done115
