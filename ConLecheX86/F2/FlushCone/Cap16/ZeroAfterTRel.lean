import ConLecheX86.F2.FlushCone.Cap16.ZeroCMInst
import ConLecheX86.F2.Flush.SideEmpty
import ConLecheX86.F2.Prove.Kept.TypeBit
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.FlushCone.Cap16.ZeroAfterTRel
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Prove.Cap16 (cutTo HalfCutF WordCutF WordCutFLo)

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfterTRel

open ConLecheX86.Prove.Kept (IsE dec32)
open ConLecheX86.Prove.View (IsConstN IsLevelN)
open ConLecheX86.F2.Prove.View (T89Rel T11Rel)
open ConLecheX86.F2.Prove.Kept (T12Rel)
open ConLecheX86.Prove.Cap16.ZeroAfterTRel (dec32_none dec32_some dec32_zero keep_get ent_of_node
  node_of_liveE node_of_decodeL live_split isE_congr isConst_congr isLevel_congr words_e)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf)

/-! ## Units -/

/-- The low half of `u64At us j` is unit `j`. -/
theorem u64_lo (us : List (BitVec 32)) (j : Nat) : (u64At us j).toNat % 2 ^ 32 = (us.getD j 0).toNat := by
  unfold u64At
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0).isLt, Nat.shiftLeft_eq]
  have h1 := (us.getD j 0).isLt
  omega

/-- The high half of `u64At us j` is unit `j + 1`. -/
theorem u64_hi (us : List (BitVec 32)) (j : Nat) : (u64At us j).toNat / 2 ^ 32 = (us.getD (j + 1) 0).toNat := by
  unfold u64At
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0).isLt, Nat.shiftLeft_eq]
  have h1 := (us.getD j 0).isLt
  omega

/-- A zero 64-bit word at unit `j` is two zero units. -/
theorem u64_zero {us : List (BitVec 32)} {j : Nat} (h : u64At us j = 0#64) :
    us.getD j 0#32 = 0#32 ∧ us.getD (j + 1) 0#32 = 0#32 := by
  have h1 := u64_lo us j
  have h2 := u64_hi us j
  rw [h] at h1 h2
  have e1 : (us.getD j 0#32).toNat = 0 := h1.symm.trans (by decide)
  have e2 : (us.getD (j + 1) 0#32).toNat = 0 := h2.symm.trans (by decide)
  exact ⟨BitVec.eq_of_toNat_eq (by rw [e1]; rfl), BitVec.eq_of_toNat_eq (by rw [e2]; rfl)⟩

theorem toNat_zero32 : (0#32 : BitVec 32).toNat = 0 := rfl

/-- The 12-byte test of a store at a handle, read off its node. -/
theorem smallAt_of_node {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.smallAt h = v.small := by
  unfold Store.smallAt; rw [hv]

theorem smallAt_congr {st st' : Store} {h : Handle} (e : st.node? h = st'.node? h) :
    st.smallAt h = st'.smallAt h := by
  unfold Store.smallAt; rw [e]

/-! ## One memo row against one forced unit, at any keep test -/

/-- **The model's keep and the machine's forced cut agree at a key whose keep test is `v < P`.** -/
theorem half_keepP {t : Memo Handle Handle} {p : Handle → Handle → Bool} {P sb h x x' : Nat}
    (hp : ∀ v, p h v = decide (v < P)) (hPsb : P ≤ sb)
    (hrel : t.get? h = dec32 x) (hcut : (sb ≤ x → x' = 0) ∧ (x < sb → x' = x))
    (hlive : ∀ v : Nat, t.get? h = some v → v < P ∨ sb ≤ v) :
    (t.keep p).get? h = dec32 x' := by
  rw [keep_get]
  cases ht : t.get? h with
  | none =>
    rw [ht] at hrel
    have hx := dec32_none hrel.symm
    have hx' : x' = 0 := by
      by_cases h0 : sb ≤ x
      · exact hcut.1 h0
      · rw [hcut.2 (by omega)]; exact hx
    rw [hx', dec32_zero]
    rfl
  | some v =>
    rw [ht] at hrel
    obtain ⟨hx0, hvx⟩ := dec32_some hrel.symm
    rcases hlive v ht with hv | hv
    · have hx' : x' = x := hcut.2 (by omega)
      rw [hx', Option.filter_some_pos (by rw [hp]; simp [hv])]
      exact hrel
    · have hx' : x' = 0 := hcut.1 (by omega)
      rw [hx', Option.filter_some_neg (by rw [hp]; simp; omega), dec32_zero]

/-- **A memo relation after the step**, at one node kind `isK`, unit `off` and keep test `p`. -/
theorem memo_after2 {stB st2 stA : Store} {usB usI us2 usA : List (BitVec 32)} {t : Memo Handle Handle}
    {p : Handle → Handle → Bool} {P sb off : Nat} {isK : Store → Nat → Prop}
    (hK : ∀ (st st' : Store) (h : Nat), st.node? h = st'.node? h → (isK st h ↔ isK st' h))
    (hW : ∀ (st : Store) (h : Nat), isK st h → ∃ ent, st.nodes[h]? = some ent ∧ off < ent.node.units)
    (hA2 : ∀ h, stA.node? h = st2.node? h) (h2B : ∀ h, h < P → st2.node? h = stB.node? h)
    (hwfB : stB.WF2) (hTB : stB.TiledS2 P) (hwf2 : st2.WF2) (htop2 : st2.top ≤ us2.length)
    (hpre : ∀ j, j < us2.length → usA.getD j 0#32 = us2.getD j 0#32)
    (hlow : ∀ j, j < P → us2.getD j 0#32 = usI.getD j 0#32)
    (hcut : ∀ h, h < P → h + off < P → isK stB h →
      (sb ≤ (usB.getD (h + off) 0#32).toNat → (usI.getD (h + off) 0#32).toNat = 0) ∧
      ((usB.getD (h + off) 0#32).toNat < sb →
        (usI.getD (h + off) 0#32).toNat = (usB.getD (h + off) 0#32).toNat))
    (hnew : ∀ h, P ≤ h → h < st2.top → isK st2 h → us2.getD (h + off) 0#32 = 0#32)
    (hp : ∀ h v, h < P → isK stB h → p h v = decide (v < P))
    (hpP : ∀ h v, ¬ h < P → p h v = false)
    (hrel : ∀ h, isK stB h → t.get? h = dec32 (usB.getD (h + off) 0#32).toNat)
    (hlive : ∀ h v : Nat, h < P → isK stB h → t.get? h = some v → v < P ∨ sb ≤ v) (hPsb : P ≤ sb) :
    ∀ h, isK stA h → (t.keep p).get? h = dec32 (usA.getD (h + off) 0#32).toNat := by
  intro h hA
  have h2 : isK st2 h := (hK _ _ h (hA2 h)).1 hA
  obtain ⟨ent, hent, hoff⟩ := hW _ _ h2
  have hsp : h + ent.node.units ≤ st2.top := (hwf2.span h ent hent).2
  rw [hpre _ (by omega)]
  by_cases hP : h < P
  · have hB : isK stB h := (hK _ _ h (h2B h hP)).1 h2
    obtain ⟨entB, hentB, hoffB⟩ := hW _ _ hB
    have hst : h + entB.node.units ≤ P := ConLecheX86.Model.Store.TiledS2.no_straddle hwfB hTB h entB hentB hP
    rw [hlow _ (by omega)]
    exact half_keepP (fun v => hp h v hP hB) hPsb (hrel h hB) (hcut h hP (by omega) hB) (fun v hv => hlive h v hP hB hv)
  · rw [hnew h (by omega) (by omega) h2, toNat_zero32, dec32_zero, keep_get]
    cases ht : t.get? h with
    | none => rfl
    | some v => exact Option.filter_some_neg (by simp [hpP h v hP])

/-- **The domain of a memo after the step**: a key that keeps a row is below `P` and was a key before. -/
theorem memo_domP {stB st2 stA : Store} {t : Memo Handle Handle} {p : Handle → Handle → Bool} {P : Nat}
    {isK : Store → Nat → Prop}
    (hK : ∀ (st st' : Store) (h : Nat), st.node? h = st'.node? h → (isK st h ↔ isK st' h))
    (hA2 : ∀ h, stA.node? h = st2.node? h) (h2B : ∀ h, h < P → st2.node? h = stB.node? h)
    (hpP : ∀ h v, ¬ h < P → p h v = false)
    (hdom : ∀ h, (t.get? h).isSome → isK stB h) :
    ∀ h, ((t.keep p).get? h).isSome → isK stA h := by
  intro h hs
  rw [keep_get] at hs
  cases ht : t.get? h with
  | none => rw [ht] at hs; simp at hs
  | some v =>
    rw [ht] at hs
    by_cases hP : h < P
    · have hB := hdom h (by rw [ht]; rfl)
      exact (hK _ _ h (hA2 h)).2 ((hK _ _ h (h2B h hP)).2 hB)
    · rw [Option.filter_some_neg (by simp [hpP h v hP])] at hs
      simp at hs

/-! ## The node kinds and their footprints in units -/

/-- An expression node that is not 12 bytes (the key of T1 / T2 in the arena). -/
def IsEBig (st : Store) (h : Nat) : Prop := IsE st h ∧ st.smallAt h = false

theorem isEBig_congr (st st' : Store) (h : Nat) (e : st.node? h = st'.node? h) :
    IsEBig st h ↔ IsEBig st' h := by
  unfold IsEBig
  rw [isE_congr st st' h e, smallAt_congr e]

theorem isEBig_units (st : Store) (h : Nat) (hE : IsEBig st h) :
    ∃ ent, st.nodes[h]? = some ent ∧ 5 < ent.node.units := by
  obtain ⟨⟨n, hn⟩, hs⟩ := hE
  obtain ⟨ent, he, hv⟩ := ent_of_node hn
  refine ⟨ent, he, ?_⟩
  rw [smallAt_of_node hn] at hs
  rw [hv]
  unfold Node.units
  rw [if_neg (by rw [hs]; simp)]
  have := words_e n
  omega

/-- A node of an expression that is not 12 bytes and is no variable: the ones whose unit `h + 5` keeps a head form. -/
def IsEBigN (st : Store) (h : Nat) : Prop := IsEBig st h ∧ ConLecheX86.F2.Prove.Kept.isFv st h = false

theorem isEBigN_congr (st st' : Store) (h : Nat) (e : st.node? h = st'.node? h) :
    IsEBigN st h ↔ IsEBigN st' h := by
  unfold IsEBigN
  rw [isEBig_congr st st' h e, ConLecheX86.F2.Prove.Kept.isFv_congr e]

theorem isConst_units (st : Store) (h : Nat) (hC : IsConstN st h) :
    ∃ ent, st.nodes[h]? = some ent ∧ 7 < ent.node.units := by
  obtain ⟨n, us, hn⟩ := hC
  obtain ⟨ent, he, hv⟩ := ent_of_node hn
  exact ⟨ent, he, by rw [hv]; show 7 < 8; omega⟩

theorem isLevel_units (st : Store) (h : Nat) (hL : IsLevelN st h) :
    ∃ ent, st.nodes[h]? = some ent ∧ 4 < ent.node.units := by
  obtain ⟨l, hn⟩ := hL
  obtain ⟨ent, he, hv⟩ := ent_of_node hn
  exact ⟨ent, he, by rw [hv]; show 4 < 6; omega⟩

/-! ## The three relations after the step, at the model's states -/

/-- **The three relations after the step**, from the before state's relations and live values, the node
agreement of the store after with the promoted store and of the promoted store with the store before (below `P`),
the gap `[P, sb)`, the units (prefix, (3), the forced cut (2) at the store before, (4)), and the side tables
emptied. -/
theorem trel_after2 {L2 : Lim2} {σB σA : RState} {st2 : Store} {usB usI us2 usA : List (BitVec 32)}
    {t1B t2B : SideImg} {P sb : Nat}
    (hnA : ∀ h, σA.store.node? h = st2.node? h)
    (hnB : ∀ h, h < P → st2.node? h = σB.store.node? h)
    (ht1 : σA.t1 = σB.t1.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k))
    (ht2 : σA.t2 = σB.t2.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k))
    (hop : σA.opened = [])
    (hty : σA.constTy = σB.constTy.keep (fun k v => decide (k < P) && (v == 1 || decide (v < P))))
    (hva : σA.constVal = σB.constVal.keep (fun k v => decide (k < P) && decide (v < P)))
    (hls : σA.lsimp = σB.lsimp.keep (fun k v => decide (k < P) && decide (v < P)))
    (hlz : σA.lnz = σB.lnz.keep (fun k _ => decide (k < P)))
    (hwfB : σB.store.WF2) (hTB : σB.store.TiledS2 P)
    (hz : ∀ h : Nat, P ≤ h → h < sb → σB.store.nodes[h]? = none) (hPsb : P ≤ sb)
    (hwf2 : st2.WF2) (htop2 : st2.top ≤ us2.length)
    (hpre : ∀ j, j < us2.length → usA.getD j 0#32 = us2.getD j 0#32)
    (hlow : ∀ j, j < P → us2.getD j 0#32 = usI.getD j 0#32)
    (hc2 : ∀ (h : Nat) (n : NodeE), σB.store.node? h = some (.e n) → (Node.e n).small = false → h + 4 < P →
      WordCutF sb (u64At usB (h + 4)) (u64At usI (h + 4)))
    (hc2lo : ∀ (h : Nat) (l : NodeL), σB.store.node? h = some (.l l) → h + 4 < P →
      WordCutFLo sb (u64At usB (h + 4)) (u64At usI (h + 4)))
    (hc3 : ∀ (h : Nat) (nm us : Handle), σB.store.node? h = some (.e (.const nm us)) → h + 6 < P →
      WordCutF sb (u64At usB (h + 6)) (u64At usI (h + 6)))
    (hnew : ConLecheX86.F2.Flush.Promote.CacheZero2 st2 us2 P)
    (h12 : T12Rel L2 σB usB t1B t2B) (h89 : T89Rel σB usB) (h11 : T11Rel σB usB)
    (hl1 : ∀ h v, σB.t1.get? h = some v → (σB.store.node? v).isSome)
    (hl2 : ∀ h v, σB.t2.get? h = some v → (σB.store.node? v).isSome)
    (hlty : ∀ h v, σB.constTy.get? h = some v → v ≠ 1 → (σB.store.node? v).isSome)
    (hlva : ∀ h v, σB.constVal.get? h = some v → (σB.store.node? v).isSome)
    (hlls : ∀ h v, σB.lsimp.get? h = some v → (σB.store.node? v).isSome) :
    T12Rel L2 σA usA t1B.zero t2B.zero ∧ T89Rel σA usA ∧ T11Rel σA usA := by
  have live : ∀ {t : Memo Handle Handle}, (∀ h v, t.get? h = some v → (σB.store.node? v).isSome) →
      ∀ {isK : Store → Nat → Prop} (h v : Nat), h < P → isK σB.store h → t.get? h = some v → v < P ∨ sb ≤ v :=
    fun hl _ h v _ _ hv => live_split hz (hl h v hv)
  have one_lt : ∀ h : Nat, h < P → IsConstN σB.store h → 1 < P := fun h hh hC => by
    obtain ⟨e, he, hu⟩ := isConst_units σB.store h hC
    have hst : h + e.node.units ≤ P := ConLecheX86.Model.Store.TiledS2.no_straddle hwfB hTB h e he hh
    omega
  have liveTy : ∀ h v : Nat, h < P → IsConstN σB.store h → σB.constTy.get? h = some v → v < P ∨ sb ≤ v := fun h v hh hC hv => by
    by_cases h1 : v = 1
    · exact Or.inl (h1 ▸ one_lt h hh hC)
    · exact live_split hz (hlty h v hv h1)
  have hAB : ∀ h, h < P → σA.store.node? h = σB.store.node? h := fun h hh => (hnA h).trans (hnB h hh)
  have pT : ∀ h v, h < P → IsEBig σB.store h →
      (decide (h < P) && decide (v < P) && !σB.store.smallAt h) = decide (v < P) := by
    intro h v hh hE
    rw [hE.2]; simp [hh]
  have pTn : ∀ h v, ¬ h < P → (decide (h < P) && decide (v < P) && !σB.store.smallAt h) = false := by
    intro h v hh; simp [hh]
  have pK : ∀ h v, h < P → (decide (h < P) && decide (v < P)) = decide (v < P) := by
    intro h v hh; simp [hh]
  have pC : ∀ h v, h < P → IsConstN σB.store h → (decide (h < P) && (v == 1 || decide (v < P))) = decide (v < P) := by
    intro h v hh hC
    have h1 := one_lt h hh hC
    by_cases hv : v = 1
    · subst hv; simp [hh, h1]
    · simp [hh, hv]
  have pCn : ∀ h v, ¬ h < P → (decide (h < P) && (v == 1 || decide (v < P))) = false := by
    intro h v hh; simp [hh]
  have pKn : ∀ h v, ¬ h < P → (decide (h < P) && decide (v < P)) = false := by
    intro h v hh; simp [hh]
  have c4 : ∀ h, h < P → h + 4 < P → IsEBig σB.store h →
      (sb ≤ (usB.getD (h + 4) 0#32).toNat → (usI.getD (h + 4) 0#32).toNat = 0) ∧
      ((usB.getD (h + 4) 0#32).toNat < sb → (usI.getD (h + 4) 0#32).toNat = (usB.getD (h + 4) 0#32).toNat) := by
    intro h _ hh hE
    obtain ⟨⟨n, hn⟩, hs⟩ := hE
    have hw := (hc2 h n hn (by rw [← smallAt_of_node hn]; exact hs) hh).1
    rw [u64_lo, u64_lo] at hw
    exact hw
  have c5 : ∀ h, h < P → h + 5 < P → IsEBig σB.store h →
      (sb ≤ (usB.getD (h + 5) 0#32).toNat → (usI.getD (h + 5) 0#32).toNat = 0) ∧
      ((usB.getD (h + 5) 0#32).toNat < sb → (usI.getD (h + 5) 0#32).toNat = (usB.getD (h + 5) 0#32).toNat) := by
    intro h _ hh hE
    obtain ⟨⟨n, hn⟩, hs⟩ := hE
    have hw := (hc2 h n hn (by rw [← smallAt_of_node hn]; exact hs) (by omega)).2
    rw [u64_hi, u64_hi] at hw
    exact hw
  have c6 : ∀ h, h < P → h + 6 < P → IsConstN σB.store h →
      (sb ≤ (usB.getD (h + 6) 0#32).toNat → (usI.getD (h + 6) 0#32).toNat = 0) ∧
      ((usB.getD (h + 6) 0#32).toNat < sb → (usI.getD (h + 6) 0#32).toNat = (usB.getD (h + 6) 0#32).toNat) := by
    intro h _ hh hC
    obtain ⟨nm, us, hn⟩ := hC
    have hw := (hc3 h nm us hn hh).1
    rw [u64_lo, u64_lo] at hw
    exact hw
  have c7 : ∀ h, h < P → h + 7 < P → IsConstN σB.store h →
      (sb ≤ (usB.getD (h + 7) 0#32).toNat → (usI.getD (h + 7) 0#32).toNat = 0) ∧
      ((usB.getD (h + 7) 0#32).toNat < sb → (usI.getD (h + 7) 0#32).toNat = (usB.getD (h + 7) 0#32).toNat) := by
    intro h _ hh hC
    obtain ⟨nm, us, hn⟩ := hC
    have hw := (hc3 h nm us hn (by omega)).2
    rw [u64_hi, u64_hi] at hw
    exact hw
  have cL : ∀ h, h < P → h + 4 < P → IsLevelN σB.store h →
      (sb ≤ (usB.getD (h + 4) 0#32).toNat → (usI.getD (h + 4) 0#32).toNat = 0) ∧
      ((usB.getD (h + 4) 0#32).toNat < sb → (usI.getD (h + 4) 0#32).toNat = (usB.getD (h + 4) 0#32).toNat) := by
    intro h _ hh hL
    obtain ⟨l, hn⟩ := hL
    have hw := (hc2lo h l hn hh).1
    rw [u64_lo, u64_lo] at hw
    exact hw
  have n4 : ∀ h, P ≤ h → h < st2.top → IsEBig st2 h → us2.getD (h + 4) 0#32 = 0#32 := by
    intro h h1 h2 hE
    obtain ⟨⟨n, hn⟩, hs⟩ := hE
    exact (u64_zero ((hnew h h1 h2).1 (Or.inl ⟨n, hn, by rw [← smallAt_of_node hn]; exact hs⟩))).1
  have n5 : ∀ h, P ≤ h → h < st2.top → IsEBig st2 h → us2.getD (h + 5) 0#32 = 0#32 := by
    intro h h1 h2 hE
    obtain ⟨⟨n, hn⟩, hs⟩ := hE
    exact (u64_zero ((hnew h h1 h2).1 (Or.inl ⟨n, hn, by rw [← smallAt_of_node hn]; exact hs⟩))).2
  have n6 : ∀ h, P ≤ h → h < st2.top → IsConstN st2 h → us2.getD (h + 6) 0#32 = 0#32 := by
    intro h h1 h2 hC
    obtain ⟨nm, us, hn⟩ := hC
    exact (u64_zero ((hnew h h1 h2).2 ⟨nm, us, hn⟩)).1
  have n7 : ∀ h, P ≤ h → h < st2.top → IsConstN st2 h → us2.getD (h + 7) 0#32 = 0#32 := by
    intro h h1 h2 hC
    obtain ⟨nm, us, hn⟩ := hC
    exact (u64_zero ((hnew h h1 h2).2 ⟨nm, us, hn⟩)).2
  have nL : ∀ h, P ≤ h → h < st2.top → IsLevelN st2 h → us2.getD (h + 4) 0#32 = 0#32 := by
    intro h h1 h2 hL
    obtain ⟨l, hn⟩ := hL
    exact (u64_zero ((hnew h h1 h2).1 (Or.inr (Or.inl ⟨l, hn⟩)))).1
  have noSmall : ∀ {t : Memo Handle Handle} (k : Handle) (v : Handle),
      (t.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k)).get? k = some v →
      σA.store.smallAt k = false := by
    intro t k v hk
    obtain ⟨-, hp⟩ := Memo.get?_keep hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    rw [smallAt_congr (hAB k hp.1.1)]
    exact hp.2
  have side : ∀ {t : Memo Handle Handle} {tB : SideImg}, SideOK tB →
      SideView σA.store (fun h => (t.keep (fun k v => decide (k < P) && decide (v < P) &&
        !σB.store.smallAt k)).get? h) tB.zero := by
    intro t tB hok
    refine SideView.zero hok (fun h v hv hs => ?_)
    show (t.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k)).get? h = none
    cases hk : (t.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k)).get? h with
    | none => rfl
    | some x =>
      have h0 := noSmall h x hk
      rw [smallAt_of_node hv, hs] at h0
      cases h0
  have cnt0 : ∀ {t : Memo Handle Handle},
      (t.keep (fun k v => decide (k < P) && decide (v < P) && !σB.store.smallAt k)).smallCount σA.store = 0 := by
    intro t
    apply Memo.smallCount_eq_zero
    intro k hk
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hk
    exact noSmall k v hv
  refine ⟨⟨?_, ?_, fun p v hv => by rw [hop] at hv; simp at hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro h hE hs
    rw [ht1]
    exact memo_after2 isEBig_congr (fun st h hE => let ⟨e, he, hu⟩ := isEBig_units st h hE; ⟨e, he, by omega⟩)
      hnA hnB hwfB hTB hwf2 htop2 hpre hlow c4 n4 pT pTn
      (fun h hE => h12.t1 h hE.1 hE.2) (live hl1) hPsb h ⟨hE, hs⟩
  · intro h hE hs
    rw [ht2]
    cases hv : ConLecheX86.F2.Prove.Kept.isFv σA.store h with
    | false =>
      rw [ConLecheX86.F2.Prove.Kept.w2hi_of hv]
      exact memo_after2 isEBigN_congr (fun st h hE => isEBig_units st h hE.1)
        hnA hnB hwfB hTB hwf2 htop2 hpre hlow (fun h h1 h2 hE => c5 h h1 h2 hE.1) (fun h h1 h2 hE => n5 h h1 h2 hE.1)
        (fun h v h1 hE => pT h v h1 hE.1) pTn
        (fun h hE => (h12.t2 h hE.1.1 hE.1.2).trans (by rw [ConLecheX86.F2.Prove.Kept.w2hi_of hE.2])) (live hl2) hPsb h ⟨⟨hE, hs⟩, hv⟩
    | true =>
      rw [ConLecheX86.F2.Prove.Kept.w2hi_fv hv, toNat_zero32, dec32_zero, keep_get]
      by_cases hP : h < P
      · have hnh : σA.store.node? h = σB.store.node? h := (hnA h).trans (hnB h hP)
        have hB : IsEBig σB.store h := (isEBig_congr _ _ h hnh).1 ⟨hE, hs⟩
        rw [h12.t2 h hB.1 hB.2, ConLecheX86.F2.Prove.Kept.w2hi_fv ((ConLecheX86.F2.Prove.Kept.isFv_congr hnh).symm.trans hv), toNat_zero32,
          dec32_zero]
        rfl
      · cases ht : σB.t2.get? h with
        | none => rfl
        | some v => exact Option.filter_some_neg (by simp [hP])
  · rw [ht1]; exact side h12.side1.ok
  · rw [ht2]; exact side h12.side2.ok
  · show 0 = σA.t1.smallCount σA.store
    rw [ht1]; exact cnt0.symm
  · show 0 = σA.t2.smallCount σA.store
    rw [ht2]; exact cnt0.symm
  · exact h12.lim1
  · exact h12.lim2
  · intro h hs
    rw [ht1] at hs
    exact memo_domP isE_congr hnA hnB pTn h12.t1dom h hs
  · intro h hs
    rw [ht2] at hs
    exact memo_domP isE_congr hnA hnB pTn h12.t2dom h hs
  · exact T1OK.empty (side (t := σB.t1) h12.side1.ok).ok h12.t1ok.ord h12.t1ok.bitLen (fun i _ => SideImg.zero_slot t1B i)
  · exact h12.sh2
  · intro h hC
    rw [hty]
    exact memo_after2 isConst_congr (fun st h hC => let ⟨e, he, hu⟩ := isConst_units st h hC; ⟨e, he, by omega⟩)
      hnA hnB hwfB hTB hwf2 htop2 hpre hlow c6 n6 pC pCn
      h89.ty liveTy hPsb h hC
  · intro h hC
    rw [hva]
    exact memo_after2 isConst_congr isConst_units
      hnA hnB hwfB hTB hwf2 htop2 hpre hlow c7 n7 (fun h v hh _ => pK h v hh) pKn
      h89.val (live hlva) hPsb h hC
  · intro h hs
    rw [hty] at hs
    exact memo_domP isConst_congr hnA hnB pCn h89.tydom h hs
  · intro h hs
    rw [hva] at hs
    exact memo_domP isConst_congr hnA hnB pKn h89.valdom h hs
  · intro h hL
    rw [hls]
    exact memo_after2 isLevel_congr isLevel_units
      hnA hnB hwfB hTB hwf2 htop2 hpre hlow cL nL (fun h v hh _ => pK h v hh) pKn
      h11.simp (live hlls) hPsb h hL
  · intro h hs
    rw [hls] at hs
    exact memo_domP isLevel_congr hnA hnB pKn h11.dom h hs
  · intro h
    rw [hlz, keep_get, h11.lnz h]
    rfl

/-! ## At the instance -/

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) {DF : DeclFacts2 L2}
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

theorem zavTRel
    (hWs : ∀ S B s g, (RV.img S B s g).us = g.w.img.us)
    (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat)
    (hsb : ∀ S B s g, (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64))
    (h2 : ∀ s : St L2, W.store s = s.core.store)
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w)
    (hc2 : ∀ (h : Handle) (n : NodeE), (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.e n) →
      (Node.e n).small = false → h + 4 < RV.pt S B w.s w.g →
      WordCutF (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 4)) (u64At w.img'.us (h + 4)))
    (hc2lo : ∀ (h : Handle) (l : NodeL), (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.l l) →
      h + 4 < RV.pt S B w.s w.g →
      WordCutFLo (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 4)) (u64At w.img'.us (h + 4)))
    (hc3 : ∀ (h : Handle) (nm us : Handle),
      (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = some (.e (.const nm us)) →
      h + 6 < RV.pt S B w.s w.g →
      WordCutF (W.scr S B w.s w.g).toNat (u64At (RV.img S B w.s w.g).us (h + 6)) (u64At w.img'.us (h + 6)))
    (hlow : ∀ j, j < RV.pt S B w.s w.g → w.img2.us.getD j 0#32 = w.img'.us.getD j 0#32)
    (hnew : ConLecheX86.F2.Flush.Promote.CacheZero2 w.st2 w.img2.us (RV.pt S B w.s w.g)) :
    T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
      T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
      T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us := by
  have hK := ConLecheX86.F2.Prove.Cap16.PartZeroCM.keptOKOf M F11 Front Lw L W DF scan RV promote S B s' g' w hp
  obtain ⟨-, hafter, hT, -, -, hPP, hVQ⟩ := hp
  have hT' : TiledW (capViewCM F11 Front M Lw) w.s w.g := hT
  obtain ⟨-, -, -, -, -, -, -, -, harena, -, -, -, -, -, -, -, -, -, -, hagree, -, -, -, -, hSI2, -⟩ := hPP
  obtain ⟨⟨⟨hSO, -, -, -, -⟩, -⟩, -⟩ := hVQ
  have hKO := hK.1
  have hKM := hK.2
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hafter
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2) w.st2.top :=
    congrArg Prod.snd hafter
  subst hs
  subst hg
  have hw2 : w.st2.WF2 := hSI2.wf2
  have hPt' := hpt S B w.s w.g
  have hsb' := hsb S B w.s w.g
  have hWs' := hWs S B w.s w.g
  have hstB : W.store w.s = w.s.core.store := h2 w.s
  have hPlt : ∀ h, h < w.g.o.2.promoTop.toNat → h < RV.pt S B w.s w.g := fun h hh => by rw [hPt']; exact hh
  have hcutN : ∀ h, h < w.g.o.2.promoTop.toNat →
      (cutTo (W.store w.s) (RV.pt S B w.s w.g)).node? h = w.s.core.store.node? h := by
    intro h hh
    unfold cutTo
    rw [ConLecheX86.Link.restrict_node?, if_pos (by simp [hPt', hh]), hstB]
  refine trel_after2 (σB := w.s.core) (st2 := w.st2) (usB := w.g.w.img.us) (usI := w.img'.us)
    (us2 := w.img2.us) (P := w.g.o.2.promoTop.toNat) (sb := w.g.o.2.scrBase.toNat)
    (fun h => ConLecheX86.Link.retop_node? hw2.toWF _ _ h)
    (fun h hh => (hagree h (hPlt h hh)).trans (congrArg (fun st => st.node? h) hstB))
    rfl rfl rfl rfl rfl rfl rfl hSO.wf2 hT'.tiled hT'.z_empty hT'.pt_sb hw2
    (by rw [harena.len]; exact hw2.top_le) (fun j hj => ?_)
    (fun j hj => hlow j (hPlt j hj)) ?_ ?_ ?_ ?_
    hKO.krel.t12 hKO.t89 hKO.t11
    (fun h v hv => node_of_liveE (hKM.live.1 false .infer h v hv))
    (fun h v hv => node_of_liveE (hKM.live.1 false .whnfCore h v hv))
    (fun h v hv h1 => node_of_liveE (hKM.liveT89 h v (Or.inl ⟨hv, h1⟩)))
    (fun h v hv => node_of_liveE (hKM.liveT89 h v (Or.inr hv)))
    (fun h v hv => by obtain ⟨lu, -, hd⟩ := hKM.lsBack h v hv; exact node_of_decodeL ⟨_, hd⟩)
  · show (w.img2.us ++ _).getD j 0#32 = w.img2.us.getD j 0#32
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · intro h n hn hs hh
    have hc := hc2 h n (by rw [hcutN h (by omega)]; exact hn) hs (by rw [hPt']; exact hh)
    rw [hsb', hWs'] at hc
    exact hc
  · intro h l hn hh
    have hc := hc2lo h l (by rw [hcutN h (by omega)]; exact hn) (by rw [hPt']; exact hh)
    rw [hsb', hWs'] at hc
    exact hc
  · intro h nm us hn hh
    have hc := hc3 h nm us (by rw [hcutN h (by omega)]; exact hn) (by rw [hPt']; exact hh)
    rw [hsb', hWs'] at hc
    exact hc
  · intro h h1 h2'
    exact hnew h (by rw [hPt']; exact h1) h2'

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfterTRel
