import ConLecheX86.FlushCone.Cap16.PartFireLive
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg kindOf u32At ListAt FireAt RuleAt KindAt CRecOK crecSize)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.EnvFacts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.EnvFacts

open ConLecheX86.Prove.Cap16 (FireLive FireAtW)
open ConLecheX86.Prove.Cap16.EnvFrame (rulesExtent fireBase fireLv firePin fireExtent FireWalked)

/-- The record of the view at a record offset. -/
theorem const_at_off {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hrep : EnvRep st V img e)
    {k o : Nat} (ho : e.off[k]? = some o) : ∃ c, V.base.consts[k]? = some c := by
  have hk : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  have hl : e.off.length = V.base.consts.size := hrep.off_len
  exact ⟨V.base.consts[k]'(by omega), Array.getElem?_eq_getElem (by omega)⟩

/-- **`EnvAtBoundary.fire`, for every `sb`**: the by-position fire record of a prefix REC names only nodes of
the store, from the table's decode, `EnvRep` and `FireNamed`. -/
theorem fire_of_decode {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hwf : st.WF2) (hdec : (V.base.decode st).isSome = true) (hrep : EnvRep st V img e)
    (hfn : ∀ (k o : Nat), e.off[k]? = some o → FireNamedW e.ews o)
    {k o : Nat} (ho : e.off[k]? = some o) (hfd : FireDeadW e.ews st o) (sb : Nat) :
    FireLive e.ews sb st o := by
  intro h6 hwalk
  have hr0 : (rulesExtent e.ews o).1 ≠ 0 := hwalk.1
  obtain ⟨c, hc⟩ := const_at_off hrep ho
  have hlive : ∀ u ∈ CInfoH.hs c, u < st.top ∧ (st.node? u).isSome = true :=
    live_of_decode hwf.toWF hdec hc
  have hcrec : CRecOK e.ews e.et o c := hrep.crec k c o hc ho
  have hkind := hcrec.2.2.2.2
  have hk6 : kindOf e.ews o = fld (e.ews.getD o 0) 0 8 := rfl
  cases c with
  | axiomInfo v =>
    exfalso; rw [hk6] at h6
    have h1 : fld (e.ews.getD o 0) 0 8 = 1 := hkind
    omega
  | defnInfo v x h =>
    exfalso; rw [hk6] at h6
    have h1 : fld (e.ews.getD o 0) 0 8 = 2 := hkind.1
    omega
  | thmInfo v =>
    exfalso; rw [hk6] at h6
    have h1 : fld (e.ews.getD o 0) 0 8 = 3 := hkind
    omega
  | indInfo v caps =>
    exfalso; rw [hk6] at h6
    have h1 : fld (e.ews.getD o 0) 0 8 = 4 := hkind.1
    omega
  | ctorInfo v nP nF T =>
    exfalso; rw [hk6] at h6
    have h1 : fld (e.ews.getD o 0) 0 8 = 5 := hkind.1
    omega
  | recInfo v mI rP isK rules =>
    obtain ⟨-, -, -, -, hcount, hrules⟩ := hkind
    have hext : (rulesExtent e.ews o).2 / 2 = rules.length := by
      simp only [rulesExtent, hcount]
      omega
    have hfb : 0 < fireBase e.ews o := by
      have hfe : fireBase e.ews o = (rulesExtent e.ews o).1 + (rulesExtent e.ews o).2 := rfl
      omega
    rcases hfn k o ho h6 hwalk with hno | ⟨i, hi, heq⟩ | hz
    ·
      exact ⟨fun hkb => absurd hkb hno, fun hk1 => absurd (Or.inl hk1) hno⟩
    ·
      rw [hext] at hi
      have hrl : RuleAt e.ews e.et ((rulesExtent e.ews o).1 + 2 * i) rules[i] := by
        have := hrules i hi
        simpa only [rulesExtent] using this
      have hfire : FireAt e.ews e.et (fireBase e.ews o) rules[i].fire := by
        have h := hrl.2.2.2.2
        rwa [heq] at h
      have hmem := List.getElem_mem hi
      have hfl : ∀ u ∈ RecRuleFireH.hs rules[i].fire, u < st.top ∧ (st.node? u).isSome = true :=
        fun u hu => hlive u (mem_hs_of_fire (v := v) (mI := mI) (rP := rP) (isK := isK) hmem hu)
      cases hf : rules[i].fire with
      | plain =>
        exfalso
        rw [hf] at hfire
        have h0 : fireBase e.ews o = 0 := hfire
        omega
      | levels lvls =>
        rw [hf] at hfire hfl
        obtain ⟨-, -, hkb, hlen, hlv⟩ := hfire
        have hLv : fireLv e.ews o = lvls.length := hlen
        refine ⟨fun _ j hj _ => ?_, fun hk1 => absurd hk1 (by omega)⟩
        rw [hLv] at hj
        rw [hlv j hj]
        exact hfl lvls[j] (by simp only [RecRuleFireH.hs]; exact List.getElem_mem hj)
      | nested lvls pins =>
        rw [hf] at hfire hfl
        obtain ⟨-, -, hkb, hlen, hlv, hps⟩ := hfire
        have hLv : fireLv e.ews o = lvls.length := hlen
        have hPin : firePin e.ews o = fireBase e.ews o + 1 + (lvls.length + 1) / 2 := by
          show fireBase e.ews o + 1 + (fireLv e.ews o + 1) / 2 = _
          rw [hLv]
        refine ⟨fun _ j hj _ => ?_, fun _ j hj _ => ?_⟩
        · rw [hLv] at hj
          rw [hlv j hj]
          exact hfl lvls[j]
            (by simp only [RecRuleFireH.hs]; exact List.mem_append_left _ (List.getElem_mem hj))
        · rw [hPin] at hj ⊢
          rw [hps.2.1] at hj
          rw [hps.2.2 j hj]
          exact hfl pins[j]
            (by simp only [RecRuleFireH.hs]; exact List.mem_append_right _ (List.getElem_mem hj))
    ·
      obtain ⟨hd1, hd2⟩ := hfd h6 hwalk hz
      exact ⟨fun hkb j hj _ => hd1 hkb j hj, fun hk1 j hj _ => hd2 hk1 j hj⟩

end ConLecheX86.F2.Prove.Cap16.EnvFacts
