import ConLecheX86.F2.Prove.F7.LoopRuns
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.ReduceNatBase

open Kraken.X64

open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Loop
open_if_ns ConLecheX86.Prove

/-- The twenty names with an operation's number are con-leche's four lists. -/
theorem codedH_eq (fe : EnvV) (n : H) : codedH fe n = natOpNameH fe.wk n := by
  have h : codedNames = WkN.natOpNames ++ (WkN.natDivModNames ++ (WkN.byteOpNames ++ WkN.ofListGateNames)) := rfl
  unfold codedH natOpNameH natOpNamesH natDivModNamesH byteOpNamesH ofListGateNamesH nameIn
  rw [h, List.any_append, List.any_append, List.any_append, Bool.or_assoc, Bool.or_assoc]
  rfl

set_option maxRecDepth 20000 in
/-- The two bits of a byte are clear exactly when its last five bits are below 8. -/
theorem and24 : ∀ n < 256, ((BitVec.ofNat 8 n &&& 24#8 == 0#8) = true ↔ n % 32 < 8) := by decide

/-- **The test of two bits in the name's node**: a name is coded exactly when its flag number is 8 or more. -/
theorem coded_test {fe : EnvV} {st : Store} {us : List (BitVec 32)} (hF : NameFlagsOK st fe.wk us) {n : Handle} {v : NodeN}
    (hn : st.node? n = some (.n v)) :
    (BitVec.setWidth 8 (us.getD (n + 5) 0#32) &&& 24#8 == 0#8) = !codedH fe n := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hF n v hn
  have hw : ConLecheX86.Prove.F7.flagNumW (u64At us (n + 4)) = (us.getD (n + 5) 0#32).toNat % 32 := by
    have hu : (u64At us (n + 4)).toNat = (us.getD (n + 4) 0#32).toNat + (us.getD (n + 5) 0#32).toNat * 2 ^ 32 :=
      toNat_u64AtU us (n + 4)
    have h4 := (us.getD (n + 4) 0#32).isLt
    unfold ConLecheX86.Prove.F7.flagNumW
    rw [hu]; omega
  rw [hw] at h1 h2 h3 h4
  have hc : codedH fe n = true ↔ 8 ≤ (us.getD (n + 5) 0#32).toNat % 32 := by
    rw [codedH_eq]
    simp only [natOpNameH, Bool.or_eq_true, h1, h2, h3, h4]
    omega
  have hb : BitVec.setWidth 8 (us.getD (n + 5) 0#32) = BitVec.ofNat 8 ((us.getD (n + 5) 0#32).toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have ht := and24 ((us.getD (n + 5) 0#32).toNat % 256) (Nat.mod_lt _ (by decide))
  rw [hb]
  cases hx : codedH fe n with
  | true =>
    have := hc.mp hx
    cases hy : (BitVec.ofNat 8 ((us.getD (n + 5) 0#32).toNat % 256) &&& 24#8 == 0#8) with
    | false => rfl
    | true => have := ht.mp hy; omega
  | false =>
    have h8 : ¬ 8 ≤ (us.getD (n + 5) 0#32).toNat % 32 := fun h => by rw [hc.mpr h] at hx; cases hx
    exact ht.mpr (by omega)

section Limit

variable {fe : EnvV} {σ : RState} {r o hd : Nat}

theorem levelsNil_run {us : Handle} {l : List Handle} (hl : σ.store.viewLs? us = some l) : levelsNilQH us σ = .ok (l.isEmpty, σ) := by
  unfold levelsNilQH; cases l <;> rm_simp [hl] <;> try rfl

/-- The head is the node of `Nat.succ` without levels: no limit. -/
theorem lim_succ {f x : Handle} (hv : σ.store.viewE? o = some (.app f x)) (hh : Red.appFnS σ.store o = some hd)
    (hp : ConLecheX86.Prove.F7.Arm.PinnedConst σ.store fe .natSuccName hd) : limitH fe (codedH fe) r o σ = .ok (none, σ) := by
  obtain ⟨n0, hn, hl⟩ := hp
  rw [lim_const hv hh hn (levelsNil_run hl)]
  have : wkIs fe (fe.wk.get .natSuccName) .natSuccName = true := by unfold wkIs nameIs; exact beq_self_eq_true _
  rw [this]; rfl

/-- The head is a constant of a coded name: no limit. -/
theorem lim_coded {f x nm us : Handle} {l : List Handle} (hv : σ.store.viewE? o = some (.app f x)) (hh : Red.appFnS σ.store o = some hd)
    (hn : σ.store.viewE? hd = some (.const nm us)) (hl : σ.store.viewLs? us = some l) (hc : codedH fe nm = true) :
    limitH fe (codedH fe) r o σ = .ok (none, σ) := by
  rw [lim_const hv hh hn (levelsNil_run hl), hc, Bool.or_true]; rfl

/-- The head is a constant that is not the node of `Nat.succ` without levels, and its name is not coded: the rank. -/
theorem lim_rank {f x nm us g : Handle} {l : List Handle} (hwf : σ.store.WF) (hv : σ.store.viewE? o = some (.app f x))
    (hh : Red.appFnS σ.store o = some hd) (hn : σ.store.viewE? hd = some (.const nm us)) (hl : σ.store.viewLs? us = some l)
    (hg : ConLecheX86.Prove.F7.Arm.PinnedConst σ.store fe .natSuccName g) (hne : hd ≠ g) (hc : codedH fe nm = false) :
    limitH fe (codedH fe) r o σ = .ok (some r, σ) := by
  have hs : (wkIs fe nm .natSuccName && l.isEmpty) = false := by
    cases h1 : wkIs fe nm .natSuccName with
    | false => rfl
    | true =>
      cases l with
      | cons _ _ => rfl
      | nil =>
        exfalso
        obtain ⟨n0, hn0, hl0⟩ := hg
        have e1 : us = n0 := viewLs_inj hwf hl hl0
        have e2 : nm = fe.wk.get .natSuccName := ConLecheX86.Prove.F7.ReduceNat.wkIs_iff.mp h1
        rw [e1, e2] at hn
        exact hne (viewE_inj hwf hn hn0)
  rw [lim_const hv hh hn (levelsNil_run hl), hs, hc]; rfl

/-- The limit is the rank or none. -/
theorem lim_total {v vh : NodeE} (hv : σ.store.viewE? o = some v) (hh : Red.appFnS σ.store o = some hd) (hw : σ.store.viewE? hd = some vh)
    (hl : ∀ nm us, vh = .const nm us → ∃ l, σ.store.viewLs? us = some l) :
    ∃ lim, limitH fe (codedH fe) r o σ = .ok (lim, σ) ∧ (lim = none ∨ lim = some r) := by
  by_cases ha : ∃ f x, v = .app f x
  · obtain ⟨f, x, rfl⟩ := ha
    by_cases hc : ∃ nm us, vh = .const nm us
    · obtain ⟨nm, us, rfl⟩ := hc
      obtain ⟨l, hl⟩ := hl nm us rfl
      refine ⟨_, lim_const hv hh hw (levelsNil_run hl), ?_⟩
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact ⟨_, lim_nconst hv hh hw (fun nm us h => hc ⟨nm, us, h⟩), Or.inr rfl⟩
  · exact ⟨_, lim_napp hv (fun f x h => ha ⟨f, x, h⟩), Or.inl rfl⟩

/-- A rank that does not fit a word is no limit's word. -/
theorem limW_big (hr : 2 ^ 64 ≤ r) {lim : Option Nat} (h : lim = none ∨ lim = some r) : limW lim = BitVec.allOnes 64 := by
  rcases h with rfl | rfl
  · rfl
  · unfold limW; exact ite_eq_right (Nat.not_lt.mpr hr)

end Limit

end ConLecheX86.F2.Prove.F7.Loop
