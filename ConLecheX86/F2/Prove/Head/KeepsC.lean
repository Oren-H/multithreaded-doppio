import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.F11.EnvKeepRead

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head

namespace ConLecheX86.F2.Prove.Head

/-- The walk that sets the resolution bits changes no node. -/
theorem resMarkH_ext {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {k : Handle} {p : Bool × Store} (h : resMarkH st V ln ls k = some p) : st.Ext p.2 := by
  unfold resMarkH at h
  split at h <;> obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h <;> exact ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

/-- **A put into a kept table only lets the store grow.** -/
theorem putExtF2 (L : Lim2) (P : WmP) : PutExtF2 L P := by
  intro sl k v σ σ' h
  unfold putUMF2 at h
  obtain ⟨⟨⟩, σ1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
  have e2 : σ'.store = σ1.store := by
    have he : (((), RState.putUF2 L σ1 P.fe P.eager sl k v) : Unit × RState) = ((), σ') := Except.ok.inj h2
    have hs : RState.putUF2 L σ1 P.fe P.eager sl k v = σ' := congrArg Prod.snd he
    rw [← hs]
    exact ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.store_putU _ _ _ _ _ _ _
  have e1 : σ.store.Ext σ1.store := by
    rw [ConLecheX86.Link.freshH_run] at h1
    cases hf : RState.freshFor P.fe σ k with
    | none => simp only [hf] at h1; cases h1
    | some s' =>
      simp only [hf] at h1
      have he : (((), s') : Unit × RState) = ((), σ1) := Except.ok.inj h1
      have hs : s' = σ1 := congrArg Prod.snd he
      rw [← hs]
      unfold RState.freshFor at hf
      split at hf
      · cases hf; exact Store.Ext.refl _
      · unfold RState.fresh at hf
        split at hf
        · obtain ⟨p, hp, hq⟩ := Option.map_eq_some_iff.1 hf
          rw [← hq]; exact resMarkH_ext hp
        · cases hf; exact Store.Ext.refl _
  rw [e2]; exact e1

/-- **What holds at every label is kept by every step.** -/
theorem stepKeeps (L : Lim2) {P : WmP} (hF : FnsOK P) (hN : NatExtF2 P) (hZ : FnsZero P) : StepKeeps L P where
  safe := fun h hwf hT hr hx hwf' hlive => safe_stepF2 L hF hN (putExtF2 L P) h hwf hT hr hx hwf' hlive
  twin := fun h hwf hT ht hr hx hwf' hlive => twin_stepF2 L hF (putExtF2 L P) hZ h hwf hT ht hr hx (decodeE_isSome hwf' hlive)

/-- **`FnsOK` for the models of `wm_force`, `wm_inst` and `wm_lv`**: `lr` the walk that puts levels and values in at once. What is left is asked of the iota step, the
rule on all its arguments, the counts' table and the knot. -/
theorem fnsOK_of {P : WmP} {lr : Handle → Handle → Array Handle → RM Handle} (hlr : LrOK (LvS P.fe) lr) (hforce : P.C.force = wmForceHF2 lr) (hinst : P.C.inst = wmInstHF2 lr)
    (hlv : P.C.lv = fun t L => asks (wmLvHF2 P.fe t L))
    (hov : ∀ n c, P.fe.base.consts.toList.find? (fun c => c.cv.name == n) = some c → P.fe.ovl.find? (fun c => c.cv.name == n) = none)
    (askRaw : ∀ {c : Handle} {σ : RState} {v : Bool} {σ' : RState}, P.C.askRaw c σ = .ok (v, σ') → σ'.store = σ.store)
    (iota : ∀ {d : Nat} {c us : Handle} {ci : CInfoH} {x : Handle} {σ : RState} {v : IotaAns} {σ' : RState}, P.C.iota d c us ci x σ = .ok (v, σ') →
      σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF)
    (iotaRec : ∀ {d : Nat} {c us : Handle} {ci : CInfoH} {xs : List Handle} {σ : RState} {v : Option Handle} {σ' : RState}, P.C.iotaRec d c us ci xs σ = .ok (v, σ') →
      σ.store.WF → σ.store.Ext σ'.store)
    (core : ∀ {cheap : Bool} {d : Nat} {e : Handle} {σ : RState} {v : Handle} {σ' : RState}, P.k.whnfCore cheap d e σ = .ok (v, σ') →
      σ.store.WF → σ.store.Ext σ'.store)
    (head : ∀ {p : Handle} {d k : Nat} {σ : RState} {v : Option Handle} {σ' : RState}, P.C.head p d k σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF)
    (apps : ∀ {f : Handle} {xs : List Handle} {σ : RState} {v : Handle} {σ' : RState}, P.C.apps f xs σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF)
    (keepHead : ∀ {p q : Handle} {σ : RState} {v : Unit} {σ' : RState}, P.C.keepHead p q σ = .ok (v, σ') → σ.store.WF → σ.store.Ext σ'.store ∧ σ'.store.WF) :
    FnsOK P where
  force := fun {A i σ v σ'} hr => by
    rw [hforce] at hr
    exact fun hwf hw h => force_lawF2 hlr hr hwf hw h
  inst := fun {A t e σ v σ'} hr => by
    rw [hinst] at hr
    exact fun hwf hw h1 hs hV hg => inst_lawF2 hlr hr hwf hw h1 hs hV hg
  lv := fun {t L σ v σ'} hr => by
    rw [hlv] at hr
    exact fun hwf hT h1 _ hL h2 => lv_lawF2 (σ := σ.asked) hov hr hwf hT h1 hL h2
  askRaw := askRaw
  iota := iota
  iotaRec := iotaRec
  core := core
  head := head
  apps := apps
  keepHead := keepHead

end ConLecheX86.F2.Prove.Head
