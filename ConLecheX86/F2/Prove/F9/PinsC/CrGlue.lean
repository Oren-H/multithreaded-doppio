import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.M4a.WalksLink
import ConLecheX86.M4a.NamesLink
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F9.PinsC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The monad, step by step -/

section WMSteps

variable {σ α β : Type}

theorem wm_bind_ok {m : WM σ α} {k : α → WM σ β} {s s₁ : σ} {a : α} (h : m s = .ok (a, s₁)) :
    (m >>= k) s = k a s₁ := by
  simp only [bind, StateT.bind, h]
  rfl

theorem wm_bind_err {m : WM σ α} {k : α → WM σ β} {s : σ} {x : Exit} (h : m s = .error x) :
    (m >>= k) s = .error x := by
  simp only [bind, StateT.bind, h]
  rfl

theorem wm_pure_eq (a : α) (s : σ) : (pure a : WM σ α) s = .ok (a, s) := rfl

end WMSteps

/-! ## The literal flags: `litFlagsH` is `(natLitH, strLitH, byteLitH)`, the store unchanged -/

section Flags

def NameHitF2 : Prop :=
  ∀ {st : Store}, st.WF2 → ∀ (N : Name) {h : Handle}, st.decodeN h = some N →
    ConLecheX86.Model.NatPins.internNameTF2 N st = some (h, st)

variable (C : CoreI) (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
include hsw

end Flags

/-! ## Both walks never give up on a decoding handle -/

section Total

theorem crThen_isSome {r : Option (Bool × ConLecheX86.Model.NatPins.VisSet)}
    {k : ConLecheX86.Model.NatPins.VisSet → Option (Bool × ConLecheX86.Model.NatPins.VisSet)}
    (hr : r.isSome = true) (hk : ∀ v, (k v).isSome = true) :
    (ConLecheX86.Model.NatPins.crThen r k).isSome = true := by
  cases r with
  | none => cases hr
  | some p =>
    obtain ⟨b, v⟩ := p
    cases b
    · rfl
    · exact hk v

theorem seqW_isSome {σ : Type} {r : Option (Bool × σ)} {k : σ → Option (Bool × σ)} (hr : r.isSome = true)
    (hk : ∀ v, (k v).isSome = true) : (seqW r k).isSome = true := by
  cases r with
  | none => cases hr
  | some p =>
    obtain ⟨b, v⟩ := p
    cases b
    · rfl
    · exact hk v

variable {st : Store} {V : EnvV}

/-- NatPins' `crGo` answers on every decoding handle, from every visited set (no `WF` needed). -/
theorem npCrGo_total {natOk : Bool} {strOk : Bool × Bool} :
    ∀ (e : Handle) {E : Expr} (vis : ConLecheX86.Model.NatPins.VisSet), st.decodeE e = some E →
      (ConLecheX86.Model.NatPins.crGo st V natOk strOk vis e).isSome = true := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro E vis he
  rw [ConLecheX86.Model.NatPins.crGo]
  split
  · rfl
  · cases E with
    | bvar i => rw [decodeE_bvar_inv he]; rfl
    | sort u => obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he; rw [hv]; rfl
    | const n us => obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv he; rw [hv]; rfl
    | lit l =>
      cases l with
      | natVal k => rw [decodeE_natLit_inv he]; rfl
      | strVal x => obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he; rw [hv]; rfl
      | byteArrayVal x => obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv he; rw [hv]; rfl
    | fvar idx T =>
      obtain ⟨_, ty, -, hv, hty, hdt⟩ := decodeE_fvar_inv he
      rw [hv]
      simp only [dite_eq_left hty]
      exact crThen_isSome (ih ty hty vis hdt) (fun _ => rfl)
    | app F A =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact crThen_isSome (ih f hf vis hdf) (fun v₁ => crThen_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | lam T B =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact crThen_isSome (ih f hf vis hdf) (fun v₁ => crThen_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | forallE T B =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact crThen_isSome (ih f hf vis hdf) (fun v₁ => crThen_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | letE T W B =>
      obtain ⟨t, w, b, hv, ht, hw, hb, hdt, hdw, hdb⟩ := decodeE_letE_inv he
      rw [hv]
      simp only [dite_eq_left ht, dite_eq_left hw, dite_eq_left hb]
      exact crThen_isSome (ih t ht vis hdt) (fun v₁ => crThen_isSome (ih w hw v₁ hdw)
        (fun v₂ => crThen_isSome (ih b hb v₂ hdb) (fun _ => rfl)))
    | proj S i X =>
      obtain ⟨sh, xh, hv, -, hx, -, hdx⟩ := decodeE_proj_inv he
      rw [hv]
      simp only [dite_eq_left hx]
      split
      · exact crThen_isSome (ih xh hx vis hdx) (fun _ => rfl)
      · rfl

/-- ResWalk's `crGo` answers on every decoding handle, from every visited set and base set (no `WF` needed). -/
theorem rwCrGo_total {natOk : Bool} {strOk : Bool × Bool} {base : HSet} :
    ∀ (e : Handle) {E : Expr} (vis : HSet), st.decodeE e = some E →
      (ConLecheX86.Model.crGo st V natOk strOk base e vis).isSome = true := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro E vis he
  rw [ConLecheX86.Model.crGo]
  split
  · rfl
  · cases E with
    | bvar i => rw [decodeE_bvar_inv he]; rfl
    | sort u => obtain ⟨uh, hv, -⟩ := decodeE_sort_inv he; rw [hv]; rfl
    | const n us => obtain ⟨nh, ush, hv, -⟩ := decodeE_const_inv he; rw [hv]; dsimp only; split <;> rfl
    | lit l =>
      cases l with
      | natVal k => rw [decodeE_natLit_inv he]; dsimp only; split <;> rfl
      | strVal x => obtain ⟨sh, hv, -⟩ := decodeE_strLit_inv he; rw [hv]; dsimp only; split <;> rfl
      | byteArrayVal x => obtain ⟨sh, hv, -⟩ := decodeE_byteLit_inv he; rw [hv]; dsimp only; split <;> rfl
    | fvar idx T =>
      obtain ⟨_, ty, -, hv, hty, hdt⟩ := decodeE_fvar_inv he
      rw [hv]
      simp only [dite_eq_left hty]
      exact seqW_isSome (ih ty hty vis hdt) (fun _ => rfl)
    | app F A =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_app_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact seqW_isSome (ih f hf vis hdf) (fun v₁ => seqW_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | lam T B =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_lam_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact seqW_isSome (ih f hf vis hdf) (fun v₁ => seqW_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | forallE T B =>
      obtain ⟨f, a, hv, hf, ha, hdf, hda⟩ := decodeE_forallE_inv he
      rw [hv]
      simp only [dite_eq_left hf, dite_eq_left ha]
      exact seqW_isSome (ih f hf vis hdf) (fun v₁ => seqW_isSome (ih a ha v₁ hda) (fun _ => rfl))
    | letE T W B =>
      obtain ⟨t, w, b, hv, ht, hw, hb, hdt, hdw, hdb⟩ := decodeE_letE_inv he
      rw [hv]
      simp only [dite_eq_left ht, dite_eq_left hw, dite_eq_left hb]
      exact seqW_isSome (ih t ht vis hdt) (fun v₁ => seqW_isSome (ih w hw v₁ hdw)
        (fun v₂ => seqW_isSome (ih b hb v₂ hdb) (fun _ => rfl)))
    | proj S i X =>
      obtain ⟨sh, xh, hv, -, hx, -, hdx⟩ := decodeE_proj_inv he
      rw [hv]
      by_cases hfd : (V.findV st sh).isSome = true
      · simp only [hfd, ↓reduceIte, dite_eq_left hx]
        exact seqW_isSome (ih xh hx vis hdx) (fun _ => rfl)
      · simp only [hfd, Bool.false_eq_true, ↓reduceIte]
        rfl

end Total

/-! ## Both models are `resolves env` -/

section Values

variable {st : Store} {V : EnvV} {env : Env}

/-- **NatPins' `constsResolveH` on a decoding handle**: `resolves env E`, the state unchanged. -/
theorem npConstsResolveH_eq (C : CoreI) {s : C.CS} {fl : Bool × Bool × Bool} (hwf : (C.store s).WF)
    (henv : EnvOKV (C.store s) V env) (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) {e : Handle} {E : Expr}
    (he : (C.store s).decodeE e = some E) :
    ConLecheX86.Model.NatPins.constsResolveH C V fl e s = .ok (resolves env E, s) := by
  unfold ConLecheX86.Model.NatPins.constsResolveH
  have ht := npCrGo_total (V := V) (natOk := fl.1) (strOk := fl.2) e ∅ he
  cases hc : ConLecheX86.Model.NatPins.crGo (C.store s) V fl.1 fl.2 ∅ e with
  | none => rw [hc] at ht; cases ht
  | some p =>
    obtain ⟨b, vis'⟩ := p
    have hb := (ConLecheX86.Link.NatPins.crGo_spec hwf henv (by rw [hfl]; rfl) (by rw [hfl]; rfl) e
      (ConLecheX86.Link.NatPins.VisOK.empty _ _) he hc).1
    subst hb
    rfl

/-- NatPins' `constsResolveH` gives up on a handle that does not decode. -/
theorem npConstsResolveH_none (C : CoreI) {s : C.CS} {fl : Bool × Bool × Bool} (hwf : (C.store s).WF) {e : Handle}
    (he : (C.store s).decodeE e = none) :
    ConLecheX86.Model.NatPins.constsResolveH C V fl e s = .error .exhausted := by
  have hv : (C.store s).viewE? e = none := by
    cases hve : (C.store s).viewE? e with
    | none => rfl
    | some w =>
      have := decodeE_isSome_of_view hwf hve
      rw [he] at this; cases this
  unfold ConLecheX86.Model.NatPins.constsResolveH
  rw [ConLecheX86.Model.NatPins.crGo]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, hv]

/-- **ResWalk's `constsResolveH` on a decoding handle**: `some (resolves env E)` (the R bits by `ResOK` at a
boundary view). -/
theorem rwConstsResolveH_eq {natOk : Bool} {strOk : Bool × Bool} (hwf : st.WF2) (henv : EnvOKV st V env)
    (hR : V.ovl = [] → ConLecheX86.Link.ResOK env st) (hN : natOk = natLitStored env) 
    (hS : strOk = (strLitKept env, byteLitStored env))
    {e : Handle} {E : Expr} (he : st.decodeE e = some E) :
    ConLecheX86.Model.constsResolveH st V natOk strOk e = some (resolves env E) := by
  have ht := rwCrGo_total (V := V) (natOk := natOk) (strOk := strOk) (base := crBase st V) e {} he
  cases hc : ConLecheX86.Model.constsResolveH st V natOk strOk e with
  | none =>
    unfold ConLecheX86.Model.constsResolveH at hc
    cases hg : ConLecheX86.Model.crGo st V natOk strOk (crBase st V) e {} with
    | none => rw [hg] at ht; cases ht
    | some p => rw [hg] at hc; cases hc
  | some b => rw [constsResolveH_eq hwf.toWF henv hR hN hS he hc]

/-- ResWalk's `constsResolveH` gives up on a handle that does not decode (its R bit is clear by `ResOK`). -/
theorem rwConstsResolveH_none {natOk : Bool} {strOk : Bool × Bool} (hwf : st.WF2) (hR : V.ovl = [] → ConLecheX86.Link.ResOK env st)
    {e : Handle} (he : st.decodeE e = none) : ConLecheX86.Model.constsResolveH st V natOk strOk e = none := by
  have hv : st.viewE? e = none := by
    cases hve : st.viewE? e with
    | none => rfl
    | some w =>
      have := decodeE_isSome_of_view hwf.toWF hve
      rw [he] at this; cases this
  have hb : (crBase st V).contains e = false := by
    unfold crBase
    by_cases ho : V.ovl.isEmpty = true
    · simp only [ho, ↓reduceIte]
      cases hc : st.res.contains e with
      | false => rfl
      | true =>
        obtain ⟨E, hE, -⟩ := hR (List.isEmpty_iff.mp ho) e hc
        rw [he] at hE; cases hE
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, Std.HashSet.contains_empty]
  unfold ConLecheX86.Model.constsResolveH
  rw [ConLecheX86.Model.crGo]
  simp only [hb, Std.HashSet.contains_empty, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hv,
    Option.map_none]

end Values

/-! ## The glue -/

section Glue

variable {V : EnvV} {env : Env}

/-- **THE `consts_resolve` GLUE**: NatPins' `constsResolveH` (a `WM`, the state unchanged) is ResWalk's
`constsResolveH` on the current store, a `none` being the give-up `.exhausted`; for every handle, with the flags
`fl = (natLitStored env, strLitKept env, byteLitStored env)`. -/
theorem constsResolveH_glue (C : CoreI) {s : C.CS} {fl : Bool × Bool × Bool} (hwf : (C.store s).WF2)
    (henv : EnvOKV (C.store s) V env) (hR : V.ovl = [] → ConLecheX86.Link.ResOK env (C.store s))
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) (e : Handle) :
    ConLecheX86.Model.NatPins.constsResolveH C V fl e s =
      (match ConLecheX86.Model.constsResolveH (C.store s) V fl.1 fl.2 e with
        | some b => .ok (b, s)
        | none => .error .exhausted) := by
  cases hd : (C.store s).decodeE e with
  | none =>
    rw [npConstsResolveH_none C hwf.toWF hd, rwConstsResolveH_none hwf hR hd]
  | some E =>
    rw [npConstsResolveH_eq C hwf.toWF henv hfl hd,
      rwConstsResolveH_eq hwf henv hR (by rw [hfl]) (by rw [hfl]) hd]

variable {T : ConLecheX86.Prove.Store.Tables2}

/-- **Iface's `crM` is NatPins' `constsResolveH`** at the cells' view with the flags `(litN x, litS x)`, on a state
whose store is the cells' store. -/
theorem crM_glue_fl (x : QX T) (C : CoreI) {s : C.CS} {fl : Bool × Bool × Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) (e : Handle) :
    ConLecheX86.Model.NatPins.constsResolveH C x.V fl e s =
      (match crM x e with
        | some b => .ok (b, s)
        | none => .error .exhausted) := by
  have hwf' : (C.store s).WF2 := hs ▸ hwf
  have henv' : EnvOKV (C.store s) x.V env := hs ▸ henv
  have hR' : x.V.ovl = [] → ConLecheX86.Link.ResOK env (C.store s) := hs ▸ hR
  have h := constsResolveH_glue C hwf' henv' hR' hfl e
  have hl1 : litN x = fl.1 := by rw [hfl]; exact natLitH_eq hwf.toWF henv.wk henv
  have hl2 : litS x = fl.2 := by rw [hfl]; exact ConLecheX86.Link.litFlagsH_eq hwf.toWF henv.wk henv
  rw [hs] at h
  unfold crM
  rw [hl1, hl2]
  exact h

/-- **Iface's `crM` is NatPins' `constsResolveH`** at the cells' view with the flags `(litN x, litS x)`, on a state
whose store is the cells' store. (`crM_glue_fl`: with any flags equal to `(natLitStored env, strLitKept env, byteLitStored env)`, e.g.
the arm's `litFlagsH` result read at an earlier store.) -/
theorem crM_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF2)
    (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st) (e : Handle) :
    ConLecheX86.Model.NatPins.constsResolveH C x.V (litN x, litS x) e s =
      (match crM x e with
        | some b => .ok (b, s)
        | none => .error .exhausted) :=
  crM_glue_fl x C hs hwf henv hR
    (by unfold litN litS; rw [natLitH_eq hwf.toWF henv.wk henv, ConLecheX86.Link.litFlagsH_eq hwf.toWF henv.wk henv]) e

theorem closed0H_sat (C : CoreI) {s : C.CS} {e : Handle} (h : (C.store s).lbr e = satLbr) :
    ConLecheX86.Model.NatPins.closed0H C e s = .error .exhausted := by
  unfold ConLecheX86.Model.NatPins.closed0H; rw [ite_eq_left h]

theorem closed0H_val (C : CoreI) {s : C.CS} {e : Handle} (h : (C.store s).lbr e ≠ satLbr) :
    ConLecheX86.Model.NatPins.closed0H C e s = .ok ((C.store s).lbr e == 0, s) := by
  unfold ConLecheX86.Model.NatPins.closed0H; rw [ite_eq_right h]

/-- **Iface's `termGuardM` is NatPins' `termGuardH`** at the cells' view with the flags `(litN x, litS x)`, on a
state whose store is the cells' store (the state unchanged; a `none` is the give-up `.exhausted`); any flags equal to
`(natLitStored env, strLitKept env, byteLitStored env)`. -/
theorem termGuardH_glue_fl (x : QX T) (C : CoreI) {s : C.CS} {fl : Bool × Bool × Bool} (hs : C.store s = x.st)
    (hwf : x.st.WF2) (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st)
    (hfl : fl = (natLitStored env, strLitKept env, byteLitStored env)) (e : Handle) :
    ConLecheX86.Model.NatPins.termGuardH C x.V fl e s =
      (match termGuardM x e with
        | some b => .ok (b, s)
        | none => .error .exhausted) := by
  unfold ConLecheX86.Model.NatPins.termGuardH termGuardM
  by_cases hsat : x.st.lbr e = satLbr
  · rw [wm_bind_err (closed0H_sat C (by rw [hs]; exact hsat)), ite_eq_left hsat]
  · rw [wm_bind_ok (closed0H_val C (by rw [hs]; exact hsat)), ite_eq_right hsat]
    by_cases h0 : x.st.lbr e = 0
    · have hb0 : ((C.store s).lbr e == 0) = true := by rw [hs, h0]; rfl
      simp only [hb0, ↓reduceIte]
      rw [wm_bind_ok (rfl : ConLecheX86.Model.NatPins.noFvarH C e s = .ok (!(C.store s).hasFV e, s))]
      cases hfv : x.st.hasFV e
      · have hb1 : (!(C.store s).hasFV e) = true := by rw [hs, hfv]; rfl
        simp only [hb1, ↓reduceIte]
        rw [wm_bind_ok (rfl : ConLecheX86.Model.NatPins.getSt C s = .ok (C.store s, s)), hs]
        cases hlp : x.st.hasLP e
        · simp only [Bool.not_false, ↓reduceIte, h0, and_self]
          exact crM_glue_fl x C hs hwf henv hR hfl e
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, true_and]
          rfl
      · have hb1 : (!(C.store s).hasFV e) = false := by rw [hs, hfv]; rfl
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, h0, true_and]
        rfl
    · have hb0 : ((C.store s).lbr e == 0) = false := by
        rw [hs]; exact beq_eq_false_iff_ne.mpr h0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, h0, false_and]
      rfl

/-- **Iface's `termGuardM` is NatPins' `termGuardH`** with the flags `(litN x, litS x)`. -/
theorem termGuardH_glue (x : QX T) (C : CoreI) {s : C.CS} (hs : C.store s = x.st) (hwf : x.st.WF2)
    (henv : EnvOKV x.st x.V env) (hR : x.V.ovl = [] → ConLecheX86.Link.ResOK env x.st) (e : Handle) :
    ConLecheX86.Model.NatPins.termGuardH C x.V (litN x, litS x) e s =
      (match termGuardM x e with
        | some b => .ok (b, s)
        | none => .error .exhausted) :=
  termGuardH_glue_fl x C hs hwf henv hR
    (by unfold litN litS; rw [natLitH_eq hwf.toWF henv.wk henv, ConLecheX86.Link.litFlagsH_eq hwf.toWF henv.wk henv]) e

end Glue

end ConLecheX86.F2.Prove.F9.PinsC
