import ConLecheX86.F2.Prove.F9.CrHrun
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.M4a.WalksLink
import ConLecheX86.M4a.NamesLink
import ConLecheX86.M3k.Iface
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.WalkPureAux

namespace ConLecheX86.F2.Prove.F9.CrHrun
open_if_ns ConLecheX86.Prove.F9.CrHrun

/-! ## 1. `crV` is `constsResolve` on a decoding handle -/

theorem crV_eq_resolves {st : Store} {V : EnvV} {env : Env} {nl : Bool} {sl : Bool × Bool} (hok : EnvOKV st V env)
    (hN : nl = natLitStored env) (hS : sl = (strLitKept env, byteLitStored env)) :
    ∀ (h : Handle) (e : Expr), st.decodeE h = some e → crV st V nl sl h = resolves env e := by
  intro h
  refine Nat.strongRecOn h ?_
  intro h ih e hd
  obtain ⟨v, hv⟩ := ConLecheX86.Link.dE_view hd
  cases v with
  | bvar i =>
    obtain rfl := ConLecheX86.Link.dE_bvar hv hd
    rw [crV_bvar hv]; simp [resolves]
  | sort u =>
    obtain ⟨U, _, rfl⟩ := ConLecheX86.Link.dE_sort hv hd
    rw [crV_sort hv]; simp [resolves]
  | natLit n =>
    obtain rfl := ConLecheX86.Link.dE_natLit hv hd
    rw [crV_natLit hv, hN]; simp [resolves, natLitStored]
  | strLit x =>
    rw [crV_strLit hv, hS]
    rcases ConLecheX86.Link.dE_strLit hv hd with ⟨hm, s, rfl⟩ | ⟨hm, b, rfl⟩
    · simp [resolves, litFlagAt, hm]
    · simp [resolves, litFlagAt, hm]
  | const n us =>
    obtain ⟨N, Us, hN', _, rfl⟩ := ConLecheX86.Link.dE_const hv hd
    rw [crV_const hv]; simp only [resolves, ConLecheX86.Link.findV_isSome hok hN']
  | fvar i ty =>
    obtain ⟨hty, t, hdt, rfl⟩ := ConLecheX86.Link.dE_fvar hv hd
    rw [crV_fvar hv hty, ih ty hty t hdt]; simp [resolves]
  | app f a =>
    obtain ⟨hf, ha, ef, ea, hdf, hda, rfl⟩ := ConLecheX86.Link.dE_app hv hd
    rw [crV_app hv hf ha, ih f hf ef hdf, ih a ha ea hda]; simp [resolves]
  | lam ty b =>
    obtain ⟨hty, hb, et, eb, hdt, hdb, rfl⟩ := ConLecheX86.Link.dE_lam hv hd
    rw [crV_lam hv hty hb, ih ty hty et hdt, ih b hb eb hdb]; simp [resolves]
  | forallE ty b =>
    obtain ⟨hty, hb, et, eb, hdt, hdb, rfl⟩ := ConLecheX86.Link.dE_forallE hv hd
    rw [crV_forallE hv hty hb, ih ty hty et hdt, ih b hb eb hdb]; simp [resolves]
  | letE ty w b =>
    obtain ⟨hty, hw, hb, et, ew, eb, hdt, hdw, hdb, rfl⟩ := ConLecheX86.Link.dE_letE hv hd
    rw [crV_letE hv hty hw hb, ih ty hty et hdt, ih w hw ew hdw, ih b hb eb hdb]
    simp [resolves, Bool.and_assoc]
  | proj sn i x =>
    obtain ⟨hx, N, ex, hN', hdx, rfl⟩ := ConLecheX86.Link.dE_proj hv hd
    rw [crV_proj hv hx, ih x hx ex hdx]
    simp only [resolves, ConLecheX86.Link.findV_isSome hok hN']

/-! ## 2. `RBitsOK` from `EnvOKV` and the model's `ResOK` -/

variable [X86WP.XHost]

omit [X86WP.XHost] in
/-- **The R bits answer `true` in `crV`**, from the model's R-bit invariant at a boundary view and the view
denoting `env`. `WkOK st fe.wk` is `EnvOKV`'s field `wk`. -/
theorem rBitsOK_of_resOK {fe : EnvV} {st : Store} {env : Env} (hwf : st.WF) (hok : EnvOKV st fe env)
    (hR : fe.ovl = [] → ConLecheX86.Link.ResOK env st) : RBitsOK fe st := by
  intro ho h hb
  obtain ⟨e, hd, he⟩ := hR ho h hb
  rw [ConLecheX86.Link.natLitH_eq hwf hok.wk hok, ConLecheX86.Link.litFlagsH_eq hwf hok.wk hok]
  rw [crV_eq_resolves hok rfl rfl h e hd]
  exact he

omit [X86WP.XHost] in
/-- M3k's `Store.ResOK` is M4a's `ResOK` (con-leche's `ConLecheX86.Model.ResT env e` is `e.constsResolve env = true`). -/
theorem resOK_of_storeResOK {env : Env} {st : Store} (h : Store.ResOK env st) :
    ConLecheX86.Link.ResOK env st := h

omit [X86WP.XHost] in
theorem rBitsOK_of_storeResOK {fe : EnvV} {st : Store} {env : Env} (hwf : st.WF) (hok : EnvOKV st fe env)
    (hR : fe.ovl = [] → Store.ResOK env st) : RBitsOK fe st :=
  rBitsOK_of_resOK hwf hok (fun ho => resOK_of_storeResOK (hR ho))

/-! ## The step from the table to the view -/

/-- A view without an overlay is its table. -/
theorem envV_eq_ofT_of_ovl_nil {fe : EnvV} (h : fe.ovl = []) : fe = EnvV.ofT fe.base fe.wk := by
  cases fe
  simp_all [EnvV.ofT]

/-- The same step as a rewrite of `EnvOKV`, the form the consumers take it in. -/
theorem envOKV_of_base {st : Store} {fe : EnvV} {env : Env} (h : fe.ovl = [])
    (hok : EnvOKV st (EnvV.ofT fe.base fe.wk) env) : EnvOKV st fe env := by
  rw [envV_eq_ofT_of_ovl_nil h]; exact hok

omit [X86WP.XHost] in
/-- The one-node test reads the nodes and the name words, not what is open. -/
theorem crV_withCtx (st : Store) (G : List Handle) (fe : EnvV) (a : Bool) (b : Bool × Bool) (h : Handle) : crV (st.withCtx G) fe a b h = crV st fe a b h := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [crV, crV, show (st.withCtx G).viewE? h = st.viewE? h from rfl]
    have hf : ∀ n, fe.findV (st.withCtx G) n = fe.findV st n := fun _ => rfl
    cases st.viewE? h with
    | none => rfl
    | some v =>
      cases v <;> simp only [hf]
      case fvar i ty =>
        by_cases h1 : ty < h
        · simp only [h1, ↓reduceDIte, ih _ h1]
        · simp only [h1, ↓reduceDIte]
      case app f x =>
        by_cases h1 : f < h
        · by_cases h2 : x < h
          · simp only [h1, h2, ↓reduceDIte, ih _ h1, ih _ h2]
          · simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
      case lam ty x =>
        by_cases h1 : ty < h
        · by_cases h2 : x < h
          · simp only [h1, h2, ↓reduceDIte, ih _ h1, ih _ h2]
          · simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
      case forallE ty x =>
        by_cases h1 : ty < h
        · by_cases h2 : x < h
          · simp only [h1, h2, ↓reduceDIte, ih _ h1, ih _ h2]
          · simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
      case letE ty v x =>
        by_cases h1 : ty < h
        · by_cases h2 : v < h
          · by_cases h3 : x < h
            · simp only [h1, h2, h3, ↓reduceDIte, ih _ h1, ih _ h2, ih _ h3]
            · simp only [h1, h2, h3, ↓reduceDIte]
          · simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
      case proj sn i e =>
        by_cases h1 : e < h
        · simp only [h1, ↓reduceDIte, ih _ h1]
        · simp only [h1, ↓reduceDIte]

/-- **`RBitsOK` from the view's R-bit fact** `RBase`, stated at the table: at a boundary view the table is the view. The fact speaks of the store with nothing open; the test reads the nodes
and the name words alone, so it is the same whatever is open. -/
theorem rBitsOK_of_rbase {fe : EnvV} {st : Store} (hwf : st.WF)
    (h : ConLecheX86.Prove.View.RBase st fe) : RBitsOK fe st := by
  intro ho
  obtain ⟨env, hv, hr, -, -⟩ := h
  intro h hb
  have h1 := rBitsOK_of_storeResOK (st := st.withCtx []) (ConLecheX86.Link.wf_withCtx hwf []) (envOKV_of_base ho hv) (fun _ => hr) ho h hb
  rw [crV_withCtx] at h1
  exact h1

end ConLecheX86.F2.Prove.F9.CrHrun
