module

public import ConLecheX86.F2.Models.StrictLink

@[expose] public section

namespace ConLecheX86.Link.StrictStated

open ConLeche ConLecheX86.Model ConLecheX86.Link

variable {P env : Env} {fe : EnvV} {k : KnotH} {r : CoreFns}

/-- **The key lemma**: opening a fvar-free term whose loose bvars are below `j` at the fvars
`fvar (d + j - 1 - m)` (the reversed push order of the binders `0 .. j-1`) and closing it back over the range
`[d, d + j)` gives the term back. -/
theorem abstractRange_instantiateList_fvars {d j : Nat} {vs : List Expr} (hlen : vs.length = j)
    (hvs : ∀ m (hm : m < vs.length), ∃ ty, vs[m] = Expr.fvar (d + (j - 1 - m)) ty) :
    ∀ (A : Expr) (c : Nat), A.hasFvar = false → A.looseBVarsBounded (c + j) = true →
      (A.instantiateList vs c).abstractRange d j c = A :=
  _root_.ConLecheX86.Link.abstractRange_instantiateList_fvars hlen hvs

/-- The raw stack against the pure stack (innermost first; the head entry's binder level is the length of
the rest): each entry decodes to a raw domain `A`, the pure entry is `A` opened at the fvars of the binders
outside it, and the fvar of that binder carries the pure entry as its type. -/
abbrev RawStk : Store → Nat → List Expr → List H → List Expr → Prop := _root_.ConLecheX86.Link.RawStk

/-- The fvars of a telescope at depth `d`: binder `m` is `fvar (d + m) _`. -/
abbrev FVsAt : Nat → List Expr → Prop := _root_.ConLecheX86.Link.FVsAt

theorem inferLamsOutSH_runs (hI : IfaceOK P env fe) {d : Nat} {fvs : Array H} {FV : List Expr} :
    ∀ (stk : List H) {cur : H} {s₀ : RState} {STK : List Expr} {CUR : Expr},
      KOKL P env fe s₀ → fvs.toList.map s₀.store.decodeE = FV.map some → FVsAt d FV →
      RawStk s₀.store d FV stk STK → s₀.store.decodeE cur = some CUR →
      Runs P env fe s₀ (inferLamsOutSH d fvs stk (stk.length - 1) cur)
        (fun st res => ∃ v, st.decodeE res = some v ∧ inferLamsOut d STK (stk.length - 1) CUR = .ok v) :=
  _root_.ConLecheX86.Link.inferLamsOutSH_runs hI

/-- `inferLamsLeafSH` is con-leche's pure `inferLamsLeaf`. -/
theorem inferLamsLeafSH_runs (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} {t : H}
    {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr} {FV : List Expr}
    {STK : List Expr} (hs : KOKL P env fe s₀) (ht : s₀.store.decodeE t = some T)
    (hfv : fvs.toList.map s₀.store.decodeE = FV.map some) (hFV : FVsAt d FV)
    (hstk : RawStk s₀.store d FV stk STK) (hn : stk.length = n)
    (hw : Expr.WScoped (d + n) (T.instantiateList FV.reverse)) :
    Runs P env fe s₀ (inferLamsLeafSH k d t n fvs stk)
      (fun st res => ∃ v, st.decodeE res = some v ∧ inferLamsLeaf r d T n FV.reverse STK = .ok v) :=
  _root_.ConLecheX86.Link.inferLamsLeafSH_runs hI hk hs ht hfv hFV hstk hn hw

theorem inferLamsSH_loop (hI : IfaceOK P env fe) (hk : RecSpec P env fe k r) {d : Nat} :
    ∀ (fuel : Nat) {t : H} {n : Nat} {fvs : Array H} {stk : List H} {s₀ : RState} {T : Expr}
      {FV : List Expr} {STK : List Expr},
      KOKL P env fe s₀ → s₀.store.decodeE t = some T →
      fvs.toList.map s₀.store.decodeE = FV.map some → FVsAt d FV → FV.length = n →
      RawStk s₀.store d FV stk STK → stk.length = n →
      Expr.WScoped (d + n) (T.instantiateList FV.reverse) →
      Runs P env fe s₀ (inferLamsSH k d fuel t n fvs stk)
        (fun st res => ∃ v, st.decodeE res = some v ∧
          inferLams r d fuel T n FV.reverse STK = .ok v) :=
  _root_.ConLecheX86.Link.inferLamsSH_loop hI hk

/-- The changed λ telescope against `inferBody`'s λ tail. -/
theorem inferLamsSH_tail {eager : Bool} (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hk : RecSpec P env fe k (pureFns CheckMode.verified eager env)) {d fuel : Nat}
    {b ty fv : H} {bE tyE : Expr} {s₀ : RState} (hs : KOKL P env fe s₀)
    (hb : s₀.store.decodeE b = some bE) (hty : s₀.store.decodeE ty = some tyE)
    (hfv : s₀.store.decodeE fv = some (.fvar d tyE))
    (hwty : Expr.WScoped d tyE) (hwb : Expr.WScoped d bE) :
    Runs P env fe s₀ (inferLamsSH k d fuel b 1 #[fv] [ty])
      (fun st res => ∃ v', st.decodeE res = some v' ∧ Expr.WScoped d v' ∧
        (do
          let bt ← (pureFns CheckMode.verified eager env).infer (d + 1) (bE.instantiate1 (.fvar d tyE))
          pure (Expr.forallE tyE (bt.abstract1 d))) = .ok v') :=
  _root_.ConLecheX86.Link.inferLamsSH_tail henv hI hk hs hb hty hfv hwty hwb

theorem inferBodySH_sim {eager : Bool} (henv : EnvWF env) (hI : IfaceOK P env fe)
    (hJ : ProjIfaceOK P env fe) (hk : KnotSpec P env fe eager k) :
    BodyRuns P env fe (inferBodySH k fe)
      (fun d e => inferBody (pureFns .verified eager env) env d e) :=
  _root_.ConLecheX86.Link.inferBodySH_sim henv hI hJ hk

theorem inferSB_link (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k →
    BodySpec P env fe (inferSB fe eager k) (inferTypeCore .verified eager env) :=
  _root_.ConLecheX86.Link.inferSB_link henv

end ConLecheX86.Link.StrictStated
