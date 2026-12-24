-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module
public import ConLecheX86.M4b.Route
public import ConLecheX86.M4a.Core
public import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Kernel.CheckDecl

@[expose] public section

namespace ConLecheX86.Link.Ind

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

/-- **What M4b's link assumes.** -/
structure IndHyp (C : CoreI) (KOK : Env → Env → EnvV → C.CS → Prop)
    (ccv : EnvV → CValH → Bool → Bool → Bool → WM C.CS Unit) : Prop where
  /-- M3's L-RED at the entry points (M4a's form). -/
  core : CoreSpec C KOK
  /-- M4a's constant check at a view: an accepted check is con-leche's pure `checkConstantVal` accepting
  the decoded constant at the environment the view denotes, and its type resolves with `Char.ofNat` asked at a string
  literal (`resolves`); `KOK` kept, the store only grows. -/
  ccv : ∀ {P env : Env} {s s' : C.CS} {V : EnvV} {cv : CValH} {c : ConstantVal}
      {allowOp allowReduce allowSorry : Bool},
    EnvWF env → KOK P env V s → (C.store s).decCV cv = some c →
    ccv V cv allowOp allowReduce allowSorry s = .ok ((), s') →
      KOK P env V s' ∧ (C.store s).Ext (C.store s') ∧
      checkConstantVal (pureOps .verified) env c allowOp allowReduce allowSorry = .ok () ∧
      resolves env c.type = true
  kept : ∀ {P env env' : Env} {V V' : EnvV} {s : C.CS},
    KOK P env V s → Kept.EnvExtT P env → Kept.EnvExtT P env' → V'.base = V.base →
    EnvOKV (C.store s) V' env' → PhaseEnv env' → KOK P env' V' (C.bumpGen s)

end ConLecheX86.Link.Ind
