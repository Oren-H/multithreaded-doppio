module

public import ConLecheX86.M3k.Core
public import ConLecheX86.Hand.M4a.MarkOK

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model Std.WP
open scoped Lean.Order

/-- **The marking walk keeps `KOKL` on an `RState`.** -/
theorem kokl_resMarkH {P env : Env} {V : EnvV} {s : RState} {h : Handle} {e : Expr} {b : Bool}
    {st' : Store} (hk : KOKL P env V s) (hd : s.store.decodeE h = some e)
    (hrun : resMarkH s.store V (natLitStored env) (strLitKept env, byteLitStored env) h = some (b, st')) :
    KOKL P env V { s with store := st' } := by
  by_cases hV : V.ovl = []
  · have hx : Store.Ext s.store st' := by
      have hP : env = P := Kept.view_env_of_nil hV hk.base hk.view
      subst hP
      exact (resMarkH_spec hk.wf hk.view (fun _ => hk.res) rfl rfl hd hrun).2.2.2.2.2.2
    exact hk.frame (Kept.KOK.resMark hk.toKOK hV hd hrun).1 rfl rfl hx
  · obtain rfl := Kept.resMarkH_ovl hV hrun
    exact hk

/-- The marking walk opens nothing and closes nothing. -/
theorem resMarkH_ctx {P env : Env} {V : EnvV} {s : RState} {h : Handle} {e : Expr} {b : Bool}
    {st' : Store} (hk : KOKL P env V s) (hd : s.store.decodeE h = some e)
    (hrun : resMarkH s.store V (natLitStored env) (strLitKept env, byteLitStored env) h = some (b, st')) : st'.ctx = s.store.ctx := by
  by_cases hV : V.ovl = []
  · have hP : env = P := Kept.view_env_of_nil hV hk.base hk.view
    subst hP
    exact ((resMarkH_spec hk.wf hk.view (fun _ => hk.res) rfl rfl hd hrun).2.2.2.2.2.2).ctx
  · obtain rfl := Kept.resMarkH_ovl hV hrun
    rfl

/-- **The knot's core meets `MarkOK`** at `KOKB`, for every choice of bodies. -/
theorem knotCore_markOK {b : Bool} (mkB : EnvV → Bodies) : MarkOK (knotCore mkB) (KOKB b) :=
  ⟨fun hk hd hrun => ⟨hk.flag, (resMarkH_ctx hk.up hd hrun).trans hk.closed, kokl_resMarkH hk.up hd hrun⟩, fun _ _ _ => rfl, fun _ => rfl⟩

end ConLecheX86.Link
