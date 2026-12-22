module

public import ConLecheX86.M4a.WalksLink
public import ConLecheX86.M3k.Grow

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link

/-- A view with an empty overlay denotes its table's environment. -/
theorem view_env_of_nil {st : Store} {V : EnvV} {P env : Env} (hV : V.ovl = [])
    (hb : EnvOK st V.base P) (hv : EnvOKV st V env) : env = P := by
  have h1 := hv.decode
  unfold EnvV.decode at h1
  rw [hb.decode, hV] at h1
  cases P
  simp only [bind, Option.bind, List.mapM_nil, pure, List.nil_append, Option.some.injEq] at h1
  exact h1.symm

/-- **THE REFRESH STEP**: at a view with an empty overlay, `resMarkH` on a key `k` (with the environment's
literal flags) keeps `KOK` on the marked store and answers `resolves` of the decoded key. -/
theorem KOK.resMark {P env : Env} {fe : EnvV} {s : RState} {k : Handle} {e : Expr} {b : Bool}
    {st' : Store} (h : KOK P env fe s) (hV : fe.ovl = []) (hd : s.store.decodeE k = some e)
    (hrun : resMarkH s.store fe (natLitStored env) (strLitKept env, byteLitStored env) k = some (b, st')) :
    KOK P env fe { s with store := st' } ∧ b = resolves env e := by
  have hP : env = P := view_env_of_nil hV h.base h.view
  subst hP
  obtain ⟨hb, hm, -, hR, hwf', hv', hx⟩ :=
    resMarkH_spec h.wf h.view (fun _ => h.res) rfl rfl hd hrun
  have hdecl : st'.decl = s.store.decl := by have := congrArg Store.decl hm; exact this
  have hnat : st'.natRes = s.store.natRes := by have := congrArg Store.natRes hm; exact this
  have hstr : st'.strRes = s.store.strRes := by have := congrArg Store.strRes hm; exact this
  exact ⟨KOK.withStore h hwf' hx (hR hV) (EnvOK.grow h.base hwf' hx hdecl hnat hstr) hv', hb⟩

end ConLecheX86.Link.Kept
