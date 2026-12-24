import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.Prove.View.RBits
import ConLecheX86.M4a.PinnedLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Prove.View

/-- A name's test reads no open context. -/
theorem pinEqN_withCtx (st : Store) (G : List Handle) : ∀ (N : Name) (h : Handle), (st.withCtx G).pinEqN h N = st.pinEqN h N
  | .anonymous, _ => rfl
  | .str p s, h => by
    simp only [Store.pinEqN, pinEqN_withCtx st G p]; rfl
  | .num p k, h => by
    simp only [Store.pinEqN, pinEqN_withCtx st G p]; rfl

theorem findN_withCtx (st : Store) (G : List Handle) (V : EnvV) (N : Name) : findN (st.withCtx G) V N = findN st V N := by
  unfold findN
  simp only [pinEqN_withCtx]

/-- **The R bits are sound at the store itself.** -/
theorem RBase.here {st : Store} {fe : EnvV} {env : Env} (hwf : st.WF) (h : RBase st fe) (hdec : (EnvV.ofT fe.base fe.wk).decode st = some env) :
    ConLecheX86.Link.ResOK env st := by
  obtain ⟨env', hok', hres', -⟩ := h
  have hN : ∀ N, (env'.find? N).isSome = (env.find? N).isSome := fun N =>
    (findN_isSome hok'.decode N).symm.trans ((congrArg Option.isSome (findN_withCtx st [] _ N)).trans (findN_isSome hdec N))
  have hres : Store.ResOK env' st := resOK_withCtx (st := st.withCtx []) (wf_withCtx hwf []) hres' st.ctx
  intro g hg
  obtain ⟨e, he, hr⟩ := hres g hg
  exact ⟨e, he, ConLecheX86.Model.resolves_mono (fun n hn => by rw [← hN n]; exact hn) hr⟩

end ConLecheX86.Prove.View
