import ConLecheX86.M4b.IotaRead
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Roots.InternHit2

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F11.Iota

theorem intern_run_hit {σ : Type} [IndCtx σ] (hss : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s) (s : σ)
    {v : Node} {h : Handle} (hi : (IndCtx.store s).intern2 v = some (h, IndCtx.store s)) :
    (internF2 v : AM σ Handle) s = .ok (h, s) := by
  simp only [internF2, getStore, setStore, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind, hi, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hss]

theorem topName_hit_of {σ : Type} [IndCtx σ] (hss : ∀ s : σ, IndCtx.setStore s (IndCtx.store s) = s) (s : σ)
    (str : String) (h : Handle) (hwf : (IndCtx.store s).WF2)
    (hd : Store.decodeN (IndCtx.store s) h = some (.str .anonymous str)) :
    (topNameF2 str : AM σ Handle) s = .ok (h, s) := by
  have hw := hwf.toWF
  obtain ⟨ph, xh, hv, -, -, hp, hx⟩ := decodeN_inv hd
  have hpv : (IndCtx.store s).viewN? ph = some .anonymous := decodeN_inv hp
  have h1 := intern_run_hit hss s (ConLecheX86.F2.Prove.Env.QuotAt.intern_hit hw (node?_of_viewN hpv))
  have h2 := intern_run_hit hss s (ConLecheX86.F2.Prove.Env.QuotAt.intern_hit hw (node?_of_viewS hx))
  have h3 := intern_run_hit hss s (ConLecheX86.F2.Prove.Env.QuotAt.intern_hit hw (node?_of_viewN hv))
  show (do let a ← (internNNodeF2 .anonymous : AM σ Handle); internNNodeF2 (.str a (← internSF2 str))) s = _
  simp only [internNNodeF2, internSF2, bind, StateT.bind] at *
  rw [h1]
  simp only [Except.bind]
  rw [h2]
  simp only [Except.bind]
  exact h3

end ConLecheX86.F2.Prove.F11.Iota
