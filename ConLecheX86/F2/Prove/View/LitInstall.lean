import ConLecheX86.Prove.View.LitInstall
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.View (natWk byteWk strWk)

namespace ConLecheX86.F2.Prove.Env

/-- **A declaration number never names a constant that is not in the table yet**, at the layer's `EnvRep`. -/
theorem EnvRep.declOf_le {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hR : EnvRep st V img e) (h : Handle) : st.declOf h ≤ V.base.consts.size := by
  cases hk : st.declOf h with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨v, hv⟩ := hR.decl_name h (by omega)
    have hlt := (List.getElem?_eq_some_iff.mp ((hR.word h v hv).2 k hk)).1
    rw [hR.off_len] at hlt
    omega

end ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.View

/-- **The side condition of `lit_of_install_other` comes from the layer's `EnvRep`.** -/
theorem ne_consts_succ_of_rep {st : Store} {fe : EnvV} {E : EnvT}
    {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (hb : fe.base = E) (h : Handle) :
    st.declOf h ≠ E.consts.size + 1 := by
  have hle := hR.declOf_le h
  rw [hb] at hle
  omega

/-- **The second arm with no named side condition**, read off the layer's `EnvRep` of the store before the
install. -/
theorem lit_of_install_other_rep {st : Store} {fe fe' : EnvV} {E : EnvT} {c : CInfoH} {lr : BitVec 64}
    {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (hb : fe.base = E) (hb' : fe'.base = (EnvT.pushConst st E c).2) (hw : fe'.wk = fe.wk)
    (hne : ∀ k ∈ natWk ++ byteWk ++ strWk, c.cv.name ≠ fe.wk.get k)
    (h : ConLecheX86.Prove.View.LitBasisWk st fe lr ∧ LitResOK st lr) :
    ConLecheX86.Prove.View.LitBasisWk (EnvT.pushConst st E c).1 fe' lr ∧
      LitResOK (EnvT.pushConst st E c).1 lr :=
  ConLecheX86.Prove.View.lit_of_install_other hb hb' hw hne (fun _ _ => ne_consts_succ_of_rep hR hb _) h

section Whole

variable [X86WP.XHost]

end Whole

end ConLecheX86.F2.Prove.View
