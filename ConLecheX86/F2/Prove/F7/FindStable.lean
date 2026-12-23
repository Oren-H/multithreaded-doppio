import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Prove.Env.View

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env

theorem EnvRep.lt_of_decl {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    {h : Handle} {k : Nat} (hk : st.declOf h = k + 1) : ∃ c, V.base.consts[k]? = some c ∧ c.cv.name = h := by
  obtain ⟨v, hv⟩ := hr.decl_name h (by omega)
  have ho := (hr.word h v hv).2 k hk
  have hlt : k < e.off.length := by
    rcases hx : e.off[k]? with _ | o
    · rw [hx] at ho; cases ho
    · exact (List.getElem?_eq_some_iff.mp hx).1
  rw [hr.off_len] at hlt
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨V.base.consts[k], Array.getElem?_eq_getElem hlt⟩
  exact ⟨c, hc, hr.name h v k c hv hk hc⟩

theorem declOf_stable {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hr' : ConLecheX86.F2.Prove.Env.EnvRep st' V img' e')
    (h : Handle) : st'.declOf h = st.declOf h := by
  rcases hd : st.declOf h with _ | k
  · rcases hd' : st'.declOf h with _ | k'
    · rfl
    · obtain ⟨c, hc, hn⟩ := hr'.lt_of_decl hd'
      have := hr.own_decl k' c hc
      rw [hn, hd] at this; cases this
  · obtain ⟨c, hc, hn⟩ := hr.lt_of_decl hd
    have := hr'.own_decl k c hc
    rw [hn] at this; exact this

theorem findV_stable {st st' : Store} {V : EnvV} {img img' : StoreImg2} {e e' : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hr' : ConLecheX86.F2.Prove.Env.EnvRep st' V img' e')
    (n : Handle) : V.findV st' n = V.findV st n := by
  have h := declOf_stable hr hr' n
  show (match V.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => V.base.consts[i]? | 0 => none)) =
    (match V.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => V.base.consts[i]? | 0 => none))
  rw [h]

end ConLecheX86.F2.Prove.Env
