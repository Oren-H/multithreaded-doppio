import ConLecheX86.M2.FlushEnv
import ConLecheX86.M3k.EnvGrow

namespace ConLecheX86.Link.Kept

open ConLeche ConLecheX86.Model ConLecheX86.Link

theorem EnvOK.declared_own {st : Store} {E : EnvT} {env : Env} (h : EnvOK st E env) (hwf : st.WF)
    {n : Handle} (hn : st.declOf n ≠ 0) :
    ∃ c ∈ E.consts.toList, E.findH st n = some c ∧ c.cv.name = n := by
  obtain ⟨N, c, hN, hc, hci⟩ := h.word n hn
  obtain ⟨ci, hci'⟩ := Option.isSome_iff_exists.mp hci
  have hf := h.find n N hN
  rw [hc] at hf
  have hf' : st.decCI c = env.find? N := hf
  rw [hci'] at hf'
  have hname : ci.name = N := (EnvGrow.find?_name hf'.symm).2
  have hd : st.decodeN c.cv.name = some N := by rw [EnvGrow.decCI_name hci', hname]
  exact ⟨c, findH_mem hc, hc, decodeN_inj hwf hd hN⟩

end ConLecheX86.Link.Kept
