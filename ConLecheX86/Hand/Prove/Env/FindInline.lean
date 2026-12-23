import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Prove.F7.KEnv

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Hand.Prove.Env.FindInline

/-- The CREC address the inline text computes: `rdx + 8 * rax` with `rax` the zero-extended word. -/
theorem addr_eq (eb : BitVec 64) (u : BitVec 32) :
    eb + BitVec.setWidth 64 u * 8#64 = eb + BitVec.ofNat 64 (8 * u.toNat) := by
  rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8]

section Found

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Handle} {v : NodeN}

/-- **Path (P) in place**: with the name's word `u` nonzero, the name has a constant, whose prefix CREC is at word
`u` of ENV. -/
theorem found (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : st.node? n = some (.n v)) {u : BitVec 32}
    (hu : img.us.getD (n + 4) 0#32 = u) (hu0 : (u == 0#32) = false) :
    ∃ c, V.findV st n = some c ∧ CRecOK e.ews e.et u.toNat c := by
  have hw : ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0 := by
    rw [ConLecheX86.F2.Prove.Env.nw_toNat, hu]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hu0
  obtain ⟨c, hf, hc⟩ := ConLecheX86.F2.Prove.Env.findV_P hr hn hw
  refine ⟨c, hf, ?_⟩
  rwa [ConLecheX86.F2.Prove.Env.nw_toNat, hu] at hc

/-- The same, with the found constant named: the answer is the prefix CREC of `c` at word `u`. -/
theorem crecAt (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : st.node? n = some (.n v))
    {u : BitVec 32} (hu : img.us.getD (n + 4) 0#32 = u) (hu0 : (u == 0#32) = false) :
    ∃ c, V.findV st n = some c ∧ CRecAt e c (e.eb + BitVec.setWidth 64 u * 8#64) e.eb := by
  obtain ⟨c, hf, hc⟩ := found hr hn hu hu0
  exact ⟨c, hf, u.toNat, Or.inl ⟨addr_eq _ _, rfl, hc⟩⟩

end Found

end ConLecheX86.Hand.Prove.Env.FindInline
