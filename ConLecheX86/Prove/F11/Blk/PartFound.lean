import ConLecheX86.M4b.Install

namespace PartFound

open ConLecheX86.Model

/-- A push whose name differs from `n` does not change what `findV` returns at `n`. -/
theorem findV_push_ne (st : Store) (fe : EnvV) (d : CInfoH) (n : Handle) (h : d.cv.name ≠ n) :
    (fe.push d).findV st n = fe.findV st n := by
  have hb : (d.cv.name == n) = false := by simpa using h
  simp only [EnvV.findV, EnvV.push, EnvV.pushOvl, List.find?_cons, hb]

/-- The constant just pushed is found at its own name. -/
theorem findV_push_self (st : Store) (fe : EnvV) (d : CInfoH) :
    (fe.push d).findV st d.cv.name = some d := by
  simp [EnvV.findV, EnvV.push, EnvV.pushOvl, List.find?_cons]

/-- Pushing constants none of which is named `n` does not change what `findV` returns at `n`. -/
theorem findV_pushAll_ne (st : Store) (n : Handle) :
    ∀ (rest : List CInfoH) (fe : EnvV), (∀ d ∈ rest, d.cv.name ≠ n) →
      (EnvV.pushAll rest fe).findV st n = fe.findV st n
  | [], _, _ => rfl
  | d :: rest, fe, h => by
    rw [EnvV.pushAll, findV_pushAll_ne st n rest (fe.push d) (fun e he => h e (List.mem_cons_of_mem d he)),
      findV_push_ne st fe d n (h d List.mem_cons_self)]

/-- **Each pushed constant is found at its own name, when the names are distinct.** -/
theorem findV_pushAll_of_nodup (st : Store) :
    ∀ (cs : List CInfoH) (fe : EnvV), (cs.map (·.cv.name)).Nodup →
      ∀ c ∈ cs, (EnvV.pushAll cs fe).findV st c.cv.name = some c
  | [], _, _, c, hc => absurd hc List.not_mem_nil
  | a :: rest, fe, hnd, c, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [EnvV.pushAll]
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [findV_pushAll_ne st c.cv.name rest (fe.push c)
        (fun d hd hdn => hnd.1 (List.mem_map.mpr ⟨d, hd, hdn⟩)), findV_push_self]
    · exact findV_pushAll_of_nodup st rest (fe.push a) hnd.2 c hc'

/-- **The field's shape, with the names' distinctness as a premise** (the form of `Block.Fresh.nodup`). -/
theorem found_of_nodup (fe fe' : EnvV) (cs : List CInfoH) (st : Store) (he : fe' = EnvV.pushAll cs fe)
    (hnd : (cs.map (·.cv.name)).Nodup) : ∀ c ∈ cs, ∃ n, fe'.findV st n = some c := by
  intro c hc
  subst he
  exact ⟨c.cv.name, findV_pushAll_of_nodup st cs fe hnd c hc⟩

end PartFound
