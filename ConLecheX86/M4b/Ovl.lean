module

public import ConLecheX86.M4b.Shim

@[expose] public section

namespace ConLecheX86.Model

/-- **The overlay popped down to its oldest `k` entries** (the newest entries go; `k ≥ length` keeps all). -/
def EnvV.popOvlTo (V : EnvV) (k : Nat) : EnvV := { V with ovl := V.ovl.drop (V.ovl.length - k) }

/-- The model's fold of `popTemp` over the saved list drops one overlay entry per element. -/
theorem EnvV.foldr_popTemp (ps : List (Handle × Option CInfoH)) (fe : EnvV) :
    ps.foldr (fun (n, prev) acc => acc.popTemp n prev) fe = { fe with ovl := fe.ovl.drop ps.length } := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n, prev⟩ := p
    rw [List.foldr_cons, ih]
    simp only [EnvV.popTemp, List.length_cons, List.tail_drop]

/-- The model's fold of `popTemp` is the machine's `ovl_pop_to` at `V.ovl.length - prevs.length`, when the
fold pops no more entries than the overlay holds. -/
theorem EnvV.foldr_popTemp_eq_popOvlTo (ps : List (Handle × Option CInfoH)) (fe : EnvV)
    (h : ps.length ≤ fe.ovl.length) :
    ps.foldr (fun (n, prev) acc => acc.popTemp n prev) fe = fe.popOvlTo (fe.ovl.length - ps.length) := by
  rw [EnvV.foldr_popTemp, EnvV.popOvlTo, Nat.sub_sub_self h]

end ConLecheX86.Model
