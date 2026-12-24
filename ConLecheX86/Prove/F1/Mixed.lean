import ConLecheX86.Prove.F1.Blocks
import ConLecheX86.M5.Renum

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum

namespace ConLecheX86.Prove.F1

/-- The common data, the `levelParams` left. -/
def mixCv (f h : Nat → Nat) (c : CVRec) : CVRec := ⟨f c.name, c.levelParams, h c.type⟩
def mixTy (f h : Nat → Nat) (t : IndTypeRec) : IndTypeRec := { t with cv := mixCv f h t.cv, ctors := t.ctors.map f, all := t.all.map f }
def mixCt (f h : Nat → Nat) (c : IndCtorRec) : IndCtorRec := { c with cv := mixCv f h c.cv, induct := c.induct.map f }
def mixRc (f h : Nat → Nat) (r : IndRecRec) : IndRecRec := { r with cv := mixCv f h r.cv, rules := r.rules.map (ruleIds f h), all := r.all.map f }

/-- The `levelParams` alone. -/
def lpCv (f : Nat → Nat) (c : CVRec) : CVRec := { c with levelParams := c.levelParams.map f }
def lpTy (f : Nat → Nat) (t : IndTypeRec) : IndTypeRec := { t with cv := lpCv f t.cv }
def lpCt (f : Nat → Nat) (c : IndCtorRec) : IndCtorRec := { c with cv := lpCv f c.cv }
def lpRc (f : Nat → Nat) (r : IndRecRec) : IndRecRec := { r with cv := lpCv f r.cv }

/-- The counts do not see it. -/
theorem CountsOK.mix {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec} (H : CountsOK tys cts rcs) (f h : Nat → Nat) :
    CountsOK (tys.map (mixTy f h)) (cts.map (mixCt f h)) (rcs.map (mixRc f h)) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨fun t ht => ?_, fun c hc => ?_, fun r hr => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht; exact h1 t' ht'
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; exact h2 c' hc'
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, b, c, d, e⟩ := h3 r' hr'
    refine ⟨a, b, c, d, fun ru hru => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (show ru ∈ r'.rules.map (ruleIds f h) from hru)
    exact e u hu

end ConLecheX86.Prove.F1
