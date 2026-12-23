import ConLecheX86.Prove.F11.BelowKeep.Base

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.F11.BelowKeep

theorem kExtKeep_iff {α : Type} {c : RM α} : Knot.KExtKeep c ↔ ExtKeep.Knot.KExtKeep c :=
  ⟨fun h s s' a r => extTop_iff.1 (h s s' a r), fun h s s' a r => extTop_iff.2 (h s s' a r)⟩

theorem knotKeepsX_iff {K : KnotH} : Knot.KnotKeepsX K ↔ ExtKeep.Knot.KnotKeepsX K :=
  ⟨fun h => ⟨fun c d i => kExtKeep_iff.1 (h.whnfCore c d i), fun d i => kExtKeep_iff.1 (h.whnf d i), fun d i => kExtKeep_iff.1 (h.infer d i),
      fun d i => kExtKeep_iff.1 (h.inferIO d i), fun d a b => kExtKeep_iff.1 (h.defeq d a b), fun d a b => kExtKeep_iff.1 (h.defeqE d a b)⟩,
    fun h => ⟨fun c d i => kExtKeep_iff.2 (h.whnfCore c d i), fun d i => kExtKeep_iff.2 (h.whnf d i), fun d i => kExtKeep_iff.2 (h.infer d i),
      fun d i => kExtKeep_iff.2 (h.inferIO d i), fun d a b => kExtKeep_iff.2 (h.defeq d a b), fun d a b => kExtKeep_iff.2 (h.defeqE d a b)⟩⟩

theorem bodiesKeepX_of {B : Bodies} (h : ExtKeep.Knot.BodiesKeepX B) : Knot.BodiesKeepX B where
  whnfCore := fun e K hK c d i => kExtKeep_iff.2 (h.whnfCore e K (knotKeepsX_iff.1 hK) c d i)
  whnf := fun e K hK d i => kExtKeep_iff.2 (h.whnf e K (knotKeepsX_iff.1 hK) d i)
  infer := fun e K hK d i => kExtKeep_iff.2 (h.infer e K (knotKeepsX_iff.1 hK) d i)
  inferIO := fun e K hK d i => kExtKeep_iff.2 (h.inferIO e K (knotKeepsX_iff.1 hK) d i)
  defeq := fun e K hK d a b => kExtKeep_iff.2 (h.defeq e K (knotKeepsX_iff.1 hK) d a b)
  inferW := fun e K hK d i p => kExtKeep_iff.2 (h.inferW e K (knotKeepsX_iff.1 hK) d i p)

end ConLecheX86.Prove.F11.BelowKeep
