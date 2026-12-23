import ConLecheX86.Prove.F10.BiInit.Cuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.BiInit

variable {T : BiTabs}

theorem mws_getD {x : Args T} {k : Nat} (hkN : k < x.ws.length) :
    x.mws.getD k 0 = (x.ws.getD k 0#64).toNat := by
  simp only [Args.mws, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hkN]; rfl

/-- A slot written on both sides keeps `HRel`. -/
theorem hrel_upd {H : Nat → Option Handle} {hs : List (BitVec 32)} (hh : HRel H hs) {dst : Nat}
    (hd : dst < hs.length) {h : Handle} {v : BitVec 32} (hv : v.toNat = h) :
    HRel (upd H dst h) (hs.set dst v) := by
  refine ⟨by rw [List.length_set]; exact hh.1, ?_⟩
  intro i h' hi
  unfold upd at hi
  by_cases e : i = dst
  · subst e
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hd]
    exact hv
  · simp only [e, ↓reduceIte] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]
    exact hh.2 i h' hi

end ConLecheX86.Prove.F10.BiInit
