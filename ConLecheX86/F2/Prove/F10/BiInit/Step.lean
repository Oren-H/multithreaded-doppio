import ConLecheX86.Prove.F10.BiInit.Step
import ConLecheX86.F2.Prove.F10.BiInit.Cuts
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F10.BiInit (HRel hrel_upd)

namespace ConLecheX86.F2.Prove.F10.BiInit

variable {T : BiTabs}

theorem mws_getD {x : Args T} {k : Nat} (hkN : k < x.ws.length) :
    x.mws.getD k 0 = (x.ws.getD k 0#64).toNat := by
  simp only [Args.mws, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hkN]; rfl

theorem mws_len (x : Args T) : x.mws.length = x.ws.length := by simp [Args.mws]

/-- **The ghost's step at `k`** exists. -/
theorem ghost_step {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length) :
    ∃ g', stepG x.bs c.g (decStep (x.mws.getD k 0)) = some g' ∧
      runG x.bs (x.mws.take (k + 1)) x.g0 = some g' := by
  have hk' : k < x.mws.length := by rw [mws_len]; exact hkN
  obtain ⟨g, hall⟩ := Option.isSome_iff_exists.mp hinv.gall
  obtain ⟨gk, gk', h1, h2, h3⟩ := runG_prefix hall hk'
  rw [hinv.ghost] at h1
  cases h1
  refine ⟨gk', ?_, h3⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  exact h2

/-- **The invariant at `k + 1`**, from the model's step `stepHMkF2` at `k` and images that stand for its result. -/
theorem inv_succ {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length) {r' : BiSt}
    (hstep : stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) = some r') {img' : StoreImg2} {vi' : T.V.Img}
    {hs' : List (BitVec 32)} (himg : StoreImgOK2 r'.st img') (hvok : T.V.ok r'.st img' vi')
    (hgeom : Geom c.img img') (hhrel : HRel r'.H hs') (hw2 : NameW2 r'.st img'.us (flagT r'.flags))
    (he2 : ElW2 r'.st img'.us) (hc3 : ConstW3 r'.st img'.us) (hfl : ∀ p ∈ r'.flags, p.2 < 256)
    (hpads : ConLecheX86.Model.Store.FrontPads2 r'.st img'.us) :
    ∃ g', Inv x (k + 1) ⟨img', vi', hs', r', g'⟩ := by
  obtain ⟨g', hg, hrun⟩ := ghost_step hinv hkN
  have hk' : k < x.mws.length := by rw [mws_len]; exact hkN
  obtain ⟨_, hG, hR, hF⟩ := stepHMk_specF2 hinv.ctx hinv.img.wf hinv.rel hinv.frel hstep hg
  refine ⟨g', ⟨hkN, ?_, hrun, hinv.gall, himg, hvok, hinv.grow.trans hgeom, hR, hF, hhrel, hw2, he2, hc3, ?_, hfl,
    hinv.wsl, hinv.bsl, hpads, hG.ext.ctx.trans hinv.ctx, hgeom.keep.1.trans hinv.flo⟩⟩
  · rw [runSteps_take_succF2 hk', hinv.run]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at hstep
    exact hstep
  · intro h
    simp only [Store.declOf]
    rw [hG.decl]
    exact hinv.decl h

/-- A slot the ghost defines is defined in the model, with the handle `HRel` reads. -/
theorem slot_of_ghost {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) {i : Nat} {v : BV}
    (hv : rdS c.g.H i = some v) :
    ∃ h, rdS c.r.H i = some h ∧ Dec c.r.st h v ∧ (c.hs.getD i 0).toNat = h := by
  obtain ⟨h, hh, hd⟩ := rel_rd hinv.rel hv
  refine ⟨h, hh, hd, ?_⟩
  unfold rdS at hh
  split at hh
  · exact hinv.hrel.2 i h hh
  · cases hh

/-- **COPY's model step** (op 16), from the ghost's: the slot `a` is defined; the step writes it to `dst`. -/
theorem copy_model {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 16) :
    ∃ h, (c.hs.getD (decStep (x.mws.getD k 0)).a 0).toNat = h ∧
      stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) =
        some { c.r with H := upd c.r.H (decStep (x.mws.getD k 0)).dst h } := by
  obtain ⟨g', hg, -⟩ := ghost_step hinv hkN
  generalize decStep (x.mws.getD k 0) = s at hg hop ⊢
  obtain ⟨op, dst, a, b⟩ := s
  simp only at hop
  subst hop
  unfold stepG at hg
  unfold stepHMkF2
  by_cases hd : cBIH ≤ dst
  · simp only [hd, ↓reduceIte] at hg; cases hg
  simp only [hd, ↓reduceIte] at hg ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨v, hv, -⟩ := hg
  obtain ⟨h, hh, -, hhs⟩ := slot_of_ghost hinv hv
  exact ⟨h, hhs, by simp only [hh, Option.bind_eq_bind, Option.bind_some]⟩

end ConLecheX86.F2.Prove.F10.BiInit
