import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.Walk.CtxCloseC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Walk (CloseOK InPlace PlaceOK ctxN)

namespace ConLecheX86.F2.Prove.Ctx

theorem idxOf_first {l : List Handle} {w : Handle} {i : Nat} (h1 : l[i]? = some w) (h2 : ∀ j : Nat, j < i → l[j]? ≠ some w) : l.idxOf? w = some i := by
  unfold List.idxOf?
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h1
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨hi, by simp [e], fun j hj => ?_⟩
  have := h2 j hj
  rw [List.getElem?_eq_getElem (Nat.lt_trans hj hi)] at this
  simpa using this

variable [XHost]

/-- **The nest `vs` from the depth `d` on is served by the open context.** -/
theorem closeOK_of_nest {st : Store} {us cw : List (BitVec 32)} {S top : BitVec 64} {d : Nat} {vs opened : List Handle} {lows : List Nat}
    (hT : CtxTab st opened lows top cw) (hpl : CtxPlaces opened us) (hrd : RdOK (S + 277872640#64) (4 * (4 * ctxN)))
    (hbnd : 0 < vs.length → d + vs.length ≤ 2 ^ 29) (hd : d < 2 ^ 64) (hpos : ∀ (i : Nat) (v : Handle), vs[i]? = some v → v ≠ 0)
    (hnear : ∀ (i : Nat) (v : Handle), vs[i]? = some v → d + i < 65536 → opened[d + i]? = some v)
    (hfar : ∀ (i : Nat) (v : Handle), vs[i]? = some v → 65536 ≤ d + i → ∃ T, st.viewE? v = some (.fvar (d + i) T))
    (hlow : ∀ i : Nat, i < vs.length → d + i < 65536 → ∃ l, lows[d + i]? = some l ∧ ∀ (j : Nat) (v : Handle), vs[j]? = some v → j ≤ i → l ≤ v) :
    CloseOK st us cw S d vs opened lows top := by
  have hlt : ∀ (i : Nat) (v : Handle), vs[i]? = some v → i < vs.length := fun i v h => (List.getElem?_eq_some_iff.mp h).1
  refine ⟨hT.len, hrd, ?_, fun w idx ty hv => ?_, fun h0 hn w hw => ?_, hT, hpl, fun h0 hn => ?_⟩
  · rcases Nat.eq_zero_or_pos vs.length with h0 | h0
    · omega
    · have := hbnd h0; omega
  · by_cases hin : InPlace us cw d vs.length w
    · obtain ⟨h1, h2, h3, h4⟩ := id hin
      obtain ⟨p, hp⟩ : ∃ p, (us.getD (w + 5) 0#32).toNat = p := ⟨_, rfl⟩
      rw [hp] at h1 h2 h3 h4
      have h1' : p < 65536 := h1
      have hi : p - d < vs.length := by omega
      have hg : vs[p - d]? = some vs[p - d] := List.getElem?_eq_getElem hi
      have ho := hnear _ _ hg (by omega)
      rw [show d + (p - d) = p by omega] at ho
      have hw : vs[p - d] = w := (hT.node p _ ho).symm.trans h2
      rw [hw] at hg ho
      have hw0 := hpos _ _ hg
      obtain ⟨T, hT'⟩ := hT.name p w ho hw0
      have e := hv.symm.trans hT'
      simp only [Option.some.injEq, NodeE.fvar.injEq] at e
      refine .inl ⟨hin, ?_, ?_⟩
      · rw [e.1]; unfold farNum nameBase; exact decide_eq_false (by omega)
      · rw [hp]
        refine idxOf_first hg fun j hj hc => ?_
        have h5 := hpl _ _ (hnear j w hc (by omega)) hw0
        omega
    · refine .inr ⟨hin, ?_⟩
      by_cases hm : w ∈ vs
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
        have hin' := hlt i w hi
        rcases Nat.lt_or_ge (d + i) 65536 with h1 | h1
        · have ho := hnear i w hi h1
          have h5 := hpl _ _ ho (hpos i w hi)
          exact absurd ⟨by rw [h5]; exact h1, by rw [h5]; exact hT.node _ _ ho, by rw [h5]; omega, by rw [h5]; omega⟩ hin
        · obtain ⟨T, hT'⟩ := hfar i w hi h1
          have e := hv.symm.trans hT'
          simp only [Option.some.injEq, NodeE.fvar.injEq] at e
          left
          have := hbnd (by omega)
          rw [e.1]; unfold farNum; exact decide_eq_true (by omega)
      · right
        cases hx : vs.idxOf? w with
        | none => rfl
        | some i => exact absurd (ConLecheX86.F2.Prove.Walk.idx_mem hx).1 hm
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    have hjl := hlt j w hj
    have hn' : d + vs.length ≤ 65536 := hn
    obtain ⟨l, h1, h2⟩ := hlow (vs.length - 1) (by omega) (by omega)
    have hg : vs[vs.length - 1]? = some vs[vs.length - 1] := List.getElem?_eq_getElem (by omega)
    have ho := hnear _ _ hg (by omega)
    have h3 := hT.low _ _ ho (hpos _ _ hg)
    rw [h1] at h3
    have h4 := h2 j w hj (by omega)
    have e : l = (cw.getD (4 * (d + vs.length - 1) + 3) 0#32).toNat := by
      have := Option.some.inj h3
      rw [this]; unfold cwd
      rw [show d + (vs.length - 1) = d + vs.length - 1 by omega]
    rw [← e]; exact h4
  · have hn' : d < 65536 := hn
    obtain ⟨i, hi⟩ : ∃ i, i = min (d + vs.length) 65536 - d - 1 := ⟨_, rfl⟩
    have hg : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    have h1 := (List.getElem?_eq_some_iff.mp (hnear i _ hg (by omega))).1
    show min (d + vs.length) 65536 ≤ opened.length
    omega

end ConLecheX86.F2.Prove.Ctx
