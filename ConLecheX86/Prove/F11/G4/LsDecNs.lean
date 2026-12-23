import ConLecheX86.Prove.F11.G4.Calls
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Drv.TailModel
import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.M4b.BlockShape
import ConLecheX86.M4a.Env

open Kraken.X64

namespace ConLecheX86.Prove.F11.G4.LsDecNs

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

/-- Live names decode as a list (`Drv.CheckBlockTail.tail_decNs_of_liveNm`'s proof, here without its section's
`[XHost]`, which it does not use). -/
theorem decNs_of_liveNm {st : Store} :
    ∀ {hs : List Handle}, (∀ n ∈ hs, Leaf.LiveNm st n) → (st.decNs hs).isSome
  | [], _ => by simp [Store.decNs]
  | a :: as, h => by
    have h1 : (st.decodeN a).isSome := h a (by simp)
    have h2 : (st.decNs as).isSome := decNs_of_liveNm (fun n hn => h n (by simp [hn]))
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨As, hAs⟩ := Option.isSome_iff_exists.1 h2
    simp only [Store.decNs] at hAs
    simp [Store.decNs, List.mapM_cons, hA, hAs]

theorem decNs_lps_of_cvLiveN {st : Store} {cv : CValH} (h : G2.CVLiveN st cv) :
    (st.decNs cv.lps).isSome :=
  decNs_of_liveNm h.2.2

theorem decNs_lps_ext {st st' : Store} {cv : CValH} (h : G2.CVLiveN st cv) (hx : st.Ext st') :
    (st'.decNs cv.lps).isSome :=
  decNs_isSome_ext hx (decNs_lps_of_cvLiveN h)

/-- **The call-site form**: the `i`-th record of `recs`, live at `st`, has decoding level parameters at every
extension `st'`. In `RecTysOkLoop` it is `decNs_rec_lps hlive hlt hext2'`. -/
theorem decNs_rec_lps {st st' : Store} {recs : List RecShape} {i : Nat}
    (hlive : ∀ rc ∈ recs, G2.CVLiveN st rc.cvR) (hlt : i < recs.length) (hx : st.Ext st') :
    (st'.decNs (recs[i]).cvR.lps).isSome :=
  decNs_lps_ext (hlive _ (List.getElem_mem hlt)) hx

/-- `decCV` from its three parts. -/
theorem decCV_some {st : Store} {cv : CValH} (hn : (st.decodeN cv.name).isSome)
    (hl : (st.decNs cv.lps).isSome) (he : (st.decodeE cv.type).isSome) :
    ∃ v, st.decCV cv = some v := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨Ls, hLs⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp he
  exact ⟨⟨N, Ls, E⟩, by simp [Store.decCV, hN, hLs, hE]⟩

/-- **`CvA.ok`'s decode conjunct at a `lit_shape_ok` call**, from `LsA.regs` and the store's well-formedness. -/
theorem decCV_of_lsA {σ : RState} {x : G4.LsA} {t : MachineData} (hr : G4.LsA.regs σ x t)
    (hwf : σ.store.WF) : ∃ v, σ.store.decCV ⟨x.n, x.lps, x.ty⟩ = some v := by
  obtain ⟨-, -, -, hn, hty, hl⟩ := hr
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (show (σ.store.viewE? x.ty).isSome = true from hty)
  exact decCV_some hn hl (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)

end ConLecheX86.Prove.F11.G4.LsDecNs
