import ConLecheX86.Prove.F9.FoldFLink
import ConLecheX86.Hand.Own.Claim

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Decl.Cap16Fold

namespace ConLecheX86.Hand.Own.FoldOwn

section FoldF

variable {I : Iface} {V : Views I.P} {Lv : I.P.St → I.G → I.P.Rec → Prop}
  {Fl : I.P.St → I.G → I.P.St → I.G → Prop}

/-- **The accept from the tier state, with the own claim** (`acceptT_of_links` with two premises added): the front's own
fact for `(σ, rs)` (`hown`: con-leche parses the prelude bytes `preB` into `r1` and `b` into `r`, and the records decode
at `σ` to the prepared list), and the tier state's pins `pinsOfBuf pb` (`hpins`). Then the plain checking function
accepts `b` at the prelude parsed from `preB` and at the pins `pinsOfBuf pb`. -/
theorem acceptT_of_links_own (L : Links I.P V) (hLs : LvStep I Lv) (hF : FlushKeep I V Lv Fl)
    {preB b pb : ByteArray} {σ σt : I.P.St} {rs : List I.P.Rec} {g0 : I.G} {σn : I.P.St} {gn : I.G}
    (hfront : I.P.front b pb = .ok (σ, rs))
    (hown : ∃ (r1 r : Frontend.ParseResultD),
      Frontend.parseChunks [preB] = .ok r1 ∧ Frontend.parseChunks [b] = .ok r ∧
        rs.map (V.declOf σ) = (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList)
    (hpins : V.pinsOf σt = ConLecheX86.Model.Pins.pinsOfBuf pb)
    (hT : V.Inv σ → (∀ x ∈ rs, V.RecOk σ x) →
      V.Inv σt ∧ V.envOf σt = V.envOf σ ∧
        ∀ x ∈ rs, Lv σt g0 x ∧ V.RecOk σt x ∧ V.declOf σt x = V.declOf σ x)
    (hfold : FoldF I Fl σt g0 rs σn gn) : ConLecheX86.Hand.Own.Claim.AccOwnB preB b pb := by
  intro hs
  obtain ⟨hI, henv, hrs, -⟩ := L.front hfront
  obtain ⟨r1, r, hpre, hparse, hprep⟩ := hown
  obtain ⟨hIt, henvt, hrst⟩ := hT hI hrs
  obtain ⟨hrun, -, -, -⟩ := foldF_link L hLs hF hfold hIt (by rw [hpins]; exact hs) (R := rs)
    (fun y hy => ⟨(hrst y hy).1, (hrst y hy).2.1⟩) (fun x hx => hx)
  have hmap : rs.map (V.declOf σt) = rs.map (V.declOf σ) :=
    List.map_congr_left fun y hy => (hrst y hy).2.2
  rw [hmap, hprep, henvt, henv, hpins] at hrun
  exact ⟨r1, r, _, hpre, hparse, PureRun.checkDeclsPure hrun⟩

end FoldF

section Fold

variable {P : Parts} {V : Views P}

end Fold

end ConLecheX86.Hand.Own.FoldOwn
