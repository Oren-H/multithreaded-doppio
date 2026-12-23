import ConLecheX86.F2.Prove.F1.RenumLines
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Compose.FrPost.FrontModel
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.M4a.Real
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M1.LinkIntern
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.Prove.F10.FrMainC
import ConLecheX86.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F1.Lines

open Kraken.X64

open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Parse
open ConLecheX86.Prove.F1.Lines

namespace ConLecheX86.F2.Compose.FrPost.PartInl
open_if_ns ConLecheX86.Compose.FrPost.PartInl
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

open ConLecheX86.F2.Prove.F9.IfaceWhole (St CW)

variable {L2 : ConLecheX86.Model.Lim2}
/-- **The conjunct from `WKOK`** (the general citation). `σ.rs.store` is the store the well-known names were
read in, and `σ.inl` is that store's anonymous-name and zero-level handles; then the two inline handles decode,
which is `InlineOK`. -/
theorem inl_of_wkok {σ : St L2} {st : Store} {wk : WK}
    (hst : σ.rs.store = st) (hinl : σ.inl = (wk.nAnon, wk.lZero))
    (hw : ConLecheX86.Link.WKOK st wk) :
    ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2 := by
  rw [hst, hinl]
  exact hw.inline

theorem wkok_entry {room : Room} {cap : Nat} {preB b : ByteArray} {o : BiOut} {rN : BiSt}
    {p0 p1 p2 p3 : PState}
    (hcap1 : 2 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    (ho : biInitTF2 (Store.empty2 cap) = some (o, rN.st))
    (h0 : startMF2 rN.st = .ok p0) (h1 : ConLecheX86.F2.Prove.F1.Lines.streamM room p0 (splitLines preB.data.toList) = .ok p1)
    (h2 : startMF2 p1.st = .ok p2) (h3 : ConLecheX86.F2.Prove.F10.FrMainC16.InputM room p2 (splitLines b.data.toList) p3)
    (hpre : preB.size < USize.size) (hb : b.size < USize.size) :
    ConLecheX86.Link.WKOK p3.st o.wk := by
  have hwf0 := ConLecheX86.Link.empty2_WF hcap1 hcap2
  obtain ⟨hwf1, -, hW1, -⟩ := ConLecheX86.Link.biInitT_specF2 hwf0 ho
  obtain ⟨hwf2, hx2, -⟩ :=
    ConLecheX86.Link.Parse.parseStream_linkF2 rdSpec_sound hwf1 (parseStream_of_stream hpre h0 h1)
  obtain ⟨m', h3'⟩ := h3
  obtain ⟨-, hx3, -⟩ := ConLecheX86.F2.Prove.F1.RenumLines.parse_link_of_streamR hwf2 hb h2 h3'
  exact ConLecheX86.Link.WKOK.ext (hx2.trans hx3) hW1

end ConLecheX86.F2.Compose.FrPost.PartInl
