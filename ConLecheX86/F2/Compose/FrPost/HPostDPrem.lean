import ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5
import ConLecheX86.F2.Prove.F10.HoistRoomC16
import ConLecheX86.F2.Compose.FrPost.PostJ

open Kraken.X64

namespace ConLecheX86.F2.Compose.FrPost.HPostDPrem

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5)

variable [XHost]

/-- **`hpa`**: the pin-buffer base the post holds, the address of `pn_data__bytes`, is the call's own, by the
call's `PinsAt`. -/
theorem hpa_D (a : CallArgs) (h : ConLecheX86.Hand.Own.PinCells.PinsAt a) :
    ConLecheX86.Hand.Own.Weak.pnA = a.pins :=
  h.1.symm

/-- **`hpl`**: the pin-buffer length word the post holds, the number stored at `pn_data__len`, is the call's own
size, by the call's `PinsAt`. -/
theorem hpl_D (a : CallArgs) (h : ConLecheX86.Hand.Own.PinCells.PinsAt a) :
    BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen = BitVec.ofNat 64 a.pb.size :=
  congrArg (BitVec.ofNat 64) h.2.symm

/-- **`hlit` at route D**: the literal word at the return is zero. The keep conjunct of the post (the
seventeenth, `LKeepC` at the line family), middle component `g.wi.lit = x.wi.lit`; at `x := xgJ5 a` the entry
image's word is `0#64` by `rfl`. -/
theorem hlit_D {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {a : CallArgs}
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).lit = 0#64 :=
  (hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.2.1.trans rfl

/-- **The explicit stack's bounds at route D**: the top and the limit at the return are the map's. The keep conjunct of the
post, its last two components; at `x := xgJ5 a` the entry image's bounds are the map's by `rfl`. -/
theorem hxs_D {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {a : CallArgs}
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xB = ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk ∧
      (g.wi : ConLecheX86.Prove.F1.PgView.LImg).xlim =
        ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk) := by
  have hk := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hk.2.2.2.1.trans rfl, hk.2.2.2.2.trans rfl⟩

/-- **`hsb` at route D**: STRBUF's byte list is as long as the map says. The tenth conjunct of
`postFactsJ`, second component, `LOKc`'s `sbuf` field. -/
theorem hsb_D {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)} {a : CallArgs}
    (g : ConLecheX86.F2.Prove.F10.FrMainC16.Out
      (ConLecheX86.F2.Compose.Bridge.FrontTM.frontT (mapOf a))
      (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf)
      ConLecheX86.F2.Prove.F10.HoistRoom.hoistV)
    (hg : ConLecheX86.F2.Compose.FrPost.PostJ.postFactsJ room preB (xgJ5 a) g (Wof a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) :
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).sbuf.length = (mapOf a).cStrbuf :=
  (hg.2.2.2.2.2.2.2.2.2.1).2.sbuf

end ConLecheX86.F2.Compose.FrPost.HPostDPrem
