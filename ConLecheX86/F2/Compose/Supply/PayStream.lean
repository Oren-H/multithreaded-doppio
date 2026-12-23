import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.PayRo
import ConLecheX86.F2.Compose.Supply.StreamWF2

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.PayStream

theorem streamOKC16 (h64 : System.Platform.numBits = 64) (room : ConLecheX86.Model.Parse.Room) :
    ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK room := by
  intro st p p' b hwf hb hs hstream
  obtain ⟨h1, h2, h3, h4⟩ :=
    ConLecheX86.F2.Compose.Supply.StreamWF2.streamOK_closed h64 room st p p' b hwf hb hs hstream
  exact ⟨h1, h2, h3, h4⟩

theorem streamOKAll : ConLecheX86.F2.Compose.Supply.PayRo.StreamOKAll :=
  fun h64 room => streamOKC16 h64 room

theorem pay_hstream_closed (h64 : System.Platform.numBits = 64) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      ConLecheX86.F2.Prove.F10.FrMainC16.StreamOK (fun _ _ => true) :=
  ConLecheX86.F2.Compose.Supply.PayRo.pay_hstream streamOKAll h64

end ConLecheX86.F2.Compose.Supply.PayStream
