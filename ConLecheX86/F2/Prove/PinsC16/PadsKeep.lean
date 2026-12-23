import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.F2.Store.Whole2

open Kraken.X64

namespace ConLecheX86.F2.Prove.PinsC16.Pads

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

/-- **A grown image of the same store keeps the pads**: the units below the top are unchanged (`Grow2.old`, the
image's top is the store's). -/
theorem grow {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hg : Grow2 img img') :
    PadsOK2 st img.us → PadsOK2 st img'.us :=
  fun hz => hz.frame rfl (fun u hu => hg.old u (hok.top ▸ hu))

/-- `grow` at the whole image (`WGrow2` is `Grow2` of the store's image). -/
theorem wgrow {st : Store} {w w' : WholeImg2} (hok : WholeOK2 st w) (hg : WGrow2 w w') :
    PadsOK2 st w.img.us → PadsOK2 st w'.img.us :=
  grow hok.img hg

end ConLecheX86.F2.Prove.PinsC16.Pads
