import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Compose.Bridge.DeclLiveT

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Compose.Bridge

def dwT (V : Tables2) : Tables2 where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ DeclWordOK2 st img.us
  acc := V.acc
  noro := V.noro

def dlT (V : Tables2) : Tables2 where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ ConLecheX86.Prove.Pins.DeclLive st
  acc := V.acc
  noro := V.noro

end ConLecheX86.F2.Compose.Bridge
