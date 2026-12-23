import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.Compose.Bridge.WTg

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Bridge

variable [XHost]

def genPartG (i0 : StoreTImg) : ConLecheX86.F2.Compose.Bridge.B11.GenPart (wTg i0) where
  gen i := i.gen
  fr S i := BvarCells S i.bv
  cells S i := ConLecheX86.F2.Compose.Bridge.B11.genPartT.cells S i
  ok h := ConLecheX86.F2.Compose.Bridge.B11.genPartT.ok h.1
  acc {S _} h := ConLecheX86.F2.Compose.Bridge.B11.genPartT.acc (S := S) h
  upd i g := { i with gen := g }
  upd_cells S i g := ConLecheX86.F2.Compose.Bridge.B11.genPartT.upd_cells S i g
  made hok hso hv hint hso' hgo hpo hgr hgb hgl hpz :=
    ⟨ConLecheX86.F2.Compose.Bridge.B11.genPartT.made hok.1 hso hv hint hso' hgo hpo hgr hgb hgl hpz, hok.2.1,
      hgb.trans hok.2.2.1, hgl.trans hok.2.2.2⟩
  upd_acc {S _ _} h hgb hgl := ConLecheX86.F2.Compose.Bridge.B11.genPartT.upd_acc (S := S) h hgb hgl

end ConLecheX86.F2.Compose.Bridge
