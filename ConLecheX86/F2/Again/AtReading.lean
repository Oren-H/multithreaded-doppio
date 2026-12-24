import ConLecheX86.F2.Again.UnresolveC
import ConLecheX86.F2.Compose.FrPost.FrontMarked
import ConLecheX86.F2.Compose.HostT
import ConLecheX86.F2.Compose.PinsF2M
import ConLecheX86.F2.Store.TiledEnd2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Compose.HostT2

/-- The image of the whole view in the junction's layout. -/
noncomputable def viewImg [XHost] (a : CallArgs) (g : (MMi a).I.G) : ConLecheX86.F2.Prove.View.WholeImg := @ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w _ _ (OutAt a) g

end ConLecheX86.F2.Compose.HostT2

namespace ConLecheX86.F2.Again

open ConLecheX86.F2.Compose.HostT2 (viewImg)

structure AtReading (st : Store) (us : List (BitVec 32)) : Prop where
  marks : ConLecheX86.F2.Compose.FrPost.FrontMarked.FrontMarks st
  halves : HalvesZero st us
  tiled : TiledTo2 st us st.top

variable [XHost]

/-- The store behind the reading. -/
noncomputable def storeAt (a : CallArgs) (q : FrontGhost (MMi a).I) : Store :=
  (show ConLecheX86.F2.Prove.F9.IfaceWhole.St _ from q.σ0).rs.store

/-- Its image. -/
noncomputable def imgAt (a : CallArgs) (q : FrontGhost (MMi a).I) : StoreImg2 := (viewImg a q.g0).img

/-- Its general table. -/
noncomputable def genAt (a : CallArgs) (q : FrontGhost (MMi a).I) : GenImg := (viewImg a q.g0).tv.gen

/-- `AtReading` of a witness of the front's output. -/
def AtReadingQ (a : CallArgs) (q : FrontGhost (MMi a).I) : Prop := AtReading (storeAt a q) (imgAt a q).us

end ConLecheX86.F2.Again
