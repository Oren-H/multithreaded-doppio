import ConLecheX86.Prove.Env.InstallBlock
import ConLecheX86.Prove.Env.BlockLit
import ConLecheX86.Prove.Env.BlockRep
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg StoreImgOK StoreCells StoreAcc HotCells)
open ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)

namespace ConLecheX86.Prove.Env.InstallBlock

/-- The ghost values of a call at the view. -/
structure VArgs where
  st : Store
  E : EnvT
  wk : Wk
  img : StoreImg
  e : EnvImg
  L : List CInfoH
  j0 : Nat
  hs : List (BitVec 32)
  lr : BitVec 64

namespace VArgs
/-- The block's CREC offsets. -/
def offs (y : VArgs) : List Nat := chainOffs y.e.ews y.j0 y.L.length
/-- The store after the installs (M4a's `installH` folded). -/
def st' (y : VArgs) : Store := (instAll y.wk y.L (y.st, y.E)).1
/-- The table after the installs and the block's tables (M4b's `indArmH`). -/
def E' (y : VArgs) : EnvT := envAfter y.wk y.st y.E y.L (blockTabs y.e.ews y.offs y.L)
/-- The store image with the block's name words written. -/
def img' (y : VArgs) : StoreImg := { y.img with ws := nwFold y.e.ews y.img.ws y.offs }
/-- The ENV image with the block's ghost offsets. -/
def e' (y : VArgs) : EnvImg := { y.e with off := y.e.off ++ y.offs }
/-- The word at `S + 704` after the block. -/
def lr' (y : VArgs) : BitVec 64 := (foldM y.e.ews y.hs y.img.ws y.lr y.offs).2
end VArgs

variable [XHost]

/-- The machine contract's ghost values for a view call. -/
def VArgs.mx (y : VArgs) : Args := ⟨y.img.ws, y.hs, y.lr, y.e.eb, y.e.ews, y.j0, y.L.length⟩

end ConLecheX86.Prove.Env.InstallBlock
