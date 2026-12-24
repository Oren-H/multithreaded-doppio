import ConLecheX86.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.Prove.F11.Blk.CrecREntry
import ConLecheX86.Prove.F11.Blk.CrecRLps
import ConLecheX86.Prove.F11.Blk.CrecRInd
import ConLecheX86.Prove.F11.Blk.CrecSrcDesc

open Kraken.X64

namespace ConLecheX86.Prove.F11.Blk

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Std Std.ExtHashMap
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvRep EnvCells EnvAcc EnvGeom CRecOK AgreeBelow)
open ConLecheX86.Prove.F11.Nest (EnvPfxKeep)

section Keep

variable [XHost]

theorem envPfxKeep_recGrow {e : EnvImg} {ws' : List (BitVec 64)} {sz : Nat} (hag : AgreeBelow e.rws ws' e.rt) :
    EnvPfxKeep e { e with rws := ws', rt := e.rt + sz } :=
  G2.envPfxKeep_of_append rfl (Nat.le_refl _) (fun _ _ => rfl) rfl (Nat.le_add_right _ _) hag

end Keep

end ConLecheX86.Prove.F11.Blk
