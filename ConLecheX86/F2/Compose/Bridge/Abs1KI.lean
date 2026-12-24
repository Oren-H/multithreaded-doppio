import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.Prove.Walk.AbsModel
import ConLecheX86.M3a.RedLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.Abs1KI
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

theorem decode_of_regs0 {V : ConLecheX86.F2.Prove.F7.KView} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V}
    {σ : RState} {a : HD} {t : MachineData}
    (hr : HD.regs0 σ a t) (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ) : (σ.store.decodeE a.i).isSome :=
  ConLecheX86.Prove.F7.IotaB.Mdl.decodeE_isSome_of_live hrep.1.wf hr.2.2.2

end ConLecheX86.F2.Compose.Bridge.Abs1KI
