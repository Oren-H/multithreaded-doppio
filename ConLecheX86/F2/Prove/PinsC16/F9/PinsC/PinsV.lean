import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.M6.PinsLink
import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.PinsC16.F9.PinsC.PinsV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1.Decl (DeclAcc)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16
open_if_ns ConLecheX86.Prove.F9.PinsC.C16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsI)

/-! ## The pin state inside the view -/

/-- `pn_variant`'s cells (`pnVariantC.pre` at `r14 = S`, `r15 = B`). -/
def PVCells (S B : BitVec 64) (x : F2.Prove.PinsC16.VarArgs) : SepProp :=
  ConLecheX86.Prove.Pins.PinWords S x.p x.ps ∗ (x.p ↦ᵣ ConLecheX86.Prove.Pins.bitsOf x.ps.buf) ∗
    (x.W ↦₆₄* x.recs) ∗ ((x.W + 2097152#64) ↦ₛ x.pb) ∗ WholeCells2 B S x.w ∗
    ConLecheX86.Prove.PinsC16.DumpCellsV S x.W x.g

theorem pvCells_preE (x : F2.Prove.PinsC16.VarArgs) (t : MachineData) :
    F2.Prove.PinsC16.pnVariantEC.pre x t = PVCells t.regs.r14.toBitVec t.regs.r15.toBitVec x := rfl

/-- `pn_variant`'s pure arguments besides `rdi` (`pnVariantC.args` without its first conjunct). -/
def PVOK (x : F2.Prove.PinsC16.VarArgs) : Prop :=
  F2.Prove.Pins.StoreOK x.st x.w x.anonH x.lzH ∧ ConLecheX86.Prove.Pins.PinOK x.p x.ps x.recs ∧
    x.pb.length = 4194304 ∧ x.W.toNat + 8388608 < 2 ^ 64 ∧ ConLecheX86.Prove.PinsC16.DumpOK x.g ∧
    F2.Prove.PinsC16.StoreEnvOK x.st x.w (ConLecheX86.Prove.PinsC16.envOf x.W x.g)

/-- `pn_variant`'s access facts (`pnVariantC.acc`). -/
def PVAcc (S B : BitVec 64) (x : F2.Prove.PinsC16.VarArgs) : Prop :=
  RdOK x.p x.ps.buf.size ∧ WrOK x.W (8 * 2048) ∧ WrOK (x.W + 2097152#64) 4194304 ∧ WholeAcc2 B S x.w ∧
    ConLecheX86.Prove.PinsC16.DumpAcc S x.W x.g

/-- The ghost after a return of `pn_variant`. -/
def pvAfter (x : F2.Prove.PinsC16.VarArgs) (st' : Store) (w' : WholeImg2) (ps' : Pins.PinSt)
    (recs' : List (BitVec 64)) (pb' : List (BitVec 8)) (g' : ConLecheX86.Prove.PinsC16.DumpG) :
    F2.Prove.PinsC16.VarArgs :=
  { x with st := st', w := w', ps := ps', recs := recs', pb := pb', g := g' }

/-! ## `dm_tp_check` -/

/-! ## `dm_cert_check` -/

end ConLecheX86.F2.Prove.F9.PinsC.C16
