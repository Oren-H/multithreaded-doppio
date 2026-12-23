import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4b.BlockTail
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DgenSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11.G4T.MinorSlot (slotKind slotM slotA slotB SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Lists and level-parameter lists in the chunks -/

/-! ## The SHAPE (rows SH_*, MS_*, CS_*, RS_*), in the chunks -/

/-! ## The classes (TMAJ, NFS) and the RD (rows TMAJ_*, NFS_*, RD_*, CSL_*), in the chunks -/

/-! ## The OUT (rows OUT_*, OE_*), in the chunks -/

/-! ## Owned chunks: the records made in the room -/

/-! ## The contract -/

variable [XHost]

variable (T : TierI)

/-- **The model of `ib_gen_rec_check`**: M4b's `genRecCheck` at the tier's context. -/
noncomputable def genModel (x : ConLecheX86.Prove.F11.Dgen.GenA) (fe : EnvV) : RM ConLecheX86.Prove.F11.Dgen.GenV :=
  @genRecCheckF2 RState T.I x.mode fe x.p x.nested x.params x.tbl x.rd x.ms x.block

noncomputable def genRecC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.Dgen.GenA) :=
  ibEC T (ConLecheX86.Prove.F11.Dgen.genSig nd) (genModel T) (fun a => L.img a.x.env = a.a.E) (fun _ _ _ _ => True)

end ConLecheX86.F2.Prove.F11.Dgen
