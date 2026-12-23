import ConLecheX86.F2.Prove.F11.Blk.IndAsmIface
import ConLecheX86.F2.Prove.F11.Blk.InstallIBCallCM202
import ConLecheX86.F2.Prove.F11.Blk.InstallIBOvlB1
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F11.Blk.IndAsmIface
import ConLecheX86.Prove.F11.Blk.InstallIBCallCM202
import ConLecheX86.Prove.F11.Blk.InstallIBOvlB1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Blk.IIns.Asm
open_if_ns ConLecheX86.Prove.F11.Blk.IIns.Asm
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem crecPiece : CrecPiece (W := W) (K := K) (I := I) (hI := hI) (hN := hN) :=
  fun htgt hc y hmem h14 h15 hrdi hrsi hcc hlive hlen h0 hfl h1lo h1hi h2 h3 hnp hni h4 h5
    hrep htop hlo hneed hroom hA hacc hracc hxacc harea hal hdf hret hend =>
  Part202.wpS_crec_call_ind htgt hc y hmem h14 h15 hrdi hrsi hcc hlive hlen h0 hfl h1lo h1hi h2 h3 hnp hni
    h4 h5 hrep htop hlo hneed hroom hA hacc hracc hxacc harea hal hdf hret hend

theorem ovlPiece : OvlPiece (W := W) (K := K) (I := I) (hI := hI) (hN := hN) :=
  IIns.ovl_push_call_b1 (W := W) (K := K) (I := I) (hI := hI) (hN := hN)

end ConLecheX86.F2.Prove.F11.Blk.IIns.Asm
