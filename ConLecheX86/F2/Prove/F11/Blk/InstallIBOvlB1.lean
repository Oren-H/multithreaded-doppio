import ConLecheX86.F2.Prove.F11.Blk.IndAsmIface
import ConLecheX86.Prove.F11.Blk.CapsLive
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
import ConLecheX86.Prove.F11.Blk.InstallIBOvlB1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk
open ConLecheX86.F2.Prove.F11.Blk.IIns.Asm

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem ovl_push_call_b1 : OvlPiece (W := W) (K := K) (I := I) (hI := hI) (hN := hN) := by
  intro rest Q E s P F nd hOP y hrax hmem h14 h15 hnode hPush hCR hrep htop hlo hneed hroom
    hacc hracc harea hal hdf hret hend
  simp only [ConLecheX86.Prove.F11.Blk.IIns.Asm.ovlP, List.cons_append, List.nil_append]
  xstep 1
  refine wpS_callIW (envTier W K I hI hN) (F := F) (by xtgt) hOP y
    ?hmem ?h14 ?h15 ?hregs hrep htop hlo ?hneed hroom hCR hacc hracc ?hxacc ?harea ?hal ?hdf
    ?hret ?hend
  case hmem =>
    refine SepProp.entails_trans hmem ?_
    simp only [IAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, hnode, hPush⟩
    first
      | exact hrax
      | simpa using hrax
      | (show s.regs.rax.toBitVec = y.a.r; exact hrax)
  case hneed => exact hneed
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    repeat (first
      | exact hend ra' a' s' hg' hm'
      | replace hm' := ConLecheX86.Prove.F11.Blk.IIns.ovlb1_any_absorb hm')
  case hret =>
    intro s' v σ' x' φ' rt' hM _ hrep' hgeo' hka' hext' hφ' hext'_pk hrt' hroom'
    obtain rfl : σ' = @IndCtx.bumpGen RState (envTier W K I hI hN).I y.σ := ConLecheX86.Prove.F11.Blk.IIns.ovlb1_bump_ok hM
    simp only [IAt]
    refine ConLecheX86.Prove.F11.Blk.IIns.ovlb1_wpS_pure_r4 (fun hrte => ?_)
    first
      | exact hret s' x' φ' rt' hrep' hgeo' hka' hφ' hext'_pk hrt' hroom' hrte
      | exact hret s' x' φ' rt' hrep' hgeo' hka' hext' hφ' hrt' hroom' hrte
      | exact hret s' _ x' φ' rt' hrep' hgeo' hka' hext' hφ' hrt' hroom' hrte

end ConLecheX86.F2.Prove.F11.Blk.IIns
