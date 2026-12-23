import ConLecheX86.F2.Prove.F11.Blk.InstallIBCallCM202
import ConLecheX86.F2.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.Prove.F11.StreamRO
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
import ConLecheX86.Prove.F11.Blk.BandHmemC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk.Part202
open_if_ns ConLecheX86.F2.Prove.F11.Blk.Part202

set_option linter.unusedSectionVars false

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

theorem band_hmemc {nc : Nat} {y : IArgs (envTier W K I hI hN) CmA}
    {x : KImg (envTier W K I hI hN).V} {φ : Nat} {rt rsp hp ep m1 wb : BitVec 64}
    {hdr en aw cw rws : List (BitVec 64)} {wrs : WR}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} {Q1 Q2 Q3 Q4 Q5 F : SepProp}
    (hdw : y.a.dw = [w0, w1, w2, w3, w4, w5, w6, w7])
    (hW : y.a.W = wrs ++ [(m1, aw)] ++ [(m1 + BitVec.ofNat 64 (8 * aw.length), cw)])
    (hinH : InRO y.a.R hp hdr) (hinE : InRO y.a.R ep en)
    (hwrl : WRLay wb wrs rws) :
    ((hp ↦₆₄ᵣ* hdr) ∗ (ep ↦₆₄ᵣ* en) ∗ Q1 ∗
       ((y.a.D + 8#64) ↦₆₄ w1) ∗ ((y.a.D + 16#64) ↦₆₄ w2) ∗ ((y.a.D + 48#64) ↦₆₄ w6) ∗
       KCells (envTier W K I hI hN).V y.S y.B x ∗ KnotWords y.S y.lim φ false ∗
         IbRoom y.S y.rb rt y.rl ∗
       (ROCells y.a.R ∗ (y.a.D ↦₆₄ w0) ∗
          (((y.a.D + 24#64) ↦₆₄ w3) ∗ ((y.a.D + 32#64) ↦₆₄ w4) ∗
           ((y.a.D + 40#64) ↦₆₄ w5) ∗ ((y.a.D + 56#64) ↦₆₄ w7)) ∗
          (m1 ↦₆₄* aw) ∗ ((m1 + BitVec.ofNat 64 (8 * aw.length)) ↦₆₄* cw)) ∗
       memRegion y.lo (rsp.toNat - y.lo.toNat) ∗
       (Q2 ∗ Q3 ∗ y.a.b.cells ∗ ((Q4 ∗ Q5) ∗ (wb ↦₆₄* rws)) ∗ F))
      ⊢ IAt (envTier W K I hI hN) y x φ rt ((cmSig DescAtG nc).xcells y.a) rsp
          (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5 ∗ F) := by
  simp only [IAt, cmSig, hdw, hW]
  rw [ConLecheX86.Prove.F11.Blk.Part202.desc8_cells, ConLecheX86.Prove.F11.Blk.Part202.wrCells_append, ConLecheX86.Prove.F11.Blk.Part202.wrCells_append, ConLecheX86.Prove.F11.Blk.IIns.wrCells_one, ConLecheX86.Prove.F11.Blk.IIns.wrCells_one,
    ← ConLecheX86.Prove.F11.Blk.IIns.wrLay_cells wrs wb rws hwrl]
  first
    | (conv => rhs; rw [← ConLecheX86.Prove.F11.Blk.IIns.ro_eqB hinH, ← ConLecheX86.Prove.F11.Blk.IIns.ro_eqB hinE])
    | (conv => rhs; rw [← ConLecheX86.Prove.F11.Blk.IIns.ro_eqB hinE, ← ConLecheX86.Prove.F11.Blk.IIns.ro_eqB hinH])
  first
    | xent
    | (simp only [SepProp.sepConj_assoc, SepProp.sepConj_comm, SepProp.sepConj_left_comm]
       exact SepProp.entails_refl _)
