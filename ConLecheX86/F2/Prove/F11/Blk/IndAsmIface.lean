import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.F2.Prove.F11.Blk.InstallIBCallCM
import ConLecheX86.Prove.F11.Blk.IndBand
import ConLecheX86.F2.Prove.F11.Blk.InstallIBIndBE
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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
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

def CrecPiece : Prop :=
  ∀ {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nd : Nat}
    {cv : CValH} {caps : IndCapsH},
    (∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec) →
    (cm0 W K I hI hN DescAtG nd).Meets 0 f →
    ∀ y : IArgs (envTier W K I hI hN) CmA,
    (P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt
      ((cmSig DescAtG nd).xcells y.a) s.regs.rsp.toBitVec F) →
    s.regs.r14.toBitVec = y.S → s.regs.r15.toBitVec = y.B →
    ((callEntry s 0).noMem.regs.rdi.toBitVec.setWidth 32).toNat = 0 →
    (callEntry s 0).noMem.regs.rsi.toBitVec = y.a.D →
    y.a.c = .indInfo cv caps →
    CInfoLive y.σ.store y.a.c →
    y.a.dw.length = 8 →
    y.a.dw.getD 0 0#64 = G2.capsW0 caps → caps.flags = none →
    (lo32 y.a.dw 1).toNat = cv.name → (hi32 y.a.dw 1).toNat = cv.type →
    ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 2 0#64) cv.lps →
    y.a.dw.getD 3 0#64 = G2.capsW3 caps →
    caps.nparams < 2 ^ 32 → caps.nIdx < 2 ^ 32 →
    ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 4 0#64) caps.all →
    ListIn y.a.b y.a.R y.a.W (y.a.dw.getD 5 0#64) caps.ctors →
    KRep (envTier W K I hI hN).V y.fe y.x y.σ → y.φ ≤ fuelTop →
    y.lo.toNat + cStackSlack ≤ y.lim.toNat →
    y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat →
    IbRoomOK y.rb y.rt y.rl →
    Area0Facts y.x.env y.a.b →
    KAcc (envTier W K I hI hN).V y.S y.B y.x → IbRoomAcc y.S y.rt y.rl →
    (RdOK y.a.D (8 * y.a.dw.length) ∧ y.a.b.acc ∧ ROAcc y.a.R ∧ WRAcc y.a.W) →
    StackArea y.lo (s.regs.rsp.toBitVec - 8#64) →
    s.regs.rsp.toBitVec.toNat % 16 = 0 → s.df = false →
    (∀ (s' : MachineData) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64),
      KRep (envTier W K I hI hN).V y.fe x' y.σ → IGeom (envTier W K I hI hN) y.x x' →
      KAcc (envTier W K I hI hN).V y.S y.B x' →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store y.σ.store y.x.img x'.img →
      y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      CR0 x'.env (afterCall s s').noMem.regs.rax.toBitVec y.a.c →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt (envTier W K I hI hN) y x' φ' rt'
          ((cmSig DescAtG nd).xcells y.a ∗
            (cmSig DescAtG nd).out y.a () (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F))) →
    (∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') →
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P)

def OvlPiece : Prop :=
  ∀ {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {nd : Nat},
    (ovlPushICN (envTier W K I hI hN) CR0 nd).Meets 0 (Kraken.Labels.label! "ovl_push") →
    ∀ y : IArgs (envTier W K I hI hN) OvA,
    s.regs.rax.toBitVec = y.a.r →
    (P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt SepProp.emp s.regs.rsp.toBitVec F) →
    s.regs.r14.toBitVec = y.S → s.regs.r15.toBitVec = y.B →
    (∃ v, y.σ.store.node? y.a.c.cv.name = some (.n v)) →
    PushOK y.σ.store y.a.c →
    CR0 y.x.env y.a.r y.a.c →
    KRep (envTier W K I hI hN).V y.fe y.x y.σ → y.φ ≤ fuelTop →
    y.lo.toNat + cStackSlack ≤ y.lim.toNat →
    y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat →
    IbRoomOK y.rb y.rt y.rl →
    KAcc (envTier W K I hI hN).V y.S y.B y.x → IbRoomAcc y.S y.rt y.rl →
    StackArea y.lo (s.regs.rsp.toBitVec - 8#64) →
    s.regs.rsp.toBitVec.toNat % 16 = 0 → s.df = false →
    (∀ (s' : MachineData) (x' : KImg (envTier W K I hI hN).V) (φ' : Nat) (rt' : BitVec 64),
      KRep (envTier W K I hI hN).V (y.fe.pushOvl y.a.c) x' (@IndCtx.bumpGen RState (envTier W K I hI hN).I y.σ) →
      IGeom (envTier W K I hI hN) y.x x' →
      KAcc (envTier W K I hI hN).V y.S y.B x' →
      φ' ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store (@IndCtx.bumpGen RState (envTier W K I hI hN).I y.σ).store y.x.img x'.img →
      y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl → rt' = y.rt →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt (envTier W K I hI hN) y x' φ' rt' SepProp.emp
          s.regs.rsp.toBitVec F))) →
    (∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') →
    wpS (ConLecheX86.Prove.F11.Blk.IIns.Asm.ovlP ++ rest) Q E s (SepProp.Satisfies P)

end ConLecheX86.F2.Prove.F11.Blk.IIns.Asm
