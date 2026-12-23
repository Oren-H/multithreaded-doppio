import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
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
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The machine state at `callq ib_install`**, after the four moves: `rbp` and `rsi` the table pointer that
`ib_check_block` answered, `rdi` the SHAPE pointer, `r12` the overlay's constant count read from `S_OVL_N`. -/
def atInstall (s : MachineData) (ovlN : BitVec 64) : MachineData :=
  { s with
    regs :=
      { s.regs with
        rsi := s.regs.rax
        rdi := s.regs.rbx
        rbp := s.regs.rax
        r12 := ⟨ovlN⟩ } }

theorem tail4 (T : TierI) {CR : T.V.Env → BitVec 64 → CInfoH → Prop}
    {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat} {code : Program} {k : Nat}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (hk : XInfixAt code k)
    (hin : (installIC T CR FA nd).Meets 0 (Kraken.label! "ib_install"))
    (y : IArgs T InA) (ovlN : BitVec 64)
    (hrd536 : RdOK (s.regs.r14.toBitVec + 536#64) 8)
    (hpa : s.regs.rbx.toBitVec = y.a.pa) (hq : s.regs.rax.toBitVec = y.a.q)
    (hblk : (y.a.b.bb, y.a.b.bw) ∈ y.a.R)
    (hmem : (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P) ⊢
      IAt T y y.x y.φ y.rt (WRCells y.a.R ∗ inWr T y) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : ∀ t : MachineData, t.regs.rdi.toBitVec = y.a.pa → t.regs.rsi.toBitVec = y.a.q →
      InA.regs FA y.σ y.a t)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : ROAcc y.a.R ∧ y.a.b.acc ∧ RdOK y.a.q (8 * y.a.qws.length))
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (cs : List CInfoH) (s0 σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @blockConstantsF2 RState T.I y.a.p y.σ = .ok (cs, s0) →
      σ' = Nat.repeat (@IndCtx.bumpGen RState T.I) cs.length s0 →
      KRep T.V (EnvV.pushAll cs y.fe) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      (∃ recs : List (BitVec 64), recs.length = cs.length ∧
        ∀ j (h1 : j < recs.length) (h2 : j < cs.length), CR x'.env recs[j] cs[j]) →
      wpS ⸨prog|
        movq %r12, %rdi
        movq 536(%r14), %rsi
        subq %r12, %rsi
        movq %rax, %r12
        callq ib_block_reads
        testl %eax, %eax
        je cl_reject
        movq %rbx, %rdi
        movq %rbp, %rsi
        movq %r12, %rdx
        callq ib_install_prefix
        popq %r12
        popq %rbp
        popq %rbx
        ret⸩ Q E (afterCall (atInstall s ovlN) s')
        (SepProp.Satisfies (IAt T y x' φ' rt'
          (WRCells y.a.R ∗ (inWr T y ∗ inOutL σ' y.a cs (afterCall (atInstall s ovlN) s').noMem y.rt rt'))
          s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry (atInstall s ovlN) ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS ⸨prog|
      movq %rax, %rbp
      movq 536(%r14), %r12
      movq %rbx, %rdi
      movq %rbp, %rsi
      callq ib_install
      movq %r12, %rdi
      movq 536(%r14), %rsi
      subq %r12, %rsi
      movq %rax, %r12
      callq ib_block_reads
      testl %eax, %eax
      je cl_reject
      movq %rbx, %rdi
      movq %rbp, %rsi
      movq %r12, %rdx
      callq ib_install_prefix
      popq %r12
      popq %rbp
      popq %rbx
      ret⸩ Q E s (SepProp.Satisfies (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P)) := by
  xrun hk
  refine wpS_callInstall T (by xtgt) hin y hblk hmem h14 h15 (hregs _ ?_ ?_) hrep htop hlo hneed hroom
    hacc hracc hxacc harea hal hdf hret hend
  · first | exact hpa | simpa [callEntry, atInstall] using hpa
  · first | exact hq | simpa [callEntry, atInstall] using hq

end ConLecheX86.F2.Prove.F11.Blk
