import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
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

/-- **The machine state at `callq ib_block_reads`**, after the three argument moves and the subtraction: `rdi` the
overlay index `j0` that `r12` held, `rsi` the count of the block's constants (the count word `S_OVL_N` read after
the install, less `j0`), `r12` the descriptor list `ib_install` answered in `rax`. -/
def atBlockReads (s : MachineData) (ovlN : BitVec 64) : MachineData :=
  { s with
    regs :=
      { s.regs with
        rdi := s.regs.r12
        rsi := ⟨ovlN - s.regs.r12.toBitVec⟩
        r12 := s.regs.rax }
    status := Flags.sub ovlN s.regs.r12.toBitVec }

/-- **Call 5 of `ib_check_ind_decl`**: `ib_block_reads` over the block's constants on the overlay, and the give-up
at `cl_reject` when it answers false.

`z` is the ghost of `ib_block_reads`: the overlay index `j0` and the constants `cs`. The arm owes the count cell
`S_OVL_N` (`S + 536`) in the heap with the value `ovlN` (`hrd536` and the carved-out cell), the two register facts
that tie `j0` and `|cs|` to the machine's words (`hj0`, `hn`), and the three `wargs` of `blockReadsC` (`hw`). -/
theorem tail5 (T : TierI) {W : IArgs T Iota.BR → Prop} {nd : Nat} {code : Program} {k : Nat}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (hk : XInfixAt code k)
    (hbr : (ibKW T (Iota.sigBR nd) (fun x fe => @recsReadF2 RState T.I fe x.cs) W).Meets 0
      (Kraken.label! "ib_block_reads"))
    (z : IArgs T Iota.BR) (ovlN : BitVec 64)
    (hrd536 : RdOK (s.regs.r14.toBitVec + 536#64) 8)
    (hj0 : s.regs.r12.toBitVec.toNat = z.a.j0)
    (hn : (ovlN - s.regs.r12.toBitVec).toNat = z.a.cs.length)
    (hmem : (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P) ⊢
      IAt T z z.x z.φ z.rt (SepProp.emp ∗ SepProp.emp) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = z.S) (h15 : s.regs.r15.toBitVec = z.B)
    (hrep : KRep T.V z.fe z.x z.σ) (htop : z.φ ≤ fuelTop)
    (hlo : z.lo.toNat + cStackSlack ≤ z.lim.toNat)
    (hneed : z.lo.toNat + (64 + nd) + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK z.rb z.rt z.rl)
    (hw : W z)
    (hacc : KAcc T.V z.S z.B z.x) (hracc : IbRoomAcc z.S z.rt z.rl)
    (harea : StackArea z.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (c : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @recsReadF2 RState T.I z.fe z.a.cs z.σ = .ok (true, σ') →
      KRep T.V z.fe x' σ' → IGeom T z.x x' → KAcc T.V z.S z.B x' → z.σ.store.Ext σ'.store →
      φ' ≤ z.φ → ConLecheX86.F2.Prove.F7.KPadsKept z.σ.store σ'.store z.x.img x'.img → z.rt.toNat ≤ rt'.toNat → IbRoomOK z.rb rt' z.rl → x'.env = z.x.env →
      c.regs.rdi = s.regs.rbx → c.regs.rsi = s.regs.rbp → c.regs.rdx = s.regs.rax →
      c.regs.rbx = s.regs.rbx → c.regs.rbp = s.regs.rbp → c.regs.rsp = s.regs.rsp →
      c.regs.r12 = s.regs.rax → c.regs.r13 = s.regs.r13 →
      c.regs.r14 = s.regs.r14 → c.regs.r15 = s.regs.r15 →
      X86WP.Mech.keptC 0 = 0 → X86WP.Mech.keptC 1 = 0 → X86WP.Mech.keptC 2 = 0 → X86WP.Mech.keptC 3 = 0 →
      c.df = false →
      wpS ⸨prog|
        callq ib_install_prefix
        popq %r12
        popq %rbp
        popq %rbx
        ret⸩ Q E c
        (SepProp.Satisfies (IAt T z x' φ' rt' (SepProp.emp ∗ ⌜rt' = z.rt⌝)
          s.regs.rsp.toBitVec F)))
    (hrej : ∀ (t : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      @recsReadF2 RState T.I z.fe z.a.cs z.σ = .ok (false, σ') →
      KRep T.V z.fe x' σ' → IGeom T z.x x' → KAcc T.V z.S z.B x' → z.σ.store.Ext σ'.store →
      φ' ≤ z.φ → ConLecheX86.F2.Prove.F7.KPadsKept z.σ.store σ'.store z.x.img x'.img → z.rt.toNat ≤ rt'.toNat → IbRoomOK z.rb rt' z.rl → x'.env = z.x.env →
      t.regs.rbx = s.regs.rbx → t.regs.rbp = s.regs.rbp → t.regs.rsp = s.regs.rsp →
      t.regs.r12 = s.regs.rax → t.regs.r13 = s.regs.r13 →
      t.regs.r14 = s.regs.r14 → t.regs.r15 = s.regs.r15 →
      X86WP.Mech.keptC 0 = 0 → X86WP.Mech.keptC 1 = 0 → X86WP.Mech.keptC 2 = 0 → X86WP.Mech.keptC 3 = 0 →
      t.df = false →
      (t.dmem ⊨ IAt T z x' φ' rt' (SepProp.emp ∗ ⌜rt' = z.rt⌝) s.regs.rsp.toBitVec F) →
      E (Kraken.label! "cl_reject") t)
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry (atBlockReads s ovlN) ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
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
      ret⸩ Q E s (SepProp.Satisfies (((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovlN) ∗ P)) := by
  xrun hk
  all_goals try xacc
  refine wpS_callKW T (by xtgt) hbr z ?hmem h14 h15 ?hregs hrep htop hlo ?hneed hroom hw hacc hracc
    trivial harea hal ?hdf ?hret hend
  case hmem => exact hmem
  case hdf => first | rfl | exact hdf
  case hneed => simp only [Iota.sigBR]; exact hneed
  case hregs =>
    refine ⟨?_, ?_⟩
    · simpa [callEntry, atBlockReads, Reg64s.get64, Reg64s.set64] using hj0
    · simpa [callEntry, atBlockReads, Reg64s.get64, Reg64s.set64] using hn
  case hret =>
    intro s' v σ' x' φ' rt' hM hres hrep' hgeo hacc' hext hφ hext_pk hrt hroom' henv
    cases v
    ·
      have hr0 : s'.regs.rax.toBitVec.toNat = 0 := hres
      xrun hk
      ·
        intro m hm
        exact hrej _ σ' x' φ' rt' hM hrep' hgeo hacc' hext hφ hext_pk hrt hroom' henv rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl hm
      ·
        exfalso
        rename_i hne
        rw [show BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 from by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega] at hne
        simp at hne
    ·
      have hr1 : s'.regs.rax.toBitVec.toNat = 1 := hres
      xrun hk
      ·
        exfalso
        rename_i hz
        have hzz := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hzz
        omega
      ·
        exact hret _ σ' x' φ' rt' hM hrep' hgeo hacc' hext hφ hext_pk hrt hroom' henv rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end ConLecheX86.F2.Prove.F11.Blk
