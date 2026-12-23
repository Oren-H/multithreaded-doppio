import ConLecheX86.F2.Prove.F11.CrestForms
import ConLecheX86.F2.Prove.F11.CrestCode
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.CrestCanonCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove.F11.Crest.Canon
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest ConLecheX86.Prove.F11.Crest.Canon

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Crest

variable [XHost] (T : TierI)

/-! ## The frame -/

/-! ## The cuts -/

structure LG where
  i : Nat
  phs : List Handle
  bw : List (BitVec 32)
  σ : RState
  x : KImg T.V
  φ : Nat

structure FG where
  o : Option Handle
  bw : List (BitVec 32)
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : LG T) | inst (g : LG T) | fin (g : FG T)

/-- The facts of the frame (the registers after the room test), at every cut after the entry. -/
def Fr (nd : Nat) (a : IArgs T CCA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.r13.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = s.regs.r13.toBitVec - BitVec.ofNat 64 (bufSz a.a.n) ∧
    s.regs.rsp.toBitVec = s.regs.rbx.toBitVec ∧ s.regs.rbp.toBitVec.toNat = a.a.n ∧ a.a.n < 2 ^ 32 ∧
    a.lim.toNat + bufSz a.a.n ≤ s.regs.r13.toBitVec.toNat ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (nccC T nd).args a s0 ∧ (nccC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- What the model has done at the loop head after `g.i` steps. -/
def LoopG (a : IArgs T CCA) (g : LG T) : Prop :=
  g.i ≤ a.a.n ∧ g.bw.length = a.a.n ∧ g.bw.take g.i = g.phs.map (BitVec.ofNat 32) ∧
    (List.range g.i).mapM (phsF T) a.σ = .ok (g.phs, g.σ) ∧ (∀ h ∈ g.phs, LiveE g.σ.store h) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

def InstG (a : IArgs T CCA) (g : LG T) : Prop :=
  g.bw = g.phs.map (BitVec.ofNat 32) ∧ g.phs.length = a.a.n ∧
    @nestPhsF2 RState T.I a.a.n a.σ = .ok (g.phs, g.σ) ∧ (∀ h ∈ g.phs, LiveE g.σ.store h) ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img

def FinG (a : IArgs T CCA) (g : FG T) (s : MachineData) : Prop :=
  g.bw.length = a.a.n ∧ @nestCanonCrestF2 RState T.I a.a.names a.a.us a.a.n a.a.cty a.σ = .ok (g.o, g.σ) ∧
    resOH g.o g.σ s ∧ KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧
    a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The frame's nine words and the buffer (`f` = `r13`, the buffer at `rbx`). -/
def FrameM (a : IArgs T CCA) (ra : Int64) (t s : MachineData) (bw : List (BitVec 32)) : SepProp :=
  ((s.regs.r13.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.r13.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.r13.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.r13.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.r13.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.r13.toBitVec + 32#64) ↦₆₄ a.a.p) ∗
    ((s.regs.r13.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 a.a.names.length) ∗
    ((s.regs.r13.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.us) ∗
    ((s.regs.r13.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.cty) ∗ memRegion s.regs.r13.toBitVec 8 ∗
    X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec bw ∗
    memRegion (s.regs.rbx.toBitVec + BitVec.ofNat 64 (4 * a.a.n)) (bufSz a.a.n - 4 * a.a.n)

/-- **The numbers of the frame** at every cut after the entry: `r13` and `rsp` against the entry's `rsp`, the stack
limit below `rsp`, the stack area at a callee's entry, the buffer and the nine frame words writable, the alignment. -/
theorem fr_facts {nd : Nat} (hnd : 72 ≤ nd) {a : IArgs T CCA} {t s : MachineData} (h : Fr T nd a t s) :
    s.regs.r13.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat ∧
    s.regs.rsp.toBitVec.toNat + bufSz a.a.n = s.regs.r13.toBitVec.toNat ∧
    a.lo.toNat + cStackSlack ≤ a.lim.toNat ∧ a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ a.φ ≤ fuelTop ∧
    StackArea a.lo (s.regs.rsp.toBitVec - 8#64) ∧ WrOK s.regs.rbx.toBitVec (bufSz a.a.n) ∧
    WrOK s.regs.r13.toBitVec 80 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 := by
  obtain ⟨htsp, hrbx, hrsp, -, -, hlimB, -, -, -, -, -, -, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := h
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := hargs
  obtain ⟨-, -, -, harea⟩ := hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hlo, hr8, hw⟩ := harea
  have hsl : cStackSlack = 1048576 := rfl
  have h13r := s.regs.r13.toBitVec.isLt
  have h13 : s.regs.r13.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.r13.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    omega
  have hlimlt := a.lim.isLt
  have hsp : s.regs.rsp.toBitVec.toNat + bufSz a.a.n = s.regs.r13.toBitVec.toNat := by
    rw [hrsp, hrbx, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hm := bufSz_mod a.a.n
  have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbx : s.regs.rbx.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hrsp]
  refine ⟨h13, hsp, hlim, by omega, hφt, ⟨by omega, by omega, ?_⟩, ?_, ?_, by omega⟩
  · rw [hsp8]
    exact hw.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  · refine hw.within ?_
    rw [BitVec.toNat_sub]
    omega
  · refine hw.within ?_
    rw [BitVec.toNat_sub]
    omega

end ConLecheX86.F2.Prove.F11.Crest.Canon
