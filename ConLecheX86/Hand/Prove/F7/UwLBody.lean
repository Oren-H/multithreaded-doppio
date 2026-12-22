import ConLecheX86.F2.Prove.F7.UnfoldWhnfIface2

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc rmC whnfCoreC Geom)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- At `unfold_whnf_c__lbody`: `LamPre`'s facts but its stack pointer (the call's entry facts, the model state `σ1`
and image `x1` reached by knot calls, the head's model facts, the λ value `v = .lam ty b`, `kk ≥ 1` arguments), the
fuel step taken (`2 ≤ φ1`), the spine's arguments `args` (`kk` of them), and the registers of the λ body: `rbx` the
term, `rbp` the value, `r12 = kk`, `r13 = 80 + bufSz kk`, `rsp = r0 - 80 - bufSz kk` and `r9 = r0 - 80 - 4 kk` for
the frame's top `r0 = t.rsp - 40`, above the stack limit. -/
def LBodyH (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (v kk ty b : Nat) (args : List Handle) (s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  (uwcC2 V K n nu).args x t.noMem ∧ (uwcC2 V K n nu).acc x t.noMem ∧
  KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧
  ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧
  HeadM V x v σ1 ∧ 1 ≤ kk ∧ Red.numArgsS σ1.store x.a.i 0 = some kk ∧ (σ1.store.viewE? x.a.i).isSome ∧
  LiveE σ1.store v ∧ σ1.store.viewE? v = some (.lam ty b) ∧ 2 ≤ φ1 ∧
  Red.appArgsAccS σ1.store x.a.i [] = some args ∧ args.length = kk ∧
  s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = kk ∧
  s.regs.r13.toBitVec.toNat = 80 + bufSz kk ∧
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz kk) ∧
  s.regs.r9.toBitVec = t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (4 * kk) ∧
  x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
  s.regs.rsp.toBitVec.toNat + 80 + bufSz kk + 40 = t.regs.rsp.toBitVec.toNat

/-- The memory at `unfold_whnf_c__lbody`: the arena at the image `x1`, the rest of the knot's cells, the knot words
with the fuel `φ1 - 2`, the stack area below `rsp`, the padding `[rsp, B)`, the buffer at `B = r0 - 80 - 4 kk`
holding `args`, the 80 bytes `[r0 - 80, r0)`, the 40-byte frame at `r0` and the caller's `R`. -/
def LBodyMem (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (x1 : KImg V) (φ1 : Nat) (kk : Nat)
    (args : List Handle) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x1.img.us ∗
    (KRest V x.S x.B x1 ∗ KnotWords x.S x.lim (φ1 - 2) x.e ∗ emp ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - x.lo.toNat) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsp.toBitVec - 40#64 - 80#64 - BitVec.ofNat 64 (4 * kk))
        (args.map (BitVec.ofNat 32)) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64 - 80#64) 80 ∗
      (TailFr ra t (t.regs.rsp.toBitVec - 40#64) ∗ R))

def LBodyRuns (n nu : Nat) : Prop :=
  ∀ (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg V)
    (φ1 v kk ty b : Nat) (args : List Handle) (s : MachineData),
    LBodyH V K n nu x t σ1 x1 φ1 v kk ty b args s →
    SepProp.Satisfies (LBodyMem V x R ra t x1 φ1 kk args) s.dmem →
    Runs (Kraken.Labels.label! "unfold_whnf_c__lbody") s
      (fun st => AtTail V K n nu x R ra t st ∨ (uwcC2 V K n nu).Outcome 0 x R ra t st)

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
