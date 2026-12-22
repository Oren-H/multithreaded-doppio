import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.Hand.Prove.F5.InlineLoops

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable (V : KView) [XHost]

theorem exitS_fillK {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk L ++ rest) k)
    (he : k + (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {P F : SepProp} {β : Type}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e0 : Handle) (buf : BitVec 64) (kk : Nat) (old : List (BitVec 32))
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (ConLecheX86.Prove.Store.pointsToWords32 buf old ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e0) (hrsi : s.regs.rsi.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hk : Red.numArgsS σ.store e0 0 = some kk)
    (hold : old.length = kk) (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e0 [] = some args →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T)
        (ConLecheX86.Hand.Prove.F5.InlineLoops.fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
          (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  let fa : FillArgs := { st := σ.store, img := x.img, e := e0, buf := buf, k := kk, old := old }
  refine ConLecheX86.Hand.Prove.F5.InlineLoops.fill_exit hb he fa
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F)
    hrdi hrdx hrsi hk1 hk hrep.1 hold hbuf ?_ hwr ?_ ?_
  ·
    show RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
    rw [h15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    intro m hm
    refine SepProp.Satisfies.mono (SepProp.entails_trans hmem ?_) hm
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent
  ·
    intro s' args hargs _
    refine wpS_conseq (fun mm hmm => SepProp.Satisfies.mono ?_ hmm) (hret s' args hargs)
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent

/-- The end of a block whose fall-through post `Q` follows from a run from the label `l` (the next block's head):
an exit at `l`. -/
theorem wpS_nil_exitK {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {l : String} {T : MachineState → Prop}
    (hQ : ∀ sd, Runs (Kraken.Labels.label! l) sd T → Q sd)
    (h : ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M) : wpS [] Q E s M :=
  wpS_nil fun m hm => hQ _ (h m hm)

end ConLecheX86.F2.Prove.F7
