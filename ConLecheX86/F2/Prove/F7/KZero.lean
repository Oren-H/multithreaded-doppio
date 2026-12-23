import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.M3a.IotaRead
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KZero

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The model's never-zero read and the zero-ness class -/

/-! ## The call -/

section Call

variable (V : KView) [XHost]

/-- The caller's cells beside what `lvl_zeroness` reads (the arena units, the limit word) and the stack area. -/
def ZFrame {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) : SepProp :=
  ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 y.S x.img.tapp ∗
    HotCellsLam2 y.S x.img.tlam ∗
    HotCellsPi2 y.S x.img.tpi ∗
    V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
    V.keptCells y.S y.B x.kept ∗ FuelCell y.S φ ∗ TowerCell y.S y.e ∗ xc

/-- **`lvl_zeroness` called from a function in the knot form**, at any
view `V`: `edi` a level handle `u` of the model state's store that decodes to `l`. -/
theorem wpS_callZeroness {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hz : F2.Prove.Lvl.Zeroness.zC.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp) (u : Handle) (l : Level)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = u) (hdec : σ.store.decodeL u = some l)
    (hok : StoreImgOK2 σ.store x.img) (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ s' : MachineData,
      (afterCall s s').regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass l) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let zx : F2.Prove.Lvl.Zeroness.Args :=
    ⟨y.S, y.B, σ.store, x.img.us, y.lo, y.lim, u, l⟩
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
  have esp : (callEntry s 0).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have esp' : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := esp
  refine wpS_callR' htgt hz (x := zx) (F := ZFrame V y x φ xc ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (F2.Prove.Lvl.Zeroness.zC.pre zx (callEntry s 0).noMem ∗ _)
    simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, zx, esp', ZFrame, KAt,
      KCells, StoreCells2, KnotWords, LimitCell]
    rw [hsplit]
    xent
  ·
    refine ⟨e14, e15, ?_, hok.wf2, hok.arena, hdec, ?_⟩
    · show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = u
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrdi
    · show y.lo.toNat + 32 ≤ y.lim.toNat
      unfold cStackSlack at hlo; omega
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [F2.Prove.Lvl.Zeroness.zC, F2.Prove.Lvl.Zeroness.Cells, zx, esp', ZFrame, KAt,
      KCells, StoreCells2, KnotWords, LimitCell, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb hm')
  ·
    refine ⟨RdOK.of_wr hacc.1.2.1, RdOK.of_wr (hacc.1.1.sub 56 8 (by omega)), ?_⟩
    show StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [esp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end Call

end ConLecheX86.F2.Prove.F7
