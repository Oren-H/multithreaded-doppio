import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.Prove.Store.WordsAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.F5.Spine

namespace ConLecheX86.Prove.F7

/-- The two 32-bit cell lists are one: the heap layer's and the store layer's `↦₃₂*`. -/
theorem p32_eq (a : BitVec 64) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih =>
    show (X86WP.Heap.pointsTo32 a v ∗ X86WP.Heap.pointsToWords32 (a + 4#64) vs) =
      (X86WP.Heap.pointsTo32 a v ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) vs)
    rw [ih]

variable (V : KView) [XHost]

theorem wpS_callSpineLen {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineLenC.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (he : (σ.store.viewE? e).isSome)
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData),
      (∃ k h : Nat, Red.numArgsS σ.store e 0 = some k ∧ Red.appFnS σ.store e = some h ∧
        (afterCall s s').regs.rax.toBitVec.toNat = k ∧ (afterCall s s').regs.rdx.toBitVec.toNat = h ∧
        (σ.store.viewE? h).isSome) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let sa : SpArgs := { st := σ.store, img := x.img, e := e }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := sa)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
      ConLecheX86.Prove.Store.HotCells y.S 128#64 136#64 144#64 152#64 160#64 x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCells y.S 192#64 200#64 208#64 216#64 224#64 x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCells y.S 256#64 264#64 272#64 280#64 288#64 x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (spineLenC.pre sa (callEntry s 0).noMem ∗ _)
    simp only [spineLenC, e15, e15', sa, KAt, KCells, ConLecheX86.Prove.Store.StoreCells]
    rw [hsplit]
    xent
  ·
    refine ⟨hrep.1, he, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = e
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [spineLenC, sa, e15, e15', KAt, KCells, ConLecheX86.Prove.Store.StoreCells, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (8 * x.img.ws.length)
    rw [e15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

theorem wpS_callSpineFill {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineFillC.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle) (buf : BitVec 64) (k : Nat) (old : List (BitVec 32))
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (ConLecheX86.Prove.Store.pointsToWords32 buf old ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hrsi : s.regs.rsi.toBitVec = buf) (hrdx : s.regs.rdx.toBitVec.toNat = k)
    (he : (σ.store.viewE? e).isSome) (hk : Red.numArgsS σ.store e 0 = some k)
    (hold : old.length = k) (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64) (hwr : WrOK buf (4 * k))
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
        (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : FillArgs := { st := σ.store, img := x.img, e := e, buf := buf, k := k, old := old }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
      ConLecheX86.Prove.Store.HotCells y.S 128#64 136#64 144#64 152#64 160#64 x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCells y.S 192#64 200#64 208#64 216#64 224#64 x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCells y.S 256#64 264#64 272#64 280#64 288#64 x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (spineFillC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [spineFillC, e15, e15', fa, KAt, KCells, ConLecheX86.Prove.Store.StoreCells, p32_eq]
    rw [hsplit]
    xent
  ·
    refine ⟨hrep.1, he, ?_, ?_, ?_, hk, hold, hbuf⟩
    · show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = e
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrdi
    · show (callEntry s 0).noMem.regs.rsi.toBitVec = buf
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrsi
    · show (callEntry s 0).noMem.regs.rdx.toBitVec.toNat = k
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrdx
  ·
    intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [spineFillC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨args, hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hargs, hh1⟩ := hh1
    refine hret s' args hargs mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e15, e15', KAt, KCells, ConLecheX86.Prove.Store.StoreCells, Reg64s.get64, p32_eq]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    refine ⟨?_, hwr⟩
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (8 * x.img.ws.length)
    rw [e15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.Prove.F7
