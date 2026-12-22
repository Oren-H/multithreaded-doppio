import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfPeel2
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.Hand.Prove.F7.InlineKnot

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KAt KCells KRep KAcc KArgs KImg KView)
open ConLecheX86.Prove.F7 (KnotWords cStackSlack callEntry_r15)
open ConLecheX86.F2.Prove.F5.Spine (FillArgs spineFillC2)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable (V : KView) [XHost]

theorem callSpineFill2 {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineFillC2.Meets 0 f)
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
  have hsub := ConLecheX86.Prove.F7.rsp_sub8_toNat s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : FillArgs := { st := σ.store, img := x.img, e := e, buf := buf, k := k, old := old }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (spineFillC2.pre fa (callEntry s 0).noMem ∗ _)
    simp only [spineFillC2, e15', fa, KAt, KCells, StoreCells2, ConLecheX86.Prove.F7.p32_eq]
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
    simp only [spineFillC2, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨args, hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hargs, hh1⟩ := hh1
    refine hret s' args hargs mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e15', KAt, KCells, StoreCells2, Reg64s.get64, ConLecheX86.Prove.F7.p32_eq]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    refine ⟨?_, hwr⟩
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
    rw [e15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- **`spine_fill` into a buffer that is still a region**: the buffer's `4 k` bytes are
opened as `k` u32 cells first, then `callSpineFill2`. -/
theorem callSpineFillR2 {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β : Type}
    (htgt : ∀ mm pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineFillC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle) (buf : BitVec 64) (k : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (memRegion buf (4 * k) ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hrsi : s.regs.rsi.toBitVec = buf) (hrdx : s.regs.rdx.toBitVec.toNat = k)
    (he : (σ.store.viewE? e).isSome) (hk : Red.numArgsS σ.store e 0 = some k)
    (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64) (hwr : WrOK buf (4 * k))
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
        (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_words32 (a := buf) (k := k)
    (Y := KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F) hbuf
    (SepProp.entails_trans hmem (by simp only [KAt]; xent)) ?_
  intro old hold
  exact callSpineFill2 V (fun mm _ pr => htgt mm pr) hc y x σ φ xc e buf k old (by simp only [KAt]; xent)
    h14 h15 hrdi hrsi hrdx he hk hold hbuf hwr hrep hacc harea hlo8 hal hdf hret

/-! ## Part B: the piece (blocks w2, w3, falling into w4) -/

/-- The text of the piece: `w2`, `w3` and the peel block `w4` (the stepping stops at `w4`'s label; the two jumps to
`unfold_whnf_c__peel_end` leave it). -/
def codeLam : Program :=
  ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++
    (ConLecheX86.F2.Prove.F7.UnfoldCode.w3w ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3l)) ++
    ConLecheX86.F2.Prove.F7.UnfoldCode.w4

theorem lam_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) : ∃ k', XInfixAt codeLam k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  have h2 := h1.append_left.append_left.append_left.append_left
  have e : ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w4 =
      (ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1) ++ codeLam := by
    simp only [codeLam, ConLecheX86.F2.Prove.F7.UnfoldCode.w3f, List.append_assoc]
  rw [e] at h2
  exact ⟨_, h2.append_right⟩

/-- The text's buffer size: `(4 k + 15) & -16`. -/
def bufSz (n : Nat) : Nat := (4 * n + 15) / 16 * 16

omit [XHost] in
theorem bufSz_ge (k : Nat) : 4 * k ≤ bufSz k := by unfold bufSz; omega
omit [XHost] in
theorem bufSz_lt (k : Nat) : bufSz k < 4 * k + 16 := by unfold bufSz; omega
omit [XHost] in
theorem bufSz_mod (k : Nat) : bufSz k % 16 = 0 := by unfold bufSz; omega

omit [XHost] in
/-- The mask `-16` rounds down to a multiple of 16. -/
theorem land_mask16 {n : Nat} (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 16) = n / 16 * 16 := by
  have hm : (2 ^ 64 - 16 : Nat) = (2 ^ 60 - 1) <<< 4 := by rw [Nat.shiftLeft_eq]
  have hq : n / 16 * 16 = (n >>> 4) <<< 4 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · by_cases h64 : i < 64
    · have e : 4 + (i - 4) = i := by omega
      simp [h4, show i - 4 < 60 by omega, e]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this, h4, show ¬ i - 4 < 60 by omega]
  · simp [h4]

omit [XHost] in
/-- `leaq 15(,%r12,4), %rcx; andq $-16, %rcx` is `bufSz k`. -/
theorem bufSz_bv {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64) &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 15#64).toNat = 4 * k + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (18446744073709551600#64).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by omega), BitVec.toNat_ofNat]
  unfold bufSz; omega

omit [XHost] in
/-- `leaq 95(,%r12,4), %rcx; andq $-16, %rcx` is `80 + bufSz k`: the 80 bytes and the buffer in one size. -/
theorem bufSz_bv95 {k : Nat} (hk : 4 * k + 95 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 95#64) &&& 18446744073709551600#64 = BitVec.ofNat 64 (80 + bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 95#64).toNat = 4 * k + 95 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (18446744073709551600#64).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by omega), BitVec.toNat_ofNat]
  unfold bufSz; omega

/-- The knot form's cells without the arena words (`KCells` is the arena words and these). -/
def KRest (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

omit [XHost] in
/-- **`KCells` splits off its arena**. -/
theorem kcells_split (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

/-- The stack layout: the `B` bytes below `r` are the padding at the bottom and the buffer's `4 k` bytes at the
top, right below `r`. -/
theorem alloc_split_top {lo r : BitVec 64} {B k : Nat} (hn : lo.toNat + B ≤ r.toNat) (hB : 4 * k ≤ B) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 B) (B - 4 * k) ∗
        (memRegion (r - BitVec.ofNat 64 (4 * k)) (4 * k) ∗
          memRegion lo ((r - BitVec.ofNat 64 B).toNat - lo.toNat)) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := B) hn]
  have e : (r - BitVec.ofNat 64 B).toNat = r.toNat - B := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]
  have hs := memRegion_split (r - BitVec.ofNat 64 B) (B - 4 * k) (4 * k) (by omega)
  rw [show B - 4 * k + 4 * k = B by omega] at hs
  rw [hs]
  have e2 : r - BitVec.ofNat 64 B + BitVec.ofNat 64 (B - 4 * k) = r - BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e2, sepConj_assoc]

/-- The rest of the memory at `unfold_whnf_c__lbody` and the peel: `KRest`, the knot words with the
fuel `φ - 2`, `xc`, the stack area below the new `rsp` (`r0 - 80 - bufSz k`), the padding `[rsp, r0 - 80 - 4 k)`, the
buffer at `r0 - 80 - 4 k` holding the arguments, the 80 bytes, `F`. -/
def lamP {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc F : SepProp) (args : List Handle)
    (r0 : BitVec 64) (kk : Nat) : SepProp :=
  KRest V y.S y.B x ∗ KnotWords y.S y.lim (φ - 2) y.e ∗ xc ∗
    memRegion y.lo ((r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - y.lo.toNat) ∗
    memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * kk)) (args.map (BitVec.ofNat 32)) ∗
    memRegion (r0 - 80#64) 80 ∗ F

/-- The peel's ghost. -/
def lamG {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (args : List Handle)
    (b : Handle) (r0 : BitVec 64) (kk : Nat) (s1 : MachineData) : PeelG where
  σ := σ
  img := x.img
  B := y.B
  args := args
  b := b
  s0 := s1
  P := lamP V y x φ xc F args r0 kk

/-- What holds at `unfold_whnf_c__lbody` (both λ paths meet there), in the generic knot form: the spine's arguments
`args` (`kk ≥ 1` of them), `rbx = t`, `rbp = v`, `r12 = kk`, `r13 = 80 + bufSz kk`, `r14` as at `s0`, `r15` the arena,
`rsp = r0 - 80 - bufSz kk` above the limit, `r9 = r0 - 80 - 4 kk` (the buffer), DF clear, `Kept s0`. -/
def LBodyPre {β : Type} (y : KArgs V β) (σ : RState) (t v kk : Nat) (args : List Handle) (r0 : BitVec 64)
    (s0 s : MachineData) : Prop :=
  Red.appArgsAccS σ.store t [] = some args ∧ args.length = kk ∧ 1 ≤ kk ∧
    s.regs.rbx.toBitVec.toNat = t ∧ s.regs.rbp.toBitVec.toNat = v ∧
    s.regs.r12.toBitVec.toNat = kk ∧ s.regs.r13.toBitVec.toNat = 80 + bufSz kk ∧
    s.regs.r14 = s0.regs.r14 ∧ s.regs.r15.toBitVec = y.B ∧
    s.regs.rsp.toBitVec = r0 - 80#64 - BitVec.ofNat 64 (bufSz kk) ∧
    s.regs.r9.toBitVec = r0 - 80#64 - BitVec.ofNat 64 (4 * kk) ∧
    y.lim.toNat ≤ (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat ∧
    (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat + 80 + bufSz kk = r0.toNat ∧
    s.df = false ∧ Kept s0 s

/-- The memory at `unfold_whnf_c__lbody`: the arena and `lamP`. -/
def LBodyMemG {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc F : SepProp) (args : List Handle)
    (r0 : BitVec 64) (kk : Nat) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B x.img.us ∗ lamP V y x φ xc F args r0 kk

/-- Where every run of the λ prologue ends: `cl_exhausted` (a give-up: `r14`, `r15`, `df`, `Kept` as at the entry
`s0`), or `unfold_whnf_c__lbody` with the fuel step taken (`2 ≤ φ`) and the spine's arguments in the buffer (`LBodyPre`,
`LBodyMemG`). -/
def LamOut {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk : Nat)
    (r0 : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "cl_exhausted" ∧ st.data.regs.r14 = s0.regs.r14 ∧
      st.data.regs.r15 = s0.regs.r15 ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
      SepProp.Satisfies (SepProp.anyHeap ∗ F) st.data.dmem) ∨
  (st.pc = Kraken.Labels.label! "unfold_whnf_c__lbody" ∧ 2 ≤ φ ∧ ∃ args : List Handle,
      LBodyPre V y σ t v kk args r0 s0 st.data ∧
      SepProp.Satisfies (LBodyMemG V y x φ xc F args r0 kk) st.data.dmem)

/-- The registers at the piece's entry. -/
def lamPre {β : Type} (y : KArgs V β) (t v kk : Nat) (r0 : BitVec 64) (s0 s : MachineData) : Prop :=
  s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧ s.regs.rbx.toBitVec.toNat = t ∧
    s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = kk ∧ s.regs.rsp.toBitVec = r0 ∧
    s.df = false ∧ s.regs.r14 = s0.regs.r14 ∧ s.regs.r15 = s0.regs.r15 ∧ s.df = s0.df ∧ Kept s0 s

inductive LCut | lam

/-- One cut, at the piece's label (no loop: measure 0). -/
def cutsL {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc F : SepProp) (t v kk : Nat) (r0 : BitVec 64)
    (s0 : MachineData) : Cuts LCut where
  lab | .lam => "unfold_whnf_c__lam"
  pre | .lam => lamPre V y t v kk r0 s0
  mem | .lam => fun _ => SepProp.Satisfies (KAt V y x φ xc r0 F)
  meas | .lam => fun _ => 0

omit [XHost] in
/-- A spine has at most as many arguments as its
handle. -/
theorem numArgsS_le2 {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
          have := numArgsS_le2 N (h := f) (by simp only [Handle] at *; omega) hk
          simp only [Handle] at *; omega
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna'] at hk; cases hk; simp only [Handle] at *; omega

/-! ## The copy loop after `unfold_whnf_c__buf_lam` (`w3w`), then `unfold_whnf_c__lbody` -/

theorem w3w_eq : ConLecheX86.F2.Prove.F7.UnfoldCode.w3w =
    ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_whnf_c__wm2f2l" ++ [] := rfl

set_option maxHeartbeats 4000000 in
theorem r_lam {k : Nat} (hk : XInfixAt codeLam k) {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState)
    (φ : Nat) (xc F : SepProp) (t v kk : Nat) (r0 : BitVec 64) (s0 : MachineData)
    (hkk1 : 1 ≤ kk) (hnk : Red.numArgsS σ.store t 0 = some kk) (ht : (σ.store.viewE? t).isSome)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) (harea : StackArea y.lo r0)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat) (hal : r0.toNat % 16 = 0) (hr80 : 80 ≤ r0.toNat) :
    (cutsL V y x φ xc F t v kk r0 s0).Region (LamOut V y x σ φ xc F t v kk r0 s0) .lam := by
  have hX3 : XInfixAt (ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++
      (ConLecheX86.F2.Prove.F7.UnfoldCode.w3w ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3l))) k :=
    X86WP.infix_append_left hk
  have hb3f0 : XInfixAt (ConLecheX86.F2.Prove.F7.UnfoldCode.w3w ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3l)
      (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w2.length + ConLecheX86.F2.Prove.F7.UnfoldCode.w3.length) :=
    X86WP.Loop.infix_right_at (X86WP.Loop.infix_right_at hX3 rfl) rfl
  have hb3w : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_whnf_c__wm2f2l" ++ [])
      (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w2.length + ConLecheX86.F2.Prove.F7.UnfoldCode.w3.length) :=
    w3w_eq ▸ hb3f0.append_left
  have he3w : (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w2.length + ConLecheX86.F2.Prove.F7.UnfoldCode.w3.length) +
      (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_whnf_c__wm2f2l").length + ([] : Program).length =
      (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w2.length + ConLecheX86.F2.Prove.F7.UnfoldCode.w3.length) +
        ConLecheX86.F2.Prove.F7.UnfoldCode.w3w.length := by
    simp only [w3w_eq, List.length_append, List.length_nil] <;> omega
  have hb3l : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w3l
      ((k + ConLecheX86.F2.Prove.F7.UnfoldCode.w2.length + ConLecheX86.F2.Prove.F7.UnfoldCode.w3.length) +
        ConLecheX86.F2.Prove.F7.UnfoldCode.w3w.length) :=
    X86WP.Loop.infix_right_at hb3f0 rfl
  xenter hk
  obtain ⟨h14, h15, hbx, hbp, h12, hsp, hdf, h14', h15', hdf', hkept⟩ := hpre
  subst hsp
  simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell, sepConj_assoc] at hmem ⊢
  rw [← h14]
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  xrun hk stops ["unfold_whnf_c__lbody", "unfold_whnf_c__wm2f2l"]
  all_goals first
    | exact exit_end (fun m' hm' => Or.inl ⟨rfl, h14', h15', hdf', hkept,
        ConLecheX86.Prove.F7.WhnfCore.end_any hm' (by xent)⟩)
    | exact exit_end (fun m' hm' => Or.inl ⟨rfl, h14', h15', hdf', hkept,
        SepProp.Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left (entails_anyHeap _))) hm'⟩)
    | skip
  rename_i hf1 _ hlim0 hroom
  have hok := hrep.1
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp ht
  have ht32 := (live_facts2 hok htv).2.2.2.2
  have hkkt : kk ≤ t := by have := numArgsS_le2 (t + 1) (Nat.lt_succ_self t) hnk; omega
  have hbsz : s.regs.r12.toBitVec * 4#64 + 95#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (80 + bufSz kk) :=
    bufSz_bv95 (by omega) h12
  rw [hbsz] at hroom ⊢
  have hrl := s.regs.rsp.toBitVec.isLt
  have hlimN := y.lim.isLt
  have hloN := y.lo.isLt
  have hB4 := bufSz_ge kk
  have hBlt := bufSz_lt kk
  have hBm := bufSz_mod kk
  have hL0 : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    have := hlim0
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at this
    exact this
  have hR0 : 80 + bufSz kk ≤ s.regs.rsp.toBitVec.toNat - y.lim.toNat := by
    have := hroom
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  have hr1 : (s.regs.rsp.toBitVec - 80#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsub : s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz kk) =
      s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub]
  have hφ2 : 2 ≤ φ := by
    have h1 := hf1
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h1
    omega
  have hfuel : BitVec.ofNat 64 φ - 2#64 = BitVec.ofNat 64 (φ - 2) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := hf1
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 ⊢
    omega
  have hslack : y.lo.toNat + 1048576 ≤ y.lim.toNat := hlo
  have hbufN : (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat =
      s.regs.rsp.toBitVec.toNat - 80 - bufSz kk := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbuf4N : (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * kk)).toNat =
      s.regs.rsp.toBitVec.toNat - 80 - 4 * kk := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 80#64) 80 ∗
        (memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
          (memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * kk)) (4 * kk) ∗
            memRegion y.lo ((s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - y.lo.toNat))) := by
    rw [memRegion_split_below (n := 80) (by omega)]
    rw [show s.regs.rsp.toBitVec.toNat - 80 = (s.regs.rsp.toBitVec - 80#64).toNat from hr1.symm]
    rw [alloc_split_top (lo := y.lo) (r := s.regs.rsp.toBitVec - 80#64) (B := bufSz kk) (k := kk) (by omega) hB4]
  have hwr : WrOK (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * kk)) (4 * kk) := by
    refine harea.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hr9E : s.regs.rsp.toBitVec - 80#64 - s.regs.r12.toBitVec * 4#64 =
      s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * kk) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
    omega
  refine ConLecheX86.Hand.Prove.F7.InlineKnot.fill_exit_knotR V hb3w he3w y x σ (φ - 2) xc
    (memRegion (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
      memRegion (s.regs.rsp.toBitVec - 80#64) 80 ∗ F)
    (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)) t
    (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * kk)) kk ?hmem ?h15 ?hrdi ?hrsi ?hrdx hkk1 hnk
    (by omega) hwr hrep hacc ?hret
  case h15 => exact h15
  case hrdx => exact h12
  case hmem =>
    intro m hm
    refine SepProp.Satisfies.mono ?_ hm
    simp only [KAt, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell]
    rw [h14, hsplit, hfuel]
    xent
  case hrdi =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = t
    simp only [BitVec.toNat_setWidth]; omega
  case hrsi =>
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
    omega
  case hret =>
    intro s3 args hargs hlen
    have hrsp : (BitVec.ofNat 64 (80 + bufSz kk)).toNat = 80 + bufSz kk := by rw [BitVec.toNat_ofNat]; omega
    have hlimB : y.lim.toNat ≤ (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat := by
      rw [hbufN]; omega
    have hnwB : (s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat + 80 + bufSz kk =
        s.regs.rsp.toBitVec.toNat := by
      rw [hbufN]; omega
    refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb3l rfl) (exit_end (fun m' hm' => Or.inr ⟨rfl, hφ2, args,
      ⟨hargs, hlen, hkk1, hbx, hbp, h12, hrsp, h14', h15, rfl,
        (by first
          | exact hr9E
          | (apply BitVec.eq_of_toNat_eq
             simp only [ConLecheX86.Hand.Prove.F5.InlineLoops.fillOut, BitVec.toNat_sub, BitVec.toNat_add,
               BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
             omega)), hlimB, hnwB, hdf, hkept⟩, ?_⟩))
    refine SepProp.Satisfies.mono ?_ hm'
    simp only [LBodyMemG, lamP, KAt, kcells_split]
    xent

theorem lam_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {β : Type} (y : KArgs V β)
    (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk : Nat) {s : MachineData}
    (hmem : SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F) s.dmem)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hbx : s.regs.rbx.toBitVec.toNat = t) (hbp : s.regs.rbp.toBitVec.toNat = v)
    (h12 : s.regs.r12.toBitVec.toNat = kk) (hkk1 : 1 ≤ kk)
    (hnk : Red.numArgsS σ.store t 0 = some kk) (ht : (σ.store.viewE? t).isSome)
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) (harea : StackArea y.lo s.regs.rsp.toBitVec)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hr80 : 80 ≤ s.regs.rsp.toBitVec.toNat) (hdf : s.df = false) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__lam") s
      (LamOut V y x σ φ xc F t v kk s.regs.rsp.toBitVec s) :=
  (cutsL V y x φ xc F t v kk s.regs.rsp.toBitVec s).runs_label
    (fun i => match i with
      | .lam => r_lam V (lam_infix hk).choose_spec y x σ φ xc F t v kk _ s hkk1 hnk ht hrep hacc harea
          hlo hal hr80)
    .lam rfl ⟨h14, h15, hbx, hbp, h12, rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hmem

/-! ## `unfold_whnf_c__lbody` (`w3l`): the λ's body, the peel's first test -/

/-- The text from `unfold_whnf_c__lbody`: `w3l` and the peel block `w4` (the stepping stops at `w4`'s label; the two
jumps to `unfold_whnf_c__peel_end` leave it). -/
def codeLB : Program := ConLecheX86.F2.Prove.F7.UnfoldCode.w3l ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w4

theorem lb_infix {k : Nat} (hk : XInfixAt codeLam k) : ∃ k', XInfixAt codeLB k' := by
  have e : codeLam = (ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w3w) ++ codeLB := by
    simp only [codeLam, codeLB, List.append_assoc]
  rw [e] at hk
  exact ⟨_, hk.append_right⟩

/-- Where every run from `unfold_whnf_c__lbody` ends: `LBodyPre` still, and the peel's head with `PeelHead` and
`PeelMem`, or the peel's end with `PeelOut` (`kk = 1`, or the λ's body not a λ), at the ghost `lamG` whose entry
state is the end state. -/
def LBodyOut {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk b : Nat)
    (args : List Handle) (r0 : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop :=
  LBodyPre V y σ t v kk args r0 s0 st.data ∧
  ((st.pc = Kraken.Labels.label! "unfold_whnf_c__peel" ∧
      PeelHead (lamG V y x σ φ xc F args b r0 kk st.data) st.data ∧
      SepProp.Satisfies (PeelMem (lamG V y x σ φ xc F args b r0 kk st.data)) st.data.dmem) ∨
    PeelOut (lamG V y x σ φ xc F args b r0 kk st.data) st)

inductive LBCut | lbody

/-- One cut, at `unfold_whnf_c__lbody` (no loop: measure 0). -/
def cutsLB {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk : Nat)
    (args : List Handle) (r0 : BitVec 64) (s0 : MachineData) : Cuts LBCut where
  lab | .lbody => "unfold_whnf_c__lbody"
  pre | .lbody => LBodyPre V y σ t v kk args r0 s0
  mem | .lbody => fun _ => SepProp.Satisfies (LBodyMemG V y x φ xc F args r0 kk)
  meas | .lbody => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_lbody {k : Nat} (hk : XInfixAt codeLB k) {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState)
    (φ : Nat) (xc F : SepProp) (t v kk ty b : Nat) (args : List Handle) (r0 : BitVec 64) (s0 : MachineData)
    (hv : σ.store.viewE? v = some (.lam ty b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x) :
    (cutsLB V y x σ φ xc F t v kk args r0 s0).Region (LBodyOut V y x σ φ xc F t v kk b args r0 s0) .lbody := by
  have hb4 : XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.w4 (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w3l.length) :=
    X86WP.Loop.infix_right_at hk rfl
  xenter hk
  have hpre' := hpre
  obtain ⟨hargs, hlen, hkk1, hbx, hbp, h12, h13, h14', h15, hsp, h9, hlimB, hnwB, hdf, hkept⟩ := hpre'
  have hok := hrep.1
  obtain ⟨-, hfldv, -, hendv, -⟩ := live_facts2 hok hv
  have hu3 : (Node.e (NodeE.lam ty b)).units = 3 := rfl
  obtain ⟨-, hlb⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hlb
  have hb32 := (live_facts2 hok hbv).2.2.2.2
  have hbp2 : s.regs.rbp.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hfb : x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by rw [hbp]; exact hfldv.2
  have hdi1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = b :=
    unit_val hfb hb32
  obtain ⟨htagb, -, -, hendb, -⟩ := live_facts2 hok hbv
  have hdb : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat <
      x.img.us.length := by
    have := Node.units_pos (Node.e bv); omega
  have htagb' : fld (hdrAt x.img.us
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat) 0 8 =
      tagOf (Node.e bv) := by
    rw [hdi1]; exact htagb
  have hlb' : (σ.store.viewE? (BitVec.setWidth 64
      (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat).isSome := by
    rw [hdi1]; exact hlb
  have hbv' : σ.store.viewE? (BitVec.setWidth 64
      (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = some bv := by
    rw [hdi1]; exact hbv
  have hpeel1 : betaPeelHF2 b 0 args.toArray 1 σ = betaPeelHF2
      (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0 args.toArray
      (1#64 : BitVec 64).toNat σ := by
    rw [hdi1]; rfl
  have h12k : s.regs.r12.toBitVec.toNat = args.length := by rw [h12, hlen]
  have h1k : (1#64 : BitVec 64).toNat ≤ args.length := by rw [hlen]; simpa using hkk1
  have h11 : 1 ≤ (1#64 : BitVec 64).toNat := by decide
  have hrdB : RdOK y.B (4 * x.img.us.length) := RdOK.of_wr hacc.1.2.1
  simp only [LBodyMemG]
  rw [← h15]
  have hmP : ∀ m' : DataMem, SepProp.Satisfies
      (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ lamP V y x φ xc F args r0 kk) m' →
      ∀ s1 : MachineData, SepProp.Satisfies (PeelMem (lamG V y x σ φ xc F args b r0 kk s1)) m' := by
    intro m' hm' s1
    refine SepProp.Satisfies.mono ?_ hm'
    simp only [PeelMem, lamG]
    rw [h15]
    xent
  xrun hk stops ["unfold_whnf_c__peel"]
  all_goals try refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb4 rfl) ?_
  ·
    rename_i hrc
    have hrcN := congrArg BitVec.toNat hrc
    refine exit_end (fun m' hm' => ⟨hpre, Or.inr ⟨rfl, ⟨h15, h12k, h11, h1k, hlb', hpeel1, hok, hrdB, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, Or.inl ?_, hmP m' hm' _⟩⟩)
    show (1#64 : BitVec 64).toNat = args.length
    omega
  ·
    rename_i hne hn6
    have hn6' : ¬ BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64
        (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 6#8 := by
      simpa using hn6
    refine exit_end (fun m' hm' => ⟨hpre, Or.inr ⟨rfl, ⟨h15, h12k, h11, h1k, hlb', hpeel1, hok, hrdB, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, Or.inr ⟨bv, hbv', ?_⟩, hmP m' hm' _⟩⟩)
    exact ConLecheX86.Prove.F7.WhnfCore.notlam_of_tag (fun h6 => hn6' ((tag6_iff htagb').mpr h6))
  ·
    rename_i hne h6
    have hne1 : (1#64 : BitVec 64) ≠ s.regs.r12.toBitVec := by simpa using hne
    have hne2 : (1#64 : BitVec 64).toNat ≠ s.regs.r12.toBitVec.toNat := fun h => hne1 (BitVec.eq_of_toNat_eq h)
    have hte : tagOf (Node.e bv) = 6 := (tag6_iff htagb').mp h6
    obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag hte
    refine exit_end (fun m' hm' => ⟨hpre, Or.inl ⟨rfl, ⟨⟨h15, h12k, h11, h1k, hlb', hpeel1, hok, hrdB, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, ?_, ty', bd', hbv'⟩, hmP m' hm' _⟩⟩)
    show (1#64 : BitVec 64).toNat < args.length
    omega

/-- **From `unfold_whnf_c__lbody` to the peel**: from every state there that `LBodyPre` and `LBodyMemG` admit, every
run reaches `LBodyOut`. -/
theorem lbody_peel0_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {β : Type}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk ty b : Nat) (args : List Handle)
    (r0 : BitVec 64) (s0 : MachineData) {s : MachineData}
    (hv : σ.store.viewE? v = some (.lam ty b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hpre : LBodyPre V y σ t v kk args r0 s0 s)
    (hmem : SepProp.Satisfies (LBodyMemG V y x φ xc F args r0 kk) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__lbody") s (LBodyOut V y x σ φ xc F t v kk b args r0 s0) :=
  (cutsLB V y x σ φ xc F t v kk args r0 s0).runs_label
    (fun i => match i with
      | .lbody => r_lbody V (lb_infix (lam_infix hk).choose_spec).choose_spec y x σ φ xc F t v kk ty b args r0 s0
          hv hrep hacc)
    .lbody rfl hpre hmem

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
