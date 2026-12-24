import ConLecheX86.F2.Prove.F1.PsLines2MaskMem
import ConLecheX86.F2.Prove.F1.PsLines2TabMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-! ## The masks' cell while the word at 4044 is in use -/

/-- The masks' cell with the word `c` at 4044. -/
def MkC4 (S : BitVec 64) (macc c : BitVec 32) (mn ml : List (BitVec 32)) : SepProp :=
  ((S + 4032#64) ↦₃₂ macc) ∗ memRegion (S + 4040#64) 4 ∗ ((S + 4044#64) ↦₃₂ c) ∗ (X86WP.Heap.pointsToWords32 (S + 3112960#64) mn) ∗ (X86WP.Heap.pointsToWords32 (S + 3129344#64) ml)

example : True := by have := @MkC4.eq_1; trivial

theorem reg48 (S : BitVec 64) : memRegion (S + 4040#64) 8 = (memRegion (S + 4040#64) 4 ∗ memRegion (S + 4044#64) 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split (S + 4040#64) 4 4 (by decide), show S + 4040#64 + BitVec.ofNat 64 4 = S + 4044#64 by rw [BitVec.add_assoc]; rfl]

section
variable {P F : SepProp} {S : BitVec 64} {a c v : BitVec 32} {mn ml : List (BitVec 32)} {idx : BitVec 64}

/-- The word at 4044 given back. -/
theorem mk4_close : MkC4 S a c mn ml ⊢ MkCells S a mn ml := by
  unfold MkC4 MkCells
  rw [reg48, sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pts4 _ _)))

/-- The store of the word at 4044. -/
theorem mk4_wr (h : P ⊢ MkCells S a mn ml ∗ F) : X86WP.MemWr (Satisfies P) (S + 4044#64) .W32 c (Satisfies (MkC4 S a c mn ml ∗ F)) := by
  intro m hm
  have h1 := Satisfies.mono h hm
  unfold MkCells at h1
  rw [reg48] at h1
  have e : ∀ A B C D E : SepProp, ((A ∗ (B ∗ C) ∗ D ∗ E) ∗ F) = (C ∗ (A ∗ B ∗ D ∗ E ∗ F)) := by intros; ac_rfl
  rw [e] at h1
  obtain ⟨u, h1⟩ := open4 h1
  refine X86WP.Heap.MemWr.weaken (X86WP.Heap.MemWr.of_pts32 (v := c) (entails_refl _)) (fun m' hm' => ?_) m h1
  unfold MkC4
  rw [show ∀ A B C D E : SepProp, ((A ∗ B ∗ C ∗ D ∗ E) ∗ F) = (C ∗ (A ∗ B ∗ D ∗ E ∗ F)) by intros; ac_rfl]
  exact hm'

/-- The load of the word at 4044. -/
theorem mk4_rd (h : P ⊢ MkC4 S a c mn ml ∗ F) : X86WP.MemRd (Satisfies P) (S + 4044#64) .W32 c := by
  unfold MkC4 at h
  exact X86WP.Heap.MemRd.of_pts32 (F := ((S + 4032#64) ↦₃₂ a) ∗ memRegion (S + 4040#64) 4 ∗ (X86WP.Heap.pointsToWords32 (S + 3112960#64) mn) ∗
    (X86WP.Heap.pointsToWords32 (S + 3129344#64) ml) ∗ F) (entails_trans h (Entails.of_eq (by ac_rfl)))

/-- The store of the mask beside a number's text, the word at 4044 in use. -/
theorem mk4_num_wr (h : P ⊢ MkC4 S a c mn ml ∗ F) (hl : mn.length = 4096) (hb : idx.toNat < 4096) :
    X86WP.MemWr (Satisfies P) (S + idx * 4#64 + 3112960#64) .W32 v (Satisfies (MkC4 S a c (mn.set idx.toNat v) ml ∗ F)) := by
  have e4 : 4 * idx.toNat / 4 = idx.toNat := by omega
  unfold MkC4 at h ⊢
  have := X86WP.Heap.MemWr.of_words32_in (a := S + 3112960#64) (vs := mn) (v := v) (F := ((S + 4032#64) ↦₃₂ a) ∗ memRegion (S + 4040#64) 4 ∗ ((S + 4044#64) ↦₃₂ c) ∗
    X86WP.Heap.pointsToWords32 (S + 3129344#64) ml ∗ F) (entails_trans h (Entails.of_eq (by ac_rfl))) (mk_num_at S (idx := idx) (by omega)) (by omega) (by omega)
  rw [e4] at this
  exact X86WP.Heap.MemWr.weaken this fun m hm => Satisfies.mono (Entails.of_eq (by ac_rfl)) hm

end

/-! ## The loop's memory with `K` in the place of the masks -/

variable {V : Tables2} {W : RestView} [XHost]

/-- The loop's memory without the masks' cell. -/
def LoopR (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
  ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
  ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (enc x.ls).length)) ∗
  memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ RdTs t.regs.r14.toBitVec g) ∗ R)

example : True := by have := @LoopR.eq_1; trivial

/-- **The loop's memory with `K` in the place of the masks' cell.** -/
def LoopMemK (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd) (K : SepProp) (r : BitVec 64) : SepProp :=
  K ∗ LoopR dc x R ra t q g r

example : True := by have := @LoopMemK.eq_1; trivial

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {K K' : SepProp} {r idx S a : BitVec 64}

theorem loopMem_K : LoopMem dc x R ra t q g r = LoopMemK dc x R ra t q g (MkCells t.regs.r14.toBitVec g.macc g.mn g.ml) r := by
  unfold LoopMem LoopMemK LoopR
  rw [rdCells_mk]
  ac_rfl

theorem loopMemK_mono (h : K ⊢ K') : LoopMemK dc x R ra t q g K r ⊢ LoopMemK dc x R ra t q g K' r := sepConj_mono_left h

/-- A load of the masks' cell alone. -/
theorem K_rd {w : Width} {v : w.type} (h : ∀ F, X86WP.MemRd (Satisfies (K ∗ F)) a w v) : X86WP.MemRd (Satisfies (LoopMemK dc x R ra t q g K r)) a w v := h _

/-- A store into the masks' cell alone. -/
theorem K_wr {w : Width} {v : w.type} (h : ∀ F, X86WP.MemWr (Satisfies (K ∗ F)) a w v (Satisfies (K' ∗ F))) :
    X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q g K r)) a w v (Satisfies (LoopMemK dc x R ra t q g K' r)) := h _

theorem numK_key (hS : S = t.regs.r14.toBitVec) (v : BitVec 64) (hb : idx.toNat < g.kn.length) :
    X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q g K r)) (S + idx * 8#64 + 2097152#64) .W64 v
      (Satisfies (LoopMemK dc x R ra t q { g with kn := g.kn.set idx.toNat v } K r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_key_wr (ws := g.kn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMemK, LoopR, RdTs]; xent) hb) ?_
  intro m hm
  simp only [LoopMemK, LoopR, RdTs]
  xsep hm

theorem numK_val (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) (hb : 2 * idx.toNat < g.vn.length) :
    X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q g K r)) (S + idx * 8#64 + 2129920#64) .W32 v
      (Satisfies (LoopMemK dc x R ra t q { g with vn := g.vn.set (2 * idx.toNat) v } K r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_val_wr (vs := g.vn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMemK, LoopR, RdTs]; xent) hb) ?_
  intro m hm
  simp only [LoopMemK, LoopR, RdTs]
  xsep hm

theorem numK_len (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) (hb : 2 * idx.toNat + 1 < g.vn.length) :
    X86WP.MemWr (Satisfies (LoopMemK dc x R ra t q g K r)) (S + idx * 8#64 + 2129924#64) .W32 v
      (Satisfies (LoopMemK dc x R ra t q { g with vn := g.vn.set (2 * idx.toNat + 1) v } K r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_len_wr (vs := g.vn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMemK, LoopR, RdTs]; xent) hb) ?_
  intro m hm
  simp only [LoopMemK, LoopR, RdTs]
  xsep hm

/-- The loop's memory again: the masks' values are the ghost's. -/
theorem loopMemK_out {a : BitVec 32} {mn ml : List (BitVec 32)} (h : K ⊢ MkCells t.regs.r14.toBitVec a mn ml) :
    LoopMemK dc x R ra t q g K r ⊢ LoopMem dc x R ra t q { g with macc := a, mn := mn, ml := ml } r := by
  rw [loopMem_K]; exact loopMemK_mono h

/-! ### Loads and stores over the loop's memory itself -/

theorem lm_acc_rd (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + 4032#64) .W32 g.macc := by
  subst hS; rw [loopMem_K]; exact K_rd fun F => mk_acc_rd (entails_refl _)

theorem lm_acc_wr (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + 4032#64) .W32 v (Satisfies (LoopMem dc x R ra t q { g with macc := v } r)) := by
  subst hS; rw [loopMem_K, loopMem_K]; exact K_wr fun F => mk_acc_wr (entails_refl _)

theorem lm_num_rd (hS : S = t.regs.r14.toBitVec) (hl : g.mn.length = 4096) (hb : idx.toNat < 4096) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 + 3112960#64) .W32 (g.mn.getD idx.toNat 0#32) := by
  subst hS; rw [loopMem_K]; exact K_rd fun F => mk_num_rd (entails_refl _) hl hb

end

end ConLecheX86.F2.Prove.F1.PsLines2
