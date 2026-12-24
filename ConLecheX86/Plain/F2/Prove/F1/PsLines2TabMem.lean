import ConLecheX86.Plain.F2.Prove.F1.PsLines2Open

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F1.PsLines2

theorem slot12 (t : BitVec 64) : ((cMul * t) >>> 52).toNat = slot 12 t := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem ix_tab (S idx : BitVec 64) (A c : Nat) :
    S + idx * BitVec.ofNat 64 8 + BitVec.ofNat 64 (A + c) = S + BitVec.ofNat 64 A + BitVec.ofNat 64 (8 * idx.toNat + c) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := idx.isLt
  omega

section
variable {P F : SepProp} {S idx ea e : BitVec 64}

theorem tab_rd64 {ws : List (BitVec 64)} (A : Nat) (hk : ea = e) (hf : IxForm e S idx 8 A)
    (h : P ⊢ ((S + BitVec.ofNat 64 A) ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD idx.toNat 0#64) := by
  subst hk; simp only [IxForm] at hf; subst hf
  have e := ix_tab S idx A 0
  rw [Nat.add_zero, Nat.add_zero] at e
  rw [WordList.words_cell _ ws _ hb, sepConj_assoc] at h
  rw [e]
  exact MemRd.of_pts64 h

theorem tab_wr64 {ws : List (BitVec 64)} {v : BitVec 64} (A : Nat) (hk : ea = e) (hf : IxForm e S idx 8 A)
    (h : P ⊢ ((S + BitVec.ofNat 64 A) ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies (((S + BitVec.ofNat 64 A) ↦₆₄* ws.set idx.toNat v) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  have e := ix_tab S idx A 0
  rw [Nat.add_zero, Nat.add_zero] at e
  rw [e]
  exact MemWr.of_words64_word64 h hb

theorem tab_rd32 {vs : List (BitVec 32)} (A c : Nat) (hk : ea = e) (hf : IxForm e S idx 8 (A + 4 * c))
    (h : P ⊢ ((S + BitVec.ofNat 64 A) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat + c < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (2 * idx.toNat + c) 0#32) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [ix_tab, show 8 * idx.toNat + 4 * c = 4 * (2 * idx.toNat + c) by omega]
  rw [WordList.words32_cell _ vs _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

theorem tab_wr32 {vs : List (BitVec 32)} {v : BitVec 32} (A c : Nat) (hk : ea = e) (hf : IxForm e S idx 8 (A + 4 * c))
    (h : P ⊢ ((S + BitVec.ofNat 64 A) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat + c < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (((S + BitVec.ofNat 64 A) ↦₃₂* vs.set (2 * idx.toNat + c) v) ∗ F)) := by
  subst hk; simp only [IxForm] at hf; subst hf
  rw [ix_tab, show 8 * idx.toNat + 4 * c = 4 * (2 * idx.toNat + c) by omega]
  rw [WordList.words32_cell _ vs _ hb, sepConj_assoc] at h
  refine MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set _ vs _ hb v] at hm
  exact hm

/-! ## The number table -/

@[xside] theorem num_key_rd {ws : List (BitVec 64)} (hk : ea = e) (hf : IxForm e S idx 8 2097152)
    (h : P ⊢ ((S + 2097152#64) ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD idx.toNat 0#64) := tab_rd64 2097152 hk hf h hb
@[xside] theorem num_key_wr {ws : List (BitVec 64)} {v : BitVec 64} (hk : ea = e) (hf : IxForm e S idx 8 2097152)
    (h : P ⊢ ((S + 2097152#64) ↦₆₄* ws) ∗ F) (hb : idx.toNat < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies (((S + 2097152#64) ↦₆₄* ws.set idx.toNat v) ∗ F)) :=
  tab_wr64 2097152 hk hf h hb
@[xside] theorem num_val_rd {vs : List (BitVec 32)} (hk : ea = e) (hf : IxForm e S idx 8 2129920)
    (h : P ⊢ ((S + 2129920#64) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (2 * idx.toNat) 0#32) := tab_rd32 2129920 0 hk hf h hb
@[xside] theorem num_len_rd {vs : List (BitVec 32)} (hk : ea = e) (hf : IxForm e S idx 8 2129924)
    (h : P ⊢ ((S + 2129920#64) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD (2 * idx.toNat + 1) 0#32) := tab_rd32 2129920 1 hk hf h hb
@[xside] theorem num_val_wr {vs : List (BitVec 32)} {v : BitVec 32} (hk : ea = e) (hf : IxForm e S idx 8 2129920)
    (h : P ⊢ ((S + 2129920#64) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (((S + 2129920#64) ↦₃₂* vs.set (2 * idx.toNat) v) ∗ F)) :=
  tab_wr32 2129920 0 hk hf h hb
@[xside] theorem num_len_wr {vs : List (BitVec 32)} {v : BitVec 32} (hk : ea = e) (hf : IxForm e S idx 8 2129924)
    (h : P ⊢ ((S + 2129920#64) ↦₃₂* vs) ∗ F) (hb : 2 * idx.toNat + 1 < vs.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies (((S + 2129920#64) ↦₃₂* vs.set (2 * idx.toNat + 1) v) ∗ F)) :=
  tab_wr32 2129920 1 hk hf h hb

end

/-- The access to a place of a table: eight bytes at `A + 8 * i` inside the window of the reader's memory. -/
theorem tab_wrok [XHost] {S idx : BitVec 64} (h : RdTabAcc S) (A n : Nat) (h1 : 2097152 ≤ A)
    (h2 : A + 8 * idx.toNat + n ≤ 2425024) : X86WP.WrOK (S + idx * 8#64 + BitVec.ofNat 64 A) n := by
  have e := ix_tab S idx A 0
  rw [Nat.add_zero, Nat.add_zero] at e
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, e, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact rdTab_wr h _ n (by omega) h2

/-! ## The three stores of a number put into its table, over the loop's memory -/

section
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove ConLecheX86.Prove.F1
variable {V : Tables2} {W : RestView} [XHost] {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData}
  {q : PImg V (withTab W)} {g : Rd} {r idx S : BitVec 64}

theorem num_put_key (hS : S = t.regs.r14.toBitVec) (v : BitVec 64) (hb : idx.toNat < g.kn.length) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 8#64 + 2097152#64) .W64 v
      (Satisfies (LoopMem dc x R ra t q { g with kn := g.kn.set idx.toNat v } r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_key_wr (ws := g.kn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; xent) hb) ?_
  intro m hm
  simp only [LoopMem, RdCells]
  xsep hm

theorem num_put_val (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) (hb : 2 * idx.toNat < g.vn.length) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 8#64 + 2129920#64) .W32 v
      (Satisfies (LoopMem dc x R ra t q { g with vn := g.vn.set (2 * idx.toNat) v } r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_val_wr (vs := g.vn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; xent) hb) ?_
  intro m hm
  simp only [LoopMem, RdCells]
  xsep hm

theorem num_put_len (hS : S = t.regs.r14.toBitVec) (v : BitVec 32) (hb : 2 * idx.toNat + 1 < g.vn.length) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 8#64 + 2129924#64) .W32 v
      (Satisfies (LoopMem dc x R ra t q { g with vn := g.vn.set (2 * idx.toNat + 1) v } r)) := by
  subst hS
  refine X86WP.Heap.MemWr.weaken (num_len_wr (vs := g.vn) rfl (IxForm.intro _ _ _ _) (by simp only [LoopMem, RdCells]; xent) hb) ?_
  intro m hm
  simp only [LoopMem, RdCells]
  xsep hm

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
