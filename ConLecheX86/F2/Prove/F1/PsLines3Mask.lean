import ConLecheX86.F2.Prove.F1.PsLines2Mem
import ConLecheX86.F2.Prove.F1.PsLines2Ahead
import ConLecheX86.F2.Prove.F1.PsLines2MaskMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r idx S : BitVec 64}

/-- **The load of an expression's mask.** -/
theorem lm_exm_rd (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hi : idx.toNat < q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868800#64) .W32 (q.ids.exm.getD idx.toNat 0#32) := by
  subst hS
  have h := ConLecheX86.Prove.Store.MemRd.of_words32_in (P := LoopMem dc x R ra t q g r) (a := xmB q.ids.ex.base) (vs := q.ids.exm)
    (by dsimp only [LoopMem, PCells, IdCells, MaskCells, toW]; xent) (xm_at q.ids.ex.base (idx := idx) (by omega)) (by omega) (by omega)
  rwa [show 4 * idx.toNat / 4 = idx.toNat by omega] at h

/-- **The load of the mask of the expression before.** -/
theorem lm_exm_rdp (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (h0 : 0 < idx.toNat) (hi : idx.toNat ≤ q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868804#64) .W32 (q.ids.exm.getD (idx.toNat - 1) 0#32) := by
  subst hS
  have h := ConLecheX86.Prove.Store.MemRd.of_words32_in (P := LoopMem dc x R ra t q g r) (a := xmB q.ids.ex.base) (vs := q.ids.exm)
    (by dsimp only [LoopMem, PCells, IdCells, MaskCells, toW]; xent) (xm_prev_at q.ids.ex.base (idx := idx) h0 (by omega)) (by omega) (by omega)
  rwa [show 4 * (idx.toNat - 1) / 4 = idx.toNat - 1 by omega] at h

/-- **The store of an expression's mask.** -/
theorem lm_exm_wr (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hi : idx.toNat < q.ids.xl) (v : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868800#64) .W32 v (Satisfies (LoopMem dc x R ra t (q.ahead idx.toNat v) g r)) := by
  subst hS
  have h := ConLecheX86.Prove.Store.MemWr.of_words32_in (v := v) (P := LoopMem dc x R ra t q g r) (a := xmB q.ids.ex.base) (vs := q.ids.exm)
    (by dsimp only [LoopMem, PCells, IdCells, MaskCells, toW]; xent) (xm_at q.ids.ex.base (idx := idx) (by omega)) (by omega) (by omega)
  rw [show 4 * idx.toNat / 4 = idx.toNat by omega] at h
  refine X86WP.Heap.MemWr.weaken h fun m hm => ?_
  dsimp only [LoopMem, PCells, IdCells, MaskCells, toW, PImg.ahead]
  xsep hm

/-- A stale count and a stale top do not touch the masks. -/
theorem ahead_qSt (q : PImg V (withTab W)) (c0 t0 n : Nat) (v : BitVec 32) :
    ({ q with img := { q.img with top := t0 }, ids := { q.ids with ne := c0 } } : PImg V (withTab W)).ahead n v =
      { q.ahead n v with img := { (q.ahead n v).img with top := t0 }, ids := { (q.ahead n v).ids with ne := c0 } } := rfl

end

section
variable {S b idx : BitVec 64} {A : Prop} {xl : Nat}

/-- The access to a mask. -/
theorem exm_ok (h : WrOK (xmB b) (4 * xl)) (hS : S = b) (hl : A ∧ xl ≤ 2 ^ 28) (hi : idx.toNat < xl) : WrOK (S + idx * 4#64 - 536868800#64) 4 := by
  subst hS; exact xm_ok h hl.2 hi

/-- The access to the mask before it. -/
theorem exm_okp (h : WrOK (xmB b) (4 * xl)) (hS : S = b) (hl : A ∧ xl ≤ 2 ^ 28) (h0 : 0 < idx.toNat) (hi : idx.toNat ≤ xl) : WrOK (S + idx * 4#64 - 536868804#64) 4 := by
  subst hS; exact xm_prev_ok h hl.2 h0 hi

end

/-! ### The same by the number -/

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r idx S b : BitVec 64} {A : Prop} {v xl : Nat}

omit [XHost] in
theorem ofNat_idx (hr : idx = BitVec.ofNat 64 v) (hv : v ≤ 2 ^ 28) : idx.toNat = v := by
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The mask of the expression `v`. -/
theorem lp_exm (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hr : idx = BitVec.ofNat 64 v) (hv : v < q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868800#64) .W32 (q.ids.exm.getD v 0#32) := by
  have e := ofNat_idx hr (Nat.le_trans (Nat.le_of_lt hv) hl.2)
  have h := lm_exm_rd (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (idx := idx) hS hl (by omega)
  rwa [e] at h

/-- The mask of the expression before `v`. -/
theorem lp_exmp (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hr : idx = BitVec.ofNat 64 v) (h0 : 0 < v) (hv : v ≤ q.ids.xl) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868804#64) .W32 (q.ids.exm.getD (v - 1) 0#32) := by
  have e := ofNat_idx hr (Nat.le_trans hv hl.2)
  have h := lm_exm_rdp (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (idx := idx) hS hl (by omega) (by omega)
  rwa [e] at h

/-- The mask of the expression `v` is written. -/
theorem lp_exm_wr (hS : S = q.ids.ex.base) (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hr : idx = BitVec.ofNat 64 v) (hv : v < q.ids.xl) (m : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 - 536868800#64) .W32 m (Satisfies (LoopMem dc x R ra t (q.ahead v m) g r)) := by
  have e := ofNat_idx hr (Nat.le_trans (Nat.le_of_lt hv) hl.2)
  have h := lm_exm_wr (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (idx := idx) hS hl (by omega) m
  rwa [e] at h

theorem lp_exmok (h : WrOK (xmB b) (4 * xl)) (hS : S = b) (hl : A ∧ xl ≤ 2 ^ 28) (hr : idx = BitVec.ofNat 64 v) (hv : v < xl) :
    WrOK (S + idx * 4#64 - 536868800#64) 4 :=
  exm_ok h hS hl (by rw [ofNat_idx hr (Nat.le_trans (Nat.le_of_lt hv) hl.2)]; exact hv)

theorem lp_exmokp (h : WrOK (xmB b) (4 * xl)) (hS : S = b) (hl : A ∧ xl ≤ 2 ^ 28) (hr : idx = BitVec.ofNat 64 v) (h0 : 0 < v) (hv : v ≤ xl) :
    WrOK (S + idx * 4#64 - 536868804#64) 4 :=
  exm_okp h hS hl (by rw [ofNat_idx hr (Nat.le_trans hv hl.2)]; exact h0) (by rw [ofNat_idx hr (Nat.le_trans hv hl.2)]; exact hv)

omit [XHost] in
/-- The word that was laid is the one that is read. -/
theorem ahead_get (q : PImg V W) {n : Nat} (m : BitVec 32) (h : n < q.ids.exm.length) : (q.ahead n m).ids.exm.getD n 0#32 = m := by
  rw [ahead_exm, List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

omit [XHost] in
/-- The masks of the numbers that are bound stay. -/
theorem ahead_ne (q : PImg V W) {n i : Nat} (m : BitVec 32) (h : i ≠ n) : (q.ahead n m).ids.exm.getD i 0#32 = q.ids.exm.getD i 0#32 := by
  rw [ahead_exm, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h), ← List.getD_eq_getElem?_getD]

end

end ConLecheX86.F2.Prove.F1.PsLines2
