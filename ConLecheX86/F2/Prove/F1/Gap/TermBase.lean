import ConLecheX86.F2.Prove.F1.MaskJump
import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.Prove.F1.PaApp
import ConLecheX86.F2.Store.Facts2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc NamAcc)
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)

namespace ConLecheX86.F2.Prove.F1.Gap

/-! ## The operands -/

/-- `cmpq cap, r; jae`: below the capacity, so inside the map. -/
theorem idx_lt {r : BitVec 64} {cap n : Nat} (hc : cap ≤ 2 ^ 32) (hn : cap ≤ n) (h : r.ult (BitVec.ofNat 64 cap) = true) : r.toNat < n := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  omega

/-- The word that is read at `r * 4` is the map's word at the id. -/
theorem idx_word {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (r * 4#64).toNat / 4 = r.toNat := by
  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega

/-- `testl r, r; je`: the word is not 0. -/
theorem word_ne {w : BitVec 32} (h : (w == 0#32) = false) : w ≠ 0#32 := by
  intro e; rw [e] at h; exact absurd h (by decide)

theorem word_reg (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := w.isLt; omega)]

/-! ## The model's step -/

theorem exprEntry_bind {p : PState} {j : Nat} {r : ExprRec} {h : Handle} {st' : Store} (hj : nextId p.exprs j = .ok ())
    (hn : exprNodeMkF2 p r = .ok (h, st')) : exprEntryF2 p j r = .ok { p with st := st', exprs := p.exprs.push h } := by
  unfold exprEntryF2
  rw [hj]
  simp only [bind, Except.bind, hn]
  rfl

/-- An expression's line whose id is free is renumbered: its place is the next one. -/
theorem term_step {m : RenMap} {i : Nat} {r : ExprRec} (hfree : m.exprs.free i = true) :
    renLine m (.expr i r) = some (.expr m.exprs.next (exprIds m.names.word m.levels.word m.exprs.word r), ren .expr m i) := by
  show (if m.exprs.free i then _ else _) = _
  rw [ite_eq_left hfree]
  rfl

/-! ## The regions -/

variable [XHost]

/-- The cut table of an applier without a loop. -/
def entryCuts (l : String) {α : Type} (c : Contract α) (d : Nat) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := l
  pre _ s := s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ c.args x s.noMem ∧ c.acc x s.noMem ∧
    StackAt d s.regs.rsp.toBitVec
  mem _ s := Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x t.noMem ∗ R))
  meas _ _ := 0

/-- One region from the entry is the contract. -/
theorem meets_entry {l : String} {α : Type} {c : Contract α} {d : Nat} (hd : d < 2 ^ 64)
    (h : ∀ x R ra t, (entryCuts l c d x R ra t).Region (c.Outcome d x R ra t) ()) : c.Meets d (Kraken.Labels.label! l) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (entryCuts l c d x R ra t).runs_label (fun _ => h x R ra t) () rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

variable {V : Tables2} {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}

/-- The contract's cells, from the registers. -/
theorem applyG_pre (x : GArgs V R) (t : MachineData) : (applyG V mk entry regs).pre x t.noMem =
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ GCells t.regs.r14.toBitVec x.ids x.g)) := rfl

/-- A give-up of an applier, the caller's cells kept. -/
theorem termG_end {d : Nat} {x : GArgs V R} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) : (applyG V mk entry regs).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

theorem term_tail {regs : ExprRec → MachineData → Prop} {d : Nat} (hd : d < 2 ^ 64) {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : IdTail.EndOK .expr P Q mask)
    {x : GArgs V ExprRec} {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hT : ∀ st, (applyG V LineRec.expr exprEntryF2 regs).Outcome d x R ra t st → T st)
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hstk : StackAt d t.regs.rsp.toBitVec) (hok : GapOK x.p x.m x.img x.ids x.g) (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec)
    (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : x.ids.ex.cells.getD x.i 0#32 = 0#32)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {h : Handle} (hax : s.regs.rax.toBitVec.toNat = h)
    (hnode : exprNodeMkF2 x.p (exprIds x.m.names.word x.m.levels.word x.m.exprs.word x.r) = .ok (h, st')) (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img')
    (hdec : (st'.decodeE h).isSome) (hvok : V.ok st' img' vi') (hva : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img') {k : BitVec 32}
    (hk : x.i < 2 ^ 28 → Covers x.ids.tab (mask x.ids x.i k) (NamesOf st' h)) :
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ GCellsK t.regs.r14.toBitVec x.ids x.g k)) ∗ R))) := by
  subst hax
  exact tail_end hend hd hT hok hcx hi h0 hsa hia hna hrsp hsaved hdf hkept hal hstk k hX hok' hdec hk hvok hva hgr
    (fun hfree hnext => ⟨_, exprIds x.m.names.word x.m.levels.word x.m.exprs.word x.r, term_step hfree, exprEntry_bind hnext hnode⟩) (fun m hm => Satisfies.mono (by xent) hm)

theorem term_tailA {regs : ExprRec → MachineData → Prop} {d : Nat} (hd : d < 2 ^ 64) {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : IdTail.EndOK .expr P Q mask)
    {x : GArgs V ExprRec} {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hT : ∀ st, (applyG V LineRec.expr exprEntryF2 regs).Outcome d x R ra t st → T st)
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hstk : StackAt d t.regs.rsp.toBitVec) (hok : GapOK x.p x.m x.img x.ids x.g) (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec)
    (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hi : x.i < x.ids.cap) (h0 : x.ids.ex.cells.getD x.i 0#32 = 0#32)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} {h : Handle} (hax : s.regs.rax.toBitVec.toNat = h)
    (hnode : exprNodeMkF2 x.p (exprIds x.m.names.word x.m.levels.word x.m.exprs.word x.r) = .ok (h, st')) (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img')
    (hdec : (st'.decodeE h).isSome) (hvok : V.ok st' img' vi') (hva : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hk : ∀ k, Covers x.ids.tab k (NamesOf st' h)) :
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ GCells t.regs.r14.toBitVec x.ids x.g)) ∗ R))) := by
  subst hax
  exact tail_endA hend hd hT hok hcx hi h0 hsa hia hna hrsp hsaved hdf hkept hal hstk hX hok' hdec hk hvok hva hgr
    (fun hfree hnext => ⟨_, exprIds x.m.names.word x.m.levels.word x.m.exprs.word x.r, term_step hfree, exprEntry_bind hnext hnode⟩) (fun m hm => Satisfies.mono (by xent) hm)

end ConLecheX86.F2.Prove.F1.Gap
