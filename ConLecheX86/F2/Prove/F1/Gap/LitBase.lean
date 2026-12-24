import ConLecheX86.F2.Prove.F1.MaskJump
import ConLecheX86.F2.Prove.F1.Gap.Tail
import ConLecheX86.F2.Prove.F1.Gap.Bufs
import ConLecheX86.F2.Prove.F1.ApplySteps
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.Prove.F1.PaBVar
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc NamAcc)
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Gap.Lit
open ConLecheX86.F2.Prove.F1.Gap
open ConLecheX86.F2.Prove.F1.IdTail

/-! ## The tests of an operand, and the model's step -/

/-- `cmpq cap, r; jae`: below the capacity. -/
theorem idx_lt {r : BitVec 64} {cap : Nat} (hc : cap ≤ 2 ^ 32) (h : r.ult (BitVec.ofNat 64 cap) = true) : r.toNat < cap := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  lia

/-- The word read at `r * 4` is the map's word at the id. -/
theorem idx_word {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (r * 4#64).toNat / 4 = r.toNat := by
  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; lia

/-- `testl r, r; je`: the word is not 0. -/
theorem word_ne {w : BitVec 32} (h : (w == 0#32) = false) : w ≠ 0#32 := by
  intro e; rw [e] at h; exact absurd h (by decide)

theorem word_reg (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := w.isLt; lia)]

theorem expr_step {p : PState} {m : RenMap} {i : Nat} {r : ExprRec} {h : Handle} {st' : Store} (hn : nextId p.exprs m.exprs.next = .ok ()) (hf : m.exprs.free i = true)
    (hmk : exprNodeMkF2 p (exprIds m.names.word m.levels.word m.exprs.word r) = .ok (h, st')) :
    ∃ j r', renLine m (.expr i r) = some (.expr j r', { m with exprs := m.exprs.bind i }) ∧ exprEntryF2 p j r' = .ok { p with st := st', exprs := p.exprs.push h } := by
  refine ⟨m.exprs.next, exprIds m.names.word m.levels.word m.exprs.word r, ?_, ?_⟩
  · unfold renLine; dsimp only; rw [ite_eq_left hf]
  · unfold exprEntryF2
    rw [hn]
    simp only [bind, Except.bind, hmk]
    rfl

variable [XHost]

/-- **The contract of an applier that reads a buffer** and gives it back as it was. -/
abbrev applyGB (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop) (B : R → MachineData → SepProp)
    (bacc : R → MachineData → Prop) (inv : PState → Prop) : Contract (GArgs V R) := applyBIG V mk entry regs B B bacc inv

variable {V : Tables2} {R' : Type} {mk : Nat → R' → LineRec} {entry : PState → Nat → R' → Except Exit PState} {regs : R' → MachineData → Prop} {B : R' → MachineData → SepProp}
  {bacc : R' → MachineData → Prop} {inv : PState → Prop}

omit [XHost] in
/-- Four parts of the memory go. -/
theorem drop4 {m : DataMem} {A B C D F : SepProp} (h : m ⊨ A ∗ (B ∗ (C ∗ (D ∗ F)))) : m ⊨ anyHeap ∗ F :=
  ConLecheX86.Prove.F1.Apply.drop3 (A := A ∗ B) (Satisfies.mono (Entails.of_eq (sepConj_assoc _ _ _).symm) h)

/-- The slot below the entry's stack pointer. -/
theorem push_wr {d : Nat} {r : BitVec 64} (hd : d + 16 < 2 ^ 64) (h : StackAt (d + 16) r) : WrOK (r - 8#64) 16 := by
  obtain ⟨-, h2⟩ := h
  refine h2.within ?_
  rw [show r - 8#64 - (r - BitVec.ofNat 64 (d + 16)) = BitVec.ofNat 64 (d + 16) - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- The memory at the entry, from the registers. -/
theorem gb_pre (x : GArgs V R') (t : MachineData) : (applyGB V mk entry regs B bacc inv).pre x t.noMem =
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (GCells t.regs.r14.toBitVec x.ids x.g ∗ B x.r t.noMem))) := rfl

/-- A give-up. -/
theorem gb_end {d : Nat} {x : GArgs V R'} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) : (applyGB V mk entry regs B bacc inv).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
theorem keep_bind (ids : IdImg) (i : Nat) (v : BitVec 32) (n : Nat) (k : BitVec 32) : IdKeep ids (Kind.expr.bind ids i v n k) := by constructor <;> first | rfl | exact .refl _

omit [XHost] in
/-- A term's handle is no 0 and has 32 bits. -/
theorem kid_word {st : Store} {img : StoreImg2} (h : StoreImgOK2 st img) {w : BitVec 64} (hd : (st.decodeE w.toNat).isSome = true) :
    (BitVec.setWidth 32 w).toNat = w.toNat ∧ BitVec.setWidth 32 w ≠ 0#32 := by
  obtain ⟨h1, -, h2⟩ := MkApp.kid_facts2 h hd
  have e : (BitVec.setWidth 32 w).toNat = w.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2]
  exact ⟨e, fun h0 => by rw [h0] at e; have : (0#32).toNat = 0 := rfl; lia⟩

omit [XHost] in
/-- The memory behind the last `popq`, put in the common end's order. -/
theorem gb_mem {r v a : BitVec 64} {dg : Nat} (hdg : dg + 16 < 2 ^ 64) {P S C G B F : SepProp} (h : P ⊢ ((r - 8#64) ↦₆₄ v) ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 16#64 - BitVec.ofNat 64 dg) dg ∗
    ((r ↦₆₄ a) ∗ (G ∗ (S ∗ (C ∗ (B ∗ F)))))))) : P ⊢ (r ↦₆₄ a) ∗ G ∗ (memRegion (r - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ S ∗ C ∗ B ∗ F) := by
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
  refine entails_trans h (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_)
  xent

set_option maxHeartbeats 2000000 in
theorem gb_tail {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK .expr P Q mask) {dg : Nat} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R'}
    {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hT : ∀ st, (applyGB V mk entry regs B bacc inv).Outcome (dg + 16) x R ra t st → T st)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec) (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hG : GapOK x.p x.m x.img x.ids x.g) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hi : x.i < x.ids.cap) (h0 : x.ids.ex.cells.getD x.i 0#32 = 0#32) {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hd : (st'.decodeE s.regs.rax.toBitVec.toNat).isSome = true) {k : BitVec 32} (hk : x.i < 2 ^ 28 → Covers x.ids.tab (mask x.ids x.i k) (NamesOf st' s.regs.rax.toBitVec.toNat))
    (hinv : inv { x.p with st := st', exprs := x.p.exprs.push s.regs.rax.toBitVec.toNat })
    (hstep : nextId x.p.exprs x.m.exprs.next = .ok () → x.m.exprs.free x.i = true → ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', { x.m with exprs := x.m.exprs.bind x.i }) ∧
      entry x.p j r' = .ok { x.p with st := st', exprs := x.p.exprs.push s.regs.rax.toBitVec.toNat }) :
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCellsK s.regs.r14.toBitVec x.ids x.g k ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ B x.r t.noMem ∗ R))) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  obtain ⟨hv, hv0⟩ := kid_word hok' hd
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hstk0 : StackAt 0 s.regs.rsp.toBitVec := by
    rw [hsp]
    obtain ⟨-, h2⟩ := hstk
    have h3 : WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) (0 + 8) := h2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    exact ⟨RdOK.of_wr h3, h3⟩
  obtain ⟨hfree, hnext, -⟩ := hG.ex.bind hG.cap hi h0 hv0
  refine tail_bind hend hcx hi hG.ex.len hG.cap hG.ex.le ⟨hG.masks.xlen, hG.masks.lim⟩ hG.masks.llen hS hia (by rw [h14]; exact hna) (by rw [hsp]; exact hal) hdf hstk0 (fun st hb hm => ?_)
  · refine hT _ (Or.inl ⟨rfl, ⟨hb.rsp.trans (congrArg (· + 8#64) hsp), hb.df, ?_, ?_⟩, ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hb.kept, trivial⟩)
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hb.saved
      exact ⟨c1.trans hbx, c2.trans hbp, c3.trans h12, c4.trans h13, c5.trans h14, c6.trans h15⟩
    · apply sysv_ret_mem (Nat.le_of_lt hdg)
      have hG' := hG.bindK .expr hX hok' (v := BitVec.setWidth 32 s.regs.rax.toBitVec) (by show (st'.decodeE (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat).isSome = true; rw [hv]; exact hd) hv0 hi h0
        (k := mask x.ids x.i k) (by rw [hv]; exact hk)
      rw [hv] at hG'
      refine Satisfies.mono ?_ hm
      rw [hsp, h14]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right img'
        (Entails.sepExists_right vi' (Entails.sepExists_right _ (Entails.sepExists_right _ (SepProp.pure_intro ⟨hstep hnext hfree, hG', hvok', hgr, StoreAcc2.of_grow hsa hgr, hva', hia, hinv,
          keep_bind _ _ _ _ _, (hstep hnext hfree).elim fun _ h => h.elim fun _ h => markOK_of (κ := .expr) h.1 _ _⟩)))))))))) 
      xent

theorem gb_tailA {P : Program} {Q : (MachineState → Prop) → MachineData → Prop} {mask : IdImg → Nat → BitVec 32 → BitVec 32} (hend : EndOK .expr P Q mask) {dg : Nat} (hdg : dg + 16 < 2 ^ 64) {x : GArgs V R'}
    {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} (hT : ∀ st, (applyGB V mk entry regs B bacc inv).Outcome (dg + 16) x R ra t st → T st)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hstk : StackAt (dg + 16) t.regs.rsp.toBitVec) (hcx : s.regs.rcx.toBitVec.toNat = x.i) (hG : GapOK x.p x.m x.img x.ids x.g) (hia : IdAcc x.ids) (hna : NamAcc t.regs.r14.toBitVec)
    (hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img) (hi : x.i < x.ids.cap) (h0 : x.ids.ex.cells.getD x.i 0#32 = 0#32) {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hX : Store.Ext x.p.st st') (hok' : StoreImgOK2 st' img') (hvok' : V.ok st' img' vi') (hva' : V.acc t.regs.r14.toBitVec vi') (hgr : Grow2 x.img img')
    (hd : (st'.decodeE s.regs.rax.toBitVec.toNat).isSome = true) (hk : ∀ k, Covers x.ids.tab k (NamesOf st' s.regs.rax.toBitVec.toNat))
    (hinv : inv { x.p with st := st', exprs := x.p.exprs.push s.regs.rax.toBitVec.toNat })
    (hstep : nextId x.p.exprs x.m.exprs.next = .ok () → x.m.exprs.free x.i = true → ∃ j r', renLine x.m (mk x.i x.r) = some (mk j r', { x.m with exprs := x.m.exprs.bind x.i }) ∧
      entry x.p j r' = .ok { x.p with st := st', exprs := x.p.exprs.push s.regs.rax.toBitVec.toNat }) :
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ GCells s.regs.r14.toBitVec x.ids x.g ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ B x.r t.noMem ∗ R))) := fun m hm => by
  obtain ⟨k, h⟩ := GCells.showK hm
  exact gb_tail hend hdg hT hsp hsv hdf hkept hal hstk hcx hG hia hna hsa hi h0 hX hok' hvok' hva' hgr hd (fun _ => hk _) hinv hstep m h

/-- Without a buffer it is `applyG`. -/
theorem applyG_of_gb {d : Nat} {e : Int64} (h : (applyGB V mk entry regs (fun _ _ => emp) (fun _ _ => True) (fun _ => True)).Meets d e) : (applyG V mk entry regs).Meets d e := by
  refine Contract.Meets.refine h (fun y t m R hargs hacc _ => ⟨y, emp, ?_, ⟨hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2, trivial⟩, ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2, trivial⟩, fun s => ?_,
    fun _ h => h, fun _ _ h => h⟩)
  · rw [sepConj_emp]
    show _ ⊢ StoreCells2 _ _ _ ∗ (V.cells _ _ ∗ (GCells _ _ _ ∗ emp))
    rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    refine sepExists_elim fun p' => sepExists_elim fun m' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => sepExists_elim fun g' => ?_
    refine Entails.sepExists_right p' (Entails.sepExists_right m' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ids' (Entails.sepExists_right g' ?_)))))
    rw [sepConj_emp]
    exact ConLecheX86.Prove.Twin.pure_mono (fun ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10⟩) _

end ConLecheX86.F2.Prove.F1.Gap.Lit
