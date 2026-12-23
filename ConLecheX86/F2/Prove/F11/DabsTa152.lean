import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.Prove.Store.MkApp
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Heap.Store
import X86WP.Heap.LendContract
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Heap.Lend X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.TargetAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

namespace Ta152

open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)

theorem any_frame' {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb' {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame' hm

/-- Opening a `lendC` post: the lent part `D` beside four existentials and a pure fact. -/
theorem sat_open4 {β γ δ ε : Type} {A B D F : SepProp} {φ : β → γ → δ → ε → Prop}
    {C : β → γ → δ → ε → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ ((D ∗ C a b c d) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepConj_sepExists, sepExists_sepConj] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_pure_left_comm, sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm,
    sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

/-! ## The stack area in the pieces the frame uses -/

/-- **The frame**: the saved `r13` at `rsp - 8`, the 8 unused bytes of the 48-byte frame at `rsp - 16`, the
40-byte context block at `rsp - 56`, and the rest of the stack area below it. -/
theorem area_fr (lo r : BitVec 64) (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 56#64) 40 ∗
        memRegion lo (r.toNat - 56 - lo.toNat))) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e : r.toNat - lo.toNat = r.toNat - 56 - lo.toNat + 40 + 8 + 8 := by omega
  rw [e, memRegion_split lo _ 8 (by omega), memRegion_split lo _ 8 (by omega),
    memRegion_split lo _ 40 (by omega)]
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat) = r - 56#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a2 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat + 40) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a3 : lo + BitVec.ofNat 64 (r.toNat - 56 - lo.toNat + 40 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [a1, a2, a3]
  ac_rfl

/-- **The callee's return cell** taken off the top of what is left of the stack area at `rsp = r - 56`. -/
theorem area_call (lo r : BitVec 64) (h : lo.toNat + 64 ≤ r.toNat) :
    memRegion lo (r.toNat - 56 - lo.toNat) =
      memRegion (r - 64#64) 8 ∗ memRegion lo (r.toNat - 64 - lo.toNat) := by
  have hr := r.isLt
  have hl := lo.isLt
  have e : r.toNat - 56 - lo.toNat = r.toNat - 64 - lo.toNat + 8 := by omega
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 64 - lo.toNat) = r - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split lo _ 8 (by omega), a1]
  ac_rfl

/-- **The callee's return cell** off the top of the stack area at the caller's own stack pointer. -/
theorem area_ret8 (lo r : BitVec 64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have a1 : lo + BitVec.ofNat 64 (r.toNat - 8 - lo.toNat) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e8, show r.toNat - lo.toNat = r.toNat - 8 - lo.toNat + 8 from by omega,
    memRegion_split lo _ 8 (by omega), a1]
  ac_rfl

/-- A word list handed back as the bytes it occupies. -/
theorem words64_memRegion : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | w :: ws, a, h => by
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length from by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion a w)
      (words64_memRegion ws (a + BitVec.ofNat 64 8) (by omega))

/-- The 40 bytes of the context block as the five words the five stores write. -/
theorem region40_cells (a : BitVec 64) :
    memRegion a 40 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8))) := by
  have a2 : a + 8#64 + 8#64 = a + 16#64 := by bv_omega
  have a3 : a + 16#64 + 8#64 = a + 24#64 := by bv_omega
  have a4 : a + 24#64 + 8#64 = a + 32#64 := by bv_omega
  have e4 : memRegion (a + 24#64) 16 = memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 := by
    have h := memRegion_split (a + 24#64) 8 8 (by omega)
    rw [a4] at h; simpa using h
  have e3 : memRegion (a + 16#64) 24 = memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 16 := by
    have h := memRegion_split (a + 16#64) 8 16 (by omega)
    rw [a3] at h; simpa using h
  have e2 : memRegion (a + 8#64) 32 = memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 24 := by
    have h := memRegion_split (a + 8#64) 8 24 (by omega)
    rw [a2] at h; simpa using h
  have e1 : memRegion a 40 = memRegion a 8 ∗ memRegion (a + 8#64) 32 := by
    simpa using memRegion_split a 8 32 (by omega)
  rw [e1, e2, e3, e4]

/-- **The frame given back**: the saved `r13` cell, the 8 unused bytes, the context block and the callee's
return cell, folded back into the stack area the contract hands over at the return. -/
theorem frame_join (lo r v : BitVec 64) (cw : List (BitVec 64)) (hcw : cw.length = 5)
    (h : lo.toNat + 64 ≤ r.toNat) :
    (((r - 8#64) ↦₆₄ v) ∗ (memRegion (r - 16#64) 8 ∗ (((r - 56#64) ↦₆₄* cw) ∗
        (memRegion (r - 64#64) 8 ∗ memRegion lo (r.toNat - 64 - lo.toNat))))) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  rw [area_fr lo r (by omega), area_call lo r h]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _)
    (sepConj_mono ?_ (entails_refl _)))
  have h5 := words64_memRegion cw (r - 56#64) (by rw [hcw]; omega)
  rw [hcw] at h5
  simpa using h5

/-- The five words of the context block as the five stores leave them. -/
theorem ctx_cells (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    (a ↦₆₄* [w0, w1, w2, w3, w4]) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗
        ((a + 32#64) ↦₆₄ w4)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show a + 8#64 + 8#64 + 8#64 + 8#64 = a + 32#64 from by bv_omega,
    show a + 8#64 + 8#64 + 8#64 = a + 24#64 from by bv_omega,
    show a + 8#64 + 8#64 = a + 16#64 from by bv_omega]

/-- The stack area in the pieces the entry's own stores use: the saved `r13` cell at `r - 8`, the 8 unused
bytes at `r - 16`, the five words of the context block from `r - 56` up, and the rest below. -/
theorem area_fr7 (lo r : BitVec 64) (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 56#64) 8 ∗
        (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
          (memRegion (r - 24#64) 8 ∗ memRegion lo (r.toNat - 56 - lo.toNat))))))) := by
  rw [area_fr lo r h, region40_cells (r - 56#64),
    show r - 56#64 + 8#64 = r - 48#64 from by bv_omega,
    show r - 56#64 + 16#64 = r - 40#64 from by bv_omega,
    show r - 56#64 + 24#64 = r - 32#64 from by bv_omega,
    show r - 56#64 + 32#64 = r - 24#64 from by bv_omega]
  ac_rfl

/-- The context block as the five cells the five stores leave, at the addresses the stepped code computes. -/
theorem ctx_cells7 (r : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 64) :
    ((r - 56#64) ↦₆₄* [w0, w1, w2, w3, w4]) =
      ((r - 56#64) ↦₆₄ w0) ∗ (((r - 48#64) ↦₆₄ w1) ∗ (((r - 40#64) ↦₆₄ w2) ∗
        (((r - 32#64) ↦₆₄ w3) ∗ ((r - 24#64) ↦₆₄ w4)))) := by
  rw [ctx_cells (r - 56#64), show r - 56#64 + 8#64 = r - 48#64 from by bv_omega,
    show r - 56#64 + 16#64 = r - 40#64 from by bv_omega,
    show r - 56#64 + 24#64 = r - 32#64 from by bv_omega,
    show r - 56#64 + 32#64 = r - 24#64 from by bv_omega]

/-! ## `NoRO` of the cells the caller keeps of the walk's post -/

theorem hotCells_noRO (S o0 o1 o2 o3 o4 : BitVec 64) (h : HotImg) :
    SepProp.NoRO (HotCells S o0 o1 o2 o3 o4 h) := by
  have w32 : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
      SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
    intro vs
    induction vs with
    | nil => intro a; exact SepProp.NoRO.emp
    | cons v vs ih => intro a; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold HotCells
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
      ((SepProp.NoRO.pointsTo64 _ _).sepConj (w32 h.slots h.base)))))

theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  have w32 : ∀ (vs : List (BitVec 32)) (a : BitVec 64), SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
    intro vs
    induction vs with
    | nil => intro a; exact SepProp.NoRO.emp
    | cons v vs ih => intro a; exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 HotCellsApp2
  exact (w32 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    (((hotCells_noRO _ _ _ _ _ _ _).sepConj
      ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
        (SepProp.NoRO.pointsTo32 _ _)))).sepConj
      (((hotCells_noRO _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))).sepConj ((hotCells_noRO _ _ _ _ _ _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))))))))

theorem walkCells_noRO (S lim : BitVec 64) (gen : BitVec 32) (wbase : BitVec 64)
    (ws : List (BitVec 64)) : SepProp.NoRO (WalkCells S lim gen wbase ws) := by
  unfold WalkCells
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsToWords64 _ _)))

/-- A read-only assertion is lent as itself (its heaps are read-only byte cells already). -/
theorem lends_roPlain {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, Plain.of_mapped hm, h, hh,
    ⟨fun a c hca => ?_, hm⟩⟩
  obtain ⟨b, rfl⟩ := hc a c hca
  exact roImage_of_ro hca

variable [XHost]

theorem wpS_open4 {β γ δ ε : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B D F : SepProp}
    {φ : β → γ → δ → ε → Prop} {C : β → γ → δ → ε → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ ((D ∗ C a b c d) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((D ∗ (∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d)) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

/-! ## The walk called with the context block lent read-only -/

/-- What the entry OWNS of the records the walk reads: the context block it wrote (writable, in its own frame)
and the two read-only lists its caller lent it. -/
def goOwn {V : Tables2} (y : GoArgs V) : SepProp :=
  (y.ctx ↦₆₄* ctxWords y.ms y.p.k y.lvls y.hl y.hv.length) ∗ ((y.ms ↦₆₄ᵣ* y.msw) ∗ (y.hl ↦₃₂ᵣ* y.hv))

theorem lends_goOwn {V : Tables2} (y : GoArgs V) : Lends (goOwn y) y.ctxCells := by
  unfold goOwn ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.ctxCells
  exact Lends.sepConj (Lends.pointsToWords64 _ _)
    (lends_roPlain ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_words32RO _ _)))

/-- The walk's arguments at the call of `ib_target_abs_go`: the entry's own arguments, with the context block
in the entry's frame at `ctx`, and the generation `g` and the walk words `ws` the bump left. -/
def goY {V : Tables2} (x : TaArgs V) (ctx : BitVec 64) (g : BitVec 32) (ws : List (BitVec 64)) :
    GoArgs V :=
  ⟨x.st, x.img, x.vi, x.p, x.lvls, ctx, shMembers x.hdr, x.msw, x.hl, x.hv, x.lim, g, x.wbase, ws, x.lo⟩

/-- The rest of the walk's `pre`: everything but the records. -/
def goRest {V : Tables2} (y : GoArgs V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗
    WalkCells t.regs.r14.toBitVec y.lim y.gen y.wbase y.ws ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)

/-- What the caller keeps of the walk's `post`: all of it but the records (which come back as `goOwn`). -/
def goKeep {V : Tables2} (y : GoArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜taw y.names y.lvls y.holes t.regs.rdi.toBitVec.toNat y.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP y.names y.lvls y.holes st') absKind y.gen ws' ∧
      StampsLe y.gen ws' ∧ ∀ k, k < 16 → k ≠ absKind → LiveFrom k y.gen y.ws y.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec y.lim y.gen y.wbase ws' ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))

/-- **The walk's contract with the context block lent**: the caller hands `goOwn` over as the read-only
`ctxCells` and has it back, writable, at the return (`X86WP.Heap.meets_lend`). -/
def goLendC (V : Tables2) (dm : Nat) : Contract (GoArgs V) :=
  lendC (goC V dm) (fun y _ => goOwn y) goRest goKeep

theorem goLend_meets {V : Tables2} {dm : Nat}
    (hgo : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    (goLendC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go") := by
  refine meets_lend hgo (fun y _ => goOwn y) (fun y _ => y.ctxCells) goRest goKeep
    (fun y _ => lends_goOwn y) (fun y t => ?_) (fun y t s => ?_) (fun y t s => ?_)
  · simp only [goC, goRest]
    xent
  · simp only [goC, goKeep]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun ws' => pure_elim fun hφ => ?_
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro st'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro img'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro vi'))
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro ws'))
    refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
    refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap y.ctxCells))
    xent
  · simp only [goKeep]
    refine SepProp.NoRO.sepExists fun st' => SepProp.NoRO.sepExists fun img' =>
      SepProp.NoRO.sepExists fun vi' => SepProp.NoRO.sepExists fun ws' => ?_
    exact (SepProp.NoRO.pure _).sepConj ((storeCells_noRO _ _ _).sepConj ((V.noro _ _).sepConj
      ((walkCells_noRO _ _ _ _ _).sepConj (SepProp.NoRO.memRegion _ _))))

/-! ## The cuts of `ib_target_abs` -/

/-- The two cuts: the entry, and `ib_target_abs__run` at the generation `g` and the walk words `ws` (every slot
of kind 13 dead for the walk's own predicate, every other kind's live slots those of the entry). -/
inductive TaCut | entry | run (g : BitVec 32) (ws : List (BitVec 64))

/-- What holds at `ib_target_abs__run`: the frame is made, `r13` is saved at `rsp - 8` and still holds its entry
value, the context block is written, and the memo of kind 13 is empty at the generation `g`. -/
def runPre {V : Tables2} (dm : Nat) (x : TaArgs V) (t : MachineData) (g : BitVec 32)
    (ws : List (BitVec 64)) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.rdi = t.regs.rdi ∧
    Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (taC V dm).args x t ∧ (taC V dm).acc x t ∧
    X86WP.RdOK t.regs.rsp.toBitVec 8 ∧ ws.length = aWords ∧
    MemoOK (AbsP x.p.memberNames x.lvls (IbList.hs x.hv) x.st) absKind g ws ∧ StampsLe g ws ∧
    ∀ j, j < 16 → j ≠ absKind → LiveFrom j x.gen x.ws g ws

/-- The context block as the five stores leave it, in the frame at `rsp - 56`. -/
def ctxAt {V : Tables2} (x : TaArgs V) (r : BitVec 64) : SepProp :=
  ((r - 56#64) ↦₆₄* ctxWords (shMembers x.hdr) x.p.k x.lvls x.hl x.hv.length)

def taCuts {V : Tables2} (dm : Nat) (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts TaCut where
  lab
    | .entry => "ib_target_abs"
    | .run _ _ => "ib_target_abs__run"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (taC V dm).args x t ∧
        (taC V dm).acc x t ∧ X86WP.RdOK t.regs.rsp.toBitVec 8
    | .run g ws => fun s => runPre dm x t g ws s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((taC V dm).pre x t.noMem ∗ R))
    | .run g ws => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (ctxAt x t.regs.rsp.toBitVec ∗
            (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
              V.cells t.regs.r14.toBitVec x.vi ∗
              WalkCells t.regs.r14.toBitVec x.lim g x.wbase ws ∗
              ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
              memRegion x.lo (t.regs.rsp.toBitVec.toNat - 56 - x.lo.toNat)) ∗ R))))
  meas
    | .entry => fun _ => 1
    | .run _ _ => fun _ => 0

/-! ## The return -/

/-- **A return of `ib_target_abs`**: the contract's outcome from the cells after the walk, the frame undone. -/
theorem ta_ret {V : Tables2} {dm : Nat} {x : TaArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : taw x.p.memberNames x.lvls (IbList.hs x.hv) t.regs.rdi.toBitVec.toNat x.st =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      ∀ k, k < 16 → k ≠ absKind → LiveFrom k x.gen x.ws gen' ws')
    (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32)
    (hroom : x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat)
    (v : BitVec 64) (cw : List (BitVec 64)) (hcw : cw.length = 5)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v) ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
          (((t.regs.rsp.toBitVec - 56#64) ↦₆₄* cw) ∗
            (memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗
              memRegion x.lo (t.regs.rsp.toBitVec.toNat - 64 - x.lo.toNat)))))) ∗ R)) :
    (taC V dm).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left
    (entails_trans (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
      (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
        (frame_join x.lo t.regs.rsp.toBitVec v cw hcw hroom))))) ?_))) hm
  exact fun h hp => ⟨st', img', vi', gen', ws', (pure_intro hφ) h hp⟩

/-! ## The regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) {V : Tables2} {dm : Nat}
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (taCuts dm x R ra t).Region ((taC V dm).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsi, hdx, hcx, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hsia, hdxa, hcxa, himg, hvok, h32, hve, hshape, hhvl, hholes, hwsl, hwb, hst, hslack, hroom⟩ :=
    id hargs
  obtain ⟨hsacc, hvacc, hW, hRa, hRms, hRhl, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hhdrl, hshK, hshL, hmsn⟩ := id hshape
  have hrlt := t.regs.rsp.toBitVec.isLt
  have hspn : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have haln : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspn]; exact hal
  have hroom' : x.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspn]; exact hroom
  have hSA' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hspn]; exact hSA
  have hsacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hsacc
  have h532 : X86WP.WrOK (s.regs.r14.toBitVec + 532#64) 4 :=
    hsacc'.1.within (by
      rw [show s.regs.r14.toBitVec + 532#64 - s.regs.r14.toBitVec = 532#64 from by bv_omega]
      decide)
  have h928 : X86WP.RdOK (s.regs.r14.toBitVec + 928#64) 8 :=
    X86WP.RdOK.within_wr hsacc'.1 (by
      rw [show s.regs.r14.toBitVec + 928#64 - s.regs.r14.toBitVec = 928#64 from by bv_omega]
      decide)
  have hsh : 6 < x.hdr.length := by rw [hhdrl]; decide
  have h532r : X86WP.RdOK (s.regs.r14.toBitVec + 532#64) 4 := X86WP.RdOK.of_wr h532
  have hsin : s.regs.rsi.toBitVec = x.a := by rw [hsi]; exact hsia
  have hRa' : X86WP.RdOK s.regs.rsi.toBitVec 72 := by
    rw [hsin, show (72 : Nat) = 8 * x.hdr.length from by rw [hhdrl]; rfl]; exact hRa
  have hstk56 : StackAt 56 s.regs.rsp.toBitVec := hSA'.guard (by omega)
  have hw56 : X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) 64 := hstk56.2
  have hr56 : X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) 64 := hstk56.1
  have hw8 : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 8 :=
    hw56.within (by
      rw [show s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) = 48#64 from by
        bv_omega]
      decide)
  have hwctx : X86WP.WrOK (s.regs.rsp.toBitVec - 56#64) 40 :=
    hw56.within (by
      rw [show s.regs.rsp.toBitVec - 56#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) = 0#64 from by
        bv_omega]
      decide)
  have e56n : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ek : BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) =
      BitVec.ofNat 64 x.p.k := by
    have hv : (lo32 x.hdr 0).toNat = x.p.k := hshK
    simp only [lo32, BitVec.toNat_setWidth] at hv
    have hlt := (x.hdr.getD 0 0#64).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    omega
  have el : BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 32)) =
      BitVec.ofNat 64 x.lvls := by
    have hv : (hi32 x.hdr 3).toNat = x.lvls := hshL
    simp only [hi32, BitVec.toNat_setWidth] at hv
    have hlt := (x.hdr.getD 3 0#64 >>> 32).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ec : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.hv.length := by
    have h1 : s.regs.rcx.toBitVec.toNat = x.hv.length := by rw [hcx]; exact hcxa
    have hlt := s.regs.rcx.toBitVec.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h1]
    omega
  have ed : s.regs.rdx.toBitVec = x.hl := by rw [hdx]; exact hdxa
  rw [show (taC V dm).pre x t.noMem =
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ ShapeCells x.a x.hdr x.msw x.hl x.hv ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) from rfl]
  simp only [ShapeCells, WalkCells]
  rw [← h14, ← h15, ← hsp, ← hsia, ← hsi, area_fr7 x.lo s.regs.rsp.toBitVec (by omega)]
  xrun hk
  ·
    rename_i hc
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; omega
    have hb := memo_bump hst hnc
    xcut (.run (x.gen + 1#32) x.ws)
    · exact ⟨by first | (xnormt; rw [hspn]) | xnormt, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR,
        hwsl, hb.1 _ _ (by decide), hb.2.1, fun j hj _ => LiveFrom.bump hj hst hnc⟩
    · rw [ek, el, ec, ed] at hm
      simp only [ctxAt, ctxWords, WalkCells, ShapeCells]
      rw [ctx_cells7, ← h13, ← h14, ← h15, ← hsp, ← hsia, ← hsi]
      xsep hm
  ·
    have hwr := memo_wrap hwsl
    rw [ek, el, ec, ed, area_call x.lo s.regs.rsp.toBitVec (by omega)]
    xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗
          (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
            (((s.regs.rsp.toBitVec - 56#64) ↦₆₄* ctxWords (shMembers x.hdr) x.p.k x.lvls x.hl
                x.hv.length) ∗
              (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
                V.cells s.regs.r14.toBitVec x.vi ∗
                ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
                (s.regs.rsi.toBitVec ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.msw) ∗
                (x.hl ↦₃₂ᵣ* x.hv) ∗
                memRegion x.lo (s.regs.rsp.toBitVec.toNat - 64 - x.lo.toNat) ∗ R))))
    case hd => omega
    case hmem =>
      simp only [wrapC, ctxWords, shMembers, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 from by
        bv_omega, memRegion_zero, SepProp.emp_sepConj, ctx_cells7]
      xent
    case hal => xnormt; rw [e56n]; omega
    case hdf => xn hdf
    case hargs => exact ⟨hwsl, hwb⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hW, h532, h928⟩
    case hstk =>
      simp only [Reg64s.get64]
      have hb64 : StackArea x.lo (s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 8) := by
        rw [show s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 8
          = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 from by bv_omega]
        exact hSA'.below (n := 64) (by omega)
      refine hb64.guard (slack := 0) ?_
      have e : (s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 8).toNat =
          s.regs.rsp.toBitVec.toNat - 64 := by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [e]; omega
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', -, -, -, -, -⟩ := hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hdi'
      xcut (.run 1#32 (clearStamps x.ws))
      · exact ⟨by first | (xnormt; rw [hspn]) | xnormt, hdi'.trans hrdi,
          ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl,
          hkept, hal, hargs, hacc, hrR, (length_clearStamps _).trans hwsl, hwr.1 _ _ (by decide),
          hwr.2.1, fun j hj _ => LiveFrom.wrap hj hwsl⟩
      · simp only [ctxAt, WalkCells, ShapeCells]
        rw [← h13, ← h14, ← h15, ← hsp, ← hsia, ← hsi,
          area_call x.lo s.regs.rsp.toBitVec (by omega)]
        xsep hm

theorem r_run {k : Nat} (hk : XInfixAt code k) {V : Tables2} {dm : Nat}
    (hgo : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go"))
    (x : TaArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    (taCuts dm x R ra t).Region ((taC V dm).Outcome 0 x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hwl, hmemo, hsg, hlive⟩ := hpre
  obtain ⟨hsi, hdx, hcx, himg, hvok, h32, hve, hshape, hhvl, hholes, hwsl, hwb, hst, hslack, hroom⟩ :=
    id hargs
  obtain ⟨hsacc, hvacc, hW, hRa, hRms, hRhl, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hhdrl, hshK, hshL, hmsn⟩ := id hshape
  have hrlt := t.regs.rsp.toBitVec.isLt
  have e56 : (t.regs.rsp.toBitVec - 56#64).toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp, e56]
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hshK]; exact (lo32 x.hdr 0).isLt
  have hl32 : x.lvls < 2 ^ 32 := by rw [← hshL]; exact (hi32 x.hdr 3).isLt
  have hSA56 : StackAt 56 t.regs.rsp.toBitVec := hSA.guard (by omega)
  have hSAs : StackArea x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact hSA.below (by omega)
  have hrdict : X86WP.RdOK s.regs.rsp.toBitVec 40 := by
    have := hSA56.1
    rw [hsp]
    exact this.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; omega)
  simp only [ctxAt, ShapeCells, WalkCells]
  rw [show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 from by rw [hsp]; bv_omega,
    show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 from by rw [hsp]; bv_omega,
    show t.regs.rsp.toBitVec.toNat - 56 = s.regs.rsp.toBitVec.toNat from hspn.symm,
    show t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec from hsp.symm,
    show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 from by rw [hsp]; bv_omega]
  rw [← h14, ← h15, area_ret8 x.lo s.regs.rsp.toBitVec (by omega)]
  xrun hk
  xcallHe (goLend_meets hgo) with (goY x s.regs.rsp.toBitVec g ws) (frame := F)
  case F =>
    exact ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        (memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗ ((x.a ↦₆₄ᵣ* x.hdr) ∗ R)))
  case hd => omega
  case hmem =>
    simp only [goLendC, lendC, goOwn, goRest, goY, WalkCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    xnormt
    rw [hspn]
    omega
  case hdf => xn hdf
  case hargs =>
    simp only [goLendC, lendC, goC, goY, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.names, ConLecheX86.F2.Prove.F11.TargetAbs.GoArgs.holes, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    refine ⟨trivial, himg, hvok, ?_, ?_, hmsn, hk32, hl32, hhvl, hholes, hwl, hwb, hmemo, hsg, hslack⟩
    · rw [hrdi]; exact h32
    · rw [hrdi]; exact hve
  case hacc =>
    simp only [goLendC, lendC, goC, goY, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hsacc, hvacc, hW, hrdict, hRms, hRhl, hSAs.below (n := 8) (by rw [hspn]; omega)⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact (hSAs.below (n := 8) (by rw [hspn]; omega)).guard (by
      have : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [this, hspn]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb' (any_absorb' (any_absorb' (any_absorb' hm')))⟩))
  case hret =>
    intro s'' hres
    refine wpS_open4 (fun st' img' vi' ws' hφ => ?_)
    simp only [goOwn, goY, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    have hres' : s''.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      have h := hres; simp only [goLendC, lendC, goC, goY] at h; xnorm_at h; exact h
    xrun hk
    xend
    refine ta_ret st' img' vi' g ws' ?_ rfl ?_ hkept ?_ (by xnormt; exact hres') hroom
      t.regs.r13.toBitVec (ctxWords (shMembers x.hdr) x.p.k x.lvls x.hl x.hv.length) rfl ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · exact ⟨hbx, hbp, h12, rfl, h14, h15⟩
    · refine ⟨?_, hφ.2.1, hφ.2.2.1, ?_, hφ.2.2.2.2.1,
        hφ.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1,
        fun j hj hne => (hlive j hj hne).trans (hφ.2.2.2.2.2.2.2.2 j hj hne)⟩
      · have h1 := hφ.1
        xnorm_at h1
        xnormt
        rw [← hrdi]
        exact h1
      · have h2 := hφ.2.2.2.1
        xnorm_at h2
        rw [← h14]
        exact h2
    · simp only [WalkCells, ShapeCells]
      rw [show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 from by rw [hsp]; bv_omega,
        show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 from by rw [hsp]; bv_omega,
        show t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec - 8#64 from by rw [hsp]; bv_omega,
        show t.regs.rsp.toBitVec.toNat - 64 = (s.regs.rsp.toBitVec - 8#64).toNat from by
          have hlt := s.regs.rsp.toBitVec.isLt
          have h8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          omega,
        show t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec from hsp.symm,
        show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 from by rw [hsp]; bv_omega,
        ← h14, ← h15]
      xsep hm
    ·
      xnormt
      refine hSA56.1.within ?_
      have e : ((s.regs.rsp.toBitVec + 48#64) - (t.regs.rsp.toBitVec - BitVec.ofNat 64 56)).toNat = 48 := by
        rw [hsp]; bv_omega
      rw [e]
      omega

/-- **`ib_target_abs` meets `taC V dm`** on every host that holds the text at `k`, given `walk_wrap`'s contract
and the walk's. -/
theorem ta_meets_code {k : Nat} (hk : XInfixAt code k) {V : Tables2} {dm : Nat}
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hgo : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    (taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (taCuts dm x R ra t).runs_label (fun
    | .entry => r_entry hk hwrap x R ra t
    | .run g ws => r_run hk hgo x R ra t g ws)
    .entry rfl ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      hal, hargs, hacc, hstk.ret (by decide)⟩ hmem

theorem ib_target_abs_meets_of_go {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_abs k)
    (V : Tables2) (dm : Nat) (hkeep : TablesKeep2 V)
    (hdecl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (happ : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hpi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))

    (hlet : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let"))
    (hproj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hgo : (goC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs_go")) :
    (taC V dm).Meets 0 (Kraken.Labels.label! "ib_target_abs") :=
  ta_meets_code (code_eq_text ▸ hk) hwrap hgo

end Ta152

end ConLecheX86.F2.Prove.F11.TargetAbs
