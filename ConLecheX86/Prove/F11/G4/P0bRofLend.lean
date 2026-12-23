import ConLecheX86.Prove.F7.KCall
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.TierLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.G4.RofLend

/-! ## The atoms -/

theorem knotWords_noRO (S lim : BitVec 64) (φ : Nat) (e : Bool) : SepProp.NoRO (KnotWords S lim φ e) := by
  unfold KnotWords LimitCell FuelCell TowerCell
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))

/-- The heap layer's owned u32 cells lend as the read-only cells. -/
theorem lends_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

/-- The read-only cells of an owned list's words are its `HsRO`. -/
theorem hsRO_of_words [XHost] {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (hv : vs.map BitVec.toNat = hs) (hr : RdOK L (4 * vs.length)) :
    pointsToWords32RO L vs ∗ emp ⊢ ConLecheX86.Prove.F11.HsRO L hs := by
  rw [sepConj_emp]
  unfold ConLecheX86.Prove.F11.HsRO
  exact entails_trans (pure_intro (show vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length) from ⟨hv, hr⟩))
    (sepExists_intro (P := fun vs : List (BitVec 32) =>
      ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ pointsToWords32RO L vs) vs)

/-! ## The lending contract of an `rmC` callee -/

section KLend

variable (V : KView) [XHost]

/-- What the caller keeps of an `rmC` post: all of it but the argument records. -/
def klendKeep {β γ : Type} (sig : KSig β γ) (m : β → EnvV → Bool → RM γ) (a : KArgs V β) (t s : MachineData) :
    SepProp :=
  ∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller passes beside the lent cells, at the ghost `y` (the pure fact pins the ghost). -/
def klendPass {β : Type} (y : KArgs V β) (X : SepProp) (a : KArgs V β) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ X ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

omit [XHost] in
theorem klendKeep_noRO {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x)) (a : KArgs V β) (t s : MachineData) :
    SepProp.NoRO (klendKeep V sig m a t s) := by
  unfold klendKeep
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((hcells _ _ _).sepConj ((knotWords_noRO _ _ _ _).sepConj
    (SepProp.NoRO.memRegion _ _)))

theorem post_klendKeep {β γ : Type} (sig : KSig β γ) (m : β → EnvV → Bool → RM γ) (n : Nat) (a : KArgs V β)
    (t s : MachineData) :
    (rmC V sig m n).post a t s ⊢ klendKeep V sig m a t s ∗ anyHeap := by
  simp only [rmC, klendKeep]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    pure_elim fun hφ => ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (sig.xcells a.a)))
  xent

/-- **An `rmC` callee met with lending**: the caller lends `Own` (read-only as `Lent`) and passes `X` beside it,
`Lent ∗ X` being the callee's argument records at the ghost `y`. -/
theorem rmC_lend {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ} {n : Nat} {f : Int64}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x))
    (hc : (rmC V sig m n).Meets 0 f) (y : KArgs V β) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (rmC V sig m n) (fun _ _ => Own) (klendPass V y X) (klendKeep V sig m)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (klendPass V y X) (klendKeep V sig m) (fun _ _ => hl) ?_
    (post_klendKeep V sig m n) (klendKeep_noRO V hcells)
  intro a t
  simp only [klendPass, rmC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hx)))
  xent

/-! ## The call rule -/

/-- **THE CALL RULE OF THE KNOT FORM WITH LENDING.** As `wpS_callK`, the argument records given as `Own ∗ X`:
`Own` lent read-only as `Lent`, `X` read-only already and duplicated (`hdup`), `Lent ∗ X` the callee's records;
after the return the caller has `Own ∗ X` again. -/
theorem wpS_callK_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSig β γ} {m : β → EnvV → Bool → RM γ} {n : Nat}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmC V sig m n).Meets 0 f) (y : KArgs V β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ KAt V y y.x y.φ (Own ∗ X) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (Own ∗ X) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt (rmC_lend V hcells hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8) (by omega)
    (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ X ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [KAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right hdup)))) ?_
    xent
  ·
    refine ⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, klendKeep] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- `xcallKL hcells hc with y Own Lent X (frame := f)`: a call to a knot-form function with lending
(`wpS_callK_lend`); the goals left are named by its hypotheses (`hl hx hdup` besides `wpS_callK`'s). -/
syntax "xcallKL " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKL $hcells $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.G4.RofLend.wpS_callK_lend _ (F := ?$f:ident) $hcells (by xtgt) $h $y
      $o $l $x ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf
      ?hret ?hend)

end KLend

end ConLecheX86.Prove.F11.G4.RofLend
