import ConLecheX86.Prove.F11.TierCall
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F7.KFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11

/-! ## The atoms -/

theorem KnotWords_noRO (S lim : BitVec 64) (φ : Nat) (e : Bool) : SepProp.NoRO (KnotWords S lim φ e) := by
  unfold KnotWords LimitCell FuelCell TowerCell
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))

theorem IbRoom_noRO (S base top lim : BitVec 64) : SepProp.NoRO (IbRoom S base top lim) := by
  unfold IbRoom
  exact (SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo64 _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj (SepProp.NoRO.memRegion _ _)))

theorem words32_noRO (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih => rw [X86WP.Heap.pointsToWords32_cons]; exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

theorem lends_words32 (a : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a vs) (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (ih _)

theorem roPlain_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (pointsToWords32RO a vs) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32RO_nil]; exact ROPlain.emp
  | cons v vs ih => rw [pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

/-! ## The lending contract of an `ibC` callee -/

variable (T : TierI) [XHost]

/-- What the caller keeps of an `ibC` post: all of it but the argument records (`sig.xcells`, read-only views the
caller lent or holds a copy of). -/
def lendKeep {β γ : Type} (sig : ISig β γ) (m : β → EnvV → RM γ) (a : IArgs T β) (t s : MachineData) : SepProp :=
  ∃∗ v : γ, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64,
    ⌜m a.a a.fe a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep T.V (sig.view a.a a.fe v) x' σ' ∧ IGeom T a.x x' ∧
      KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl⌝ ∗
    (KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗
      sig.out a.a v s a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller passes beside the lent cells, at the ghost `y` (the pure fact pins the ghost). -/
def lendPass {β : Type} (y : IArgs T β) (X : SepProp) (a : IArgs T β) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ X ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

theorem lendKeep_noRO {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt')) (a : IArgs T β) (t s : MachineData) :
    SepProp.NoRO (lendKeep T sig m a t s) := by
  unfold lendKeep
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => SepProp.NoRO.sepExists fun rt' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((T.cells_noRO _ _ _).sepConj ((KnotWords_noRO _ _ _ _).sepConj
    ((IbRoom_noRO _ _ _ _).sepConj ((hout _ _ _ _ _).sepConj (SepProp.NoRO.memRegion _ _)))))

theorem post_lendKeep {β γ : Type} (sig : ISig β γ) (m : β → EnvV → RM γ) (a : IArgs T β) (t s : MachineData) :
    (ibC T sig m).post a t s ⊢ lendKeep T sig m a t s ∗ anyHeap := by
  simp only [ibC, lendKeep]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
    sepExists_elim fun rt' => pure_elim fun hφ => ?_
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro v))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro σ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro x'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro φ'))
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro rt'))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hφ))
  refine entails_trans ?_ (sepConj_mono_right (entails_anyHeap (sig.xcells a.a)))
  xent

/-- **An `ibC` callee met with lending**: the caller lends `Own` (read-only as `Lent`) and passes `X` beside it,
`Lent ∗ X` being the callee's argument records at the ghost `y`. -/
theorem ibC_lend {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ} {f : Int64}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt'))
    (hc : (ibC T sig m).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (ibC T sig m) (fun _ _ => Own) (lendPass T y X) (lendKeep T sig m)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (lendPass T y X) (lendKeep T sig m) (fun _ _ => hl) ?_
    (post_lendKeep T sig m) (lendKeep_noRO T hout)
  intro a t
  simp only [lendPass, ibC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hx))))
  xent

/-! ## The call rule -/

/-- **THE CALL RULE OF THE F11 FORM WITH LENDING.** As `wpS_callI`, the argument records given as `Own ∗ X`:
`Own` lent read-only as `Lent`, `X` read-only already and duplicated (`hdup`), `Lent ∗ X` the callee's records. -/
theorem wpS_callI_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {m : β → EnvV → RM γ}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt'))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibC T sig m).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt (Own ∗ X) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl)
    (hacc : KAcc T.V y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl) (hxacc : sig.xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      m y.a y.fe y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem →
      KRep T.V (sig.view y.a y.fe v) x' σ' → IGeom T y.x x' → KAcc T.V y.S y.B x' → y.σ.store.Ext σ'.store →
      φ' ≤ y.φ → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt T y x' φ' rt' ((Own ∗ X) ∗ sig.out y.a v (afterCall s s').noMem y.rt rt')
          s.regs.rsp.toBitVec F)))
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
  refine wpS_callR' htgt (ibC_lend T hout hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8) (by omega)
    (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗ X ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [IAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_right hdup))))) ?_
    xent
  ·
    refine ⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [lendC, lendKeep] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hacc', hext, hφ, hrt, hroom'⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' rt' hm hres hrep' hgeom hacc' hext hφ hrt hroom' mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb hm')
  ·
    refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- `xcallIL hout hc with y Own Lent X (frame := f)`: a call to an F11 function with lending
(`wpS_callI_lend`); the goals left are named by its hypotheses (`hl hx hdup` besides `wpS_callI`'s). -/
syntax "xcallIL " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIL $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callI_lend _ (F := ?$f:ident) $hout (by xtgt) $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
      ?hret ?hend)

end ConLecheX86.Prove.F11
