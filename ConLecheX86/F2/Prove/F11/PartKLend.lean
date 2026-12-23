import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.TierLend
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords fuelTop cStackSlack)
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The lending contract of an `rmC` callee -/

variable (V : KView) [XHost]

/-- What the caller keeps of an `rmC` post: all of it but the argument records (`sig.xcells`, read-only views the
caller lent or holds a copy of). The knot-form analogue of `lendKeep`. -/
def kLendKeep {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (a : KArgs V α)
    (t s : MachineData) : SepProp :=
  ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller passes beside the lent cells, at the ghost `y` (the pure fact pins the ghost). The knot-form
analogue of `lendPass`. -/
def kLendPass {α : Type} (y : KArgs V α) (X : SepProp) (a : KArgs V α) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ X ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

omit [XHost] in
theorem kLendKeep_noRO {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x)) (a : KArgs V α) (t s : MachineData) :
    SepProp.NoRO (kLendKeep V sig m a t s) := by
  unfold kLendKeep
  refine SepProp.NoRO.sepExists fun v => SepProp.NoRO.sepExists fun σ' => SepProp.NoRO.sepExists fun x' =>
    SepProp.NoRO.sepExists fun φ' => ?_
  exact (SepProp.NoRO.pure _).sepConj ((hcells _ _ _).sepConj ((KnotWords_noRO _ _ _ _).sepConj
    (SepProp.NoRO.memRegion _ _)))

/-- The callee's post gives what the caller keeps (the lent argument records go into `anyHeap`). -/
theorem post_kLendKeep {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β) (n : Nat)
    (a : KArgs V α) (t s : MachineData) :
    (rmC V sig m n).post a t s ⊢ kLendKeep V sig m a t s ∗ anyHeap := by
  simp only [rmC, kLendKeep]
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
`Lent ∗ X` being the callee's argument records at the ghost `y`. The knot-form analogue of `ibC_lend`. -/
theorem rmC_lend {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat} {f : Int64}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x))
    (hc : (rmC V sig m n).Meets 0 f) (y : KArgs V α) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (rmC V sig m n) (fun _ _ => Own) (kLendPass V y X) (kLendKeep V sig m)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (kLendPass V y X) (kLendKeep V sig m)
    (fun _ _ => hl) ?_ (post_kLendKeep V sig m n) (kLendKeep_noRO V hcells)
  intro a t
  simp only [kLendPass, rmC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hx)))
  xent

/-! ## The call rule -/

/-- **THE CALL RULE OF THE KNOT FORM WITH LENDING.** As `wpS_callK`, the argument records given as `Own ∗ X`:
`Own` lent read-only as `Lent`, `X` read-only already and duplicated (`hdup`), `Lent ∗ X` the callee's records. -/
theorem wpS_callK_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat}
    (hcells : ∀ S B x, SepProp.NoRO (KCells V S B x))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (rmC V sig m n).Meets 0 f) (y : KArgs V α) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ KAt V y y.x y.φ (Own ∗ X) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : β) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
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
    simp only [lendC, kLendKeep] at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [show ∀ (A B C D : SepProp), (A ∗ ((B ∗ (C ∗ D)) ∗ (X ∗ F))) = (C ∗ (A ∗ ((B ∗ D) ∗ (X ∗ F)))) from
      fun A B C D => by ac_rfl, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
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

/-- `xcallKL2 hcells hc with y Own Lent X (frame := f)`: a call to a knot-form (`rmC`) function with lending
(`wpS_callK_lend`); the goals left are named by its hypotheses (`hl hx hdup` besides `wpS_callK`'s). -/
syntax "xcallKL2 " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKL2 $hcells $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.wpS_callK_lend _ (F := ?$f:ident) $hcells (by xtgt) $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf
      ?hret ?hend)

end ConLecheX86.F2.Prove.F11
