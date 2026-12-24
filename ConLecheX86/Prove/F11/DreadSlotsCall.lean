import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.TierLend
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F7.KCall
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F11.DreadSlotsRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.Prove.F11.Dread.SlotsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

/-! ## `NoRO` of what `ib_class_read_minor` leaves -/

theorem slotCells_noRO (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : SepProp.NoRO (slotCells o sl P) := by
  cases sl <;>
  · unfold slotCells SlotCells
    exact (SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
      ((SepProp.NoRO.pointsTo32 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj (SepProp.NoRO.pointsTo64 _ _))))

theorem chunk_noRO (sl : ClassSlot) (u w P : BitVec 64) : SepProp.NoRO (chunk sl u w P) := by
  unfold chunk
  have hp : SepProp.NoRO (payloadCells sl P) := by
    cases sl with
    | motive k => exact words32_noRO _ _
    | minor c cn ihs => exact words32_noRO _ _
  exact (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.memRegion _ _).sepConj (hp.sepConj
    (SepProp.NoRO.memRegion _ _)))

theorem minorOut_noRO (o : BitVec 64) (v : Option ClassSlot) (rt rt' : BitVec 64) :
    SepProp.NoRO (minorOut o v rt rt') := by
  unfold minorOut
  split
  · exact SepProp.NoRO.sepExists fun P => (slotCells_noRO _ _ _).sepConj (chunk_noRO _ _ _ _)
  · exact (SepProp.NoRO.memRegion _ _).sepConj (SepProp.NoRO.memRegion _ _)

variable (T : TierI) [XHost]

/-! ## The lending contract of an `ibWC` callee -/

/-- What the caller passes beside the lent cells, with the written cells. -/
def lendPassW {β : Type} (y : IArgs T β) (X W : SepProp) (a : IArgs T β) (t : MachineData) : SepProp :=
  ⌜a = y⌝ ∗ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ (X ∗ W) ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

theorem ibWC_lend {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ}
    {wargs : IArgs T β → Prop} {f : Int64}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt'))
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp) (hl : Lends Own Lent)
    (hx : Lent ∗ X ⊢ sig.xcells y.a) :
    (lendC (ibWC T sig wpre m wargs) (fun _ _ => Own) (lendPassW T y X (wpre y.a)) (lendKeep T sig m)).Meets 0 f := by
  refine meets_lend hc (fun _ _ => Own) (fun _ _ => Lent) (lendPassW T y X (wpre y.a)) (lendKeep T sig m)
    (fun _ _ => hl) ?_ (post_lendKeep T sig m) (lendKeep_noRO T hout)
  intro a t
  simp only [lendPassW, ibWC]
  rw [sepConj_pure_left_comm]
  refine pure_elim fun ha => ?_
  subst ha
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (sepConj_mono_left hx)))))
  xent

theorem wpS_callIW_lend {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ} {wargs : IArgs T β → Prop}
    (hout : ∀ a v s rt rt', SepProp.NoRO (sig.out a v s rt rt'))
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (ibWC T sig wpre m wargs).Meets 0 f) (y : IArgs T β) (Own Lent X : SepProp)
    (hl : Lends Own Lent) (hx : Lent ∗ X ⊢ sig.xcells y.a) (hdup : X ⊢ X ∗ X)
    (hmem : P ⊢ IAt T y y.x y.φ y.rt ((Own ∗ X) ∗ wpre y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep T.V y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hw : wargs y)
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
  refine wpS_callR' htgt (ibWC_lend T hout hc y Own Lent X hl hx) (x := y) (F := X ∗ F) (D := 8) (by omega)
    (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((Own ∗ (⌜y = y⌝ ∗ (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (X ∗ wpre y.a) ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)))) ∗ (X ∗ F))
    rw [pure_sepConj_of_true rfl]
    simp only [IAt]
    rw [hsplit]
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono_left (sepConj_mono_right hdup)))))) ?_
    xent
  ·
    refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hw⟩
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

/-- `xcallIWL hout hc with y Own Lent X (frame := f)`: a call to an `ibWC` function with lending
(`wpS_callIW_lend`); the goals left are named by its hypotheses. -/
syntax "xcallIWL " term:max term:max " with " term:max term:max term:max term:max
  " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIWL $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_callIW_lend _ (F := ?$f:ident) $hout (by xtgt) $h
      $y $o $l $x ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc
      ?harea ?hal ?hdf ?hret ?hend)

/-! ## `env_find` from the F11 form, through an `EnvLink` -/

end ConLecheX86.Prove.F11.Dread.SlotsProof
