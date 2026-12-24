import ConLecheX86.F2.Prove.F1.Gap.FarArea
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.Lines (splitLines enc)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (streamR)
open ConLecheX86.Prove.Twin (IdKeepW)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.FrViewC16 (FrArgs)

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The number of words of the list's area. -/
def farWords (sm : BitVec 64) : Nat := 2 * 2 ^ farTop sm

/-- What stands in the list's memory between two streams at the mark `g`. -/
def FarFreeAt (sm : BitVec 64) (g : Bool) (c : BitVec 64 × BitVec 64 × BitVec 64) (ws : List (BitVec 64)) : Prop :=
  ws.length = farWords sm ∧ (g = false → c = (0#64, 0#64, 0#64) ∧ AreaFree ws)

/-- The list's words and its area, without `S_SMALL`. -/
def FarRest (S sm : BitVec 64) (g : Bool) : SepProp :=
  ∃∗ c : BitVec 64 × BitVec 64 × BitVec 64, ∃∗ ws : List (BitVec 64), ⌜FarFreeAt sm g c ws⌝ ∗ AreaCells S (farPlace S sm) c ws

/-- **The list's memory between two streams.** -/
def FarMem (S sm : BitVec 64) (g : Bool) : SepProp := ((S + 2184#64) ↦₆₄ sm) ∗ FarRest S sm g

/-- **At the start**: the list's words of the state block are 0, and so is the area. -/
theorem farRest_zero (S sm : BitVec 64) :
    (((S + 3720#64) ↦₆₄ 0#64) ∗ ((S + 3728#64) ↦₆₄ 0#64) ∗ ((S + 3736#64) ↦₆₄ 0#64)) ∗
        (((S + 3776#64) ↦₆₄ 0#64) ∗ ((S + 3784#64) ↦₆₄ 0#64) ∗ ((S + 3792#64) ↦₆₄ 0#64)) ∗
        (((S + 3800#64) ↦₆₄ 0#64) ∗ ((S + 3808#64) ↦₆₄ 0#64) ∗ ((S + 3816#64) ↦₆₄ 0#64)) ∗
        (farPlace S sm ↦₆₄* List.replicate (farWords sm) 0#64) ⊢ FarRest S sm false := by
  refine entails_trans ?_ (sepExists_intro (0#64, 0#64, 0#64))
  refine entails_trans ?_ (sepExists_intro (List.replicate (farWords sm) 0#64))
  refine entails_trans ?_ (pure_intro ⟨List.length_replicate, fun _ => ⟨rfl, fun s hs => ?_⟩⟩)
  · unfold AreaCells
    have h1 := three_region (S + 3720#64) 0#64 0#64 0#64
    have h2 := three_region (S + 3776#64) 0#64 0#64 0#64
    rw [show S + 3720#64 + 8#64 = S + 3728#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3720#64 + 16#64 = S + 3736#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
    rw [show S + 3776#64 + 8#64 = S + 3784#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show S + 3776#64 + 16#64 = S + 3792#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
    refine entails_trans (sepConj_mono h1 (sepConj_mono_left h2)) (Entails.of_eq ?_)
    ac_rfl
  · rw [List.length_replicate] at hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

variable [XHost]

open Std Std.ExtHashMap in
/-- **A ghost value read off the lent memory**: a contract is met when it is met with the memory opened at every value. -/
theorem meets_open {β ι : Type} {c : Contract β} {P : β → ι → MachineData → SepProp} {φ : β → ι → Prop} {d : Nat} {e : Int64}
    (hpre : ∀ y t, c.pre y t ⊢ ∃∗ i, ⌜φ y i⌝ ∗ P y i t)
    (h : ∀ i, ({ c with pre := fun y t => P y i t, args := fun y t => c.args y t ∧ φ y i } : Contract β).Meets d e) : c.Meets d e := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, m1, m2, hu, hi, ha, m3, m4, hu', hi', hb, hsat⟩ := hcall
  obtain ⟨hh, hp, hk⟩ := Satisfies.mono (sepConj_mono_left (hpre y t.noMem)) hsat
  rw [sepExists_sepConj] at hp
  obtain ⟨i, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  exact h i y R ra t ⟨hal, hdf, m1, m2, hu, hi, ha, m3, m4, hu', hi', hb, hh, hp.2, hk⟩ ⟨hargs, hp.1⟩ hacc hstk

/-- The access to it, and to the names' table of the masks. -/
def FarMemAcc (S sm : BitVec 64) : Prop := WrOK S 4096 ∧ WrOK (farPlace S sm) (8 * farWords sm) ∧ ConLecheX86.Prove.F1.Apply.NamAcc S

/-- The ghost values of `fr_parse`'s call: the arguments, the renumbering, the word `S_SMALL`. -/
structure FrArgsF (V : Tables2) (W : RestView) where
  a : FrArgs V W
  m : RenMap
  sm : BitVec 64

/-- **`fr_parse` with the list's memory lent**: a whole stream, begun without a gap. -/
def frParseF (V : Tables2) (W : RestView) (room : Room) : Contract (FrArgsF V W) where
  pre x t := (x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
    (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q false ∗
    FarMem t.regs.r14.toBitVec x.sm false
  args x t := t.regs.rdi.toBitVec = x.a.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.B.length ∧ x.a.B.length < 2 ^ 64 ∧
    (GapOK x.a.p x.m x.a.q.img x.a.q.ids false ∧ V.ok x.a.p.st x.a.q.img x.a.q.vi ∧ W.ok x.a.p x.a.q.wi)
  post x t _ := ∃∗ p' : PState, ∃∗ m' : RenMap, ∃∗ q' : PImg V W, ∃∗ g' : Bool,
    ⌜streamR (applyLineMF2 room) (x.a.p, x.m) (splitLines (bytesU x.a.B)) = .ok (p', m') ∧
      ((∃ r', GapOK p' r' q'.img q'.ids g') ∧ V.ok p'.st q'.img q'.vi ∧ W.ok p' q'.wi) ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.a.q.img q'.img ∧ W.keep x.a.q.wi q'.wi ∧ IdKeepW x.a.q.ids q'.ids⌝ ∗
    ((x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' g' ∗
      FarMem t.regs.r14.toBitVec x.sm g')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.a.base x.a.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧ RdOK x.a.tb x.a.pb ∧ WrOK x.a.tb x.a.pb ∧
    RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q ∧ FarMemAcc t.regs.r14.toBitVec x.sm

/-- **From `frParseG`.** -/
theorem frParseF_of {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (frParseG V W room).Meets d e) : (frParseF V W room).Meets d e := by
  refine meets_open (ι := (BitVec 64 × BitVec 64 × BitVec 64) × List (BitVec 64)) (φ := fun y i => FarFreeAt y.sm false i.1 i.2)
    (P := fun x i t => (x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q false ∗
      ((t.regs.r14.toBitVec + 2184#64) ↦₆₄ x.sm) ∗ AreaCells t.regs.r14.toBitVec (farPlace t.regs.r14.toBitVec x.sm) i.1 i.2) ?_ fun i => ?_
  · intro y t
    simp only [frParseF, FarMem, FarRest, sepConj_sepExists]
    refine sepExists_elim fun c => sepExists_elim fun ws => ?_
    refine entails_trans ?_ (sepExists_intro (c, ws))
    refine Entails.of_eq ?_
    ac_rfl
  · obtain ⟨c, ws⟩ := i
    refine Contract.Meets.refine h ?_
    intro y t m R ha hac _
    obtain ⟨⟨h1, h2, h3, h4⟩, hl, hf⟩ := ha
    obtain ⟨rfl, hfree⟩ := hf rfl
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hac
    refine ⟨⟨y.a, y.m, farPlace t.noMem.regs.r14.toBitVec y.sm, ws, y.sm⟩, emp, ?_, ⟨h1, h2, h3, h4, hfree, rfl, hl⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8, by rw [hl]; exact g9.1, g9.2⟩, ?_,
      fun _ h => h, fun _ _ h => h⟩
    · rw [sepConj_emp]; exact entails_refl _
    · intro s
      rw [sepConj_emp]
      simp only [frParseG, frParseF, FarMem, FarRest]
      refine sepExists_elim fun p' => sepExists_elim fun m' => sepExists_elim fun r' => sepExists_elim fun q' => sepExists_elim fun g' => sepExists_elim fun c' => sepExists_elim fun ws' => ?_
      refine pure_elim fun ⟨a1, ⟨a2, a3, a4⟩, a5, a6, a7, a8, a9, a10⟩ => ?_
      refine entails_trans ?_ (sepExists_intro p')
      refine entails_trans ?_ (sepExists_intro m')
      refine entails_trans ?_ (sepExists_intro q')
      refine entails_trans ?_ (sepExists_intro g')
      refine entails_trans ?_ (pure_intro ⟨a1, ⟨⟨r', a2⟩, a3, a4⟩, a5, a6, a7, a8⟩)
      have hr : AreaCells t.noMem.regs.r14.toBitVec (farPlace t.noMem.regs.r14.toBitVec y.sm) c' ws' ⊢ FarRest t.noMem.regs.r14.toBitVec y.sm g' := by
        unfold FarRest
        refine entails_trans ?_ (sepExists_intro c')
        refine entails_trans ?_ (sepExists_intro ws')
        exact pure_intro ⟨a9.trans hl, fun hg => (a10 hg).2⟩
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hr)))))))

end ConLecheX86.F2.Prove.F1.Gap
