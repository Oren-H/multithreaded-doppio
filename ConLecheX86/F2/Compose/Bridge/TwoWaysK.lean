import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk (NoFlags testP two_ways)
open ConLecheX86.F2.Compose.Bridge.KeptNum (numOf cells_numOf others)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again meets_again)

namespace ConLecheX86.F2.Compose.Bridge.TwoWaysK

variable [XHost]

theorem mark_of_view {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (S B : BitVec 64)
    (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) : ∃ F : SepProp, KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ⊢ ((S + 96#64) ↦₆₄ (numOf x.kept).wk.mark) ∗ F := by
  have h : (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).keptCells S B x.kept = (others M S x.kept ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S (numOf x.kept)) := cells_numOf M S B x.kept
  unfold KCells
  rw [h, ConLecheX86.F2.Prove.Walk.Wn.NumCells, ConLecheX86.Hand.Kept.WkTab.WkCells, ConLecheX86.Hand.Kept.WkTab.wkHints]
  have r : ∀ {A P C F : SepProp}, P = (C ∗ F) → (A ∗ P) = (C ∗ (A ∗ F)) := fun h => by rw [h, sepConj_left_comm]
  have l : ∀ {A P C F : SepProp}, P = (C ∗ F) → (P ∗ A) = (C ∗ (F ∗ A)) := fun h => by rw [h, sepConj_assoc]
  exact ⟨_, Entails.of_eq (r (r (r (r (r (r (r (r (r (l (r (r rfl))))))))))))⟩

def LaterK {V : KView} {α : Type} (a : KArgs V α) (_t : MachineData) (b : KArgs V α) (_s : MachineData) : Prop := ∃ x' : KImg V, KGeom V a.x x' ∧ x'.img = a.x.img ∧ b = { a with x := x' }

theorem rmC_again {V : KView} {α β : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n d : Nat} {e B : Int64}
    (hA : MeetsW (rmC V sig m n) (Again (rmC V sig m n) d LaterK B) d e) (hB : (rmC V sig m n).Meets d B) : (rmC V sig m n).Meets d e := by
  refine meets_again hA hB (fun a b t t' s hup hsp _ _ _ => ?_) (fun a b t t' s _ _ _ _ _ _ => trivial) (fun a b t t' p s _ hsv he => ConLecheX86.Prove.Exit.GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro)
  obtain ⟨x1, hg, hi, rfl⟩ := hup
  simp only [rmC, MachineData.noMem]
  rw [hsp, hi]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun hP => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro ⟨h1, h2, h3, hg.trans h4, h5, h6, h7⟩))))

def LaterI {T : TierI} {α : Type} (a : IArgs T α) (_t : MachineData) (b : IArgs T α) (_s : MachineData) : Prop := ∃ x' : KImg T.V, KGeom T.V a.x x' ∧ x'.img = a.x.img ∧ b = { a with x := x' }

theorem ibC_again {T : TierI} {α β : Type} {sig : ConLecheX86.Prove.F11.ISig α β} {m : α → EnvV → RM β} {d : Nat} {e B : Int64}
    (hA : MeetsW (ibC T sig m) (Again (ibC T sig m) d LaterI B) d e) (hB : (ibC T sig m).Meets d B) : (ibC T sig m).Meets d e := by
  refine meets_again hA hB (fun a b t t' s hup hsp _ _ _ => ?_) (fun a b t t' s _ _ _ _ _ _ => trivial) (fun a b t t' p s _ hsv he => ConLecheX86.Prove.Exit.GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro)
  obtain ⟨x1, hg, hi, rfl⟩ := hup
  simp only [ibC, MachineData.noMem]
  rw [hsp, hi]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => sepExists_elim fun rt' => pure_elim fun hP => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (Entails.sepExists_right rt'
    (SepProp.pure_intro ⟨h1, h2, h3, ConLecheX86.F2.Prove.F11.IGeom.trans T (IGeom.of_kgeom T hg) h4, h5⟩)))))

theorem ibWC_again {T : TierI} {α β : Type} {sig : ConLecheX86.Prove.F11.ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β} {wargs : IArgs T α → Prop} {d : Nat} {e B : Int64}
    (hA : MeetsW (ibWC T sig wpre m wargs) (Again (ibWC T sig wpre m wargs) d LaterI B) d e) (hB : (ibWC T sig wpre m wargs).Meets d B) : (ibWC T sig wpre m wargs).Meets d e := by
  refine meets_again hA hB (fun a b t t' s hup hsp _ _ _ => ?_) (fun a b t t' s _ _ _ _ _ _ => trivial) (fun a b t t' p s _ hsv he => ConLecheX86.Prove.Exit.GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro)
  obtain ⟨x1, hg, hi, rfl⟩ := hup
  simp only [ibWC, ibC, MachineData.noMem]
  rw [hsp, hi]
  refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => sepExists_elim fun rt' => pure_elim fun hP => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (Entails.sepExists_right rt'
    (SepProp.pure_intro ⟨h1, h2, h3, ConLecheX86.F2.Prove.F11.IGeom.trans T (IGeom.of_kgeom T hg) h4, h5⟩)))))

theorem rmC_two {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {V : KView} (hV : V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {α β : Type} {sig : ConLecheX86.Prove.F7.KSig α β} {m : α → EnvV → Bool → RM β} {n d k : Nat} {X A B : String} (hk : XInfixAt (testP X B A) k)
    (hregs : ∀ σ x t f, sig.regs σ x t → sig.regs σ x { t with status := f }) (hA : (rmC V sig m n).Meets d (Kraken.Labels.label! A)) (hB : (rmC V sig m n).Meets d (Kraken.Labels.label! B)) :
    (rmC V sig m n).Meets d (Kraken.Labels.label! X) := by
  subst hV
  refine two_ways hk ⟨fun _ _ _ => rfl, fun a t f h => ⟨h.1, h.2.1, hregs _ _ _ f h.2.2.1, h.2.2.2⟩, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    (fun a t h => ?_) (fun a t h hc => ?_) hA hB
  · obtain ⟨F, hF⟩ := mark_of_view M L a.S a.B a.x
    rw [show t.regs.r14.toBitVec = a.S from h.1]
    exact ⟨_, _, entails_trans (sepConj_mono_left hF) (Entails.of_eq (sepConj_assoc _ _ _))⟩
  · rw [show t.regs.r14.toBitVec = a.S from h.1]
    exact RdOK.of_wr (hc.1.1.1.sub 96 8 (by decide))

theorem ibWC_two {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {T : TierI} (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {α β : Type} {sig : ConLecheX86.Prove.F11.ISig α β} {wpre : α → SepProp} {m : α → EnvV → RM β} {wargs : IArgs T α → Prop} {d k : Nat} {X A B : String} (hk : XInfixAt (testP X B A) k)
    (hregs : ∀ σ x t f, sig.regs σ x t → sig.regs σ x { t with status := f }) (hA : (ibWC T sig wpre m wargs).Meets d (Kraken.Labels.label! A))
    (hB : (ibWC T sig wpre m wargs).Meets d (Kraken.Labels.label! B)) : (ibWC T sig wpre m wargs).Meets d (Kraken.Labels.label! X) := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine two_ways hk ⟨fun _ _ _ => rfl, fun a t f h => ⟨⟨h.1.1, h.1.2.1, hregs _ _ _ f h.1.2.2.1, h.1.2.2.2⟩, h.2⟩, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    (fun a t h => ?_) (fun a t h hc => ?_) hA hB
  · obtain ⟨F, hF⟩ := mark_of_view M L a.S a.B a.x
    rw [show t.regs.r14.toBitVec = a.S from h.1.1]
    exact ⟨_, _, entails_trans (sepConj_mono_left hF) (Entails.of_eq (sepConj_assoc _ _ _))⟩
  · rw [show t.regs.r14.toBitVec = a.S from h.1.1]
    exact RdOK.of_wr (hc.1.1.1.sub 96 8 (by decide))

theorem ibC_two {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {T : TierI} (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    {α β : Type} {sig : ConLecheX86.Prove.F11.ISig α β} {m : α → EnvV → RM β} {d k : Nat} {X A B : String} (hk : XInfixAt (testP X B A) k)
    (hregs : ∀ σ x t f, sig.regs σ x t → sig.regs σ x { t with status := f }) (hA : (ibC T sig m).Meets d (Kraken.Labels.label! A))
    (hB : (ibC T sig m).Meets d (Kraken.Labels.label! B)) : (ibC T sig m).Meets d (Kraken.Labels.label! X) := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine two_ways hk ⟨fun _ _ _ => rfl, fun a t f h => ⟨h.1, h.2.1, hregs _ _ _ f h.2.2.1, h.2.2.2⟩, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    (fun a t h => ?_) (fun a t h hc => ?_) hA hB
  · obtain ⟨F, hF⟩ := mark_of_view M L a.S a.B a.x
    rw [show t.regs.r14.toBitVec = a.S from h.1]
    exact ⟨_, _, entails_trans (sepConj_mono_left hF) (Entails.of_eq (sepConj_assoc _ _ _))⟩
  · rw [show t.regs.r14.toBitVec = a.S from h.1]
    exact RdOK.of_wr (hc.1.1.1.sub 96 8 (by decide))

example {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) {T : TierI} (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd k : Nat}
    (hk : XInfixAt (testP "ib_mentions_any" "ib_mentions_any_b" "ib_mentions_any__door") k)
    (hA : (ConLecheX86.F2.Prove.F11.G2.mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any__door"))
    (hB : (ConLecheX86.F2.Prove.F11.G2.mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any_b")) :
    (ConLecheX86.F2.Prove.F11.G2.mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any") := rmC_two M L hV hk (fun _ _ _ _ h => h) hA hB

end ConLecheX86.F2.Compose.Bridge.TwoWaysK
