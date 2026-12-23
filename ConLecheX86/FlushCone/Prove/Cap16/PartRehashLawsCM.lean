import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.FlushCone.Prove.Cap16.PartRehashLaws

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (TiledW capViewCM theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.Prove.Cap16.RehashLaws (tiledTo_le_top)
open ConLecheX86.Prove.Cap16 (RehashView PromoTopCell)

namespace ConLecheX86.Prove.Cap16.RehashLawsCM

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-- `RehashView.ok` at this instance. -/
theorem ok_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw))
    (_hT : (theFlushCM M F11 Front Lw L).Tiled s g) (hinv : (ICM M F11 Front Lw L).Inv s g) :
    GenImgsOK ((bvarViewCM M F11 Front Lw L).store s) g.w.img g.w.tv.gen :=
  ⟨hinv.1.1, hinv.1.2.1.2.1, hinv.1.2.1.2.2⟩

/-- `RehashView.tiled` at this instance. -/
theorem tiled_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L).Tiled s g) :
    ((bvarViewCM M F11 Front Lw L).store s).TiledTo g.o.2.promoTop.toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact hT'.tiled

/-- `RehashView.pt_le` at this instance. -/
theorem pt_le_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L).Tiled s g) (hinv : (ICM M F11 Front Lw L).Inv s g) :
    g.o.2.promoTop.toNat ≤ g.w.img.top := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  have hok : StoreImgOK s.core.store g.w.img := hinv.1.1
  rw [hok.top]
  exact tiledTo_le_top hok.wf hT'.tiled

/-- `RehashView.pt_scr` at this instance. -/
theorem pt_scr_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L).Tiled s g) (_hinv : (ICM M F11 Front Lw L).Inv s g) :
    g.o.2.promoTop.toNat ≤ ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact hT'.pt_sb

/-- **A left factor is dropped from an entry's memory** (satisfaction is not exact, so the dropped factor
rides in the rest): used to walk down `vrCM`'s eleven factors to its last, the pure cell. -/
theorem sat_drop_left {P Q R : SepProp} {m : Mem 64} (h : m ⊨ (P ∗ Q) ∗ R) : m ⊨ Q ∗ (P ∗ R) :=
  Satisfies.mono (Entails.of_eq (by ac_rfl)) h

/-- A pure fact at the head of an entry's memory. -/
theorem sat_pure_first {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ := by
  obtain ⟨_, hp, -⟩ := h
  rw [pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

theorem pt_pos_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw))
    (hT : (theFlushCM M F11 Front Lw L).Tiled s g) : 1 ≤ g.o.2.promoTop.toNat := by
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  exact hT'.pos

/-- **`RehashView.acc_of` at this instance**: the store's and T_GEN's write facts, read off the
view's own memory. They are the view's pure cell `PureW`, whose second conjunct is
`AccW M S B → WholeM.WholeAcc M S B g.w`, and `WholeAcc` is
`StoreAcc B S img ∧ (BvarAcc ∧ GenAcc) ∧ ...` (`storeT_acc`). The cell is `vrCM`'s eleventh and last factor,
so ten `sat_drop_left` steps bring it to the head. -/
theorem acc_of_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw)) (m : Mem 64) (F : SepProp)
    (hacc : (ICM M F11 Front Lw L).Acc S B)
    (h : m ⊨ (bvarViewCM M F11 Front Lw L).VR S B s g ∗ F) :
    StoreAcc B S g.w.img ∧ GenAcc g.w.tv.gen := by
  have hP : ConLecheX86.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g :=
    sat_pure_first (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left h))))))))))
  have hW := hP.2.1 hacc
  exact ⟨hW.1, hW.2.1.2⟩

theorem zero_of_CM (S B : BitVec 64) (s : St) (g : DG (theOuterCM F11 Front M Lw)) (m : Mem 64) (F : SepProp)
    (h : m ⊨ (bvarViewCM M F11 Front Lw L).VR S B s g ∗ F) :
    ConLecheX86.Prove.Cap16.ZeroOK g.w.img g.w.tv.gen := by
  have hP : ConLecheX86.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B s g :=
    sat_pure_first (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left (sat_drop_left h))))))))))
  have hz := hP.2.2.2.2
  exact ⟨hz.lg_app, hz.lg_lam, hz.lg_pi, hz.lg_gen, hz.al_app, hz.al_lam, hz.al_pi, hz.al_gen,
    hz.wrap_app, hz.wrap_lam, hz.wrap_pi, hz.wrap_gen⟩

def rvCM (VT : BitVec 64 → BitVec 64 → St → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g)) :
    RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) (bvarViewCM M F11 Front Lw L) where
  img _ _ _ g := g.w.img
  gen _ _ _ g := g.w.tv.gen
  pt _ _ _ g := g.o.2.promoTop.toNat
  VT := VT
  v_tab := v_tab
  ok := ok_CM M F11 Front Lw L
  tiled := tiled_CM M F11 Front Lw L
  pt_le := pt_le_CM M F11 Front Lw L
  pt_scr := pt_scr_CM M F11 Front Lw L
  pt_pos := pt_pos_CM M F11 Front Lw L
  acc_of := acc_of_CM M F11 Front Lw L
  zero_of := zero_of_CM M F11 Front Lw L

end

end ConLecheX86.Prove.Cap16.RehashLawsCM
