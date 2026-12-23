import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Compose.OuterKeep
import ConLecheX86.F2.Compose.OuterF11Room
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Hand.F2.Compose.Values.ArmSplitWholeR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer St DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.ArmSplitM

variable [XHost] {L2 : Lim2}

abbrev OM (Front : Outer L2) (M : LMap) (Lw : Nat) : Outer L2 :=
  ConLecheX86.F2.Compose.OuterCap.theOuterCM (ConLecheX86.F2.Compose.OuterF11M.outer M) Front M Lw

/-- **The frame of the room at the pair outer**: the capped pins' part, the front's part, the cap words. -/
def frameM (Front : Outer L2) (M : LMap) (Lw : Nat) (S B : BitVec 64) (σ : St L2) (o : (OM Front M Lw).O) :
    SepProp :=
  ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o.1.1 ∗
    (Front.cells S B σ o.1.2.2 ∗ (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ o.2)

/-- **The room out of the pair outer**: its cells are F11's facts over the map, the room with its used bytes, and
the frame. -/
theorem room_outM {Front : Outer L2} (M : LMap) (Lw : Nat) (S B : BitVec 64) (σ : St L2) (o : (OM Front M Lw).O) :
    (OM Front M Lw).cells S B σ o =
      (⌜ConLecheX86.F2.Compose.OuterF11M.IbPure M o.1.2.1 ∧ ConLecheX86.F2.Compose.OuterF11M.IbAt M S o.1.2.1⌝ ∗
        ((IbRoom S o.1.2.1.rb o.1.2.1.rt o.1.2.1.rl ∗ memRegion o.1.2.1.rb (o.1.2.1.rt.toNat - o.1.2.1.rb.toNat)) ∗
          frameM Front M Lw S B σ o)) := by
  show (ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o.1.1 ∗
      ((⌜ConLecheX86.F2.Compose.OuterF11M.IbPure M o.1.2.1 ∧ ConLecheX86.F2.Compose.OuterF11M.IbAt M S o.1.2.1⌝ ∗
          (IbRoom S o.1.2.1.rb o.1.2.1.rt o.1.2.1.rl ∗ memRegion o.1.2.1.rb (o.1.2.1.rt.toNat - o.1.2.1.rb.toNat))) ∗
        Front.cells S B σ o.1.2.2)) ∗ (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ o.2 = _
  unfold frameM
  ac_rfl

/-- **The view at the pair outer over the map, split**: the pure part, F11's room facts, the whole image's cells
over the map with the knot's three words and the room, and the frame. -/
theorem vw_roomM {Front : Outer L2} (M : LMap) (Lw : Nat) (S B : BitVec 64) (σ : St L2) (g : DG (OM Front M Lw)) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OM Front M Lw) M S B σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OM Front M Lw) M S B σ g⌝ ∗
        ⌜ConLecheX86.F2.Compose.OuterF11M.IbPure M g.o.1.2.1 ∧ ConLecheX86.F2.Compose.OuterF11M.IbAt M S g.o.1.2.1⌝ ∗
        ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗ KnotWords S g.lim g.phi false ∗
            (IbRoom S g.o.1.2.1.rb g.o.1.2.1.rt g.o.1.2.1.rl ∗
              memRegion g.o.1.2.1.rb (g.o.1.2.1.rt.toNat - g.o.1.2.1.rb.toNat))) ∗
          frameM Front M Lw S B σ g.o)) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW
  rw [room_outM]
  ac_rfl

theorem room_backM {Front : Outer L2}
    (hP : ∀ (S B : BitVec 64) (σ σ' : St L2) (o : Front.O),
      (ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
        ∃ o' : Front.O, Front.grows σ o σ' o' ∧ (Front.cells S B σ o ⊢ Front.cells S B σ' o'))
    {M : LMap} {Lw : Nat} {S B : BitVec 64} {σ σ' : St L2} {o : (OM Front M Lw).O} {rt' : BitVec 64}
    (hpure : ConLecheX86.F2.Compose.OuterF11M.IbPure M o.1.2.1 ∧ ConLecheX86.F2.Compose.OuterF11M.IbAt M S o.1.2.1)
    (hok : IbRoomOK o.1.2.1.rb rt' o.1.2.1.rl)
    (hs : ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) :
    ∃ o' : (OM Front M Lw).O, (OM Front M Lw).grows σ o σ' o' ∧
      o'.1.2.1 = ⟨o.1.2.1.rb, rt', o.1.2.1.rl⟩ ∧
      ((IbRoom S o.1.2.1.rb rt' o.1.2.1.rl ∗ memRegion o.1.2.1.rb (rt'.toNat - o.1.2.1.rb.toNat)) ∗
          frameM Front M Lw S B σ o ⊢
        (OM Front M Lw).cells S B σ' o') := by
  obtain ⟨hx, hp, hv, hl⟩ := hs
  have ep : ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o.1.1 ⊢
      ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ' o.1.1 :=
    ConLecheX86.F2.Compose.OuterPins.C16.cells_ext hx hp hv hl
  have gp : ConLecheX86.F2.Compose.OuterPins.C16.grows σ o.1.1 σ' o.1.1 :=
    ⟨rfl, rfl, congrArg (fun p => p.buf) hp, ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨f', gf, ef⟩ := hP S B σ σ' o.1.2.2 ⟨hx, hp, hv, hl⟩
  have ec : (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ o.2 ⊢
      (ConLecheX86.F2.Compose.OuterCap.capOuterM M Lw).cells S B σ' o.2 :=
    ConLecheX86.F2.Compose.OuterCap.capOuterM_cells_ext hx.cap
  have hpure' : ConLecheX86.F2.Compose.OuterF11M.IbPure M ⟨o.1.2.1.rb, rt', o.1.2.1.rl⟩ ∧
      ConLecheX86.F2.Compose.OuterF11M.IbAt M S ⟨o.1.2.1.rb, rt', o.1.2.1.rl⟩ :=
    ⟨⟨hok, hpure.1.2.1, hpure.1.2.2.1, hpure.1.2.2.2⟩, hpure.2⟩
  let o' : (OM Front M Lw).O := ((o.1.1, ⟨o.1.2.1.rb, rt', o.1.2.1.rl⟩, f'), o.2)
  refine ⟨o', ⟨⟨gp, ⟨rfl, rfl⟩, gf⟩, rfl⟩, rfl, ?_⟩
  rw [room_outM M Lw S B σ' o']
  unfold frameM
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono ep (sepConj_mono ef ec))) (pure_intro hpure')

/-- **The close at the pair outer over the map**: after a pins-same step `σ → σ'`, the whole image `w'` with the
knot's words at fuel `φ'` and the room at a new top `rt'` within the room, with the frame of `vw_roomM`, are the view
of `σ'` in a layout `g'` with the same limit word, given the pure part there. `hP` and `hs` as in `room_backM`. -/
theorem vw_room_closeM {Front : Outer L2}
    (hP : ∀ (S B : BitVec 64) (σ σ' : St L2) (o : Front.O),
      (ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
        ∃ o' : Front.O, Front.grows σ o σ' o' ∧ (Front.cells S B σ o ⊢ Front.cells S B σ' o'))
    {M : LMap} {Lw : Nat} {S B : BitVec 64}
    {σ σ' : St L2} {g : DG (OM Front M Lw)} {w' : ConLecheX86.F2.Prove.View.WholeImg} {φ' : Nat} {rt' : BitVec 64}
    (hpure : ConLecheX86.F2.Compose.OuterF11M.IbPure M g.o.1.2.1 ∧ ConLecheX86.F2.Compose.OuterF11M.IbAt M S g.o.1.2.1)
    (hok : IbRoomOK g.o.1.2.1.rb rt' g.o.1.2.1.rl)
    (hs : ConLecheX86.Model.Store.Ext σ.rs.store σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl)
    (hW : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OM Front M Lw) M S B σ' ⟨w', g.lim, φ', g.o⟩) :
    ∃ g' : DG (OM Front M Lw), g'.w = w' ∧ g'.lim = g.lim ∧ g'.phi = φ' ∧
      (OM Front M Lw).grows σ g.o σ' g'.o ∧ g'.o.1.2.1 = ⟨g.o.1.2.1.rb, rt', g.o.1.2.1.rl⟩ ∧
      ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B w' ∗ KnotWords S g.lim φ' false ∗
          (IbRoom S g.o.1.2.1.rb rt' g.o.1.2.1.rl ∗ memRegion g.o.1.2.1.rb (rt'.toNat - g.o.1.2.1.rb.toNat))) ∗
        frameM Front M Lw S B σ g.o ⊢
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OM Front M Lw) M S B σ' g') := by
  obtain ⟨o', hg, ho, he⟩ := room_backM hP (B := B) (σ' := σ') (o := g.o) (rt' := rt') hpure hok hs
  refine ⟨⟨w', g.lim, φ', o'⟩, rfl, rfl, rfl, hg, ho, ?_⟩
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW
  have hW' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OM Front M Lw) M S B σ' ⟨w', g.lim, φ', o'⟩ := hW
  have hshape :
      ((ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B w' ∗ KnotWords S g.lim φ' false ∗
          (IbRoom S g.o.1.2.1.rb rt' g.o.1.2.1.rl ∗ memRegion g.o.1.2.1.rb (rt'.toNat - g.o.1.2.1.rb.toNat))) ∗
        frameM Front M Lw S B σ g.o) =
      (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B w' ∗ (KnotWords S g.lim φ' false ∗
        ((IbRoom S g.o.1.2.1.rb rt' g.o.1.2.1.rl ∗ memRegion g.o.1.2.1.rb (rt'.toNat - g.o.1.2.1.rb.toNat)) ∗
          frameM Front M Lw S B σ g.o))) := by
    ac_rfl
  rw [hshape]
  refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
  intro m hm
  rw [sepConj_pure]
  exact ⟨he m hm, hW'⟩

omit [XHost] in
/-- Two pure facts in front of a memory give any fact they imply, in front of the same memory. -/
private theorem pure2_entails {P Q φ : Prop} {R : SepProp} (f : P → Q → φ) : ⌜P⌝ ∗ ⌜Q⌝ ∗ R ⊢ ⌜φ⌝ ∗ R := by
  intro h hh
  rw [pure_sepConj] at hh
  obtain ⟨hp, hh⟩ := hh
  rw [pure_sepConj] at hh
  obtain ⟨hq, hr⟩ := hh
  rw [pure_sepConj]
  exact ⟨f hp hq, hr⟩

/-- **`split` at the pair outer over the map**, at any front part a pins-same step keeps. -/
theorem split_OM {Front : Outer L2}
    (hP : ConLecheX86.F2.Compose.OuterAll.KeepAcross Front ConLecheX86.F2.Compose.OuterAll.PinsSame)
    (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30)
    {M : LMap} {Lw : Nat} (hM : M.Is Lw)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB) (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (OM Front M Lw) L)
      (ConLecheX86.F2.Compose.TierM.theTierMR M WL)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL)) id (fun _ r => r) := by
  intro S B σ g lo hlo
  refine ⟨⟨g.w.img, g.w.tv, g.w.env, g.w.kept, g.w.hs⟩, g.phi, g.lim, g.o.1.2.1.rb, g.o.1.2.1.rt, g.o.1.2.1.rl,
    frameM Front M Lw S B σ g.o, ?_, hlo⟩
  show ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OM Front M Lw) M S B σ g ⊢ _
  rw [vw_roomM M Lw S B σ g]
  refine pure2_entails (fun hW hI => ⟨hW.1, hW.2.2.1, hI.1.1, hI.1.2.1, hI.1.2.2.1,
    Nat.le_trans (Nat.le_of_eq hI.1.2.2.2) (hcIb hM), ?_, ?_⟩)
  ·
    intro hacc
    obtain ⟨a1, a2, a3, a4⟩ := hW.2.1 hacc
    exact ⟨⟨a1, a2, a3, RdOK.of_wr (hacc.1.sub 8192 (4 * g.w.hs.length) hW.2.2.2.1), a4⟩,
      ConLecheX86.F2.Compose.OuterF11M.ibRoomAcc_of_wr hM hacc.1 hI.2 hI.1⟩
  ·
    intro x' r' φ' rt' E' hG hx hφ hx_pk hok hEnv hEG hFN hacc' hK
    have hhs : x'.hs = g.w.hs := hG.2.2.1
    have hWn : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (OM Front M Lw) M S B
        { σ with core := r', env := E' } ⟨⟨x'.img, x'.tv, x'.env, x'.kept, x'.hs⟩, g.lim, φ', g.o⟩ := by
      refine ⟨hK, fun hacc => ?_, Nat.le_trans hφ hW.2.2.1, ?_, ?_⟩
      · obtain ⟨k1, k2, k3, -, k5⟩ := hacc' hacc
        exact ⟨k1, k2, k3, k5⟩
      · show 8192 + 4 * x'.hs.length ≤ _
        rw [hhs]
        exact hW.2.2.2.1
      ·
        exact ConLecheX86.Prove.Store.TabsZeroOK2.of_geom hW.2.2.2.2 hG.1.2.2 hG.2.1.2.1 hG.2.1.2.2
    obtain ⟨g', hw, hl, -, hgr, -, he⟩ :=
      vw_room_closeM hP (B := B) (σ := σ) (σ' := { σ with core := r', env := E' }) (g := g)
        (w' := ⟨x'.img, x'.tv, x'.env, x'.kept, x'.hs⟩) (φ' := φ') (rt' := rt') hI hok
        (ConLecheX86.F2.Compose.OuterF11.pinsSame_close (σ := σ) (r' := r') (E' := E') hx) hWn
    refine ⟨g', he, hx, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl, ?_, hgr, ?_, ?_⟩
    · obtain ⟨cs, hcs⟩ := hEnv.1
      show σ.env.consts.toList <+: E'.consts.toList
      rw [hcs, Array.toList_append]
      exact List.prefix_append _ _
    · rw [hw]; exact hEG.1
    · rw [hw]; exact hEG.2.1
    · rw [hw]; exact hEG.2.2.1
    · rw [hw]; exact hEG.2.2.2.1
    · rw [hw]; exact hG.2.1
    · rw [hw]; exact hG.2.2.2.1
    · rw [hw]; exact hG.1.1
    · rw [hw]; exact hhs
    · unfold ConLecheX86.F2.Prove.F9.IfaceWhole.NewAtW
      rw [hw]
      exact hEG.2.2.2.2
    · rw [hw]; exact hG.1.2.2
    · refine ⟨?_, ?_⟩
      ·
        unfold ConLecheX86.F2.Prove.F9.IfaceWhole.FireNewW
        rw [hw]
        exact hFN
      ·
        rw [hw]
        exact hx_pk

theorem split_outerAt (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30)
    {M : LMap} {Lw : Nat} (hM : M.Is Lw) {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    (WL : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.outerAt L2 M Lw) L)
      (ConLecheX86.F2.Compose.TierM.theTierMR M WL)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL)) id
      (fun _ r => r) :=
  split_OM (fun _ _ σ _ P _ => ⟨P, ConLecheX86.F2.Compose.OuterFront.grows_refl σ P, fun _ h => h⟩) hcIb hM L WL

/-- **`split` at the composition's views at a map**: `A := armsWhole M V.O V.L`, `T := tierOfM M V`,
`L := Drv.envLinkE (WholeM.wholeKView M V.WL)` at `V := ValueM.viewsAt M Lw hM`. -/
theorem split_viewsAt (hcIb : ∀ {M : LMap} {L : Nat}, M.Is L → M.cIb ≤ 2 ^ 30)
    (M : LMap) {Lw : Nat} (hM : M.Is Lw) (n : Nat) :
    ConLecheX86.F2.Compose.Values.ArmSplit.SplitTR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).O
        (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).LR)
      (ConLecheX86.F2.Compose.TierM.tierOfMR M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n))
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.ValueM.viewsAt M Lw hM n).WL))
      id (fun _ r => r) :=
  split_outerAt hcIb hM _ _

end ConLecheX86.F2.Compose.Values.ArmSplitM
