import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.F2.Flush.Rehash.Test2
import ConLecheX86.FlushCone.Prove.Cap16.RehashBridge

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells StackCells AccD room)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs StageV partC)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr M1)

namespace ConLecheX86.F2.Flush.Rehash

/-- **No node crosses the end of a tiling** whose start no node crosses. -/
theorem Tiles2.below {st : Store} {us : List (BitVec 32)} {a b : Nat} (hwf : st.WF2) (ht : Tiles2 st us a b) :
    (∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < a → q + e.node.units ≤ a) →
    ∀ (q : Handle) (e : Entry), st.nodes[q]? = some e → q < b → q + e.node.units ≤ b := by
  induction ht with
  | refl a => exact fun h => h
  | node a b ent hent hr ih =>
    intro ha
    apply ih
    intro q e hq hlt
    rcases Nat.lt_or_ge q a with h1 | h1
    · have := ha q e hq h1
      ((try simp only [Handle] at *); omega)
    · rcases Nat.lt_or_ge a q with h2 | h2
      · have := hwf.apart a ent q e hent hq h2
        ((try simp only [Handle] at *); omega)
      · have hqa : (q : Nat) = a := by ((try simp only [Handle] at *); omega)
        rw [hqa, hent] at hq
        cases hq
        ((try simp only [Handle] at *); omega)
  | pad a b hodd hnone hz hr ih =>
    intro ha
    apply ih
    intro q e hq hlt
    rcases Nat.lt_or_ge q a with h1 | h1
    · have := ha q e hq h1
      ((try simp only [Handle] at *); omega)
    · have hqa : (q : Nat) = a := by ((try simp only [Handle] at *); omega)
      rw [hqa, hnone] at hq
      cases hq

theorem room_of_imgs2 {st : Store} {img : StoreImg2} {g : GenImg} (h : GenImgsOK2 st img g) (P : Nat) :
    ((List.range P).filter (fun h => match st.node? h with
        | some v => (keyApp v).isSome | none => false)).length ≤ img.tapp.limit ∧
    ((List.range P).filter (fun h => match st.node? h with
        | some v => (keyLam v).isSome | none => false)).length ≤ img.tlam.limit ∧
    ((List.range P).filter (fun h => match st.node? h with
        | some v => (keyPi v).isSome | none => false)).length ≤ img.tpi.limit ∧
    ((List.range P).filter (fun h => match st.node? h with
        | some v => inGen v | none => false)).length ≤ g.limit :=
  ⟨by
      refine Nat.le_trans (Nat.le_of_eq ?_) (RehashRoom.kindCount_le h.1.wf h.1.tapp P)
      congr 1
      apply List.filter_congr
      intro x _
      cases st.node? x <;> simp [ConLecheX86.Hand.Prove.Store.HomeRange.keyAppL_isSome],
    RehashRoom.kindCount_le h.1.wf h.1.tlam P,
    RehashRoom.kindCount_le h.1.wf h.1.tpi P, RehashRoom.genCount_le h.1.wf h.2.1 P⟩

variable {I : Iface}

section
variable [XHost] {F : FlushI I} {W : BvarView I}

def rehashArgs2 (V : RehashView2 I F W) (y : LArgs I) : Args2 where
  st := W.store y.s
  st' := cutTo (W.store y.s) (V.pt y.S y.B y.s y.g)
  img := V.img y.S y.B y.s y.g
  g := V.gen y.S y.B y.s y.g
  P := V.pt y.S y.B y.s y.g
  sb := (W.scr y.S y.B y.s y.g).toNat

/-- **The frame**: everything of the stage view that `cap_rehash` does not touch - the three pure conjuncts,
the DECL cells, the swept BVAR table, the rest of the view - and the stack area below the 16 carved bytes. -/
def rehashFrame2 (V : RehashView2 I F W) (y : LArgs I) (t : MachineData) : SepProp :=
  ⌜F.Tiled y.s y.g⌝ ∗ ⌜I.Inv y.s y.g⌝ ∗
    ⌜BvarOKBelow (W.store y.s) (sweepScr (W.bv y.S y.B y.s y.g) (W.scr y.S y.B y.s y.g).toNat)
      (W.scr y.S y.B y.s y.g).toNat⌝ ∗
    (DeclCells y.S y.d ∗
      BvarCells y.S (sweepScr (W.bv y.S y.B y.s y.g) (W.scr y.S y.B y.s y.g).toNat) ∗
      V.VT y.S y.B y.s y.g ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - 16 - y.lo.toNat))

/-- **The bridge**: the text's own theorem gives the knot's part contract. -/
theorem capRehashClaim2_of_meets (V : RehashView2 I F W)
    (hm : CapRehashMeets2) : CapRehashClaim2 F W V := by
  refine meets_room_of_pre (by omega) hm ?_
  intro y t m R hargs hacc hsat
  have hnm : t.noMem.regs = t.regs := rfl
  obtain ⟨h14, h15, hlo, hrsp⟩ := hargs
  obtain ⟨hA, harea⟩ := hacc
  rw [hnm] at h14 h15 hrsp harea
  obtain ⟨hT, hInv⟩ := sat_pures_of hsat
  have hscr : BitVec.ofNat 64 (W.scr y.S y.B y.s y.g).toNat = W.scr y.S y.B y.s y.g :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (W.scr y.S y.B y.s y.g).isLt])
  have hlo16 : y.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by
    have : (room : Nat) = 4096 := rfl
    omega
  have hent : (M1 F W y.S y.B y.d y.s y.g ∗ StackCells y.lo t.noMem) ∗ R ⊢
      W.VR y.S y.B y.s y.g ∗ (⌜F.Tiled y.s y.g⌝ ∗ ⌜I.Inv y.s y.g⌝ ∗
        ⌜BvarOKBelow (W.store y.s) (sweepScr (W.bv y.S y.B y.s y.g) (W.scr y.S y.B y.s y.g).toNat)
          (W.scr y.S y.B y.s y.g).toNat⌝ ∗
        (DeclCells y.S y.d ∗
          BvarCells y.S (sweepScr (W.bv y.S y.B y.s y.g) (W.scr y.S y.B y.s y.g).toNat) ∗
          ((y.S + 2048#64) ↦₆₄ W.scr y.S y.B y.s y.g) ∗ (StackCells y.lo t.noMem ∗ R))) := by
    simp only [M1]
    exact Entails.of_eq (by ac_rfl)
  have hVR := Satisfies.mono hent hsat
  refine ⟨rehashArgs2 V y, rehashFrame2 V y t, ?_, StackArea.guard harea hlo16, ?_, ?_, ?_,
    fun _ h => h, fun _ _ h => h⟩
  ·
    show M1 F W y.S y.B y.d y.s y.g ∗ StackCells y.lo t.noMem ⊢ _
    simp only [M1, V.v_tab, capRehashC2_pre, rehashArgs2, rehashFrame2, TierCells, PromoTopCell,
      O_PROMO_TOP, O_SCR_BASE, StackCells, h14, h15, hscr]
    rw [memRegion_split_below (n := 16) hlo16]
    exact Entails.of_eq (by ac_rfl)
  ·
    refine ⟨V.ok y.S y.B y.s y.g hT hInv, cutAt_cutTo2 (V.ok y.S y.B y.s y.g hT hInv).1.wf2
      (Tiles2.below (V.ok y.S y.B y.s y.g hT hInv).1.wf2 (V.tiled y.S y.B y.s y.g hT hInv)
        (fun q e hq hlt => absurd ((V.ok y.S y.B y.s y.g hT hInv).1.wf2.span q e hq).1 (by
          ((try simp only [Handle] at *); omega))))
      ((V.ok y.S y.B y.s y.g hT hInv).1.top ▸ V.pt_le y.S y.B y.s y.g hT hInv)
      (Nat.le_trans (by decide) (V.pt_pos y.S y.B y.s y.g hT)),
      V.tiled y.S y.B y.s y.g hT hInv,
      V.zero_of y.S y.B y.s y.g m _ hVR, V.pt_scr y.S y.B y.s y.g hT hInv, V.pt_le y.S y.B y.s y.g hT hInv,
      (W.scr y.S y.B y.s y.g).isLt, V.pt_pos y.S y.B y.s y.g hT, ?_, ?_, ?_, ?_⟩
    · show nodeCount _ _ _ ≤ _
      rw [count_eq]
      exact (room_of_imgs2 (V.ok y.S y.B y.s y.g hT hInv) (V.pt y.S y.B y.s y.g)).1
    · show nodeCount _ _ _ ≤ _
      rw [count_eq]
      exact (room_of_imgs2 (V.ok y.S y.B y.s y.g hT hInv) (V.pt y.S y.B y.s y.g)).2.1
    · show nodeCount _ _ _ ≤ _
      rw [count_eq]
      exact (room_of_imgs2 (V.ok y.S y.B y.s y.g hT hInv) (V.pt y.S y.B y.s y.g)).2.2.1
    · show nodeCount _ _ _ ≤ _
      rw [count_eq]
      exact (room_of_imgs2 (V.ok y.S y.B y.s y.g hT hInv) (V.pt y.S y.B y.s y.g)).2.2.2
  ·
    rw [capRehashC2_acc, hnm, h14, h15]
    exact V.acc_of y.S y.B y.s y.g m _ hA.1 hVR
  ·
    intro st
    simp only [partC, capRehashC2_post, M2_2, rehashArgs2, rehashFrame2, TierCells, PromoTopCell,
      O_PROMO_TOP, O_SCR_BASE, StackCells, h14, h15, hscr, sepExists_sepConj_left,
      sepExists_sepConj_right]
    refine Entails.sepExists_elim fun img' => Entails.sepExists_elim fun g' => ?_
    rw [memRegion_split_below (n := 16) hlo16]
    refine Entails.sepExists_right (y.s, y.g) (Entails.sepExists_right img'
      (Entails.sepExists_right g' ?_))
    exact Entails.trans (pure_intro (show rehashStep y.s y.g y.s y.g ∧ I.LoOK y.g y.lo from
      ⟨⟨rfl, rfl⟩, hlo⟩)) (Entails.of_eq (by ac_rfl))

end

end ConLecheX86.F2.Flush.Rehash
