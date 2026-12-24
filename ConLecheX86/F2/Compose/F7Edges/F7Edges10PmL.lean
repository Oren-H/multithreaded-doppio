import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel FreshEnv ovl_n_iff)
open ConLecheX86.F2.Prove.Kept.PairTwo (GetLArgs getLC)

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- The native ghost of a call at the knot image `x`. -/
abbrev plArgs (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (x : ConLecheX86.F2.Prove.F7.KImg V) (σ : RState) (e : Bool) (a b : Nat) : GetLArgs :=
  ⟨twoOf K x.kept σ, e, F.ovl x.tv x.env, a, b⟩

/-- The rest of the knot's memory at `pm_get_l`, without the stack's area. -/
def plFrame (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) : SepProp :=
  StoreCells2 B S x.img ∗ F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S (K.xi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    K.rest S B x.kept ∗ ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S φ

/-- The knot's memory at `pm_get_l`, reordered: the call's cells and the stack's area `M` in front. -/
theorem pre_pl (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (σ : RState)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (a b : Nat) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      (((plArgs K F x σ e a b).cells S ∗ M) ∗ plFrame K F S B x lim φ) := by
  have h1 : (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      ((V.T.cells S x.tv ∗ V.envCells S B x.env) ∗ StoreCells2 B S x.img ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        V.keptCells S B x.kept ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ M) := by
    unfold ConLecheX86.F2.Prove.F7.KCells
    rw [emp_sepConj]
    ac_rfl
  rw [h1, F.cells, K.cells]
  unfold GetLArgs.cells plArgs plFrame ConLecheX86.Prove.F7.KnotWords ConLecheX86.F2.Prove.Kept.PairTwo.Two.Cells
  show _ = ((((PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept)) ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
      ((S + 536#64) ↦₆₄ F.ovl x.tv x.env)) ∗ _) ∗ _)
  ac_rfl

/-- **EDGE `defeq → pm_get_l`.** The native contract (48 bytes of stack, nothing written) gives the knot form
`DefeqC.pmGetLK` at every knot view with the kept tables' relation `K` and the overlay's count `F`, at every need `nd` from 48 on. -/
theorem pmGetLK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {nd : Nat} (hnd : 48 ≤ nd)
    (h : getLC.Meets 48 (Kraken.Labels.label! "pm_get_l")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK V nd).Meets 0 (Kraken.Labels.label! "pm_get_l") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi2, hla, hlb⟩, hrep, -, -, -, hneed⟩ := hargs
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨hane, hlen3, hcap, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hla
  obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlb
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨-, -, hpb, hhb, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have ha1 : y.a.a < 2 ^ 32 - 1 := show @LT.lt Nat instLTNat y.a.a (2 ^ 32 - 1) from by omega
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hval : ConLecheX86.Prove.Kept.bdec (plArgs K F y.x y.σ y.e y.a.a y.a.b).ans =
      (if y.fe.ovl.isEmpty then none else y.σ.getP y.e (y.a.a, y.a.b)) := by
    unfold GetLArgs.ans
    by_cases h0 : F.ovl y.x.tv y.x.env = 0#64
    · have h1 : y.fe.ovl.isEmpty = true := hn.mp (by rw [h0]; rfl)
      simp only [h0, h1, ↓reduceIte]; rfl
    · have h1 : ¬ y.fe.ovl.isEmpty = true := fun h2 => h0 (BitVec.eq_of_toNat_eq (hn.mpr h2))
      simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
      exact hkr.pair.getP (by omega) ha1 hb32 y.e
  have hle : (plArgs K F y.x y.σ y.e y.a.a y.a.b).ans ≤ 2 := by
    unfold GetLArgs.ans
    split
    · exact Nat.zero_le _
    · exact hkr.pair.getP_le (by omega) ha1 hb32 y.e
  refine ⟨(plArgs K F y.x y.σ y.e y.a.a y.a.b, y.lo), plFrame K F y.S y.B y.x y.lim y.φ, ?_,
    ⟨⟨hkr.pair.ok, hdi, Nat.pos_of_ne_zero hane, ha1, hsi2, hb32⟩, by show y.lo.toNat + 48 ≤ _; omega⟩,
    ⟨⟨⟨by rw [h14]; exact hS, hhb⟩, hpb⟩, hstk⟩, ?_, fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((plArgs K F y.x y.σ y.e y.a.a y.a.b).cells t.noMem.regs.r14.toBitVec ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_pl K F y.S y.B y.x y.σ y.lim y.φ y.e y.a.a y.a.b]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = (plArgs K F y.x y.σ y.e y.a.a y.a.b).ans⌝ ∗
      (plArgs K F y.x y.σ y.e y.a.a y.a.b).cells t.noMem.regs.r14.toBitVec) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [h14, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right (if y.fe.ovl.isEmpty then none else y.σ.getP y.e (y.a.a, y.a.b))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ?_, hrep, ConLecheX86.F2.Compose.Bridge.Kept.kgeom_refl _,
      ConLecheX86.Compose.Bridge.Kept.ext_refl _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.F7.DefeqC.pgCode _
      rw [hr, ← hval, pgCode_bdec hle]
    · rw [pre_pl K F y.S y.B y.x y.σ y.lim y.φ y.e y.a.a y.a.b, ← sepConj_assoc]
      exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.F7Edges10
