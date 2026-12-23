import ConLecheX86.F2.Compose.F7Edges.F7Edges10Pm
import ConLecheX86.F2.Prove.Kept.PmGetL

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel FreshEnv ovl_n_iff)

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

/-- **The phase probe answers 0, 1 or 2.** -/
theorem pair_getP_le_two {s : RState} {p : PairImg} (hr : PairRel s p) {a b : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (e : Bool) (g : Nat) : p.getP e g a b ≤ 2 := by
  have hkey : PairImg.key a b ≠ 0#64 := by
    intro h0
    have h1 := congrArg BitVec.toNat h0
    rw [PairImg.key, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
    omega
  have hj := PairImg.set_lt p a b
  have hw : ∀ o v, o < 2 * p.n → p.wayReadP (2 * o) e g a b = some v → v ≤ 2 := by
    intro o v ho h
    unfold PairImg.wayReadP at h
    split at h
    · rename_i hk
      have hv := (hr.vals o ho (by rw [hk.1]; exact hkey)).1
      rw [← Option.some.inj h]
      omega
    · cases h
  unfold PairImg.getP
  split
  · rename_i v h; exact hw (2 * p.set a b) v (by omega) (by rw [show 2 * (2 * p.set a b) = 4 * p.set a b by omega]; exact h)
  · split
    · rename_i v h
      exact hw (2 * p.set a b + 1) v (by omega)
        (by rw [show 2 * (2 * p.set a b + 1) = 4 * p.set a b + 2 by omega]; exact h)
    · exact Nat.zero_le _

variable [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2}

/-- The native ghost of a call at the knot image `x`. -/
abbrev plArgs (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (x : ConLecheX86.F2.Prove.F7.KImg V) (e : Bool) (a b : Nat) :
    ConLecheX86.F2.Prove.Kept.PmGetL.Args :=
  ⟨K.pi x.kept, e, F.ovl x.tv x.env, (K.li x.kept).gen, a, b⟩

/-- The rest of the knot's memory at `pm_get_l`. -/
def plFrame (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (M : SepProp) : SepProp :=
  StoreCells2 B S x.img ∗ F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S (K.xi x.kept) ∗ LCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    K.rest S B x.kept ∗ ConLecheX86.Prove.F7.LimitCell S lim ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗ M

/-- The knot's memory at `pm_get_l`, reordered: the call's cells in front. -/
theorem pre_pl (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (a b : Nat) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      (ConLecheX86.F2.Prove.Kept.PmGetL.cells S (plArgs K F x e a b) ∗ plFrame K F S B x lim φ M) := by
  have h1 : (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ M) =
      ((V.T.cells S x.tv ∗ V.envCells S B x.env) ∗ StoreCells2 B S x.img ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        V.keptCells S B x.kept ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ M) := by
    unfold ConLecheX86.F2.Prove.F7.KCells
    rw [emp_sepConj]
    ac_rfl
  rw [h1, F.cells, K.cells]
  unfold ConLecheX86.F2.Prove.Kept.PmGetL.cells plArgs plFrame ConLecheX86.Prove.F7.KnotWords LGCells
  show _ = ((PairCells S (K.pi x.kept) ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
      ((S + 536#64) ↦₆₄ F.ovl x.tv x.env) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen)) ∗ _)
  ac_rfl

/-- **EDGE `defeq → pm_get_l`.** The native contract (reservation 0, nothing written) gives the knot form
`DefeqC.pmGetLK` at every knot view with the kept tables' relation `K` and the overlay's count `F`, at every need `nd`. -/
theorem pmGetLK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (nd : Nat)
    (h : ConLecheX86.F2.Prove.Kept.PmGetL.pmGetLC.Meets 0 (Kraken.Labels.label! "pm_get_l")) :
    (ConLecheX86.F2.Prove.F7.DefeqC.pmGetLK V nd).Meets 0 (Kraken.Labels.label! "pm_get_l") := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi2, hla, hlb⟩, hrep, -, -, -, -⟩ := hargs
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨hane, -, -, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hla
  obtain ⟨-, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlb
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, -⟩ := hacc
  obtain ⟨-, -, hpb⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hg32 : (K.li y.x.kept).gen < 2 ^ 32 := by
    rw [hlr.gen]; exact Nat.lt_of_lt_of_le hlr.gen_lt (by decide)
  have hval : ConLecheX86.Prove.Kept.bdec (ConLecheX86.F2.Prove.Kept.PmGetL.ans (plArgs K F y.x y.e y.a.a y.a.b)) =
      (if y.fe.ovl.isEmpty then none else y.σ.getP y.e (y.a.a, y.a.b)) := by
    unfold ConLecheX86.F2.Prove.Kept.PmGetL.ans
    by_cases h0 : F.ovl y.x.tv y.x.env = 0#64
    · have h1 : y.fe.ovl.isEmpty = true := hn.mp (by rw [h0]; rfl)
      simp only [plArgs, h0, h1, ↓reduceIte]; rfl
    · have h1 : ¬ y.fe.ovl.isEmpty = true := fun h2 => h0 (BitVec.eq_of_toNat_eq (hn.mpr h2))
      simp only [plArgs, h0, h1, ↓reduceIte, Bool.false_eq_true]
      rw [hlr.gen]
      exact hkr.pair.getP (by omega) ha32 hb32 y.e
  have hle : ConLecheX86.F2.Prove.Kept.PmGetL.ans (plArgs K F y.x y.e y.a.a y.a.b) ≤ 2 := by
    unfold ConLecheX86.F2.Prove.Kept.PmGetL.ans
    split
    · exact Nat.zero_le _
    · exact pair_getP_le_two hkr.pair (by omega) ha32 hb32 y.e _
  refine ⟨plArgs K F y.x y.e y.a.a y.a.b,
    plFrame K F y.S y.B y.x y.lim y.φ (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)), ?_,
    ⟨hkr.pair.ok, hkr.pair.vals, hg32, hdi, by dsimp only [plArgs]; omega, ha32, hsi2, hb32⟩,
    ⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hpb.1⟩, ?_, fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ConLecheX86.F2.Prove.Kept.PmGetL.cells t.noMem.regs.r14.toBitVec (plArgs K F y.x y.e y.a.a y.a.b) ∗ _
    rw [h14, pre_pl K F y.S y.B y.x y.lim y.φ y.e y.a.a y.a.b]
    exact SepProp.entails_refl _
  · intro s
    show (⌜s.regs.rax.toBitVec.toNat =
        ConLecheX86.F2.Prove.Kept.PmGetL.ans (plArgs K F y.x y.e y.a.a y.a.b)⌝ ∗
      ConLecheX86.F2.Prove.Kept.PmGetL.cells t.noMem.regs.r14.toBitVec (plArgs K F y.x y.e y.a.a y.a.b)) ∗ _ ⊢ _
    rw [h14, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right (if y.fe.ovl.isEmpty then none else y.σ.getP y.e (y.a.a, y.a.b))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨rfl, ?_, hrep, ConLecheX86.F2.Compose.Bridge.Kept.kgeom_refl _,
      ConLecheX86.Compose.Bridge.Kept.ext_refl _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.F7.DefeqC.pgCode _
      rw [hr, ← hval, pgCode_bdec hle]
    · rw [pre_pl K F y.S y.B y.x y.lim y.φ y.e y.a.a y.a.b]
      exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.F7Edges10
