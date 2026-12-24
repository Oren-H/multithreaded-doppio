import ConLecheX86.F2.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F9.UcLinkWhole
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F9.CrHrunR
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Prove.F9.CrMeets
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Compose.Bridge.KeptNum

open Kraken.X64

/-! ## The link at the map -/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Prove.View (hOKW)
open ConLecheX86.F2.Prove.View (KeptW WholeLaws)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (HNames HWk)

namespace ConLecheX86.F2.Prove.F9.UcM
open_if_ns ConLecheX86.Prove.F9.UcM

variable [XHost]

/-! ## The data functions of the walk memo at the map's view -/

omit [XHost] in
theorem sep_fourth_last (a b l c R : SepProp) : (a ∗ b ∗ l ∗ c ∗ R) = ((a ∗ b ∗ l ∗ R) ∗ c) := by
  simp only [sepConj_assoc]
  rw [sepConj_comm c R]

/-- The map's kept tables other than the walk memo and the literal word: `WholeM.keptRestW M` without `LitCell`. -/
def restLWM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS k.rule ∗
    DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM ConLecheX86.Prove.View.oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S k

omit [XHost] in
/-- **The literal word and the walk memo are exactly four cells of the kept tables' cells, at the map.** -/
theorem cells_wholeM (M : LMap) (S B : BitVec 64) (k : KeptW) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k =
      restLWM M S B k ∗ LitCell S k.lr ∗ ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) := by
  rw [ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M S B k, ← sepConj_assoc (restLWM M S B k)]
  congr 1
  unfold restLWM ConLecheX86.F2.Prove.View.WholeM.keptRestW
  exact sep_fourth_last _ _ _ _ _

/-! ## The memo facts that the map's `keptOK` gives -/

omit [XHost] in
theorem memo_wholeM {M : LMap} {L2 : Lim2} {fe : EnvV} {im : StoreImg2} {k : KeptW} {σ : RState}
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe im k σ) :
    k.walk.length = aWords ∧ StampsLe k.gen k.walk ∧ k.wb.toNat + 8 * aWords ≤ 2 ^ 64 :=
  ⟨h.1.walkLen, h.1.stamps, h.2.wfit⟩

omit [XHost] in
/-- **A memo put keeps what the map's view asks of the kept tables**: no clause of `KeptOKW` other than the two
about the memo mentions `gen` or `walk`, and no clause of `WholeM.KeptMore M` does -- `limbLen`, the one field
the map adds, is about `lsp`. -/
theorem put_ok_wholeM {M : LMap} {L2 : Lim2} {fe : EnvV} {im : StoreImg2} {k : KeptW} {σ : RState}
    {g : BitVec 32} {w : List (BitVec 64)} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe im k σ)
    (hl : w.length = aWords) (hs : StampsLe g w) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe im (ConLecheX86.F2.Prove.F9.Uc.putW k g w) σ :=
  ⟨{ h.1 with walkLen := hl, stamps := hs }, { h.2 with }⟩

/-! ## `acc` at the map -/

theorem acc_wholeM {M : LMap} {S B : BitVec 64} {k : KeptW}
    (ha : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hl : k.walk.length = aWords) :
    WrOK k.wb (8 * aWords) := by
  rw [← hl]; exact ha.2.2.2.2.2.1

/-! ## The environment link at the map's view -/

def envLinkWholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ConLecheX86.F2.Prove.F11.Leaf.EnvLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  img := id
  cells := fun _ _ _ => rfl
  ok := fun _ _ _ _ h => h.rep
  acc := fun _ _ _ h => h

/-! ## The record -/

def ucLinkOfWholeM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ConLecheX86.F2.Prove.F9.Uc.UcLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  env := envLinkWholeM M L
  wb := fun k => k.wb
  gen := fun k => k.gen
  walk := fun k => k.walk
  lit := fun k => k.lr
  rest := restLWM M
  put := ConLecheX86.F2.Prove.F9.Uc.putW
  cells := cells_wholeM M
  put_rest := fun _ _ _ _ _ => rfl
  put_lit := fun _ _ _ => rfl
  put_wb := fun _ _ _ => rfl
  put_gen := fun _ _ _ => rfl
  put_walk := fun _ _ _ => rfl
  acc := fun S B k hk hl => acc_wholeM (M := M) (S := S) (B := B) (k := k) hk hl
  memo := fun _ _ _ _ h => memo_wholeM (M := M) h
  put_ok := fun _ _ _ _ _ _ h hl hs => put_ok_wholeM (M := M) h hl hs
  put_geom := fun k g w hl hk => ConLecheX86.F2.Prove.F9.Uc.put_geom_whole k g w hl hk
  hnames := fun _ _ _ σ hs hk h =>
    ⟨ConLecheX86.F2.Prove.F9.Uc.hnames_of_hOKW h hk.2.lit.1,
      ConLecheX86.F2.Prove.F9.Uc.hwk_of_hOKW (st := σ.store) h,
      ConLecheX86.Prove.F9.Uc.hsorry_of_hOKW (st := σ.store) h⟩

end ConLecheX86.F2.Prove.F9.UcM

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F9.CrHrunM
open_if_ns ConLecheX86.Prove.F9.CrHrunM

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.WalkPureAux
open ConLecheX86.F2.Prove.F9.CrHrun (RBitsOK hrun_core rBitsOK_of_rbase)

variable [X86WP.XHost]

/-- **`hrun` at the map's view**: the same term, with
`WholeM.wholeKView M L` for `View.wholeKView L`. NO `*_full` tie-back -- the statement carries `KImg` and
`KRep` at the view (writers' rule 3). -/
theorem hrun_of_viewM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hR : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
        RBitsOK fe σ.store) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState)
      (h : ConLecheX86.Model.Handle) (b : Bool),
      ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.F7.LiveE σ.store h →
      constsResolveH σ.store fe (natLitH σ.store fe fe.wk) (litFlagsH σ.store fe fe.wk) h = some b →
      @ConLecheX86.Model.Ind.constsResolveFFastF2 RState T.I fe h σ = .ok (b, σ) := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  intro fe x σ h b hrep hl hb
  exact ConLecheX86.F2.Prove.F9.CrHrun.hrun_core ⟨_, K, I, I_eq, cn⟩ hrep.1.wf hrep.2.2.2.1.wkOK
    (hR fe x σ hrep) hl hb

theorem rbase_of_viewM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (T : ConLecheX86.F2.Prove.F11.TierI) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (hR : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → ConLecheX86.Prove.View.RBase σ.store fe) :
    ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → ConLecheX86.Prove.View.RBase σ.store fe := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  exact hR

end ConLecheX86.F2.Prove.F9.CrHrunM
