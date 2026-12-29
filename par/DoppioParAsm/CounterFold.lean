import DoppioParAsm.Counter
import DoppioParAsm.FoldText
import DoppioParAsm.StepText

/-!
# `rg_decl_step` and `rg_drv_fold` with the counter

The contracts of the functions that do not know the counter, carried to the interface `cntI I rec`: the cell rides in the
frame. Then the theorems about the texts of `rg_decl_step` and `rg_drv_fold`, which hold for every interface, give
`drvFold_range`: `rg_drv_fold` with a counter that starts at `lo` runs `RangeFold` from `lo`.

What the release's flush and the cursor of `rg_drv_fold` need to know of a step is proved in the release for a checked record.
For a recorded one it is asked for here (`RecFacts`, `RecCur`).
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Parts WM declStep)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Decl.Tbl30 (meets_map pre_frame post_frame)
open ConLecheX86.Prove.F9.Decl.Tbl30C16 (post_add foldXFC)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs BndCells)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit MemoCells StartCells StartStep RiseCells RiseStep)
open ConLecheX86.F2.Cap16.DrvFoldR (CurLaws nextCur)
open ConLecheX86.Prove.F9.ArmX (withTbl stepXC gateXC)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)

namespace Doppio.Par

/-- A contract holds where it holds for the ghosts with `p` and for those without. -/
theorem meets_cases [XHost] {α : Type} {c : Contract α} {d : Nat} {e : Int64} (p : α → Prop)
    (h1 : ({ c with args := fun x t => p x ∧ c.args x t } : Contract α).Meets d e)
    (h2 : ({ c with args := fun x t => ¬ p x ∧ c.args x t } : Contract α).Meets d e) : c.Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  by_cases hp : p x
  · exact h1 x R ra t hcall ⟨hp, hargs⟩ hacc hstk
  · exact h2 x R ra t hcall ⟨hp, hargs⟩ hacc hstk

variable [XHost] (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) (hb : BasisStable I rec)

/-! ## The callees of `rg_decl_step` -/

/-- `basis_names_ok` does not know the counter. -/
theorem basisC_cnt {d : Nat} {e : Int64} (h : (basisC I).Meets d e) : (basisC (cntI I rec hb)).Meets d e :=
  meets_map (c1 := basisC I) (fun y : KArgs (cntI I rec hb) => (⟨y.S, y.B, y.d, y.σ.1, y.g, y.k, y.r, y.lo⟩ : KArgs I))
    (fun y _ => CntCell y.S y.σ.2)
    (fun y t => pre_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g))
    (fun _ _ h => h) (fun _ _ h => h)
    (fun y t _ => post_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- `env_facts_ok` does not know the counter: behind a checked record its contract is the one of `I`, behind a recorded
one the same with `rec`. -/
theorem factsC_cnt {d : Nat} {e : Int64} (h : (factsC I).Meets d e) (hr : (factsC (recI I rec hb)).Meets d e) :
    (factsC (cntI I rec hb)).Meets d e := by
  refine meets_cases (fun y => y.σ0.2 = 0#64) ?_ ?_
  · refine meets_map (c1 := factsC I)
      (fun y : FArgs (cntI I rec hb) => (⟨y.S, y.B, y.d, y.σ0.1, y.g0, y.σ.1, y.g, y.r, y.lo⟩ : FArgs I))
      (fun y _ => CntCell y.S y.σ.2)
      (fun y t => pre_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g)) ?_ (fun _ _ h => h)
      (fun y t _ => post_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g))
      (fun _ _ _ h => h) (fun _ _ _ _ h => h) h
    rintro y t ⟨hc, h14, h15, hdi, hk, hg, hlo, hn, hi⟩
    have hk1 := (cntP_kind.mp hk).1
    rw [ite_eq_left hc] at hk1
    exact ⟨h14, h15, hdi, hk1, hg, hlo, hn, hi⟩
  · refine meets_map (c1 := factsC (recI I rec hb))
      (fun y : FArgs (cntI I rec hb) =>
        (⟨y.S, y.B, y.d, y.σ0.1, y.g0, y.σ.1, y.g, y.r, y.lo⟩ : FArgs (recI I rec hb)))
      (fun y _ => CntCell y.S y.σ.2)
      (fun y t => pre_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g)) ?_ (fun _ _ h => h)
      (fun y t _ => post_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.σ y.g))
      (fun _ _ _ h => h) (fun _ _ _ _ h => h) hr
    rintro y t ⟨hc, h14, h15, hdi, hk, hg, hlo, hn, hi⟩
    have hk1 := (cntP_kind.mp hk).1
    rw [ite_eq_right hc] at hk1
    exact ⟨h14, h15, hdi, hk1, hg, hlo, hn, hi⟩

/-- **`rg_decl_step` with the counter.** -/
theorem declStep_cnt {k : Nat} (hk : XInfixAt StepR.code k)
    (hgate : (gateXC (cntI I rec hb)).Meets 0 (Kraken.Labels.label! "rg_decl_gate"))
    (hbasis : (basisC I).Meets 0 (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : (factsC I).Meets 0 (Kraken.Labels.label! "env_facts_ok"))
    (hfactsR : (factsC (recI I rec hb)).Meets 0 (Kraken.Labels.label! "env_facts_ok")) :
    (stepXC (cntI I rec hb)).Meets 0 (Kraken.Labels.label! "rg_decl_step") :=
  StepR.declStepX_meets_code (cntI I rec hb) hk hgate (basisC_cnt I rec hb hbasis) (factsC_cnt I rec hb hfacts hfactsR)

/-! ## The flush -/

variable (L : FlushI I)

/-- **What the flush has to know of a recorded declaration**, as `FlushI` says it of a checked one. -/
structure RecFacts : Prop where
  live : ∀ s g s' g' r r0, L.LiveF s g r → declStep (withKind I.P rec) r0 s = .ok ((), s') → I.Grows s g s' g' →
    L.LiveF s' g' r
  small : ∀ S B s g s' g' r, declStep (withKind I.P rec) r s = .ok ((), s') → I.Grows s g s' g' →
    (L.bnd S B s' g').small = (L.bnd S B s g).small
  tiled : ∀ s g s' g' r, L.Tiled s g → I.Inv s g → L.LiveF s g r → declStep (withKind I.P rec) r s = .ok ((), s') →
    I.Grows s g s' g' → L.TiledB s' g'

/-- **What `rg_drv_fold`'s cursor has to know of a recorded declaration**, as `CurLaws` says it of a checked one. -/
def RecCur (Cu : I.P.St → I.G → Prop) : Prop :=
  ∀ (d : DeclImg) (k : Nat) (r : I.P.Rec) (σ : I.P.St) (g : I.G) (σ' : I.P.St) (g' : I.G), DeclShape d → k < d.n →
    I.DeclAt d k r → L.LiveF σ g r → I.Inv σ g → I.Inv σ' g' → Cu σ g → declStep (withKind I.P rec) r σ = .ok ((), σ') →
    I.Grows σ g σ' g' → I.cur σ' = nextCur d.dw k (I.cur σ) ∧ Cu σ' g'

variable {I rec} in
omit [XHost] in
/-- A fact about both kinds of step is a fact about a step with the counter. -/
theorem cnt_elim {r : I.P.Rec} {s s' : I.P.St × BitVec 64} {φ : Prop} (h : declStep (cntP I.P rec) r s = .ok ((), s'))
    (h1 : declStep I.P r s.1 = .ok ((), s'.1) → φ) (h2 : declStep (withKind I.P rec) r s.1 = .ok ((), s'.1) → φ) : φ := by
  have h := (rangeStep_of_cnt h).1
  unfold rangeStep at h
  split at h
  · exact h2 h
  · exact h1 h

/-- **The flush with the counter**: it leaves the counter alone. -/
def cntL (hF : RecFacts I rec L) : FlushI (cntI I rec hb) where
  Fl s g s' g' := L.Fl s.1 g s'.1 g' ∧ s'.2 = s.2
  LiveF s := L.LiveF s.1
  liveF_live s := L.liveF_live s.1
  liveF_step s g s' g' r r0 hl hs hg :=
    cnt_elim hs (fun h => L.liveF_step s.1 g s'.1 g' r r0 hl h hg) (fun h => hF.live s.1 g s'.1 g' r r0 hl h hg)
  liveF_flush s g s' g' r hl hf := L.liveF_flush s.1 g s'.1 g' r hl hf.1
  own_flush s g s' g' r hl ho hf := L.own_flush s.1 g s'.1 g' r hl ho hf.1
  bnd S B s := L.bnd S B s.1
  VB S B s g := L.VB S B s.1 g ∗ CntCell S s.2
  v_bnd S B s g := by
    show I.V S B s.1 g ∗ CntCell S s.2 = BndCells S (L.bnd S B s.1 g) ∗ (L.VB S B s.1 g ∗ CntCell S s.2)
    rw [show I.V S B s.1 g = (BndCells S (L.bnd S B s.1 g) ∗ L.VB S B s.1 g) from L.v_bnd S B s.1 g, sepConj_assoc]
  Tiled s := L.Tiled s.1
  TiledB s := L.TiledB s.1
  tiled_step s g s' g' r ht hi hl hs hg :=
    cnt_elim hs (fun h => L.tiled_step s.1 g s'.1 g' r ht hi hl h hg) (fun h => hF.tiled s.1 g s'.1 g' r ht hi hl h hg)
  tiled_flush s g s' g' ht hf := L.tiled_flush s.1 g s'.1 g' ht hf.1
  small_step S B s g s' g' r hs hg :=
    cnt_elim hs (fun h => L.small_step S B s.1 g s'.1 g' r h hg) (fun h => hF.small S B s.1 g s'.1 g' r h hg)

variable (hF : RecFacts I rec L)

/-- `cap_flush` does not know the counter. -/
theorem flushCR_cnt {d : Nat} {e : Int64} (h : (flushCR I L).Meets d e) :
    (flushCR (cntI I rec hb) (cntL I rec hb L hF)).Meets d e :=
  meets_map (c1 := flushCR I L) (fun y : LArgs (cntI I rec hb) => (⟨y.S, y.B, y.d, y.s.1, y.g, y.lo⟩ : LArgs I))
    (fun y _ => CntCell y.S y.s.2)
    (fun y t => pre_frame _ _ (StackCells y.lo t) _ (cells_cnt I rec hb y.S y.B y.d y.s y.g))
    (fun _ _ h => h) (fun _ _ h => h)
    (fun y t _ => by
      show (∃∗ p : I.P.St × I.G, _) ∗ _ ⊢ _
      rw [sepExists_sepConj]
      refine sepExists_elim fun p => ?_
      rw [sepConj_assoc]
      refine pure_elim fun hp => ?_
      refine entails_trans ?_ (sepExists_intro (((p.1, y.s.2), p.2) : (I.P.St × BitVec 64) × I.G))
      refine entails_trans ?_ (pure_intro ⟨⟨hp.1, rfl⟩, hp.2⟩)
      rw [cells_cnt]
      exact Entails.of_eq (by ac_rfl))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- The six words of the tables that forget. -/
def memo_cnt (K : MemoSplit L) : MemoSplit (cntL I rec hb L hF) where
  memo S B s := K.memo S B s.1
  rest S B s g := K.rest S B s.1 g ∗ CntCell S s.2
  vb_memo S B s g := by
    show L.VB S B s.1 g ∗ CntCell S s.2 = MemoCells S (K.memo S B s.1 g) ∗ (K.rest S B s.1 g ∗ CntCell S s.2)
    rw [show L.VB S B s.1 g = (MemoCells S (K.memo S B s.1 g) ∗ K.rest S B s.1 g) from K.vb_memo S B s.1 g, sepConj_assoc]

/-- The cursor's laws. -/
theorem curLaws_cnt {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (hC : RecCur I rec L Cu) :
    CurLaws (cntI I rec hb) (cntL I rec hb L hF) (fun s => Cu s.1) where
  ok h := C.ok h
  start h1 h2 := C.start h1 h2
  step d k r s g s' g' h1 h2 h3 h4 h5 h6 h7 hs hg :=
    cnt_elim hs (fun h => C.step d k r s.1 g s'.1 g' h1 h2 h3 h4 h5 h6 h7 h hg)
      (fun h => hC d k r s.1 g s'.1 g' h1 h2 h3 h4 h5 h6 h7 h hg)
  flush s g s' g' h hf := C.flush s.1 g s'.1 g' h hf.1

/-- The step in front of the fold. -/
def start_cnt (N : StartStep L) : StartStep (cntL I rec hb L hF) where
  pl s := N.pl s.1
  cr s := N.cr s.1
  gt s := N.gt s.1
  rest S B s g := N.rest S B s.1 g ∗ CntCell S s.2
  split S B s g := by
    show I.V S B s.1 g ∗ CntCell S s.2 =
      StartCells S (N.pl s.1 g) (N.cr s.1 g) (N.gt s.1 g) ∗ (N.rest S B s.1 g ∗ CntCell S s.2)
    rw [show I.V S B s.1 g = (StartCells S (N.pl s.1 g) (N.cr s.1 g) (N.gt s.1 g) ∗ N.rest S B s.1 g) from N.split S B s.1 g,
      sepConj_assoc]
  st s g := (N.st s.1 g, s.2)
  lay s := N.lay s.1
  fill S B s g h := by
    show StartCells S 4294967295#32 0#64 0#64 ∗ (N.rest S B s.1 g ∗ CntCell S s.2) ⊢
      I.V S B (N.st s.1 g) (N.lay s.1 g) ∗ CntCell S s.2
    rw [← sepConj_assoc]
    exact sepConj_mono_left (N.fill S B s.1 g h)
  fl s g h := ⟨N.fl s.1 g h, rfl⟩
  lo s := N.lo s.1
  small S B s := N.small S B s.1

/-- The step behind a record. -/
def rise_cnt (E : RiseStep L) : RiseStep (cntL I rec hb L hF) where
  room s := E.room s.1
  num s := E.num s.1
  rest S B s g := E.rest S B s.1 g ∗ CntCell S s.2
  split S B s g := by
    show I.V S B s.1 g ∗ CntCell S s.2 = RiseCells S (E.room s.1 g) (E.num s.1 g) ∗ (E.rest S B s.1 g ∗ CntCell S s.2)
    rw [show I.V S B s.1 g = (RiseCells S (E.room s.1 g) (E.num s.1 g) ∗ E.rest S B s.1 g) from E.split S B s.1 g,
      sepConj_assoc]
  st s g := (E.st s.1 g, s.2)
  lay s := E.lay s.1
  fill S B s g h hn := by
    show RiseCells S (BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) (E.num s.1 g + 1#32) ∗
      (E.rest S B s.1 g ∗ CntCell S s.2) ⊢ I.V S B (E.st s.1 g) (E.lay s.1 g) ∗ CntCell S s.2
    rw [← sepConj_assoc]
    exact sepConj_mono_left (E.fill S B s.1 g h hn)
  fl s g h hn := ⟨E.fl s.1 g h hn, rfl⟩
  tiled s := E.tiled s.1
  lo s := E.lo s.1
  small S B s := E.small S B s.1

/-! ## The fold -/

/-- **The contract of `rg_drv_fold` in a worker**: the release's (`foldFC`), with the cell of the counter, which holds `lo` at
the start; the fold behind it is `RangeFold` from `lo`. -/
def rangeFoldC : Contract (DArgs I × BitVec 64) where
  pre y t := ((Cells I y.1.S y.1.B y.1.d y.1.σ0 y.1.g0 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗ StackCells y.1.lo t) ∗
    CntCell y.1.S y.2
  args y t := (Cap16Fold.foldFC I L).args y.1 t
  post y t _ := ∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl y.2.toNat y.1.σ0 y.1.g0 y.1.rs p.1 p.2⌝ ∗
    (((Cells I y.1.S y.1.B y.1.d p.1 p.2 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗ StackCells y.1.lo t) ∗
      CntCell y.1.S (BitVec.ofNat 64 (y.2.toNat - y.1.rs.length)))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc y t := (Cap16Fold.foldFC I L).acc y.1 t

/-- **`rg_drv_fold` with the counter runs the fold of a worker**, from the contracts of its two callees. -/
theorem drvFold_range (hF : RecFacts I rec L) (K : MemoSplit L) {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (hC : RecCur I rec L Cu)
    (N : StartStep L) (E : RiseStep L) {k : Nat} (hk : XInfixAt FoldR.codeR k)
    (hs : (stepXC (cntI I rec hb)).Meets 0 (Kraken.Labels.label! "rg_decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (withTbl (rangeFoldC I rec L)).Meets 0 (Kraken.Labels.label! "rg_drv_fold") := by
  have h := FoldR.drvFoldXFR_meets_code (cntI I rec hb) (cntL I rec hb L hF)
    (memo_cnt I rec hb L hF K) (curLaws_cnt I rec hb L hF C hC) (start_cnt I rec hb L hF N) (rise_cnt I rec hb L hF E) hk hs
    (flushCR_cnt I rec hb L hF hf)
  refine meets_map (c1 := foldXFC (cntI I rec hb) (cntL I rec hb L hF))
    (fun y : DArgs I × BitVec 64 => (⟨y.1.S, y.1.B, y.1.d, (y.1.σ0, y.2), y.1.g0, y.1.ob, y.1.os, y.1.rs,
      y.1.lo⟩ : DArgs (cntI I rec hb))) (fun _ _ => emp) ?_ (fun _ _ h => h) (fun _ _ h => h) ?_ (fun _ _ _ _ => trivial)
    (fun _ _ _ _ h => h) h
  · intro y t
    show (((Cells I y.1.S y.1.B y.1.d y.1.σ0 y.1.g0 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗ StackCells y.1.lo t) ∗
        CntCell y.1.S y.2) ∗ NatOpTblCells ⊢
      (((Cells (cntI I rec hb) y.1.S y.1.B y.1.d (y.1.σ0, y.2) y.1.g0 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗
        StackCells y.1.lo t) ∗ NatOpTblCells) ∗ emp
    rw [cells_cnt, sepConj_emp]
    exact Entails.of_eq (by ac_rfl)
  · intro y t s
    show ((∃∗ p : (I.P.St × BitVec 64) × I.G,
        ⌜Cap16Fold.FoldF (cntI I rec hb) (cntL I rec hb L hF).Fl (y.1.σ0, y.2) y.1.g0 y.1.rs p.1 p.2⌝ ∗
        ((Cells (cntI I rec hb) y.1.S y.1.B y.1.d p.1 p.2 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗ StackCells y.1.lo t)) ∗
        NatOpTblCells) ∗ emp ⊢
      (∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl y.2.toNat y.1.σ0 y.1.g0 y.1.rs p.1 p.2⌝ ∗
        (((Cells I y.1.S y.1.B y.1.d p.1 p.2 ∗ OrderCells y.1.S y.1.ob y.1.os) ∗ StackCells y.1.lo t) ∗
          CntCell y.1.S (BitVec.ofNat 64 (y.2.toNat - y.1.rs.length)))) ∗ NatOpTblCells
    rw [sepConj_emp]
    refine sepConj_mono_left (sepExists_elim fun p => pure_elim fun hp => ?_)
    obtain ⟨hr, hc⟩ := rangeFold_of_cnt I rec hb hp
    refine entails_trans ?_ (sepExists_intro ((p.1.1, p.2) : I.P.St × I.G))
    refine entails_trans ?_ (pure_intro hr)
    rw [cells_cnt, hc]
    exact Entails.of_eq (by ac_rfl)

end Doppio.Par
