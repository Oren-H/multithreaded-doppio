import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.LiftIlpCore
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F5c.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvAcc EnvCells)
open ConLecheX86.Prove.F7 (ILA resLv KLoc LimitCell FuelCell TowerCell KnotWords)
open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KRep KGeom KCells StoreStep2 EnvOKW lvlSubstK areaWs)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT wTGeom keptOKW keptCellsW)
open ConLecheX86.Prove.F5c (LPLists StackCells LvOK)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC substLW_grows)
open ConLecheX86.F2.Prove.F5c.Lift.Ilp (uloc lists lentOf OKL addr_uloc cells_uloc okl_of_holds holds_uloc
  lends_own sigC sigC_meets VW ilRest kcells_eq ilQ ilOwn ilLent noro_rest)

namespace ConLecheX86.F2.Compose.Bridge

namespace LvlSubstLift

/-! ## The model side of `lvl_subst` -/

/-- A level handle that decodes is a live level node. -/
theorem liveL_of_dec {st : Store} {u : Handle} (hd : (st.decodeL u).isSome) : (st.viewL? u).isSome := by
  rw [Store.decodeL.eq_def] at hd
  cases hv : st.viewL? u with
  | none => rw [hv] at hd; simp at hd
  | some _ => rfl

theorem substLH_ok {σ : RState} {ks vs : List Handle} {h r : Handle} {st' : Store}
    (hrun : substLWF2 σ.store ks vs h = some (r, st')) :
    Red.substLHF2 ks vs h σ = .ok (r, { σ with store := st' }) := by
  simp only [Red.substLHF2, Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hrun, set,
    StateT.set, MonadStateOf.set, Pure.pure, StateT.pure, Except.bind, Except.pure]

section Acc

variable [XHost]

theorem acc_uloc' {e : EnvImg} (he : EnvAcc e) {k : KLoc} (hk : OKL e k) (hx : k.acc) : (uloc e k).acc := by
  cases k with
  | arena q => trivial
  | env base q =>
    have hk' : base = e.eb ∨ base = e.rb := hk
    show RdOK base (8 * (areaWs e base).length)
    unfold areaWs
    by_cases h1 : base = e.eb
    · rw [ite_eq_left h1, h1]; exact RdOK.of_wr he.1
    · rw [ite_eq_right h1, hk'.resolve_left h1]; exact RdOK.of_wr he.2.2.2
  | buf a cs => exact hx

end Acc

/-! ## The view, the forms, the contracts -/

section Main

variable [XHost] {L2 : Lim2} (L : WholeLaws L2)

/-- **`lvlSubstC`'s memory** at the state block `S`, arena `B`, stack pointer `r`, with the image `img`, `vi`
(the walk memo area is NOT in it). -/
def subMem {i0 : StoreTImg} (y : SubstArgs (wTg i0)) (B S r : BitVec 64) (img : StoreImg2) (vi : StoreTImg) :
    SepProp :=
  StoreCells2 B S img ∗ wT.cells S vi ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo r

def lvFrame (S : BitVec 64) (x : KImg (VW L)) (φ : Nat) (e : Bool) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ ConLecheX86.Prove.Kept.XCells S x.kept.x ∗
    ConLecheX86.Prove.Kept.PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗
    ConLecheX86.Prove.Kept.DCells S oRuleB oRuleM oRuleS x.kept.rule ∗
    ConLecheX86.Prove.Kept.DCells S oLeqvB oLeqvM oLeqvS x.kept.leqv ∗ FuelCell S φ ∗ TowerCell S e ∗
    LitCell S x.kept.lr ∗ ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗ ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    ((S + 928#64) ↦₆₄ x.kept.wb) ∗ ((S + 532#64) ↦₃₂ x.kept.gen) ∗ (x.kept.wb ↦₆₄* x.kept.walk) ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S x.kept

/-- **The memory: the lent cells and the knot's rest are the native memory (at the view `wTg i0`) and the
frame.** -/
theorem mem_eq (i0 : StoreTImg) (S B r lim lo : BitVec 64) (x : KImg (VW L)) (φ : Nat) (e : Bool) (ila : ILA)
    (y : SubstArgs (wTg i0)) (hL : y.L = lists x.env ila) (hlim : y.lim = lim) (hlo : y.lo = lo)
    (hks : OKL x.env ila.ks) (hvs : OKL x.env ila.vs) :
    (lentOf x.env ila ∗ (ilRest L S B x ∗ KnotWords S lim φ e ∗ memRegion lo (r.toNat - lo.toNat))) =
      (subMem y B S r x.img x.tv ∗ lvFrame L S x φ e) := by
  show _ = ((StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo r) ∗
    lvFrame L S x φ e)
  simp only [LPLists.cells, hL, hlim, hlo, lists, cells_uloc _ _ hks, cells_uloc _ _ hvs,
    pointsToWords64RO_nil, emp_sepConj, StackCells, ilRest, lvFrame, KnotWords, lentOf, keptCellsW]
  ac_rfl

/-- The knot image after a call: only the store's image and the other tables' image change (the kept image is
untouched). -/
def ximg (x : KImg (VW L)) (img' : StoreImg2) (vi' : StoreTImg) : KImg (VW L) :=
  ⟨img', vi', x.env, x.kept, x.hs⟩

/-- The native ghost of a knot call, at the view `wTg` of the entry's T image. -/
def ghost (a : KArgs (VW L) ILA) : SubstArgs (wTg a.x.tv) :=
  ⟨a.σ.store, a.x.img, a.x.tv, lists a.x.env a.a, a.lim, a.lo⟩

/-- The knot post's pure part of `lvlSubstK`. -/
def lvPost (a : KArgs (VW L) ILA) (s : MachineData) (v : Handle) (σ' : RState) (x' : KImg (VW L))
    (φ' : Nat) : Prop :=
  Red.substLHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (v, σ') ∧ resLv v σ' s ∧ KRep (VW L) a.fe x' σ' ∧
    KGeom (VW L) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the return. -/
def lvQ' (a : KArgs (VW L) ILA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (VW L), ∃∗ φ' : Nat,
    ⌜lvPost L a s v σ' x' φ'⌝ ∗
      (ilRest L a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **The native contract at the knot's ghost** (the lists' read-only cells in pre and post). -/
def liftC (nd : Nat) : Contract (KArgs (VW L) ILA) where
  pre a t := ilLent L a t ∗ ilQ L a t
  args a t := (lvlSubstK (wholeKView L) nd).args a t
  post a t s := lvQ' L a t s ∗ ilLent L a t
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (lvlSubstK (wholeKView L) nd).acc a t

/-! ## What the caller keeps holds no read-only cell -/

theorem noro_Q' (a : KArgs (VW L) ILA) (t s : MachineData) : SepProp.NoRO (lvQ' L a t s) := by
  unfold lvQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((noro_rest L _ _ _).sepConj ?_)
  unfold KnotWords LimitCell FuelCell TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

/-! ## The model side at the whole view -/

/-- **The model side of the lift**: what the native post says gives the model's run of `Red.substLHF2`, the
answer's liveness as a LEVEL node, EQUAL STATE at the image after, the geometry and the store's growth. -/
theorem lift_core (a : KArgs (VW L) ILA) (hrep : KRep (VW L) a.fe a.x a.σ)
    (hdecL : ∀ v ∈ a.a.vsL.take a.a.n, (a.σ.store.decodeL v).isSome) (hdecU : (a.σ.store.decodeL a.a.h).isSome)
    {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg}
    (hrun : substLWF2 a.σ.store a.a.ksL a.a.vsL a.a.h = some (rax, st'))
    (hok' : StoreImgOK2 st' img') (htok' : wT.ok st' img' vi') (hss : StoreStep2 a.σ.store st' a.x.img img')
    (hG : wTGeom a.x.tv vi') :
    Red.substLHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (rax, { a.σ with store := st' }) ∧ (st'.viewL? rax).isSome ∧
      KRep (VW L) a.fe (ximg L a.x img' vi') { a.σ with store := st' } ∧
      KGeom (VW L) a.x (ximg L a.x img' vi') ∧ a.σ.store.Ext st' := by
  obtain ⟨hok, -, henv, hh, hk⟩ := hrep
  have henv' : EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  replace hk : keptOKW L2 a.fe a.x.img a.x.kept a.σ := hk
  have hl : LvOK a.a.ksL a.a.vsL a.σ.store = true := by
    unfold LvOK; exact List.all_eq_true.mpr hdecL
  obtain ⟨-, hext, hdr⟩ := substLW_grows a.a.h a.σ.store rax st' hok.wf2 hl hdecU hrun
  have hk1 : keptOKW L2 a.fe img' a.x.kept { a.σ with store := st' } :=
    (by first | exact L.kept_step hk hok hext hss | exact L.kept_step hk hext hss)
  refine ⟨substLH_ok hrun, liveL_of_dec hdr,
    ⟨hok', htok', EnvOKW.of_step henv' hok hext hss, L.h_step hh hext, hk1⟩, ?_, hext⟩
  obtain ⟨gl, -, gt, gtabs⟩ := hss.1
  exact ⟨⟨gl, gt, gtabs⟩, hG, rfl, rfl, (VW L).keptGeom_refl _⟩

/-! ## The three steps -/

/-- **Step 1: the native contract, at the view `wTg` of the entry's T image, at the knot's ghost.** -/
theorem lift_native {nd : Nat} (hnd : 32 ≤ nd) {f : Int64} (hn : ∀ i0, (lvlSubstC (wTg i0)).Meets 0 f) :
    (liftC L nd).Meets 0 f := by
  refine Contract.Meets.refine (sigC_meets (c := fun i0 => lvlSubstC (wTg i0)) hn) ?_
  intro a t m R hargs hacc _
  obtain ⟨⟨hr14, hr15, ⟨⟨hrdi, hrsi, hrdx, hrcx, hdecL⟩, hdecU⟩, hrep, -, -, hlim, hneed⟩, hks, hvs⟩ := hargs
  obtain ⟨⟨hsA, htA, heA, -, -⟩, ⟨hxa1, hxa2⟩, hsa⟩ := hacc
  have hrep0 := hrep
  obtain ⟨hok, htok, henv, -, -⟩ := hrep0
  have henv' : EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  have hneed' : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hok1 := okl_of_holds hks
  have hok2 := okl_of_holds hvs
  refine ⟨⟨a.x.tv, ghost L a⟩, lvFrame L a.S a.x a.φ a.e, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ subMem (ghost L a) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec
      t.noMem.regs.rsp.toBitVec a.x.img a.x.tv ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq (mem_eq L a.x.tv a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.a
      (ghost L a) rfl rfl rfl hok1 hok2)
  ·
    refine ⟨hok, ⟨htok, rfl, rfl, rfl⟩, ?_, ?_, ?_, hlim,
      (by show a.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat; omega)⟩
    ·
      show ConLecheX86.F2.Prove.F5c.LPLists.OK (lists a.x.env a.a) a.σ.store a.x.img
        t.noMem.regs.rdx.toBitVec.toNat
      rw [hrdx]
      exact ⟨rfl, holds_uloc henv'.rep hks, holds_uloc henv'.rep hvs, hdecL, by simp [lists]⟩
    ·
      refine ⟨?_, ?_, rfl⟩
      · exact hrdi.trans (addr_uloc a.x.env _ _ a.a.ks).symm
      · exact hrsi.trans (addr_uloc a.x.env _ _ a.a.vs).symm
    ·
      show (a.σ.store.decodeL t.noMem.regs.rcx.toBitVec.toNat).isSome
      rw [hrcx]; exact hdecU
  ·
    refine ⟨?_, ?_, ⟨fun j hj => absurd hj (by simp [ghost, lists]), acc_uloc' heA hok1 hxa1,
      acc_uloc' heA hok2 hxa2⟩, hsa⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
  ·
    intro s
    simp only [sigC, lvlSubstC, liftC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun vi' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrcx] at hP
    obtain ⟨hrun, hok', ⟨htok', hG⟩, -, hss⟩ := hP
    obtain ⟨hlp, hlive', hrep', hgeom, hext⟩ := lift_core L a hrep hdecL hdecU hrun hok' htok' hss hG
    simp only [lvQ', sepExists_sepConj_left]
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximg L a.x img' vi') (Entails.sepExists_right a.φ ?_)))
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine Entails.pure_right ⟨hlp, ⟨rfl, hlive'⟩, hrep', hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ ?_
    rw [hr14, hr15]
    exact Entails.trans (Entails.of_eq (mem_eq L a.x.tv a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximg L a.x img' vi') a.φ a.e a.a (ghost L a) rfl rfl rfl hok1 hok2).symm)
      (Entails.of_eq (sepConj_comm _ _))

/-- **Step 2: the caller lends the lists' cells read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lend {nd : Nat} {f : Int64} (h : (liftC L nd).Meets 0 f) :
    (lendC (liftC L nd) (ilOwn L) (ilQ L) (lvQ' L)).Meets 0 f :=
  meets_lend h (ilOwn L) (ilLent L) (ilQ L) (lvQ' L) (fun a _ => lends_own a.S a.x.env a.a)
    (fun _ _ => Entails.refl _) (fun _ _ _ => sepConj_mono_right (entails_anyHeap _))
    (fun a t s => noro_Q' L a t s)

/-- **Step 3: the lending contract is the knot form** (same ghost; `KCells` = `EnvCells` ∗ the rest). -/
theorem lift_knot {nd : Nat} {f : Int64} (h : (lendC (liftC L nd) (ilOwn L) (ilQ L) (lvQ' L)).Meets 0 f) :
    (lvlSubstK (wholeKView L) nd).Meets 0 f := by
  refine Contract.Meets.refine h ?_
  intro a t m R hargs hacc _
  refine ⟨a, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    show (KCells (VW L) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ ConLecheX86.Prove.F7.ILA.xcells a.a ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
        (EnvCells a.S a.x.env ∗ ConLecheX86.Prove.F7.ILA.xcells a.a) ∗ ilQ L a t.noMem
    rw [kcells_eq]
    unfold ilQ
    exact Entails.of_eq (by ac_rfl)
  · intro s
    rw [sepConj_emp]
    show (EnvCells a.S a.x.env ∗ ConLecheX86.Prove.F7.ILA.xcells a.a) ∗ lvQ' L a t.noMem s ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (VW L), ∃∗ φ' : Nat, ⌜lvPost L a s v σ' x' φ'⌝ ∗
        (KCells (VW L) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ ConLecheX86.Prove.F7.ILA.xcells a.a ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    rw [sepConj_comm]
    simp only [lvQ', sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
      Entails.sepExists_elim fun φ' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.pure_right hP ?_))))
    have he : x'.env = a.x.env := hP.2.2.2.1.2.2.1
    rw [kcells_eq, he]
    exact Entails.of_eq (by ac_rfl)

end Main

end LvlSubstLift

theorem lvlSubstK_of_native [XHost] {L2 : Lim2} (L : WholeLaws L2) {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.F5c.lvlSubstC (wTg i0)).Meets 0 (Kraken.Labels.label! "lvl_subst")) :
    (ConLecheX86.F2.Prove.F7.lvlSubstK (wholeKView L) nd).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  LvlSubstLift.lift_knot L (LvlSubstLift.lift_lend L (LvlSubstLift.lift_native L hnd hn))

end ConLecheX86.F2.Compose.Bridge
