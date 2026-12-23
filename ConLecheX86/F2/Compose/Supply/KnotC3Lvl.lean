import ConLecheX86Text.Version14
import ConLecheX86.Hand.Compose.Placed3.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsProof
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
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.IlpM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Prove.Lvl.Subst
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Values.F2C3
import ConLecheX86.F2.Compose.Values.F2C3Chunk
import ConLecheX86.F2.Prove.Kept.RuleBodyAt
import ConLecheX86.F2.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePut
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.PinsC16.DumpLemmas
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.Knot
import X86WP.Mech.Conseq
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2
import ConLecheX86.F2.Prove.F5c.ILPGoMeets
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkPi
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.MkLet2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.MkLListMeets2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Store.GenFix0Proof2

open Kraken.X64

/-! ## Part 1: `LvlSubstLift`, view-free -/

section LvlSubstLiftSec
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

open ConLecheX86.F2.Compose.Bridge (wTg)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Lvl.LvlSubstLift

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

end Main

end ConLecheX86.F2.Compose.Supply.KnotC3Lvl.LvlSubstLift

end LvlSubstLiftSec

/-! ## Part 2: `lvl_subst` over the map -/

section LvlSubstKMSec
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvAcc EnvCells)
open ConLecheX86.Prove.F7 (ILA resLv KLoc LimitCell FuelCell TowerCell KnotWords)
open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KRep KGeom KCells StoreStep2 EnvOKW lvlSubstK areaWs)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (WholeLaws wT wTGeom)
open ConLecheX86.Prove.F5c (LPLists StackCells LvOK)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC substLW_grows)
open ConLecheX86.F2.Prove.F5c.Lift.Ilp (uloc lists lentOf OKL addr_uloc cells_uloc okl_of_holds holds_uloc
  lends_own sigC sigC_meets)
open ConLecheX86.F2.Prove.F5c.Lift.IlpM (VW ilRest kcells_eq ilQ ilOwn ilLent noro_rest)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge (wTg)
open ConLecheX86.F2.Compose.Supply.KnotC3Lvl.LvlSubstLift (subMem liveL_of_dec substLH_ok acc_uloc')
open ConLecheX86.F2.Compose.Bridge

namespace ConLecheX86.F2.Compose.Supply.KnotC3Lvl.LvlSubstKM

section Main

variable [XHost] {L2 : Lim2} (M : LMap) (L : WholeLaws L2)

def lvFrame (S : BitVec 64) (x : KImg (VW M L)) (φ : Nat) (e : Bool) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ ConLecheX86.Prove.Kept.XCells S x.kept.x ∗
    ConLecheX86.Prove.Kept.PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗
    ConLecheX86.Prove.Kept.DCells S oRuleB oRuleM oRuleS x.kept.rule ∗
    ConLecheX86.Prove.Kept.DCells S oLeqvB oLeqvM oLeqvS x.kept.leqv ∗ FuelCell S φ ∗ TowerCell S e ∗
    LitCell S x.kept.lr ∗ ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗ ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    ((S + 928#64) ↦₆₄ x.kept.wb) ∗ ((S + 532#64) ↦₃₂ x.kept.gen) ∗ (x.kept.wb ↦₆₄* x.kept.walk) ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S x.kept

/-- **The memory: the lent cells and the knot's rest are the native memory (at the view `wTg i0`) and the
frame.** -/
theorem mem_eq (i0 : StoreTImg) (S B r lim lo : BitVec 64) (x : KImg (VW M L)) (φ : Nat) (e : Bool) (ila : ILA)
    (y : SubstArgs (wTg i0)) (hL : y.L = lists x.env ila) (hlim : y.lim = lim) (hlo : y.lo = lo)
    (hks : OKL x.env ila.ks) (hvs : OKL x.env ila.vs) :
    (lentOf x.env ila ∗ (ilRest M L S B x ∗ KnotWords S lim φ e ∗ memRegion lo (r.toNat - lo.toNat))) =
      (subMem y B S r x.img x.tv ∗ lvFrame M L S x φ e) := by
  show _ = ((StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo r) ∗
    lvFrame M L S x φ e)
  simp only [LPLists.cells, hL, hlim, hlo, lists, cells_uloc _ _ hks, cells_uloc _ _ hvs,
    pointsToWords64RO_nil, emp_sepConj, StackCells, ilRest, lvFrame, KnotWords, lentOf, ConLecheX86.F2.Prove.View.WholeM.keptCellsW]
  ac_rfl

/-- The knot image after a call: only the store's image and the other tables' image change (the kept image is
untouched). -/
def ximg (x : KImg (VW M L)) (img' : StoreImg2) (vi' : StoreTImg) : KImg (VW M L) :=
  ⟨img', vi', x.env, x.kept, x.hs⟩

/-- The native ghost of a knot call, at the view `wTg` of the entry's T image. -/
def ghost (a : KArgs (VW M L) ILA) : SubstArgs (wTg a.x.tv) :=
  ⟨a.σ.store, a.x.img, a.x.tv, lists a.x.env a.a, a.lim, a.lo⟩

/-- The knot post's pure part of `lvlSubstK`. -/
def lvPost (a : KArgs (VW M L) ILA) (s : MachineData) (v : Handle) (σ' : RState) (x' : KImg (VW M L))
    (φ' : Nat) : Prop :=
  Red.substLHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (v, σ') ∧ resLv v σ' s ∧ KRep (VW M L) a.fe x' σ' ∧
    KGeom (VW M L) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the return. -/
def lvQ' (a : KArgs (VW M L) ILA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (VW M L), ∃∗ φ' : Nat,
    ⌜lvPost M L a s v σ' x' φ'⌝ ∗
      (ilRest M L a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **The native contract at the knot's ghost** (the lists' read-only cells in pre and post). -/
def liftC (nd : Nat) : Contract (KArgs (VW M L) ILA) where
  pre a t := ilLent M L a t ∗ ilQ M L a t
  args a t := (lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t
  post a t s := lvQ' M L a t s ∗ ilLent M L a t
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).acc a t

/-! ## What the caller keeps holds no read-only cell -/

theorem noro_Q' (a : KArgs (VW M L) ILA) (t s : MachineData) : SepProp.NoRO (lvQ' M L a t s) := by
  unfold lvQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((noro_rest M L _ _ _).sepConj ?_)
  unfold KnotWords LimitCell FuelCell TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

/-! ## The model side at the whole view -/

/-- **The model side of the lift**: what the native post says gives the model's run of `Red.substLHF2`, the
answer's liveness as a LEVEL node, EQUAL STATE at the image after, the geometry and the store's growth. -/
theorem lift_core (a : KArgs (VW M L) ILA) (hrep : KRep (VW M L) a.fe a.x a.σ)
    (hdecL : ∀ v ∈ a.a.vsL.take a.a.n, (a.σ.store.decodeL v).isSome) (hdecU : (a.σ.store.decodeL a.a.h).isSome)
    {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg}
    (hrun : substLWF2 a.σ.store a.a.ksL a.a.vsL a.a.h = some (rax, st'))
    (hok' : StoreImgOK2 st' img') (htok' : wT.ok st' img' vi') (hss : StoreStep2 a.σ.store st' a.x.img img')
    (hG : wTGeom a.x.tv vi') :
    Red.substLHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (rax, { a.σ with store := st' }) ∧ (st'.viewL? rax).isSome ∧
      KRep (VW M L) a.fe (ximg M L a.x img' vi') { a.σ with store := st' } ∧
      KGeom (VW M L) a.x (ximg M L a.x img' vi') ∧ a.σ.store.Ext st' := by
  obtain ⟨hok, -, henv, hh, hk⟩ := hrep
  have henv' : EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have hl : LvOK a.a.ksL a.a.vsL a.σ.store = true := by
    unfold LvOK; exact List.all_eq_true.mpr hdecL
  obtain ⟨-, hext, hdr⟩ := substLW_grows a.a.h a.σ.store rax st' hok.wf2 hl hdecU hrun
  have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe img' a.x.kept { a.σ with store := st' } :=
    ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hk hok hext hss
  refine ⟨substLH_ok hrun, liveL_of_dec hdr,
    ⟨hok', htok', EnvOKW.of_step henv' hok hext hss, L.h_step hh hext, hk1⟩, ?_, hext⟩
  obtain ⟨gl, -, gt, gtabs⟩ := hss.1
  exact ⟨⟨gl, gt, gtabs⟩, hG, rfl, rfl, (VW M L).keptGeom_refl _⟩

/-! ## The three steps -/

/-- **Step 1: the native contract, at the view `wTg` of the entry's T image, at the knot's ghost.** -/
theorem lift_native {nd : Nat} (hnd : 32 ≤ nd) {f : Int64} (hn : ∀ i0, (lvlSubstC (wTg i0)).Meets 0 f) :
    (liftC M L nd).Meets 0 f := by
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
  refine ⟨⟨a.x.tv, ghost M L a⟩, lvFrame M L a.S a.x a.φ a.e, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ subMem (ghost M L a) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec
      t.noMem.regs.rsp.toBitVec a.x.img a.x.tv ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq (mem_eq M L a.x.tv a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.a
      (ghost M L a) rfl rfl rfl hok1 hok2)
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
    obtain ⟨hlp, hlive', hrep', hgeom, hext⟩ := lift_core M L a hrep hdecL hdecU hrun hok' htok' hss hG
    simp only [lvQ', sepExists_sepConj_left]
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximg M L a.x img' vi') (Entails.sepExists_right a.φ ?_)))
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine Entails.pure_right ⟨hlp, ⟨rfl, hlive'⟩, hrep', hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ ?_
    rw [hr14, hr15]
    exact Entails.trans (Entails.of_eq (mem_eq M L a.x.tv a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximg M L a.x img' vi') a.φ a.e a.a (ghost M L a) rfl rfl rfl hok1 hok2).symm)
      (Entails.of_eq (sepConj_comm _ _))

/-- **Step 2: the caller lends the lists' cells read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lend {nd : Nat} {f : Int64} (h : (liftC M L nd).Meets 0 f) :
    (lendC (liftC M L nd) (ilOwn M L) (ilQ M L) (lvQ' M L)).Meets 0 f :=
  meets_lend h (ilOwn M L) (ilLent M L) (ilQ M L) (lvQ' M L) (fun a _ => lends_own a.S a.x.env a.a)
    (fun _ _ => Entails.refl _) (fun _ _ _ => sepConj_mono_right (entails_anyHeap _))
    (fun a t s => noro_Q' M L a t s)

/-- **Step 3: the lending contract is the knot form** (same ghost; `KCells` = `EnvCells` ∗ the rest). -/
theorem lift_knot {nd : Nat} {f : Int64} (h : (lendC (liftC M L nd) (ilOwn M L) (ilQ M L) (lvQ' M L)).Meets 0 f) :
    (lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 f := by
  refine Contract.Meets.refine h ?_
  intro a t m R hargs hacc _
  refine ⟨a, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    show (KCells (VW M L) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ ConLecheX86.Prove.F7.ILA.xcells a.a ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
        (EnvCells a.S a.x.env ∗ ConLecheX86.Prove.F7.ILA.xcells a.a) ∗ ilQ M L a t.noMem
    rw [kcells_eq]
    unfold ilQ
    exact Entails.of_eq (by ac_rfl)
  · intro s
    rw [sepConj_emp]
    show (EnvCells a.S a.x.env ∗ ConLecheX86.Prove.F7.ILA.xcells a.a) ∗ lvQ' M L a t.noMem s ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (VW M L), ∃∗ φ' : Nat, ⌜lvPost M L a s v σ' x' φ'⌝ ∗
        (KCells (VW M L) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ ConLecheX86.Prove.F7.ILA.xcells a.a ∗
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
theorem lvlSubstK_of_nativeM [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (V : KView)
    (hV : V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0 : ConLecheX86.Prove.Store.StoreTImg,
      (ConLecheX86.F2.Prove.F5c.lvlSubstC (wTg i0)).Meets 0 (Kraken.Labels.label! "lvl_subst")) :
    (ConLecheX86.F2.Prove.F7.lvlSubstK V nd).Meets 0 (Kraken.Labels.label! "lvl_subst") := by
  subst hV
  exact lift_knot M L (lift_lend M L (lift_native M L hnd hn))

end ConLecheX86.F2.Compose.Supply.KnotC3Lvl.LvlSubstKM

end LvlSubstKMSec

section RbaSec
namespace ConLecheX86.F2.Compose.Supply.KnotC3Lvl.Rba

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (AllF8 Views)
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg freshT_keep dwT_keep wTg_keep genPartG mkVC_fresh mkVC_dw
  dw_internE fresh_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)
open ConLecheX86.F2.Prove.Kept.RBA (RbaCallees)

variable [XHost]

omit [XHost] in
/-- An `internLsC2` maker: its node is a level list, which has no cache word. -/
theorem fresh_internLs {st st' : Store} {us : List Handle} {h : Handle}
    (hm : st.internLsC2 us = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ ∀ w ∈ cacheWords2 v', w ∈ ([] : List Nat) :=
  ⟨Node.ls us, hm, fun _ hw => by
    simp [cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords] at hw⟩

theorem mkVC_dwC2 {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {E : MachineData → SepProp}
    {eacc : MachineData → Prop}
    (hmodel : ∀ st t h st', model st t = some (h, st') → ∃ v, st.internC2 v = some (h, st') ∧ ∀ p, v ≠ .n p)
    {d : Nat} {e : Int64} (hm : (mkVC2 V need model fw E eacc).Meets d e) :
    (mkVC2 (dwT V) need model fw E eacc).Meets d e := by
  refine Contract.Meets.refine hm ?_
  intro y t _ _ hargs hacc _
  obtain ⟨hso, ⟨hvo, hd⟩, hneed⟩ := hargs
  refine ⟨⟨y.st, y.img, y.vi⟩, emp, ?_, ⟨hso, hvo, hneed⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · show _ ⊢ _ ∗ emp
    rw [sepConj_emp]
    exact entails_refl _
  · intro s
    show _ ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, _
    simp only [mkVC2, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun ⟨hmod, hso', hvo', hva', hgr, hfr⟩ => ?_
    obtain ⟨v, hint, hv⟩ := hmodel _ _ _ _ hmod
    have hd' := ConLecheX86.F2.Prove.PinsC16.Dump.declWordOK_of_intern hd hso hint hgr hv
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hmod, hso', ⟨hvo', hd'⟩, hva', hgr, hfr⟩)
    rw [sepConj_emp]
    exact entails_refl _

theorem f5cCallees_fdw_of {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) (keep : TablesKeep2 T)
    (st0 : Store) {dm : Nat}
    (m_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (m_swk : ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk"))
    (m_new : ConLecheX86.F2.Prove.Store.MkApp.mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new"))
    (m_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (m_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (m_sort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (m_const : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (m_fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (m_let : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (m_proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (m_llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (m_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (subst : (ConLecheX86.F2.Prove.F5c.lvlSubstC (freshT (dwT T) st0)).Meets 0
      (Kraken.Labels.label! "lvl_subst"))
    (llistVC : ∀ {V : Tables2}, ConLecheX86.F2.Compose.Bridge.B11.GenPart V → ∀ {e : Int64},
      ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 e → ∀ {d : Nat} (hs : List (BitVec 32)),
      (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets d e)
    (hdm : dm + 128 ≤ ConLecheX86.Prove.F7.cStackSlack) :
    ConLecheX86.F2.Prove.F5c.Callees (freshT (dwT T) st0) dm where
  app := m_app
  swk := m_swk
  new := m_new
  lam := m_lam
  pi := m_pi
  keep := freshT_keep (dwT_keep keep) st0
  sort := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE (v := .sort t.regs.rdi.toBitVec.toNat)
      (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm))
    (mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native G m_sort))
  const := mkVC_fresh st0 (fun st t _ _ hm =>
      ⟨.e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat),
        by rw [Store.internC2_fixed rfl]; exact hm, fun _ hw => hw⟩)
    (mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native G m_const))
  fvar := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE
      (v := .fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
      (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm))
    (mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native G m_fvar))
  letE := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE
      (v := .letE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)
      (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm))
    (mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G m_let))
  proj := mkVC_fresh st0 (fun st t _ _ hm => fresh_internE
      (v := .proj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat)
      (fun _ _ h => by cases h) (by show st.internC2 _ = _; rw [Store.internC2_fixed rfl]; exact hm))
    (mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
      (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G m_proj))
  llist := fun hs => mkVC_fresh st0 (fun _ _ _ _ hm => fresh_internLs hm)
    (mkVC_dwC2 (fun _ _ _ _ hm => ⟨Node.ls _, hm, fun _ h => by cases h⟩) (llistVC G m_llist hs))
  subst := subst
  wrap := m_wrap
  decl := fun _ _ _ h => h.1.2
  dm_le := hdm
end ConLecheX86.F2.Compose.Supply.KnotC3Lvl.Rba

end RbaSec

section LvlTail

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (freshT dwT wTg genPartG wTg_keep dwT_keep mkVC_dw mkVC_fresh dw_internE)
open ConLecheX86.F2.Prove.F7 (cacheWords2)

namespace ConLecheX86.F2.Compose.Supply.KnotC3Lvl

/-- A level maker's model is one `intern2` of a level node: no name. -/
theorem dw_internL {st st' : Store} {v : NodeL} {h : Handle} (hm : st.internL2 v = some (h, st')) :
    ∃ v', st.intern2 v' = some (h, st') ∧ ∀ p, v' ≠ .n p :=
  ⟨.l v, hm, fun _ h => by cases h⟩

/-- A level maker's model is one `internC2` of a level node (a fixed kind), whose one cache word is word 2. -/
theorem fresh_internL {st st' : Store} {v : NodeL} {h : Handle} (hm : st.internL2 v = some (h, st')) :
    ∃ v', st.internC2 v' = some (h, st') ∧ ∀ w ∈ cacheWords2 v', w ∈ [2] := by
  refine ⟨.l v, ?_, fun w hw => ?_⟩
  · rw [Store.internC2_fixed rfl]; exact hm
  · unfold cacheWords2 at hw
    split at hw
    · cases hw
    · simpa [ConLecheX86.Prove.F7.cacheWords] using hw

variable [XHost]

theorem lvlSubstC_dw {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_subst k)
    (hs : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hm : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hi : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (dwT T)).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hk (dwT T)
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G hs))
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G hm))
    (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G hi))

/-- **`lvl_subst`'s native contract at `freshT (dwT T) st0`**: as `lvlSubstC_dw`, each maker lifted once more by
`mkVC_fresh` (a level node's one cache word is word 2, `fresh_internL`). -/
theorem lvlSubstC_fdw {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) (st0 : Store) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_subst k)
    (hs : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hm : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hi : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (freshT (dwT T) st0)).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets hk (freshT (dwT T) st0)
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native G hs)))
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native G hm)))
    (mkVC_fresh st0 (fun _ _ _ _ hm' => fresh_internL hm')
      (mkVC_dw (fun _ _ _ _ hm' => dw_internL hm') (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native G hi)))

theorem callees_dw {T : Tables2} (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart T) (keep : TablesKeep2 T)
    (m_app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (m_swk : ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk"))
    (m_new : ConLecheX86.F2.Prove.Store.MkApp.mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new"))
    (m_lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (m_pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (m_sort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (m_const : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (m_fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (m_let : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let"))
    (m_proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (m_llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (m_wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (subst : (ConLecheX86.F2.Prove.F5c.lvlSubstC (dwT T)).Meets 0 (Kraken.Labels.label! "lvl_subst")) :
    ConLecheX86.F2.Prove.F5c.Callees (dwT T) 0 where
  app := m_app
  swk := m_swk
  new := m_new
  lam := m_lam
  pi := m_pi
  keep := dwT_keep keep
  sort := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native G m_sort)
  const := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native G m_const)
  fvar := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native G m_fvar)
  letE := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native G m_let)
  proj := mkVC_dw (fun _ _ _ _ hm => dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native G m_proj)
  llist := fun hs => Rba.mkVC_dwC2 (fun _ _ _ _ hm => ⟨Node.ls _, hm, fun _ h => by cases h⟩)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native G m_llist hs)
  subst := subst
  wrap := m_wrap
  decl := fun _ _ _ h => h.2
  dm_le := by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega

open ConLecheX86.Compose (HostOf)

theorem lvlSubstC_wTg_c3 [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (i0 : StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC (wTg i0)).Meets 0 (Kraken.Labels.label! "lvl_subst") := by
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  exact ConLecheX86.F2.Prove.Lvl.Subst.lvl_subst_meets p_su (wTg i0)
    (ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0))
    (ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native (genPartG i0)
      (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0))

theorem ilpC_dw_c3 [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (i0 : StoreTImg) :
    (ConLecheX86.F2.Prove.F5c.ilpC (dwT (wTg i0))).Meets 0 (Kraken.Labels.label! "inst_lparams") := by
  obtain ⟨_, p_ilp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_inst_lparams
  obtain ⟨_, p_ap⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_la⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lam
  obtain ⟨_, p_pi⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_pi
  obtain ⟨_, p_so⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_sort
  obtain ⟨_, p_co⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
  obtain ⟨_, p_fv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  obtain ⟨_, p_le⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_let
  obtain ⟨_, p_pr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  obtain ⟨_, p_ll⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_llist
  obtain ⟨_, p_wr⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_gv⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.Hand.Compose.Placed3.inf3_st_gen_var_ls
  obtain ⟨_, p_su⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lvl_subst
  obtain ⟨_, p_ls⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lsucc
  obtain ⟨_, p_lm⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_lmax
  obtain ⟨_, p_li⟩ := HostOf.placed (ro := ConLecheX86.Text.Version14.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_limax
  have hgf0 := ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 p_gf
  exact ConLecheX86.F2.Prove.F5c.ILPGo.inst_lparams_meets p_ilp
    (callees_dw (genPartG i0) (wTg_keep i0)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_swk_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_new_meets_f2 p_ap)
      (ConLecheX86.F2.Prove.Store.MkLam.st_mk_lam_meets p_la)
      (ConLecheX86.F2.Prove.Store.MkPi.st_mk_pi_meets p_pi)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_sort_meets_f2 p_so hgf0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 p_co hgf0)
      (ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_meets_f2 p_fv hgf0)
      (ConLecheX86.F2.Prove.Store.MkLet.st_mk_let_meets_f2 p_le)
      (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 p_pr)
      (ConLecheX86.F2.Prove.Store.MkLList.st_mk_llist_meets_f2 p_ll
        (ConLecheX86.Hand.Prove.Store.GenVarLs.st_gen_var_ls_meets p_gv))
      (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_fn p_wr)
      (lvlSubstC_dw (genPartG i0) p_su
        (ConLecheX86.F2.Prove.Store.MkLSucc.st_mk_lsucc_meets p_ls hgf0)
        (ConLecheX86.F2.Prove.Store.MkLMax.st_mk_lmax_meets p_lm hgf0)
        (ConLecheX86.F2.Prove.Store.MkLIMax.st_mk_limax_meets p_li hgf0)))

/-- **`lvl_subst`'s knot form at every whole view over a map, every need `32 ≤ nd`**, with no hypothesis
(`LvlSubstKM.lvlSubstK_of_nativeM` over `lvlSubstC_wTg_c3`). -/
theorem lvlSubstK_whole [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "lvl_subst") :=
  LvlSubstKM.lvlSubstK_of_nativeM M L _ rfl hnd lvlSubstC_wTg_c3

/-- **`inst_lparams`'s knot form at every whole view over a map, every need `32 ≤ nd`**, with no hypothesis. -/
theorem instLPK_whole [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {nd : Nat} (hnd : 32 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0
      (Kraken.Labels.label! "inst_lparams") :=
  ConLecheX86.F2.Prove.F5c.Lift.IlpM.ilpKW_of_native_dw M L hnd ilpC_dw_c3

/-- **`lvl_subst` at every map and views, every need `32 ≤ nd`** (the `lvl_subst` conjunct of
`Knot.PlugIR.IotaFlat (wholeKView M V.WL) nd`). -/
theorem lvlSubstK_c3 [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ nd : Nat, 32 ≤ nd →
        (ConLecheX86.F2.Prove.F7.lvlSubstK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
          (Kraken.Labels.label! "lvl_subst") :=
  fun M _ _ V _ hnd => lvlSubstK_whole M V.WL hnd

/-- **`inst_lparams` at every map and views, every need `32 ≤ nd`** (the `inst_lparams` conjunct of
`Knot.PlugIR.IotaFlat (wholeKView M V.WL) nd`). -/
theorem instLPK_c3 [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views,
      ∀ nd : Nat, 32 ≤ nd →
        (ConLecheX86.F2.Prove.F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL) nd).Meets 0
          (Kraken.Labels.label! "inst_lparams") :=
  fun M _ _ V _ hnd => instLPK_whole M V.WL hnd

end ConLecheX86.F2.Compose.Supply.KnotC3Lvl

end LvlTail
