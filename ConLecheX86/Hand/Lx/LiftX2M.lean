import ConLecheX86.F2.Prove.F5c.IlpM
import ConLecheX86.Hand.Lx.LiftX2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F5c.Lift.Ilp
open ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2 (lends_ownX lxb_fit pure_of_sat pure_swap keptX)
open ConLecheX86.Hand.Lx (LXArgs ilpXC LxPairs LxName LxOK NaOK LxCells LxAcc oOvlN oLxBase lxWordsN)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.F5c.Lift.IlpM.LX2M

section Main

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : View.WholeLaws L2)

/-- The knot image after a call at the state block `S`. -/
def ximgX (S : BitVec 64) (x : F7.KImg (VW M L)) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32)
    (ws' lxws' : List (BitVec 64)) : F7.KImg (VW M L) :=
  ⟨img', vi', x.env, keptX S x.kept gen' ws' lxws', x.hs⟩

/-- The frame of the native call: `ilFrame` with the kept memo field's cells other than LX's. -/
def ilFrameX (S : BitVec 64) (x : F7.KImg (VW M L)) (φ : Nat) (e : Bool) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ ConLecheX86.Prove.Kept.XCells S x.kept.x ∗
    ConLecheX86.Prove.Kept.PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS x.kept.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS x.kept.leqv ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗
    ConLecheX86.Prove.F7.TowerCell S e ∗
    LitCell S x.kept.lr ∗ ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗ ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ((S + 3840#64) ↦₆₄ x.kept.irK48) ∗
    ConLecheX86.F2.Prove.Kept.MemoTable.tblCells S x.kept.mem ∗ ((S + 640#64) ↦₆₄ x.kept.mem.zmask) ∗
    FrLpu.cells S x.kept.mem.fr.lpu ∗ FrWsc.cells S x.kept.mem.fr.wsc ∗ FrLlq.cells S x.kept.mem.fr.llq ∗
    FrPwm.cells S x.kept.mem.fr.pwm ∗ FrXs.cells S x.kept.mem.fr.xs ∗ FrCtx.cells S x.kept.mem.fr.ctx ∗ FrAsk.cells S x.kept.mem.fr.ask ∗ FrHome.cells S x.kept.mem.fr.home ∗ FrLater.cells S x.kept.mem.fr.later ∗ ((S + 3888#64) ↦₃₂ x.kept.mem.fr.len)

/-- **The memory**: `S + 536` read-only, the lent cells and the knot's rest are the native memory of
`inst_lparams_x` (at the view `NV.tv P`) and the frame. -/
theorem mem_eqX (P : Store → StoreImg2 → StoreTImg → Prop) (S B r lim lo : BitVec 64) (x : F7.KImg (VW M L))
    (φ : Nat) (e : Bool) (ila : ILA) (y : LXArgs (NV.tv P))
    (hL : y.L = lists x.env ila) (hlim : y.lim = lim) (hwb : y.wbase = x.kept.wb) (hlo : y.lo = lo)
    (hlxb : y.lxb = FrLx.lxBase S) (hovl : y.ovl = BitVec.ofNat 64 x.env.n)
    (hks : OKL x.env ila.ks) (hvs : OKL x.env ila.vs) :
    ((((S + 536#64) ↦₆₄ᵣ BitVec.ofNat 64 x.env.n) ∗ lentOf x.env ila) ∗
        (ilRest M L S B x ∗ KnotWords S lim φ e ∗ memRegion lo (r.toNat - lo.toNat))) =
      ((((S + oOvlN) ↦₆₄ᵣ y.ovl) ∗ LxCells S y.lxb x.kept.mem.fr.lx.lxws ∗
        LPMem y.toLPArgs B S r x.img x.tv x.kept.gen x.kept.walk) ∗
        (ilFrameX M L S x φ e ∗ ⌜FrLx.Tie S x.kept.mem.fr.lx⌝)) := by
  show _ = ((((S + oOvlN) ↦₆₄ᵣ y.ovl) ∗ LxCells S y.lxb x.kept.mem.fr.lx.lxws ∗
    (StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ y.L.cells ∗ LimitCell S y.lim ∗
      WalkCells S x.kept.gen y.wbase x.kept.walk ∗ StackCells y.lo r)) ∗
    (ilFrameX M L S x φ e ∗ ⌜FrLx.Tie S x.kept.mem.fr.lx⌝))
  simp only [LPLists.cells, hL, hlim, hwb, hlo, hlxb, hovl, oOvlN, lists, cells_uloc _ _ hks, cells_uloc _ _ hvs,
    pointsToWords64RO_nil, emp_sepConj, StackCells, WalkCells, ilRest, ilFrameX, KnotWords, lentOf,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW, View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, FrLx.cells]
  ac_rfl

/-- The native ghost of a knot call of `inst_lparams_x` with the levels' list node `us`, at the view
`NV.tv (P a.x.tv)`. -/
def ghostX (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) (a : F7.KArgs (VW M L) ILA) (us : Nat) :
    LXArgs (NV.tv (P a.x.tv)) :=
  { st := a.σ.store, img := a.x.img, vi := a.x.tv, L := lists a.x.env a.a, n := a.a.n, ws := a.x.kept.walk,
    wbase := a.x.kept.wb, gen := a.x.kept.gen, lim := a.lim, lo := a.lo,
    lxb := FrLx.lxBase a.S, lxws := a.x.kept.mem.fr.lx.lxws, ovl := BitVec.ofNat 64 a.x.env.n, us := us,
    nmOf := FrLx.nmOf a.fe.base a.σ.store }

/-- The pairs clause of `ilpXC` at the ghost, from the knot's registers' clause and its pairs clause. -/
theorem pairs_ofX (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) (a : F7.KArgs (VW M L) ILA) {us : Nat}
    (hvs0 : a.a.vs = .arena (us + 4)) (hls0 : a.σ.store.viewLs? us = some a.a.vsL) (hus0 : us < 2 ^ 32)
    (hnle : a.x.env.n ≤ COVL)
    (hpr : a.x.env.n = 0 → a.a.n = 0 ∨ ∃ q us' : Nat, a.a.ks = .env a.x.env.eb q ∧ a.a.vs = .arena (us' + 4) ∧
      1 ≤ q ∧ us' ≠ 0 ∧ q + a.a.ksL.length ≤ 2 * a.x.env.et ∧
      u32Of (a.x.env.ews.take a.x.env.et) (q - 1) = a.a.ksL.length ∧ a.a.n < 2 ^ 32)
    {r : BitVec 64} (hnm : a.x.env.n = 0 → a.a.n = 0 ∨ (r ≠ 0#64 ∧ ∃ L, FrLx.nmOf a.fe.base a.σ.store r.toNat = some L ∧
      a.a.n ≤ L.length ∧ L.take a.a.n = a.a.ksL.take a.a.n)) :
    (ghostX M L P a us).ovl = 0#64 → (LxPairs (ghostX M L P a us) ∧ LxName (ghostX M L P a us) r) ∨ (ghostX M L P a us).n = 0 := by
  intro h0
  have he0 : a.x.env.n = 0 := by
    have h1 : (BitVec.ofNat 64 a.x.env.n).toNat = 0 := by
      rw [show BitVec.ofNat 64 a.x.env.n = 0#64 from h0]; rfl
    have h2 : a.x.env.n < 2 ^ 64 := by
      have : COVL < 2 ^ 64 := by decide
      lia
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at h1
    exact h1
  rcases hpr he0 with hn | ⟨q, us', -, hv, -, hus1, -, -, hn32⟩
  · exact Or.inr hn
  · by_cases hn0 : a.a.n = 0
    · exact Or.inr hn0
    · have hu : us = us' := by
        rw [hvs0] at hv
        injection hv with hv
        lia
      subst hu
      left
      refine ⟨⟨?_, hls0, hus1, hus0, Nat.pos_of_ne_zero hn0, hn32⟩, (hnm he0).resolve_left hn0⟩
      show uloc a.x.env a.a.vs = _
      rw [hvs0]; rfl

/-! ## The model side -/

/-- **The model side of the lift of `inst_lparams_x`**: `lift_core`'s facts at the image with LX's words left by
the call. -/
theorem lift_coreX (a : F7.KArgs (VW M L) ILA) (hrep : F7.KRep (VW M L) a.fe a.x a.σ)
    (hdecL : ∀ v ∈ a.a.vsL.take a.a.n, (a.σ.store.decodeL v).isSome) (hdecE : (a.σ.store.decodeE a.a.h).isSome)
    {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg} {gen' : BitVec 32} {ws' lxws' : List (BitVec 64)}
    (hrun : instLPWTF2 memoAlways a.σ.store a.a.ksL a.a.vsL a.a.h = some (rax, st'))
    (hok' : StoreImgOK2 st' img') (htok' : View.wT.ok st' img' vi')
    (hss : F7.StoreStep2 a.σ.store st' a.x.img img')
    (hwl : ws'.length = aWords) (hst : StampsLe gen' ws') (hG : View.wTGeom a.x.tv vi')
    (hlx : LxOK st' (FrLx.lxBase a.S) lxws') (hna : NaOK (FrLx.nmOf a.fe.base a.σ.store) (FrLx.lxBase a.S) lxws') :
    Red.instLPHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (rax, { a.σ with store := st' }) ∧ LiveE st' rax ∧
      F7.KRep (VW M L) a.fe (ximgX M L a.S a.x img' vi' gen' ws' lxws') { a.σ with store := st' } ∧
      F7.KGeom (VW M L) a.x (ximgX M L a.S a.x img' vi' gen' ws' lxws') ∧ a.σ.store.Ext st' := by
  obtain ⟨hlp, hlive, ⟨r1, r2, r3, r4, r5⟩, -, hext⟩ :=
    lift_core M L a hrep hdecL hdecE hrun hok' htok' hss hwl hst hG
  have r5' : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe img'
      (ConLecheX86.F2.Prove.F5c.Lift.IlpM.keptW' a.x.kept gen' ws') { a.σ with store := st' } := r5
  have hof : FrLx.OK a.fe { a.σ with store := st' } ⟨lxws', FrLx.lxBase a.S⟩ := FrLx.OK.of_lx hlx hok'.wf2
    (hna.mono (FrLx.nmOf_ext hext.nodes fun n _ => congrArg (fun d => d.getD n 0) hss.2.2.1))
  have hk' : View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hrep.2.2.2.2.1
  refine ⟨hlp, hlive, ⟨r1, r2, r3, r4, ⟨{ r5'.1 with },
    { r5'.2 with mem := ⟨r5'.2.mem.1, r5'.2.mem.2.1, hof, r5'.2.mem.2.2.2⟩ }⟩⟩, ?_, hext⟩
  obtain ⟨gl, -, gt, gtabs, gkeep⟩ := hss.1
  exact ⟨⟨gl, gt, gtabs, gkeep⟩, hG, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwl.trans hk'.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, FrLpu.Same.refl _, trivial, FrWsc.Same.refl _,
        FrLlq.Same.refl _, FrPwm.Same.refl _, FrXs.Same.refl _, FrCtx.Same.refl _, FrAsk.Same.refl _, FrHome.Same.refl _, FrLater.Same.refl _⟩⟩⟩

/-! ## The contracts of the steps -/

/-- What the callee is lent: `S + 536` and the lists' cells, read-only. -/
def ilLentX (a : F7.KArgs (VW M L) ILA) (_t : MachineData) : SepProp :=
  ((a.S + 536#64) ↦₆₄ᵣ BitVec.ofNat 64 a.x.env.n) ∗ lentOf a.x.env a.a

/-- **The native contract at the knot's ghost**: `instLPXK`'s arguments, `S + 536` and the lists' read-only cells
in pre and post. -/
def liftCX (nd : Nat) : Contract (F7.KArgs (VW M L) ILA) where
  pre a t := ilLentX M L a t ∗ ilQ M L a t
  args a t := (F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t
  post a t s := ilQ' M L a t s ∗ ilLentX M L a t
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).acc a t

/-! ## The three steps -/

/-- **Step 1: `ilpXC` at the view `NV.tv (P i0)` of the entry's T image `i0`, at the knot's ghost.** -/
theorem lift_nativeGX {nd : Nat} (hnd : 48 ≤ nd)
    {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop} (hF : NV.Fit P) {f : Int64}
    (hn : ∀ i0, (ilpXC (NV.tv (P i0))).Meets 0 f) : (liftCX M L nd).Meets 0 f := by
  refine Contract.Meets.refine
    (ConLecheX86.F2.Prove.F5c.Lift.IlpM.sigC_meets (c := fun i0 => ilpXC (NV.tv (P i0))) hn) ?_
  intro a t m R hargs hacc hmem
  obtain ⟨⟨⟨hr14, hr15, ⟨⟨⟨hrdi, hrsi, hrdx, hrcx, hdecL⟩, hdecE⟩, us0, hvs0, hls0, hus0⟩, hrep, -, -, hlim, hneed⟩,
    ⟨hks, hvs⟩, hpr⟩, hnm⟩ := hargs
  obtain ⟨⟨hsA, htA, heA, -, hkA⟩, ⟨hxa1, hxa2⟩, hsa⟩ := hacc
  have hrep0 := hrep
  obtain ⟨hok, htok, henv, -, hk⟩ := hrep0
  have henv' : F7.EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  have hwrap : a.x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64 := hk.2.wfit
  have hneed' : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hok1 := okl_of_holds hks
  have hok2 := okl_of_holds hvs
  have hmA : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc a.S a.x.kept.mem := hkA.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxA : FrLx.Acc a.S a.x.kept.mem.fr.lx := hmA.2.2.1
  have hfx : FrLx.OK a.fe a.σ a.x.kept.mem.fr.lx := hk.2.mem.2.2.1
  have hmeq := mem_eqX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.a
    (ghostX M L P a us0) rfl rfl rfl rfl rfl rfl hok1 hok2
  have htie : FrLx.Tie a.S a.x.kept.mem.fr.lx := by
    have hm' : m ⊨ ((((a.S + oOvlN) ↦₆₄ᵣ (ghostX M L P a us0).ovl) ∗
        LxCells a.S (ghostX M L P a us0).lxb a.x.kept.mem.fr.lx.lxws ∗
        LPMem (ghostX M L P a us0).toLPArgs a.B a.S t.noMem.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen
          a.x.kept.walk) ∗ (ilFrameX M L a.S a.x a.φ a.e ∗ ⌜FrLx.Tie a.S a.x.kept.mem.fr.lx⌝)) ∗ R := by
      rw [← hmeq]; exact hmem
    exact pure_of_sat hm'
  have hlxOK : LxOK a.σ.store (FrLx.lxBase a.S) a.x.kept.mem.fr.lx.lxws := FrLx.OK.lx hfx htie hok.wf2
  refine ⟨⟨a.x.tv, ghostX M L P a us0⟩, ilFrameX M L a.S a.x a.φ a.e ∗ ⌜FrLx.Tie a.S a.x.kept.mem.fr.lx⌝, ?_, ?_, ?_,
    ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ (((t.noMem.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ (ghostX M L P a us0).ovl) ∗
      LxCells t.noMem.regs.r14.toBitVec (ghostX M L P a us0).lxb (ghostX M L P a us0).lxws ∗
      LPMem (ghostX M L P a us0).toLPArgs t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec
        t.noMem.regs.rsp.toBitVec a.x.img a.x.tv a.x.kept.gen a.x.kept.walk) ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq hmeq
  ·
    have hlive := live_of_dec hdecE
    refine ⟨⟨hok, hF.enter htok henv'.decls, ⟨rfl, holds_uloc henv'.rep hks, holds_uloc henv'.rep hvs, hdecL,
      by simp [ghostX, lists]⟩, hk'.walkLen, hwrap, hk'.stamps⟩, ⟨?_, ?_, hrdx⟩, ?_, ?_, ⟨hlim, ?_⟩, hlxOK,
      lxb_fit hxA.2, pairs_ofX M L P a hvs0 hls0 hus0 henv'.rep.n_le hpr hnm, FrLx.OK.na hfx htie⟩
    · exact hrdi.trans (addr_uloc a.x.env _ _ a.a.ks).symm
    · exact hrsi.trans (addr_uloc a.x.env _ _ a.a.vs).symm
    · show t.noMem.regs.rcx.toBitVec.toNat < 2 ^ 32
      rw [hrcx]; exact F7.LiveE.lt32 hok.wf2 hlive
    · show ∃ E, a.σ.store.decodeE t.noMem.regs.rcx.toBitVec.toNat = some E
      rw [hrcx]; exact Option.isSome_iff_exists.mp hdecE
    · show a.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨?_, ?_, ⟨fun j hj => absurd hj (by simp [ghostX, lists]), acc_uloc heA hok1 hxa1,
      acc_uloc heA hok2 hxa2⟩, ?_, hsa⟩, ?_, ?_⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show View.wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · have := hkA.2.2.2.2.2
      show WrOK a.x.kept.wb (8 * aWords)
      rw [← hk'.walkLen]; first | exact this.1 | exact this
    · show LxAcc t.noMem.regs.r14.toBitVec (FrLx.lxBase a.S)
      rw [hr14]; exact hxA.1
    · show RdOK (t.noMem.regs.r14.toBitVec + oOvlN) 8
      rw [hr14]
      exact RdOK.of_wr (WrOK.sub hsA.1 536 8 (by decide))
  ·
    intro s
    simp only [ConLecheX86.F2.Prove.F5c.Lift.IlpM.sigC, ilpXC, liftCX, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun lxws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrcx] at hP
    obtain ⟨hrun, hok', hv', -, hss, hwl, hst, hlx', hna'⟩ := hP
    obtain ⟨htok', hG⟩ := hF.leave hv'
    obtain ⟨hlp, hlive', hrep', hgeom, hext⟩ :=
      lift_coreX M L a hrep hdecL hdecE hrun hok' htok' hss hwl hst hG hlx' hna'
    simp only [ilQ', sepExists_sepConj_left]
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximgX M L a.S a.x img' vi' gen' ws' lxws') (Entails.sepExists_right a.φ ?_)))
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine Entails.pure_right ⟨hlp, ⟨rfl, hlive'⟩, hrep', hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ ?_
    rw [hr14, hr15]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (pure_swap (ψ := FrLx.Tie a.S
      (ximgX M L a.S a.x img' vi' gen' ws' lxws').kept.mem.fr.lx) (FrLx.Tie.base a.S lxws')))) ?_
    exact Entails.trans (Entails.of_eq (mem_eqX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximgX M L a.S a.x img' vi' gen' ws' lxws') a.φ a.e a.a (ghostX M L P a us0) rfl rfl rfl rfl rfl rfl hok1
      hok2).symm)
      (Entails.of_eq (sepConj_comm _ _))

/-- **Step 2: the caller lends `S + 536` and the lists' cells read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lendX {nd : Nat} {f : Int64} (h : (liftCX M L nd).Meets 0 f) :
    (lendC (liftCX M L nd) (ilOwn M L) (ilQ M L) (ilQ' M L)).Meets 0 f :=
  meets_lend h (ilOwn M L) (ilLentX M L) (ilQ M L) (ilQ' M L) (fun a _ => lends_ownX a.S a.x.env a.a)
    (fun _ _ => Entails.refl _) (fun _ _ _ => sepConj_mono_right (entails_anyHeap _)) (fun a t s => noro_Q' M L a t s)

/-- **Step 3: the lending contract is the knot form `instLPXK`** (same ghost; `KCells` = `EnvCells` ∗ the
rest). -/
theorem lift_knotX {nd : Nat} {f : Int64} (h : (lendC (liftCX M L nd) (ilOwn M L) (ilQ M L) (ilQ' M L)).Meets 0 f) :
    (F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 f := by
  refine Contract.Meets.refine h ?_
  intro a t m R hargs hacc _
  refine ⟨a, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    show (F7.KCells (VW M L) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ ILA.xcells a.a ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
        (EnvCells a.S a.x.env ∗ ILA.xcells a.a) ∗ ilQ M L a t.noMem
    rw [kcells_eq M L]
    unfold ilQ
    exact Entails.of_eq (by ac_rfl)
  · intro s
    rw [sepConj_emp]
    show (EnvCells a.S a.x.env ∗ ILA.xcells a.a) ∗ ilQ' M L a t.noMem s ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : F7.KImg (VW M L), ∃∗ φ' : Nat, ⌜ilPost M L a s v σ' x' φ'⌝ ∗
        (F7.KCells (VW M L) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ ILA.xcells a.a ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    rw [sepConj_comm]
    simp only [ilQ', sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' =>
      Entails.sepExists_elim fun φ' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.pure_right hP ?_))))
    have he : x'.env = a.x.env := hP.2.2.2.1.2.2.1
    rw [kcells_eq, he]
    exact Entails.of_eq (by ac_rfl)

/-- **`inst_lparams_x`: native -> knot form, from the native contract at flush's view `dwT (wTg i0)`.** -/
theorem ilpXK_of_native_dw {nd : Nat} (hnd : 48 ≤ nd) {f : Int64}
    (hn : ∀ i0, (ilpXC (Compose.Bridge.dwT (Compose.Bridge.wTg i0))).Meets 0 f) :
    (F7.LxK.instLPXK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 f :=
  lift_knotX M L (lift_lendX M L (lift_nativeGX M L hnd NV.fit_d hn))

end Main

end ConLecheX86.F2.Prove.F5c.Lift.IlpM.LX2M
