import ConLecheX86.Hand.Lx.LiftCvalMX
import ConLecheX86.Hand.Lx.LiftX2M
import ConLecheX86.Hand.Prove.F7.ConstInstC
import ConLecheX86.F2.Prove.F5c.CinstAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.Prove.F5c.Lift.Facts (sigmaC sigmaC_meets viewE_of_decodeE)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)
open ConLecheX86.F2.Prove.F5c.Lift.CvalM (withLitM meets_of_withLitM)
open ConLecheX86.Hand.Lx (LxOK NaOK LxCells LxAcc lxWordsN)
open ConLecheX86.Hand.Lx.CtAtX (CtArgsX CtMemX)
open ConLecheX86.Hand.Kept
open ConLecheX86.F2.Prove.F5c.Lift.Cty.LX (ghostX)
open ConLecheX86.F2.Prove.F5c.Lift.CvalM.LX (frameMX mem_eqMX ximgXM)
open ConLecheX86.F2.Prove.F5c.CtAt.Cinst (CiArgsX CinstPost cinstAtCX)
open ConLecheX86.Hand.Prove.F7.ConstInst (CI constInstAtK)

namespace ConLecheX86.F2.Prove.F5c.Lift.CinstM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.Lift

/-! ## The model's run -/

theorem constInstH_ok {fe : EnvV} {k n us tm : Handle} {σ : RState} {c : CInfoH} {usL : List Handle} {r : Handle} {st1 : Store}
    (hv : σ.store.viewE? k = some (.const n us)) (hf : fe.findV σ.store n = some c)
    (hl : σ.store.viewLs? us = some usL) (hrun : instLPWTF2 memoAlways σ.store c.cv.lps usL tm = some (r, st1)) :
    ConLecheX86.Hand.Model.ProjLazy.constInstHF2 fe k tm σ = .ok (r, { σ with store := st1 }) := by
  simp [ConLecheX86.Hand.Model.ProjLazy.constInstHF2, Red.view, Red.findC, instLevelParamsHF2, Red.lsView, Red.readS, Red.runW,
    hv, hf, hl, hrun, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind,
    Except.pure, set, StateT.set, MonadStateOf.set]

variable [XHost]

/-- The knot arguments of `const_val_at` at the same call (its ghosts are used here). -/
def toCK {V : ConLecheX86.F2.Prove.F7.KView} (a : KArgs V CI) : KArgs V CK :=
  ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ⟨a.a.k⟩⟩

def toILA {V : ConLecheX86.F2.Prove.F7.KView} (a : KArgs V CI) (ks vs : List Handle) : KArgs V ILA :=
  ⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ⟨.arena 0, .arena 0, ks, vs, a.a.tm⟩⟩

/-- The native ghost of a knot call. -/
def ghostC {V : ConLecheX86.F2.Prove.F7.KView} (P : Store → StoreImg2 → StoreTImg → Prop) (a : KArgs V CI)
    (img : StoreImg2) (tv : StoreTImg) (e : Env.EnvImg) (kp : ConLecheX86.F2.Prove.View.KeptW) (n us : Handle) :
    CiArgsX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv P) :=
  { toCtArgsX := ghostX P (toCK a) img tv e kp n us, tm := a.a.tm }

/-! ## The model side -/

/-- **The model side of the lift**: what the native post says gives the model's run of `constInstHF2`, the answer's liveness, EQUAL
STATE at the image after, the geometry, the store's growth. -/
theorem coreC (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) CI) {n us : Handle}
    (hv : a.σ.store.viewE? a.a.k = some (.const n us)) (hlv : LiveE a.σ.store a.a.tm)
    (hrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe a.x a.σ)
    {S : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg} {ws' lxws' : List (BitVec 64)}
    {gen' : BitVec 32} {f' : Nat}
    (hP : CinstPost (ghostC (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us) S rax st' img' vi' ws' gen' f')
    (hlx : LxOK st' (FrLx.lxBase a.S) lxws') (hna : NaOK (FrLx.nmOf a.fe.base a.σ.store) (FrLx.lxBase a.S) lxws') :
    ConLecheX86.Hand.Model.ProjLazy.constInstHF2 a.fe a.a.k a.a.tm a.σ = .ok (rax, { a.σ with store := st' }) ∧ LiveE st' rax ∧
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.fe (ximgXM M L a.S a.x img' vi' gen' ws' lxws')
        { a.σ with store := st' } ∧
      KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) a.x (ximgXM M L a.S a.x img' vi' gen' ws' lxws') ∧
      a.σ.store.Ext st' ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store st' a.x.img img' := by
  obtain ⟨-, hwl, hst, c, usL, hfnd, hl, hrun, -, -, hok1, htok1, -, hss⟩ := hP
  dsimp only [ghostC, ghostX, ghost, toCK] at hfnd hl hrun hss
  replace htok1 : storeT2.ok st' img' vi' ∧ ConLecheX86.F2.Prove.View.wTGeom a.x.tv vi' := hF.leave htok1
  have hok : StoreImgOK2 a.σ.store a.x.img := hrep.1
  obtain ⟨-, -, -, -, -, -, hdl, -⟩ := CtAt.Facts.const_facts hok hv
  obtain ⟨usL', hvl', -, -, -, -, -, hulv⟩ := CtAt.Facts.ls_facts hok hdl
  have e : usL' = usL := Option.some.inj (hvl'.symm.trans hl)
  subst e
  obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hlv
  have hdE : (a.σ.store.decodeE a.a.tm).isSome := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvt
  obtain ⟨-, h2, h3, h4, h5⟩ := ConLecheX86.F2.Prove.F5c.Lift.IlpM.LX2M.lift_coreX M L (toILA a c.cv.lps usL') hrep
    (fun v hv' => hulv v (List.mem_of_mem_take hv')) hdE hrun hok1 htok1.1 hss hwl hst htok1.2 hlx hna
  exact ⟨constInstH_ok hv hfnd hl hrun, h2, h3, h4, h5, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩

/-! ## The lift -/

/-- **`const_inst_at` at the map: native -> knot form**: the native contract at every view `NV.tv (P i0)` of a family `P` that fits
gives the knot form at the map's whole view in the `withLitM` form. -/
theorem cinstKL_of_nativeGM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop}
    (hF : ConLecheX86.F2.Prove.F5c.Lift.NV.Fit P)
    (hn : ∀ i0, (cinstAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))).Meets 0 (Kraken.Labels.label! "const_inst_at")) :
    (withLitM M L (constInstAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))).Meets 0
        (Kraken.Labels.label! "const_inst_at") := by
  refine Contract.Meets.refine
    (sigmaC_meets (c := fun i0 => cinstAtCX (ConLecheX86.F2.Prove.F5c.Lift.NV.tv (P i0))) hn) ?_
  rintro a t m R ⟨⟨hr14, hr15, ⟨hrdi, ⟨n, us, hv⟩, hrsi, hlv⟩, hrep, -, hφ, hlim, hneed⟩, hl0, hl1⟩ ⟨hka, -, hsa⟩ hmem
  have hrep0 := hrep
  obtain ⟨hok, htok, henvW, -, hk⟩ := hrep0
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have henv := henvW.rep
  obtain ⟨hsA, htA, heA, -, hkA⟩ := hka
  have hmA : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc a.S a.x.kept.mem := hkA.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxA : FrLx.Acc a.S a.x.kept.mem.fr.lx := hmA.2.2.1
  have hfx : FrLx.OK a.fe a.σ a.x.kept.mem.fr.lx := hk.2.mem.2.2.1
  have hmeq := mem_eqMX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.σ.store a.fe a.a.k n
      us
  have htie : FrLx.Tie a.S a.x.kept.mem.fr.lx :=
    ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.pure_of_sat (Satisfies.mono (sepConj_mono_left (Entails.of_eq hmeq)) hmem)
  have hlxOK : LxOK a.σ.store (FrLx.lxBase a.S) a.x.kept.mem.fr.lx.lxws := FrLx.OK.lx hfx htie hok.wf2
  refine ⟨⟨a.x.tv, ghostC (P a.x.tv) a a.x.img a.x.tv a.x.env a.x.kept n us⟩,
    frameMX M a.S a.x.hs a.x.kept a.e ∗ ⌜FrLx.Tie a.S a.x.kept.mem.fr.lx⌝, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    show _ ⊢ CtMemX _ t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec t.noMem.regs.rsp.toBitVec _ _ _ _ _ _ ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq hmeq
  ·
    have hf : a.φ < 2 ^ 64 := by
      have : fuelTop = 4611686018427387904 := rfl
      omega
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hlv
    exact ⟨⟨⟨hok, hF.enter htok henvW.decls, henv, hv, ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv, hf, hl0,
      hl1, fun hb => nameOK_of_rep henv hb, hk.1.walkLen, hk.2.wfit, hk.1.stamps⟩, ⟨hlxOK, FrLx.OK.na hfx htie⟩,
      ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.lxb_fit hxA.2⟩, hrdi, hrsi,
      ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvt, hlim, hneed⟩
  ·
    refine ⟨⟨?_, ?_, heA, ?_, hsa⟩, ?_⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · have := hkA.2.2.2.2.2
      show WrOK a.x.kept.wb (8 * Walk.aWords)
      rw [← hk.1.walkLen]; first | exact this.1 | exact this
    · show LxAcc t.noMem.regs.r14.toBitVec (FrLx.lxBase a.S)
      rw [hr14]; exact hxA.1
  ·
    intro s
    simp only [sigmaC, cinstAtCX, withLitM, constInstAtK, ConLecheX86.F2.Prove.F7.rmC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun f' =>
        Entails.sepExists_elim fun lxws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hPX => ?_)
    obtain ⟨hP, hlx', hna'⟩ := hPX
    obtain ⟨hrun, hlive, hrep', hgeom, hext, hpk⟩ := coreC M L hF a hv hlv hrep hP hlx' hna'
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximgXM M L a.S a.x img' vi' gen' ws' lxws') (Entails.sepExists_right f' ?_)))
    refine Entails.pure_right ⟨hrun, ⟨rfl, hlive⟩, hrep', hgeom, hext, hP.1, hpk⟩ ?_
    rw [hr14, hr15]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right
      (ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.pure_swap (ψ := FrLx.Tie a.S ⟨lxws', FrLx.lxBase a.S⟩)
        (FrLx.Tie.base a.S lxws')))) ?_
    exact Entails.of_eq (mem_eqMX M L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximgXM M L a.S a.x img' vi' gen' ws' lxws') f' a.e st' a.fe a.a.k n us).symm

/-- **`const_inst_at` in the plain knot form at the map's whole view**: from the native contract at every view `dwT (wTg i0)`; the
two bits of the literals' word come out of the knot form's own arguments. -/
theorem cinstK_plain_dwM (M : LMap) {L2 : Lim2} (L : WholeLaws L2)
    (hn : ∀ i0, (cinstAtCX (F2.Compose.Bridge.dwT (F2.Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "const_inst_at")) :
    (constInstAtK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 (Kraken.Labels.label! "const_inst_at") :=
  meets_of_withLitM
    (fun _ _ h => (F2.Prove.View.litResOK_iff _ _).mp h.2.2.2.1.2.2.2.2.2.lit.2)
    (cinstKL_of_nativeGM M L ConLecheX86.F2.Prove.F5c.Lift.NV.fit_d hn)

end ConLecheX86.F2.Prove.F5c.Lift.CinstM
