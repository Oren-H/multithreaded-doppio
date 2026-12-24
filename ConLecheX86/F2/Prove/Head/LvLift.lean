import ConLecheX86.F2.Prove.Head.LvC
import ConLecheX86.F2.Prove.Head.NameFacts
import ConLecheX86.F2.Prove.Walk.WmLvC
import ConLecheX86.F2.Prove.Head.KeepsC
import ConLecheX86.Hand.Lx.LiftX2M

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2 (lxb_fit pure_of_sat pure_swap)
open ConLecheX86.F2.Prove.F5c.Lift.IlpM (VW ilRest kcells_eq sigC sigC_meets)
open ConLecheX86.F2.Prove.F5c.Lift.IlpM.LX2M (ximgX ilFrameX lift_coreX)
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc lxWordsN)
open ConLecheX86.Hand.Kept
open ConLecheX86.Link.Head
open ConLecheX86.Link (decodeLList_length)
open ConLecheX86.Link.IotaRec (mapM_length_some)
open ConLecheX86.F2.Prove.Env (nw)

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.F5c.Lift

/-! ## What the view says of the constant -/

theorem lv_facts {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (henv : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) {L : Handle} (h0 : L ≠ 0)
    {T T' : Expr} (h : LvS fe st L T T') :
    ∃ (cn usn : Handle) (c : CInfoH) (us : List Handle), st.viewE? L = some (.const cn usn) ∧ ConLecheX86.Prove.Env.CRecOK e.ews e.et (nw img.us cn) c ∧
      fe.findV st cn = some c ∧ st.viewLs? usn = some us ∧ c.cv.lps.length ≤ us.length ∧
      FrLx.nmOf fe.base st cn = some c.cv.lps := by
  rcases h with ⟨h, -⟩ | ⟨-, n, us, cv, x, hint, ks, ls, hv, hf, hk, hl, hlen, -⟩
  · exact absurd h h0
  rw [List.find?_eq_some_iff_getElem] at hf
  obtain ⟨hn, k, hk1, hk2, -⟩ := hf
  simp only [beq_iff_eq] at hn
  have hck : fe.base.consts[k]? = some (.defnInfo cv x hint) := by
    rw [Array.length_toList] at hk1
    rw [Array.getElem?_eq_getElem hk1, ← hk2]; simp
  have hd := henv.own_decl k _ hck
  rw [hn] at hd
  obtain ⟨v, hnv⟩ := henv.decl_name n (by omega)
  have ho := (henv.word n v hnv).2 k hd
  have hfH : fe.base.findH st n = some (.defnInfo cv x hint) := by
    unfold EnvT.findH; rw [hd]; exact hck
  obtain ⟨usL, hus⟩ : ∃ usL, st.viewLs? us = some usL := by
    unfold Store.decodeLs at hl
    cases h1 : st.viewLs? us with
    | none => rw [h1] at hl; exact absurd hl (by simp)
    | some l => exact ⟨l, rfl⟩
  refine ⟨n, us, _, usL, hv, henv.crec k _ _ hck ho, findV_of_base henv hfH, hus, ?_, by unfold FrLx.nmOf; rw [ite_eq_left (by rw [hnv]; rfl), hfH]; rfl⟩
  have h1 : ls.length = usL.length := by
    unfold Store.decodeLs at hl
    rw [hus] at hl
    dsimp only at hl
    split at hl
    · exact (decodeLList_length hl).symm
    · cases hl
  have h2 : ks.length = cv.lps.length := mapM_length_some hk
  show cv.lps.length ≤ _
  omega

theorem wmLv_ok {fe : EnvV} {L n us t : Handle} {σ : RState} {c : CInfoH} {usL : List Handle} {r : Handle} {st1 : Store}
    (hv : σ.store.viewE? L = some (.const n us)) (hf : fe.findV σ.store n = some c)
    (hl : σ.store.viewLs? us = some usL) (hrun : instLPWTF2 memoAlways σ.store c.cv.lps usL t = some (r, st1)) :
    wmLvHF2 fe t L σ = .ok (r, { σ with store := st1 }) := by
  show ConLecheX86.Hand.Model.ProjLazy.constInstHF2 fe L t σ = _
  simp [ConLecheX86.Hand.Model.ProjLazy.constInstHF2, Red.view, Red.findC, instLevelParamsHF2, Red.lsView, Red.readS, Red.runW,
    hv, hf, hl, hrun, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind,
    Except.pure, set, StateT.set, MonadStateOf.set]

section Main

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (Lw : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- **The memory**: the knot's cells are the native memory of `wm_lv` and the frame. -/
theorem lv_mem_eq (P : Store → StoreImg2 → StoreTImg → Prop) (S B r lim lo : BitVec 64) (x : F7.KImg (VW M Lw)) (φ : Nat) (e : Bool)
    (y : ConLecheX86.F2.Prove.Walk.WmLv.Args (NV.tv P)) (hlim : y.lim = lim) (hwb : y.wbase = x.kept.wb) (hlo : y.lo = lo) (hlxb : y.lxb = FrLx.lxBase S)
    (he : y.e = x.env) :
    (F7.KCells (VW M Lw) S B x ∗ KnotWords S lim φ e ∗ emp ∗ memRegion lo (r.toNat - lo.toNat)) =
      (ConLecheX86.F2.Prove.Walk.WmLv.Mem y B S r x.img x.tv x.kept.gen x.kept.walk x.kept.mem.fr.lx.lxws ∗
        (ilFrameX M Lw S x φ e ∗ ⌜FrLx.Tie S x.kept.mem.fr.lx⌝)) := by
  rw [kcells_eq]
  show _ = ((LxCells S y.lxb x.kept.mem.fr.lx.lxws ∗ (StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.View.wT.cells S x.tv ∗ (LimitCell S y.lim ∗
    (WalkCells S x.kept.gen y.wbase x.kept.walk ∗ (StackCells y.lo r ∗ EnvCells S y.e)))))) ∗ (ilFrameX M Lw S x φ e ∗ ⌜FrLx.Tie S x.kept.mem.fr.lx⌝))
  simp only [hlim, hwb, hlo, hlxb, he, emp_sepConj, StackCells, WalkCells, ilRest, ilFrameX, KnotWords,
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.irTailW, ConLecheX86.F2.Prove.Kept.MemoTable.tblAll,
    ConLecheX86.F2.Prove.Kept.MemoTable.tblRest, ConLecheX86.F2.Prove.Kept.MemoTable.frCells, FrLx.cells]
  ac_rfl

/-- The native ghost of a call. -/
def lvGhost (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) (a : F7.KArgs (VW M Lw) LvArg) (cn usn : Handle) (c : CInfoH) (us : List Handle) :
    ConLecheX86.F2.Prove.Walk.WmLv.Args (NV.tv (P a.x.tv)) :=
  { st := a.σ.store, img := a.x.img, vi := a.x.tv, L := a.a.L, cn := cn, usn := usn, e := a.x.env, o := nw a.x.img.us cn, c := c, us := us,
    ws := a.x.kept.walk, wbase := a.x.kept.wb, gen := a.x.kept.gen, lim := a.lim, lo := a.lo, lxb := FrLx.lxBase a.S, lxws := a.x.kept.mem.fr.lx.lxws,
    nmOf := FrLx.nmOf a.fe.base a.σ.store }

/-- **`wm_lv`: the native contract gives the knot form.** -/
theorem lv_of_nativeG {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop} (hF : NV.Fit P) {f : Int64} (n : Nat)
    (hn : ∀ i0, (ConLecheX86.F2.Prove.Walk.WmLv.wmLvC (NV.tv (P i0))).Meets 0 f) : (lvC (VW M Lw) wmLvHF2 n).Meets 0 f := by
  refine Contract.Meets.refine (sigC_meets (c := fun i0 => ConLecheX86.F2.Prove.Walk.WmLv.wmLvC (NV.tv (P i0))) hn) ?_
  rintro a t m R ⟨⟨⟨hr14, hr15, ⟨hrdi, hrsi⟩, hrep, -, hφ, hlim, hneed⟩, -⟩, T, T', hT, hL0, hLv⟩ ⟨hka, -, hsa⟩ hmem
  have hrep0 := hrep
  obtain ⟨hok, htok, henvW, -, hk⟩ := hrep0
  have henv' : ConLecheX86.F2.Prove.F7.EnvOKW a.fe a.σ.store a.x.img a.x.env := henvW
  replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : ConLecheX86.F2.Prove.View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  obtain ⟨cn, usn, c, us, hv, hrc, hfV, hul, hlen, hnm⟩ := lv_facts henv'.rep hL0 hLv
  obtain ⟨hsA, htA, heA, -, hkA⟩ := hka
  have hmA : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc a.S a.x.kept.mem := hkA.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxA : FrLx.Acc a.S a.x.kept.mem.fr.lx := hmA.2.2.1
  have hfx : FrLx.OK a.fe a.σ a.x.kept.mem.fr.lx := hk.2.mem.2.2.1
  have hmeq := lv_mem_eq M Lw (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e (lvGhost M Lw P a cn usn c us) rfl rfl rfl rfl rfl
  have htie : FrLx.Tie a.S a.x.kept.mem.fr.lx := pure_of_sat (Satisfies.mono (sepConj_mono_left (Entails.of_eq hmeq)) hmem)
  have hlxOK : LxOK a.σ.store (FrLx.lxBase a.S) a.x.kept.mem.fr.lx.lxws := FrLx.OK.lx hfx htie hok.wf2
  have hdE : (a.σ.store.decodeE a.a.t).isSome := by rw [hT]; rfl
  refine ⟨⟨a.x.tv, lvGhost M Lw P a cn usn c us⟩, ilFrameX M Lw a.S a.x a.φ a.e ∗ ⌜FrLx.Tie a.S a.x.kept.mem.fr.lx⌝, ?_, ?_, ?_, ?_, fun _ h => h, fun _ _ h => h⟩
  ·
    show _ ⊢ ConLecheX86.F2.Prove.Walk.WmLv.Mem _ t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec t.noMem.regs.rsp.toBitVec _ _ _ _ _ ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq hmeq
  ·
    refine ⟨{ ok := hok, vok := hF.enter htok henv'.decls, view := hv, link := rfl, rec_ := hrc, et := henv'.rep.et_le, eb := henv'.rep.eb_geom.2, lvls := hul,
              len := hlen, wlen := hk'.walkLen, wbase := hk.2.wfit, stamps := hk'.stamps, lx := hlxOK, lxb := lxb_fit hxA.2, na := FrLx.OK.na hfx htie,
              en := Nat.lt_of_le_of_lt henv'.rep.n_le (by decide), name := fun _ => hnm }, hrsi, ?_, ?_, hlim, hneed⟩
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hrdi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (ConLecheX86.F2.Prove.F5c.Lift.Ilp.live_of_dec hdE)
    · show ∃ E, a.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat = some E
      rw [hrdi]; exact ⟨T, hT⟩
  ·
    refine ⟨?_, ?_, heA, ?_, hsa, ?_⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show ConLecheX86.F2.Prove.View.wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · have := hkA.2.2.2.2.2
      show WrOK a.x.kept.wb (8 * aWords)
      rw [← hk'.walkLen]; first | exact this.1 | exact this
    · show LxAcc t.noMem.regs.r14.toBitVec (FrLx.lxBase a.S)
      rw [hr14]; exact hxA.1
  ·
    intro s
    simp only [sigC, ConLecheX86.F2.Prove.Walk.WmLv.wmLvC, lvC, ConLecheX86.F2.Prove.F7.rmCF, ConLecheX86.F2.Prove.F7.rmCX, ConLecheX86.F2.Prove.F7.rmC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun lxws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrdi] at hP
    obtain ⟨hrun, hok', hv', -, hss, hwl, hst, hlx', hna', -⟩ := hP
    obtain ⟨htok', hG⟩ := hF.leave hv'
    obtain ⟨-, -, -, -, -, -, hdl, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hv
    obtain ⟨usL', hvl', -, -, -, -, -, hulv⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hok hdl
    have e : usL' = us := Option.some.inj (hvl'.symm.trans hul)
    subst e
    obtain ⟨-, hlive', hrep', hgeom, hext⟩ := lift_coreX M Lw
      (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.e, a.lo, a.lim, ⟨.arena 0, .arena 0, c.cv.lps, usL', a.a.t⟩⟩ : F7.KArgs (VW M Lw) ILA) hrep
      (fun v hv' => hulv v (List.mem_of_mem_take hv')) hdE hrun hok' htok' hss hwl hst hG hlx' hna'
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximgX M Lw a.S a.x img' vi' gen' ws' lxws') (Entails.sepExists_right a.φ ?_)))
    refine Entails.pure_right ⟨wmLv_ok hv hfV hul hrun, ⟨rfl, hlive'⟩, hrep', hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ ?_
    rw [hr14, hr15]
    refine Entails.trans (sepConj_mono_right (sepConj_mono_right (pure_swap (ψ := FrLx.Tie a.S
      (ximgX M Lw a.S a.x img' vi' gen' ws' lxws').kept.mem.fr.lx) (FrLx.Tie.base a.S lxws')))) ?_
    exact Entails.of_eq (lv_mem_eq M Lw (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximgX M Lw a.S a.x img' vi' gen' ws' lxws') a.φ a.e (lvGhost M Lw P a cn usn c usL') rfl rfl rfl rfl rfl).symm

/-- **`wm_lv` in the head machine's form at the whole view**, from the native contract at every view `dwT (wTg i0)`. -/
theorem lv_of_native_dw {f : Int64} (n : Nat) (hn : ∀ i0, (ConLecheX86.F2.Prove.Walk.WmLv.wmLvC (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0 f) :
    (lvC (VW M Lw) wmLvHF2 n).Meets 0 f :=
  lv_of_nativeG M Lw NV.fit_d n hn

end Main

end ConLecheX86.F2.Prove.Head
