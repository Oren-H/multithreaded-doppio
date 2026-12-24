import ConLecheX86.F2.Prove.F5c.LiftIlpCore
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Prove.F5c.ILPResT
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.Walk (aWords StampsLe)

namespace ConLecheX86.F2.Prove.F5c.Lift.Ilp

/-! ## The model side -/

theorem live_of_dec {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : LiveE st c := by
  show (st.viewE? c).isSome = true
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem instLPH_ok {σ : RState} {ks vs : List Handle} {h r : Handle} {st' : Store}
    (hrun : instLPWTF2 memoAlways σ.store ks vs h = some (r, st')) :
    Red.instLPHF2 ks vs h σ = .ok (r, { σ with store := st' }) := by
  simp only [Red.instLPHF2, Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hrun, set,
    StateT.set, MonadStateOf.set, Pure.pure, StateT.pure, Except.bind, Except.pure]

section Main

variable [XHost] {L2 : Lim2} (L : View.WholeLaws L2)

/-! ## The model side at the whole view -/

/-- **The model side of the lift**: what the native post says gives the model's run of `Red.instLPHF2`, the
answer's liveness, EQUAL STATE at the image after, the geometry and the store's growth. -/
theorem lift_core (a : F7.KArgs (VW L) ILA) (hrep : F7.KRep (VW L) a.fe a.x a.σ)
    (hdecL : ∀ v ∈ a.a.vsL.take a.a.n, (a.σ.store.decodeL v).isSome) (hdecE : (a.σ.store.decodeE a.a.h).isSome)
    {rax : Nat} {st' : Store} {img' : StoreImg2} {vi' : StoreTImg} {gen' : BitVec 32} {ws' : List (BitVec 64)}
    (hrun : instLPWTF2 memoAlways a.σ.store a.a.ksL a.a.vsL a.a.h = some (rax, st'))
    (hok' : StoreImgOK2 st' img') (htok' : View.wT.ok st' img' vi')
    (hss : F7.StoreStep2 a.σ.store st' a.x.img img')
    (hwl : ws'.length = aWords) (hst : StampsLe gen' ws') (hG : View.wTGeom a.x.tv vi') :
    Red.instLPHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (rax, { a.σ with store := st' }) ∧ LiveE st' rax ∧
      F7.KRep (VW L) a.fe (ximg L a.x img' vi' gen' ws') { a.σ with store := st' } ∧
      F7.KGeom (VW L) a.x (ximg L a.x img' vi' gen' ws') ∧ a.σ.store.Ext st' := by
  obtain ⟨hok, -, henv, hh, hk⟩ := hrep
  have henv' : F7.EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  replace hk : View.keptOKW L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  have hl : LvOK a.a.ksL a.a.vsL a.σ.store = true := by
    unfold LvOK; exact List.all_eq_true.mpr hdecL
  obtain ⟨hext, hdr⟩ := walk_facts hok.wf2 hl hdecE hrun
  have hk1 : View.keptOKW L2 a.fe img' a.x.kept { a.σ with store := st' } := L.kept_step hk hok hext hss
  refine ⟨instLPH_ok hrun, live_of_dec hdr,
    ⟨hok', htok', F7.EnvOKW.of_step henv' hok hext hss, L.h_step hh hext, ?_⟩, ?_, hext⟩
  · exact ⟨{ hk1.1 with walkLen := hwl, stamps := hst }, { hk1.2 with }⟩
  · obtain ⟨gl, -, gt, gtabs, gkeep⟩ := hss.1
    exact ⟨⟨gl, gt, gtabs, gkeep⟩, hG, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwl.trans hk'.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩

/-! ## The three steps -/

/-- **Step 1: the native contract, at the view `NV.tv (P i0)` of the entry's T image `i0` (any family `P` that
fits: `wTg i0`, `dwT (wTg i0)`), at the knot's ghost.** -/
theorem lift_nativeG {nd : Nat} (hnd : 32 ≤ nd)
    {P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop} (hF : NV.Fit P) {f : Int64}
    (hn : ∀ i0, (ilpC (NV.tv (P i0))).Meets 0 f) : (liftC L nd).Meets 0 f := by
  refine Contract.Meets.refine (sigC_meets (c := fun i0 => ilpC (NV.tv (P i0))) hn) ?_
  intro a t m R hargs hacc _
  obtain ⟨⟨hr14, hr15, ⟨⟨hrdi, hrsi, hrdx, hrcx, hdecL⟩, hdecE⟩, hrep, -, -, hlim, hneed⟩, hks, hvs⟩ := hargs
  obtain ⟨⟨hsA, htA, heA, -, hkA⟩, ⟨hxa1, hxa2⟩, hsa⟩ := hacc
  have hrep0 := hrep
  obtain ⟨hok, htok, henv, -, hk⟩ := hrep0
  have henv' : F7.EnvOKW a.fe a.σ.store a.x.img a.x.env := henv
  replace hk : View.keptOKW L2 a.fe a.x.img a.x.kept a.σ := hk
  have hk' : View.KeptOKW L2 a.fe a.x.img a.x.kept a.σ := hk.1
  have hwrap : a.x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64 := hk.2.wfit
  have hneed' : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hok1 := okl_of_holds hks
  have hok2 := okl_of_holds hvs
  refine ⟨⟨a.x.tv, ghost L P a⟩, ilFrame L a.S a.x a.φ a.e, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ LPMem (ghost L P a) t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec t.noMem.regs.rsp.toBitVec
      a.x.img a.x.tv a.x.kept.gen a.x.kept.walk ∗ _
    rw [hr14, hr15]
    exact Entails.of_eq (mem_eq L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo a.x a.φ a.e a.a
      (ghost L P a) rfl rfl rfl rfl hok1 hok2)
  ·
    have hlive := live_of_dec hdecE
    refine ⟨⟨hok, hF.enter htok henv'.decls, ⟨rfl, holds_uloc henv'.rep hks, holds_uloc henv'.rep hvs, hdecL,
      by simp [ghost, lists]⟩, hk'.walkLen, hwrap, hk'.stamps⟩, ⟨?_, ?_, hrdx⟩, ?_, ?_, hlim,
      (by show a.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat; omega)⟩
    · exact hrdi.trans (addr_uloc a.x.env _ _ a.a.ks).symm
    · exact hrsi.trans (addr_uloc a.x.env _ _ a.a.vs).symm
    · show t.noMem.regs.rcx.toBitVec.toNat < 2 ^ 32
      rw [hrcx]; exact F7.LiveE.lt32 hok.wf2 hlive
    · show ∃ E, a.σ.store.decodeE t.noMem.regs.rcx.toBitVec.toNat = some E
      rw [hrcx]; exact Option.isSome_iff_exists.mp hdecE
  ·
    refine ⟨?_, ?_, ⟨fun j hj => absurd hj (by simp [ghost, lists]), acc_uloc heA hok1 hxa1,
      acc_uloc heA hok2 hxa2⟩, ?_, hsa⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec a.x.img
      rw [hr14, hr15]; exact hsA
    · show View.wT.acc t.noMem.regs.r14.toBitVec a.x.tv
      rw [hr14]; exact htA
    · have := hkA.2.2.2.2.2
      show WrOK a.x.kept.wb (8 * aWords)
      rw [← hk'.walkLen]; first | exact this.1 | exact this
  ·
    intro s
    simp only [sigC, ilpC, liftC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (Entails.pure_left fun hP => ?_)
    rw [hrcx] at hP
    obtain ⟨hrun, hok', hv', -, hss, hwl, hst⟩ := hP
    obtain ⟨htok', hG⟩ := hF.leave hv'
    obtain ⟨hlp, hlive', hrep', hgeom, hext⟩ :=
      lift_core L a hrep hdecL hdecE hrun hok' htok' hss hwl hst hG
    simp only [ilQ', sepExists_sepConj_left]
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { a.σ with store := st' }
      (Entails.sepExists_right (ximg L a.x img' vi' gen' ws') (Entails.sepExists_right a.φ ?_)))
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine Entails.pure_right ⟨hlp, ⟨rfl, hlive'⟩, hrep', hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hok.top hss.1.old⟩ ?_
    rw [hr14, hr15]
    exact Entails.trans (Entails.of_eq (mem_eq L (P a.x.tv) a.S a.B t.noMem.regs.rsp.toBitVec a.lim a.lo
      (ximg L a.x img' vi' gen' ws') a.φ a.e a.a (ghost L P a) rfl rfl rfl rfl hok1 hok2).symm)
      (Entails.of_eq (sepConj_comm _ _))

/-- **Step 2: the caller lends the lists' cells read-only** (`X86WP.Heap.meets_lend`). -/
theorem lift_lend {nd : Nat} {f : Int64} (h : (liftC L nd).Meets 0 f) :
    (lendC (liftC L nd) (ilOwn L) (ilQ L) (ilQ' L)).Meets 0 f :=
  meets_lend h (ilOwn L) (ilLent L) (ilQ L) (ilQ' L) (fun a _ => lends_own a.S a.x.env a.a)
    (fun _ _ => Entails.refl _) (fun _ _ _ => sepConj_mono_right (entails_anyHeap _)) (fun a t s => noro_Q' L a t s)

/-- **Step 3: the lending contract is the knot form** (same ghost; `KCells` = `EnvCells` ∗ the rest). -/
theorem lift_knot {nd : Nat} {f : Int64} (h : (lendC (liftC L nd) (ilOwn L) (ilQ L) (ilQ' L)).Meets 0 f) :
    (F7.instLPK (View.wholeKView L) nd).Meets 0 f := by
  refine Contract.Meets.refine h ?_
  intro a t m R hargs hacc _
  refine ⟨a, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    show (F7.KCells (VW L) a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ ILA.xcells a.a ∗
      memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ⊢
        (EnvCells a.S a.x.env ∗ ILA.xcells a.a) ∗ ilQ L a t.noMem
    rw [kcells_eq]
    unfold ilQ
    exact Entails.of_eq (by ac_rfl)
  · intro s
    rw [sepConj_emp]
    show (EnvCells a.S a.x.env ∗ ILA.xcells a.a) ∗ ilQ' L a t.noMem s ⊢
      (∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : F7.KImg (VW L), ∃∗ φ' : Nat, ⌜ilPost L a s v σ' x' φ'⌝ ∗
        (F7.KCells (VW L) a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ ILA.xcells a.a ∗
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

/-- **`inst_lparams`: native -> knot form, from the native contract at flush's view `dwT (wTg i0)`** (the view whose
predicate carries the names' declaration words; the entry's are `EnvOKW.decls`, so no premise is added). -/
theorem ilpKW_of_native_dw {nd : Nat} (hnd : 32 ≤ nd)
    (hn : ∀ i0, (ilpC (Compose.Bridge.dwT (Compose.Bridge.wTg i0))).Meets 0
      (Kraken.Labels.label! "inst_lparams")) :
    (F7.instLPK (View.wholeKView L) nd).Meets 0 (Kraken.Labels.label! "inst_lparams") :=
  lift_knot L (lift_lend L (lift_nativeG L hnd NV.fit_d hn))

end Main

end ConLecheX86.F2.Prove.F5c.Lift.Ilp
