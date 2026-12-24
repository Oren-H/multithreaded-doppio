import ConLecheX86.F2.Compose.Bridge.WkGen
import ConLecheX86.F2.Prove.F11.G0.OpenCallees
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Compose.Bridge.OpenPisModel
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## The knot's store view with the environment image pinned -/

/-- **`Wk` with the environment image pinned** to the entry image's. -/
def WkE (T : TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat) :
    ConLecheX86.F2.Prove.F11.G0.SView :=
  { Wk T fe σ0 x0 φ0 lim nw with
    ok := fun st wi => (Wk T fe σ0 x0 φ0 lim nw).ok st wi ∧ wi.x.env = x0.env
    ok_arena := fun _ _ h => h.1.1.1.arena }

theorem wkE_cells (T : TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat)
    (B S : BitVec 64) (wi : WkImg T.V) :
    (WkE T fe σ0 x0 φ0 lim nw).cells B S wi =
      (KCells T.V S B wi.x ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ false) :=
  wk_cells T fe σ0 x0 φ0 lim nw B S wi

theorem wkE_cells_img (T : TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64)
    (nw : Nat) (B S : BitVec 64) (wi : (WkE T fe σ0 x0 φ0 lim nw).Img) :
    (WkE T fe σ0 x0 φ0 lim nw).cells B S wi =
      (KCells T.V S B wi.x ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ false) :=
  wk_cells T fe σ0 x0 φ0 lim nw B S wi

/-! ## B4 at `WkE`: the makers' laws -/

section Laws

variable (T : TierI) (G : TGen T.V) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64)
  (nw : Nat)

/-- **A make keeps an image of `WkE`** (`wk_made` with the environment image kept). -/
theorem wkE_made (B S lo : BitVec 64) (st st' : Store) (wi : WkImg T.V) (v : Node) (h : Handle) (img' : StoreImg2)
    (g' : GenImg) (hok : (WkE T fe σ0 x0 φ0 lim nw).ok st wi) (hwa : (WkE T fe σ0 x0 φ0 lim nw).acc B S wi)
    (hlok : (WkE T fe σ0 x0 φ0 lim nw).lok wi lo) (hint : st.internC2 v = some (h, st'))
    (hso : StoreImgOK2 st' img') (hgo : GenOKx st' g') (hpo : PayloadOK2 st' img'.us) (hgr : Grow2 wi.x.img img')
    (hgb : g'.base = (G.gen wi.x.tv).base) (hgl : g'.lg = (G.gen wi.x.tv).lg)
    (hv : inGen v = true) (hfix : v.chunk2 = false) (hk : st.KidsOK v)
    (hf : ∀ w ∈ ConLecheX86.Prove.F7.cacheWords v, Fresh02 wi.x.img img' h w)
    (hpz : ConLecheX86.Model.Store.PadsOK2 st wi.x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    ∃ wi', (WkE T fe σ0 x0 φ0 lim nw).ok st' wi' ∧ (WkE T fe σ0 x0 φ0 lim nw).acc B S wi' ∧
      (WkE T fe σ0 x0 φ0 lim nw).lok wi' lo ∧
      ((StoreCells2 B S img' ∗ GenCells S g') ∗ wkFr T G lim B S wi ⊢ (WkE T fe σ0 x0 φ0 lim nw).cells B S wi') := by
  obtain ⟨⟨⟨hso0, htok, henv, hh, hkept⟩, hx0, ⟨hgeo, htg, hhs, hkg⟩, hφ, hpk0⟩, henv0⟩ := hok
  obtain ⟨hsa, hta, hea, hra, hka⟩ := hwa
  have hext : st.Ext st' := ext_of_intern hso0.wf hfix hint
  have hstep : StoreStep2 st st' wi.x.img img' := storeStep_of_intern hso0 hfix hk hint hf hgr
  refine ⟨⟨{ wi.x with img := img', tv := G.upd wi.x.tv g' }, wi.φ⟩, ⟨⟨⟨hso, G.made htok hso0 hv hfix hint hso hgo hpo hgr hpz,
    T.V.env_step henv hso0 hext hstep, T.V.h_step hh hext,
    (by first | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hso0 hext hstep
              | exact T.V.kept_step (σ := { σ0 with store := st }) hkept hext hstep)⟩, Store.Ext.trans hx0 hext,
    ⟨⟨hgr.len.trans hgeo.1, Nat.le_trans hgeo.2.1 hgr.top, ?_⟩, T.V.tGeom_trans htg (G.upd_geom hgb hgl), hhs,
      hkg⟩, hφ,
      ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hext hpk0 (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso0.top hgr.old)⟩, henv0⟩, ⟨StoreAcc2.of_grow hsa hgr, G.upd_acc hta hgb hgl, hea, hra, hka⟩, hlok, ?_⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hgr.tabs
    obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, v1, v2⟩ := hgeo.2.2
    exact ⟨⟨t1.trans u1, t2.trans u2, t3.trans u3, t4.trans u4, t5.trans u5, t6.trans u6⟩, hgr.keep.1.trans v1, hgr.keep.2.trans v2⟩
  · rw [wkE_cells]
    unfold KCells wkFr
    refine entails_trans ?_ (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left
      (G.upd_cells S wi.x.tv g'))))
    xentU

/-- **`GenLaws` at `WkE`.** -/
def genLaws_wkE : GenLaws (WkE T fe σ0 x0 φ0 lim nw) where
  img wi := wi.x.img
  gen wi := G.gen wi.x.tv
  fr := wkFr T G lim
  cells := wk_cells_gen T G fe σ0 x0 φ0 lim nw
  ok st wi h := wk_ok_gen T G fe σ0 x0 φ0 lim nw st wi h.1
  acc := wk_acc_gen T G fe σ0 x0 φ0 lim nw
  made B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl hv hfix hk hf hpz :=
    wkE_made T G fe σ0 x0 φ0 lim nw B S lo st st' wi v h img' g' hok hwa hlok hint hso hgo hpo hgr hgb hgl hv hfix hk hf hpz

end Laws

theorem mkFVarWC_of_mkFVarC_E (T : TierI) (G : TGen T.V) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat)
    (lim : BitVec 64) (nw : Nat) {d : Nat} {e : Int64}
    (hm : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets d e) :
    (@ConLecheX86.F2.Prove.F11.G0.mkFVarWC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets d e := by
  letI : IndCtx RState := T.I
  exact wFnC_of_genMade (c := ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC) (genLaws_wkE T G fe σ0 x0 φ0 lim nw)
    (fun s st => by rw [T.setStore_eq, T.store_eq])
    (fun s t => t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧
      ((IndCtx.store s).viewE? t.regs.rsi.toBitVec.toNat).isSome)
    (fun t => .e (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun s t => (IndCtx.store s).mkFVar2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun t => ConLecheX86.Model.Ind.internFVarEF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ h => (ConLecheX86.Link.mkFVar2_ok h).2) (fun _ _ _ _ h => internFVar_runF2 h) (fun _ => [2])
    (fun s img g t => ⟨IndCtx.store s, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ _ _ hh => hh)
    (fun s _ _ t hg hwf ⟨_, hv⟩ => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
      exact ⟨hg, ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hw, rfl, rfl⟩)
    (fun _ _ _ _ hsa hga => ⟨hsa, hga⟩)
    (fun _ _ _ _ _ _ hh => hh)
    (fun _ _ _ _ he => he.1)
    (fun _ => rfl) (fun _ => rfl)
    (fun s t hwf ⟨_, hv⟩ => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
      exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hw)
    (fun _ _ hw => hw) hm

/-! ## B1: `openPisEC` and `openPisIC` from `openPisC` at `WkE` -/

omit [XHost] in
/-- The new top of the room after a list of `n` bytes rounded up, as a number (the growth did not wrap). -/
theorem top_grow_toNat {base top lim : BitVec 64} {n : Nat} (hg : ConLecheX86.Prove.F11.G0.IbRoomGrow base top n lim) :
    (top + BitVec.ofNat 64 n).toNat = top.toNat + n := by
  have h1 := hg.nowrap
  have h2 := lim.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem openPisEC_of_openPisC (T : TierI) {nd nw : Nat} {e : Int64} (hnd : 48 + nw ≤ nd)
    (h : ∀ (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64),
      (@ConLecheX86.F2.Prove.F11.G0.openPisC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0 e) :
    (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets 0 e := by
  intro y R ra t hcall hargs hacc hstk
  refine ConLecheX86.F2.Prove.F11.StreamClosedK.meets_refine_res
    (c2 := { ConLecheX86.F2.Prove.F11.openPisEC T nd with
      args := fun y' t' => y' = y ∧ (ConLecheX86.F2.Prove.F11.openPisEC T nd).args y' t' })
    (h y.fe y.σ y.x y.φ y.lim) ?_ y R ra t hcall ⟨rfl, hargs⟩ hacc hstk
  intro y' t' m R' ⟨hy, hargs'⟩ hacc' _
  subst hy
  obtain ⟨⟨h14, h15, ⟨hrdi, hrsi, hrdx, hlive⟩, hrep, -, hslack, hneed, hroom⟩, -⟩ := hargs'
  obtain ⟨hkacc, hiba, -, hsa⟩ := hacc'
  have hwf2 : y'.σ.store.WF2 := hrep.1.wf2
  have hwf : y'.σ.store.WF := hrep.1.wf
  refine ⟨⟨y'.σ, (⟨y'.x, y'.φ⟩ : WkImg T.V), y'.rb, y'.rt, y'.rl, y'.lo⟩, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show KCells T.V y'.S y'.B y'.x ∗ ConLecheX86.Prove.F7.KnotWords y'.S y'.lim y'.φ false ∗
        ConLecheX86.Prove.F11.IbRoom y'.S y'.rb y'.rt y'.rl ∗ emp ∗
        memRegion y'.lo (t'.noMem.regs.rsp.toBitVec.toNat - y'.lo.toNat) ⊢
      ((WkE T y'.fe y'.σ y'.x y'.φ y'.lim nw).cells t'.noMem.regs.r15.toBitVec t'.noMem.regs.r14.toBitVec
          ⟨y'.x, y'.φ⟩ ∗ ConLecheX86.Prove.F11.IbRoom t'.noMem.regs.r14.toBitVec y'.rb y'.rt y'.rl ∗
          ConLecheX86.Prove.F11.G0.StackMem y'.lo t'.noMem) ∗ emp
    rw [wkE_cells, h14, h15]
    simp only [ConLecheX86.Prove.F11.G0.StackMem, SepProp.sepConj_assoc]
    xentU
  ·
    refine ⟨⟨⟨?_, ?_, igeom_refl T _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_eq _ _ _⟩, rfl⟩, ?_, ?_, hroom, ?_, hslack⟩
    · show KRep T.V y'.fe y'.x { y'.σ with store := T.I.store y'.σ }
      rw [T.store_eq]; exact hrep
    · show y'.σ.store.Ext (T.I.store y'.σ)
      rw [T.store_eq]; exact Store.Ext.refl _
    · show (T.I.store y'.σ).WF2
      rw [T.store_eq]; exact hwf2
    · show ((T.I.store y'.σ).viewE? t'.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [T.store_eq, hrsi]; exact hlive
    · show y'.lo.toNat + 48 + nw ≤ t'.noMem.regs.rsp.toBitVec.toNat
      have : y'.lo.toNat + nd ≤ t'.noMem.regs.rsp.toBitVec.toNat := hneed
      omega
  ·
    refine ⟨?_, ?_, ?_, hsa⟩
    · show KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec y'.x
      rw [h14, h15]; exact hkacc
    · show RdOK t'.noMem.regs.r15.toBitVec (4 * y'.x.img.us.length)
      rw [h15]; exact hkacc.1.2.1
    · show ConLecheX86.Prove.F11.IbRoomAcc t'.noMem.regs.r14.toBitVec y'.rt y'.rl
      rw [h14]; exact hiba
  ·
    intro s hres
    obtain ⟨r0, s0, hrun0, hrax, hrdx'⟩ := hres
    show (∃∗ r : Option (List Handle × Handle), ∃∗ s' : RState, ∃∗ wi' : WkImg T.V,
        ⌜@openPisAtFvarsFF2 RState T.I t'.noMem.regs.rdi.toBitVec.toNat t'.noMem.regs.rsi.toBitVec.toNat
            t'.noMem.regs.rdx.toBitVec.toNat y'.σ = .ok (r, s') ∧
          ((KRep T.V y'.fe wi'.x { y'.σ with store := T.I.store s' } ∧ y'.σ.store.Ext (T.I.store s') ∧
            IGeom T y'.x wi'.x ∧ wi'.φ ≤ y'.φ ∧
            ConLecheX86.F2.Prove.F7.KPadsKept y'.σ.store (T.I.store s') y'.x.img wi'.x.img) ∧ wi'.x.env = y'.x.env) ∧
          KAcc T.V t'.noMem.regs.r14.toBitVec t'.noMem.regs.r15.toBitVec wi'.x ∧
          y'.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y'.lim.toNat⌝ ∗
        ((WkE T y'.fe y'.σ y'.x y'.φ y'.lim nw).cells t'.noMem.regs.r15.toBitVec t'.noMem.regs.r14.toBitVec wi' ∗
          ConLecheX86.Prove.F11.G0.OpenOut t'.noMem.regs.r14.toBitVec y'.rb y'.rt y'.rl r ∗
          ConLecheX86.Prove.F11.G0.StackMem y'.lo t'.noMem)) ∗ emp ⊢ _
    rw [sepExists_sepConj]
    refine sepExists_elim fun r => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun s' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun wi' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, ⟨⟨hk', hx', hg', hφ', hpk'⟩, henv'⟩, hacc'', _⟩ => ?_
    rw [hrdi, hrsi, hrdx] at hrun hrun0
    rw [hrun] at hrun0
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun0
    obtain ⟨rfl, rfl⟩ := hrun0
    obtain ⟨st, rfl⟩ := op_frame T hrun
    rw [T.store_eq] at hk' hx' hpk'
    rw [h14, h15] at hacc''
    rw [wkE_cells, h14, h15]
    rcases r with _ | ⟨fvs, rr⟩
    ·
      refine Entails.sepExists_right none (Entails.sepExists_right { y'.σ with store := st }
        (Entails.sepExists_right wi'.x (Entails.sepExists_right wi'.φ (Entails.sepExists_right y'.rt ?_))))
      refine entails_trans ?_
        (SepProp.pure_intro ⟨⟨hrun, hrax, hk', hg', hacc'', hx', hφ', hpk', Nat.le_refl _, hroom⟩, henv'⟩)
      dsimp only [ConLecheX86.Prove.F11.G0.OpenOut, ConLecheX86.Prove.F11.G0.StripOut]
      rw [Nat.sub_self, memRegion_zero]
      simp only [ConLecheX86.Prove.F11.G0.StackMem, SepProp.sepConj_assoc]
      xentU
    ·
      obtain ⟨hlr, hlen, hfv⟩ := op_live T hwf hlive hrun
      dsimp only [ConLecheX86.Prove.F11.G0.OpenOut, ConLecheX86.Prove.F11.G0.StripOut,
        ConLecheX86.Prove.F11.G0.IbOut]
      simp only [SepProp.sepConj_assoc]
      rw [X86WP.Heap.sepConj_pure_left_comm, X86WP.Heap.sepConj_pure_left_comm]
      refine pure_elim fun hgrow => ?_
      have hrt' := top_grow_toNat hgrow
      have h4 : 4 * fvs.length ≤ ConLecheX86.Prove.F11.round8 (4 * fvs.length) := by
        unfold ConLecheX86.Prove.F11.round8; omega
      refine Entails.sepExists_right (some (fvs, rr)) (Entails.sepExists_right { y'.σ with store := st }
        (Entails.sepExists_right wi'.x (Entails.sepExists_right wi'.φ
          (Entails.sepExists_right (y'.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * fvs.length))) ?_))))
      refine entails_trans ?_ (SepProp.pure_intro ⟨⟨hrun, ⟨hrax, hlr, hfv⟩, hk', hg', hacc'', hx', hφ', hpk',
        by omega, hgrow.toIbRoomOK⟩, henv'⟩)
      dsimp only
      have hrdx'' : s.regs.rdx.toBitVec = y'.rt := hrdx'
      rw [hrdx'']
      unfold ConLecheX86.Prove.F11.RoomWith
      have hsub : (y'.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * fvs.length))).toNat -
          (y'.rt.toNat + 4 * fvs.length) =
          ConLecheX86.Prove.F11.round8 (4 * fvs.length) - 4 * fvs.length := by omega
      rw [pure_sepConj_of_true hlen, pure_sepConj_of_true ⟨Nat.le_refl _, by omega⟩, Nat.sub_self, memRegion_zero,
        hsub]
      simp only [ConLecheX86.Prove.F11.G0.StackMem, ConLecheX86.Prove.F11.G0.cells32, SepProp.sepConj_assoc]
      xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

theorem openPisIC_of_openPisEC (T : TierI) {nd d : Nat} {e : Int64}
    (h : (ConLecheX86.F2.Prove.F11.openPisEC T nd).Meets d e) :
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets d e := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, trivial⟩, hacc, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s
    rw [sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' =>
      sepExists_elim fun rt' => ?_
    refine pure_elim fun ⟨hp, _⟩ => ?_
    exact Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.sepExists_right rt' (SepProp.pure_intro hp)))))

theorem openPisIC_of_openPisC (T : TierI) {nd nw : Nat} {e : Int64} (hnd : 48 + nw ≤ nd)
    (h : ∀ (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64),
      (@ConLecheX86.F2.Prove.F11.G0.openPisC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0 e) :
    (ConLecheX86.F2.Prove.F11.openPisIC T nd).Meets 0 e :=
  openPisIC_of_openPisEC T (openPisEC_of_openPisC T hnd h)

end ConLecheX86.F2.Compose.Bridge

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
