import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **`ib_open_pis` in the class reader's form** `Dread.openPisC T nd`, from `openPisC` at the pinned knot view
`WkE` of every call (stack: `ib_open_pis`'s 48 bytes and its callees' `nw`). -/
theorem openPisDC_of_openPisC (T : TierI) {nd nw : Nat} {e : Int64} (hnd : 48 + nw ≤ nd)
    (h : ∀ (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64),
      (@ConLecheX86.F2.Prove.F11.G0.openPisC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0 e) :
    (ConLecheX86.F2.Prove.F11.Dread.openPisC T nd).Meets 0 e := by
  intro y R ra t hcall hargs hacc hstk
  refine ConLecheX86.F2.Prove.F11.StreamClosedK.meets_refine_res
    (c2 := { ConLecheX86.F2.Prove.F11.Dread.openPisC T nd with
      args := fun y' t' => y' = y ∧ (ConLecheX86.F2.Prove.F11.Dread.openPisC T nd).args y' t' })
    (h y.fe y.σ y.x y.φ y.lim) ?_ y R ra t hcall ⟨rfl, hargs⟩ hacc hstk
  intro y' t' m R' ⟨hy, hargs'⟩ hacc' _
  subst hy
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hrdx, hlive⟩, hrep, -, hslack, hneed, hroom⟩ := hargs'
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
      rw [h15]; exact RdOK.of_wr hkacc.1.2.1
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
    refine pure_elim fun ⟨hrun, ⟨⟨hk', hx', hg', hφ', hpk'⟩, _⟩, hacc'', _⟩ => ?_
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
        (SepProp.pure_intro ⟨hrun, hrax, hk', hg', hacc'', hx', hφ', hpk', Nat.le_refl _, hroom⟩)
      dsimp only [ConLecheX86.Prove.F11.Dread.openOut, ConLecheX86.Prove.F11.G0.OpenOut,
        ConLecheX86.Prove.F11.G0.StripOut]
      rw [pure_sepConj_of_true rfl]
      simp only [ConLecheX86.Prove.F11.G0.StackMem, SepProp.sepConj_assoc]
      xentU
    ·
      obtain ⟨hlr, hlen, hfv⟩ := op_live T hwf hlive hrun
      have hwf2' : st.WF2 := hk'.1.wf2
      have hlt : ∀ f ∈ fvs, f < 2 ^ 32 := fun f hf => by
        obtain ⟨j, ty, hv, -⟩ := hfv f hf
        exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2' (by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl)
      have hfn : ∀ f ∈ fvs, ConLecheX86.Prove.F11.Dread.FVarNode st f := fun f hf => by
        obtain ⟨j, ty, hv, -⟩ := hfv f hf
        exact ⟨j, ty, hv⟩
      dsimp only [ConLecheX86.Prove.F11.G0.OpenOut, ConLecheX86.Prove.F11.G0.StripOut,
        ConLecheX86.Prove.F11.G0.IbOut]
      simp only [SepProp.sepConj_assoc]
      rw [X86WP.Heap.sepConj_pure_left_comm, X86WP.Heap.sepConj_pure_left_comm]
      refine pure_elim fun hgrow => ?_
      have hrt' := top_grow_toNat hgrow
      refine Entails.sepExists_right (some (fvs, rr)) (Entails.sepExists_right { y'.σ with store := st }
        (Entails.sepExists_right wi'.x (Entails.sepExists_right wi'.φ
          (Entails.sepExists_right (y'.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * fvs.length))) ?_))))
      refine entails_trans ?_ (SepProp.pure_intro ⟨hrun, ⟨hrax, hlr, hfn⟩, hk', hg', hacc'', hx', hφ', hpk',
        by omega, hgrow.toIbRoomOK⟩)
      dsimp only [ConLecheX86.Prove.F11.Dread.openOut]
      have hrdx'' : s.regs.rdx.toBitVec = y'.rt := hrdx'
      rw [← hlen, pure_sepConj_of_true ⟨hrdx'', rfl, hrt', hlt⟩]
      simp only [ConLecheX86.Prove.F11.G0.StackMem, ConLecheX86.Prove.F11.G0.cells32, SepProp.sepConj_assoc]
      xentU
  · intro _ _; trivial
  · intro _ _ he; exact he

end ConLecheX86.F2.Compose.Bridge
