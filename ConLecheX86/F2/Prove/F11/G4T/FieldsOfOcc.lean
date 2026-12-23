import ConLecheX86.F2.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

section RegionsO

variable [XHost] (T : TierI)

/-- The loop's facts after field `i`, of kind `c`. -/
theorem loopRegs_next {nd : Nat} {a : IArgs T Args} {t s s' : MachineData} {g : G T} {σ' : RState}
    {x' : KImg T.V} {φ' : Nat} {c : ClassField} {top' : BitVec 64}
    (hlr : LoopRegs T nd a t s g) (hb : Base T nd a t s') (hiF : g.i < nF T a) (hc : KindsOK [c])
    (hbx' : s'.regs.rbx.toBitVec.toNat = g.i + 1)
    (h12' : s'.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (8 * (g.i + 1)))
    (hstep : ∀ rest σ'', @classFieldsOf RState T.I a.a.p a.a.ihs (g.i + 1) (a.a.fvs.drop (g.i + 1)) σ' =
        .ok (rest, σ'') →
      @classFieldsOf RState T.I a.a.p a.a.ihs g.i (a.a.fvs[g.i]'hiF :: a.a.fvs.drop (g.i + 1)) g.σ =
        .ok (c :: rest, σ''))
    (hrep' : KRep T.V a.fe x' σ') (hgeo' : KGeom T.V g.x x') (hext' : g.σ.store.Ext σ'.store) (hφ' : φ' ≤ g.φ) (hext'_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ'.store g.x.img x'.img)
    (hroom' : IbRoomOK a.rb top' a.rl) (htop' : g.top.toNat ≤ top'.toNat) :
    LoopRegs T nd a t s' ⟨g.i + 1, σ', x', φ', g.ks ++ [c], top'⟩ := by
  obtain ⟨-, -, hksl, hks, -, -, hpfx, -, hgeo, hext, hφ, hext_pk, -, htop⟩ := hlr
  refine ⟨hb, hiF, by simp [hksl], ?_, hbx', h12', ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_step c hiF hpfx hstep, hrep', hgeo.trans hgeo',
    hext.trans hext', Nat.le_trans hφ' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk), hroom', Nat.le_trans htop htop'⟩
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact hks k hk
  · exact hc k hk

set_option maxHeartbeats 4000000 in
/-- **Region `occ`**: the field's type mentions the block; one ih pair names its class: `ib_pi_binders` on the
type, the KIND word `(cls + 1, |bs|)`, the next field (or `cl_reject`). -/
theorem r_occ {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (h : H T) :
    (cuts T nd a R ra t).Region ((fieldsOfC T nd).Outcome 0 a R ra t) (.occ g h) := by
  xenter hk
  obtain ⟨hlr, hjr, hoc⟩ := hpre
  have hlr0 := hlr
  obtain ⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩ := hlr
  obtain ⟨hiF, h13, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, hbp, h8, h9⟩ := hjr
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ := hbase
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hni' : nI T a < 2 ^ 32 := hni
  have hrl64 := a.rl.isLt
  have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
    show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have ht2 : (top2 T a).toNat = (nA T a).toNat + round8 (4 * nK T a) := by
    show (nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * nK T a)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hrtop : a.rt.toNat ≤ g.top.toNat := by omega
  have hw32 := nat_lt' (show h.w < 2 ^ 32 by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlw
    obtain ⟨-, -, -, h3, hl⟩ := node_facts' hrepH.1.wf2 hrepH.1.arena hv
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (nat_le3' h3)) hl)
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = h.w := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13]; omega
  have hgeoA := hgeo.trans hgeoH
  have hkaH := hka.of_geom hgeoA
  have hlo2 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
    have := s.regs.rsp.toBitVec.isLt
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hwr1 : WrOK s.regs.r12.toBitVec 4 := by
    rw [h12]; exact hra.2.2.2.sub (8 * g.i) 4 (by omega)
  have hwr2 : WrOK (s.regs.r12.toBitVec + 4#64) 4 := by
    have := hra.2.2.2.sub (8 * g.i + 4) 4 (by omega)
    rwa [show a.rt + BitVec.ofNat 64 (8 * g.i + 4) = s.regs.r12.toBitVec + 4#64 by
      rw [h12, BitVec.add_assoc, BitVec.ofNat_add]] at this
  simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hmem ⊢
  rw [← h12, split4' (a := s.regs.r12.toBitVec) (n := 8 * (nF T a - g.i)) (by omega) (by omega),
    split4' (a := s.regs.r12.toBitVec + 4#64) (n := 8 * (nF T a - g.i) - 4) (by omega) (by omega)]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, hdf, hkept⟩, end_any' hm (by xent)⟩
  ·
    rename_i heq1
    have hr81 : (a.a.ihs.filter (·.1 == g.i)).length = 1 := by
      rw [← h8, heq1]; rfl
    xcallRe hpb with (⟨h.σ, h.x.img, a.rb, g.top, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ConLecheX86.F2.Prove.F11.G0.piBindersC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry_r14', callEntry_r15']
      rw [hlo2, h14, h15, hS, hB]
      xent
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hargs =>
      refine ⟨?_, ?_, hroom⟩
      · rw [T.store_eq]; exact ⟨hrepH.1.wf2, hrepH.1.arena⟩
      · simp only [callEntry_rdi']
        rw [hrdi]; rw [T.store_eq]; exact hlw
    case hacc =>
      refine ⟨?_, ?_⟩
      · simp only [callEntry_r15']
        rw [h15, hB]; exact RdOK.of_wr hkaH.1.2.1
      · simp only [callEntry_r14']
        rw [h14, hS]; exact roomAcc_mono hra hrtop hroom.le2
    case hstk =>
      have := harea'.guard (slack := 0) (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      simp only [Reg64s.get64]
      exact this
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 hres1
      obtain ⟨bs, r, hpb1, hrax1, hrdx1, hrcx1⟩ := hres1
      refine wpS_sat_ex (by
        conv => lhs; simp only [ConLecheX86.F2.Prove.F11.G0.piBindersC, sepExists_sepConj, sepConj_sepExists]
        exact entails_refl _) (fun bs' => ?_)
      refine wpS_sat_ex (by
        conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
        exact entails_refl _) (fun r' => ?_)
      refine wpS_sat_pure (by
        conv => lhs; simp only [G0.IbOut, sepConj_assoc]; rw [sepConj_pure_left_comm]
        exact entails_refl _) (fun hp1 => ?_)
      refine wpS_sat_pure (by
        conv => lhs; rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
        exact entails_refl _) (fun hgrow => ?_)
      have hp2 : g.top.toNat + round8 (4 * bs'.length) ≤ a.rl.toNat := hgrow.nowrap
      have hp3 : IbRoomOK a.rb (g.top + BitVec.ofNat 64 (round8 (4 * bs'.length))) a.rl := hgrow.toIbRoomOK
      have hbb : bs' = bs := by
        have e := hp1.symm.trans hpb1
        simp only [Except.ok.injEq, Prod.mk.injEq] at e
        exact e.1.1
      have hpbw : @piBinders RState T.I coreWalkFuel h.w h.σ = .ok ((bs', r'), h.σ) := by
        have := hp1; simp only [callEntry_rdi'] at this; rw [hrdi] at this; exact this
      have htopT : (g.top + BitVec.ofNat 64 (round8 (4 * bs'.length))).toNat =
          g.top.toNat + round8 (4 * bs'.length) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * bs'.length)) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hbs32 : bs'.length < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (piBinders_len _ hpbw) (by unfold coreWalkFuel; omega)
      have hrcx1' : s1.regs.rcx.toBitVec.toNat = bs'.length := by rw [hbb]; exact hrcx1
      have hS' : s.regs.r14.toBitVec = a.S := by rw [h14, hS]
      have hB' : s.regs.r15.toBitVec = a.B := by rw [h15, hB]
      simp only [Reg64s.get64, callEntry_r14', callEntry_r15', ConLecheX86.F2.Prove.F11.G0.Arena]
      rw [hlo2, hS', hB']
      xrun hk
      have hmemq : (a.a.ihs.filter (·.1 == g.i)).getD 0 default ∈ a.a.ihs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (List.mem_filter.mp (List.getElem_mem _)).1
      have hcls1 := (hq _ hmemq).2
      have hfi : a.a.fvs.getD g.i 0 = a.a.fvs[g.i]'hiF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF, Option.getD_some]
      have hocc' : @nestOcc RState T.I a.a.p.memberNames 0 0 h.w g.σ = .ok (true, h.σ) := by
        rw [← hoc]; exact hocc
      have hV1 : BitVec.setWidth 32 s.regs.r9.toBitVec + 1#32 =
          BitVec.ofNat 32 (((a.a.ihs.filter (·.1 == g.i)).getD 0 default).2 + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hV2 : BitVec.setWidth 32 s1.regs.rcx.toBitVec = BitVec.ofNat 32 bs'.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrcx1', BitVec.toNat_ofNat]
      have hK4 := round8_ge' (4 * nK T a)
      have hX : (nA T a + BitVec.ofNat 64 (4 * nK T a)).toNat = (nA T a).toNat + 4 * nK T a := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * nK T a) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      xcut (.loop ⟨g.i + 1, h.σ, h.x, h.φ,
        g.ks ++ [.recursive ((a.a.ihs.filter (·.1 == g.i)).getD 0 default).2 bs'.length],
        g.top + BitVec.ofNat 64 (round8 (4 * bs'.length))⟩)
      · refine loopRegs_next T hlr0 ⟨htsp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ hiF ?_ ?_ ?_ ?_ hrepH hgeoH hextH hφH hextH_pk hp3
          (by omega)
        · intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          exact ⟨hcls1, hbs32⟩
        · show (s.regs.rbx.toBitVec + 1#64).toNat = g.i + 1
          rw [BitVec.toNat_add, hbx, BitVec.toNat_ofNat]; omega
        · show s.regs.r12.toBitVec + 8#64 = _
          rw [h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · intro rest σ'' hr
          exact cf_rec (by rw [← hfi]; exact hfw) hocc' hr81 hpbw hr
      · simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [kinds_snoc, hksl, ← h12, kind_rec_lo hcls1 hbs32, kind_rec_hi hcls1 hbs32,
          show a.rt + BitVec.ofNat 64 (8 * (g.i + 1)) = s.regs.r12.toBitVec + 8#64 by
            rw [h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          show 8 * (nF T a - (g.i + 1)) = 8 * (nF T a - g.i) - 4 - 4 by omega,
          show (g.top + BitVec.ofNat 64 (round8 (4 * bs'.length))).toNat - (nA T a).toNat - 4 * nK T a =
            (g.top + BitVec.ofNat 64 (round8 (4 * bs'.length))).toNat -
              (nA T a + BitVec.ofNat 64 (4 * nK T a)).toNat by omega]
        rw [hV1, hV2, show g.top.toNat - (nA T a).toNat - 4 * nK T a =
          g.top.toNat - (nA T a + BitVec.ofNat 64 (4 * nK T a)).toNat by omega] at hm
        have hm2 := sat_swap hm (by xent)
          (tail_grow (X := nA T a + BitVec.ofNat 64 (4 * nK T a)) (top := g.top) (bs := bs') (by omega) (by omega))
        xsep hm2
      · show (nF T a - (g.i + 1)) * (nI T a + 5) + nI T a + 4 < (nF T a - g.i) * (nI T a + 5)
        have e : nF T a - g.i = (nF T a - (g.i + 1)) + 1 := by omega
        rw [e, Nat.succ_mul]; omega

end RegionsO

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf
