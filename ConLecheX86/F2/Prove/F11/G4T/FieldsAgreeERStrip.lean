import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeERun
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun
import ConLecheX86.Prove.F11.G4T.FieldsAgreeRStrip

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem fr_stripE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd nm : Nat) (hnd : nm + 112 ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hta : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at")) :
    StripRegionE T nd := by
  intro a R ra t vs g fv fty ct n
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, h14, h15, hdf, hkept⟩, hrbp, hr13, hrsi, hst, hfix, henv⟩ := hpre
  obtain ⟨hok, hi, hkind, hfv, hfty, hftyl⟩ := hst
  obtain ⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hil⟩ := hok
  have hneed := hfix.need
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hst8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) :=
    StackArea.guard (slack := 0) harea8 (by have := harea8.1; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by have := hfix.al; omega
  have hlo8 : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    have hs1 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [memRegion_split_below (n := 8) (by omega), hs1,
      show s.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 from rfl,
      show s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat = s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat from rfl]
  have hwf : g.σ.store.WF := hrep.1.wf2.toWF
  have hwfI2 : (@IndCtx.store RState T.I g.σ).WF2 := by rw [T.store_eq]; exact hrep.1.wf2
  have hwfI : (@IndCtx.store RState T.I g.σ).WF := by rw [T.store_eq]; exact hwf
  have hftyI : ((@IndCtx.store RState T.I g.σ).viewE? fty).isSome := by rw [T.store_eq]; exact hftyl
  have hsm := @G0.StripModel.stripPis_ok RState T.I g.σ hwfI n fty hftyI
  rw [T.store_eq] at hsm
  simp only [Frame, Copies, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← hrbx]
  xrun hk
  xcallHe hsp with (⟨g.σ, g.x.img, a.rb, g.rt, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero]
    rw [h15, hfix.B, h14, hfix.S, hlo8]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hwfI2, by rw [T.store_eq]; exact hrep.1.arena⟩, by rw [hrsi]; exact hftyI, hroom⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [h15, hfix.B]; exact RdOK.of_wr hka.1.2.1, by rw [h14, hfix.S]; exact hfix.racc.mono hrt hroom.le2⟩
  case hstk => exact hst8
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, emp_sepConj] at hres1 ⊢
    obtain ⟨r, hr, hrax, hrdx⟩ := hres1
    rw [hr13, hrsi, hsm] at hr
    have hre : r = G0.StripModel.stripP g.σ.store 7 n fty := by
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr; exact hr.1.symm
    subst hre
    refine wpS_ex2 (fun r' => ?_)
    refine wpS_pure_x (by xent) (fun hr' => ?_)
    rw [hr13, hrsi, hsm] at hr'
    have hre' : r' = G0.StripModel.stripP g.σ.store 7 n fty := by
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr'; exact hr'.1.symm
    subst hre'
    cases hsp' : G0.StripModel.stripP g.σ.store 7 n fty with
    | none =>
      have hrax0 : s1.regs.rax.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hrax, hsp']; rfl
      simp only [G0.StripOut]
      xrun hk
      xend
      exact faE_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
        (sat_end_any hm (by xent))
    | some p =>
      obtain ⟨tys, leaf⟩ := p
      have hrdx' : s1.regs.rdx.toBitVec = g.rt := hrdx (by rw [hsp']; rfl)
      obtain ⟨htyl, htysl⟩ := stripP_facts hwf n hftyl hsp'
      have hleafl : (g.σ.store.viewE? leaf).isSome := by
        have := G0.StripModel.stripP_body_view hwf n hftyl hsp'; exact this
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hleafl
      obtain ⟨-, -, hl1, -, hl32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvl
      have hrax' : s1.regs.rax.toBitVec = BitVec.ofNat 64 leaf := by
        apply BitVec.eq_of_toNat_eq; rw [hrax, hsp']; simp only [G0.bodyOr0, BitVec.toNat_ofNat]; omega
      have hraxnz : s1.regs.rax.toBitVec ≠ 0#64 := by
        rw [hrax']; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      have hn32 : n < 2 ^ 32 := by
        have := hfix.ok.kinds _ (List.mem_of_getElem? hkind); simpa using this.2
      have hct32 : ct + 1 < 2 ^ 32 := by
        have := hfix.ok.kinds _ (List.mem_of_getElem? hkind); simpa using this.1
      have hct : ct < a.a.ms.length := hfix.ok.range ct n (List.mem_of_getElem? hkind)
      simp only [G0.StripOut, G0.IbOut]
      refine wpS_pure_x (by xent) (fun hroom1 => ?_)
      rw [h14, hfix.S, h15, hfix.B]
      refine wpS_of_sat (φ := g.rt.toNat + round8 (4 * tys.length) < 2 ^ 64) (fun m hm => ?_) (fun hnw => ?_)
      · exact strip_nowrap (by omega) hroom.le2 (Satisfies.mono (by xent) hm)
      have hcwl : a.a.cw.length = 8 := hfix.ok.len
      have hrdcx : RdOK s.regs.rbx.toBitVec 64 := by rw [hrbx]; exact hfix.rdcx
      xrun hk
      have hr8 : round8 (4 * tys.length) < 2 ^ 64 := by unfold round8; omega
      have htop' : (g.rt + BitVec.ofNat 64 (round8 (4 * tys.length))).toNat = g.rt.toNat + round8 (4 * tys.length) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr8, Nat.mod_eq_of_lt hnw]
      refine wpS_intro_ex (X := fun _ : Unit => msRO (cxMS a.a.cw) a.a.ms) (φ := fun _ => True)
        (fun m hm => ⟨(), trivial, ?_⟩) (fun _ _ => ?_)
      · have := ms_copy (c := a.a) (Satisfies.mono (by xent) hm)
        exact Satisfies.mono (by xent) this
      faE_call hta with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb,
          g.rt + BitVec.ofNat 64 (round8 (4 * tys.length)), a.rl, ⟨cxMS a.a.cw, a.a.ms, ct⟩⟩ : IArgs T G4.P1.TmA)
          (frame := F2)
      case hmem =>
        delta IAt
        dsimp only
        simp only [G4.P1.tmajAtSig, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, ConLecheX86.F2.Prove.F11.G0.Arena]
        rw [hlo8]
        xent
      case h14 => first | exact hfix.S | (rw [h14]; exact hfix.S)
      case h15 => first | exact hfix.B | (rw [h15]; exact hfix.B)
      case hregs =>
        refine ⟨rfl, ?_, ?_, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.cw.getD 2 0#64 >>> 0))).toNat = a.a.ms.length
          have h1 := hfix.ok.ncls
          simp only [cxNCls, lo32, BitVec.toNat_setWidth, BitVec.ushiftRight_zero] at h1 ⊢
          omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = ct
          simp only [BitVec.toNat_setWidth]
          omega
        · exact fun M hM => tmLive_P1 ((CxLive.ext hext hfix.live).2.2.2.2 M hM)
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hfix.top
      case hlo => exact hfix.slack
      case hneed => show a.lo.toNat + (nm + 48) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom => exact hroom1.toIbRoomOK
      case hacc => exact hka
      case hracc => exact hfix.racc.mono (by rw [htop']; omega) hroom1.le2
      case hxacc => trivial
      case hxargs => trivial
      case harea => exact harea8
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any hm' (by xent))))
        · rw [F7.callEntry_r14] <;> first | exact h14 | rfl
        · rw [F7.callEntry_r15] <;> first | exact h15 | rfl
      case hret =>
        intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2
        delta IAt
        dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2 ⊢
        have hM : (@targetMajorAtF2 RState T.I a.a.ms ct) g.σ = .ok (a.a.ms[ct], g.σ) := by
          simp only [targetMajorAtF2, List.getElem?_eq_getElem hct]; rfl
        rw [hM] at hM2
        simp only [Except.ok.injEq, Prod.mk.injEq] at hM2
        obtain ⟨hv, hσ⟩ := hM2
        subst hv hσ
        simp only [G4.P1.tmajAtSig, hct, ↓reduceIte]
        refine wpS_pure_x (by xent) (fun hout => ?_)
        obtain ⟨hrax2, hrt2e⟩ := hout
        subst hrt2e
        refine wpS_intro_ex (X := fun tm => ((cxMS a.a.cw + BitVec.ofNat 64 (64 * ct)) ↦₆₄ᵣ* tm) ∗
            TmajROw (cxMS a.a.cw + BitVec.ofNat 64 (64 * ct)) a.a.ms[ct] tm)
          (φ := fun tm => TmOK a.a.ms[ct] tm ∧ RdOK (cxMS a.a.cw + BitVec.ofNat 64 (64 * ct)) 64)
          (fun m hm => ?_) (fun tm htm => ?_)
        · obtain ⟨tm, htm, h⟩ := tmaj_copy (c := a.a) hct (Satisfies.mono (by xent) hm)
          exact ⟨tm, htm, Satisfies.mono (by xent) h⟩
        obtain ⟨htmok, hrdtm⟩ := htm
        have hrax2' : s2.regs.rax.toBitVec = cxMS a.a.cw + BitVec.ofNat 64 (64 * ct) := hrax2
        clear hrax2
        xrun hk
        xcut (.spine vs g ⟨fv, fty, ct, n, tys, leaf, a.a.ms[ct], tm, x2, φ2,
          g.rt + BitVec.ofNat 64 (round8 (4 * tys.length))⟩ leaf)
        · refine ⟨⟨htsp, hrbx, hr12, rfl, rfl, ?_, hkept⟩, hrax2', hr13, ?_,
            ⟨⟨hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hil⟩, hi, hkind, hfv, hfty, by rw [hsm, hsp'],
              List.getElem?_eq_getElem hct, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo2, hka2, Nat.le_trans hφ2 hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk, htop', rfl,
              hroom2, htyl, htysl, hleafl, hl32, htmok, hrdtm, rfl, hleafl, Nat.le_refl _⟩, hfix, hx2.trans henv⟩
          · first | rfl | exact hdf
          · show s1.regs.rax.toBitVec.toNat = leaf
            rw [hrax', BitVec.toNat_ofNat]; omega
        · rw [hrdx', hrax'] at hm
          have hm1 := sat_drop (msRO (cxMS a.a.cw) a.a.ms) hm (by xent)
          simp only [Frame, Copies]
          rw [← hrbx]
          xsep hm1
        · show (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 32 + leaf < (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 33
          omega

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
