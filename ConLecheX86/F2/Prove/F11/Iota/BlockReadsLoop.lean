import ConLecheX86.F2.Prove.F11.Iota.BlockReadsTop
import ConLecheX86.F2.Prove.F11.Iota.RecOfMinors
import ConLecheX86.F2.Prove.F11.Iota.RecOfUs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads

/-! ## Helpers -/

theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 56`), split in eight. -/
theorem frame7s {lo p : BitVec 64} (h : lo.toNat + 56 ≤ (p + 56#64).toNat) :
    memRegion lo ((p + 56#64).toNat - lo.toNat) = memRegion (p + 48#64) 8 ∗ (memRegion (p + 40#64) 8 ∗
      (memRegion (p + 32#64) 8 ∗ (memRegion (p + 24#64) 8 ∗ (memRegion (p + 16#64) 8 ∗
        (memRegion (p + 8#64) 8 ∗ (memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : p + 56#64 - 8#64 = p + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 56#64 - 16#64 = p + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 56#64 - 24#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 56#64 - 32#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 56#64 - 40#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : p + 56#64 - 48#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : p + 56#64 - 56#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The high half of a 64-bit word, as the stepping tactic leaves it after `movl 12(..), %eax`
(a 32-bit load written to a 32-bit register, which zero-extends). -/
theorem hi32_toNat (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = w.toNat / 2 ^ 32 := by
  have h := w.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

theorem getD_drop (l : List (BitVec 64)) (n i : Nat) :
    (l.drop n).getD i 0#64 = l.getD (n + i) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (P x).Satisfies) : wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure factor of the memory assertion is a fact. -/
theorem sat_pure [XHost] {Q F : SepProp} {m : Mem 64} {p : Prop} (hq : Q ⊢ ⌜p⌝ ∗ F) (hm : m ⊨ Q) : p := by
  obtain ⟨hp, hh, -⟩ := hm
  obtain ⟨-, -, -, -, ⟨-, hpp⟩, -⟩ := hq hp hh
  exact hpp

/-- A pure factor of the precondition is a fact of the continuation. -/
theorem wpS_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : Prop} (hq : P ⊢ ⌜φ⌝ ∗ F)
    (kk : φ → X86WP.wpS p Q E s (SepProp.Satisfies P)) : X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  by_cases hφ : φ
  · exact kk hφ
  · intro m hm; exact absurd (sat_pure hq hm) hφ

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt BlockReads.code k) (L : EnvLink T.V) (nd nd1 : Nat) (h1 : 80 + nd1 ≤ nd)
    (hio : (iotaRecOfC T L nd1).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of")) (D : OD)
    (a : IArgs T BR) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T (crecV T L) nd D a R ra t).Region ((blockReadsC T (crecV T L) nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hrbx, hrbp, hrep, hgeo, hxenv,
    hka, hext, hφ, hext_pk⟩, hjj, hM⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi⟩, -, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hD' := hD
  obtain ⟨hcells, hrob, hrrb, hob, hrbb, hlen, hent⟩ := hD'
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hstate : WrOK a.S 4096 := hka.1.1
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS']; exact hra.2.1
  have hr1392 : RdOK (s.regs.r14.toBitVec + 1392#64) 8 := by
    rw [hS']; exact RdOK.of_wr (hstate.sub 1392 8 (by decide))
  have hr1400 : RdOK (s.regs.r14.toBitVec + 1400#64) 8 := by
    rw [hS']; exact RdOK.of_wr (hstate.sub 1400 8 (by decide))
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have e : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, IbRoom, pointsToWords64_nil, emp_sepConj]
  rw [hxenv, hcells, ← hS']
  xrun hk
  ·
    have hlt : s.regs.rbx.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
    have hjlt : g.jj < a.a.cs.length := by have h := ult_true hlt; lia
    obtain ⟨hoff5, hcrec, hkind, hrules⟩ := hent g.jj hjlt
    have hows : 2 * (a.a.j0 + a.a.cs.length) ≤ D.ows.length := hlen (by lia)
    have hn1 : 2 * (a.a.j0 + g.jj) + 1 < D.ows.length := by lia
    have hshl : s.regs.rbx.toBitVec <<< 4 = BitVec.ofNat 64 (8 * (2 * (a.a.j0 + g.jj))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hrbx]
      lia
    have hsow : (D.ob ↦₆₄* D.ows) =
        (D.ob ↦₆₄* D.ows.take (2 * (a.a.j0 + g.jj))) ∗
          ((D.ob + s.regs.rbx.toBitVec <<< 4) ↦₆₄* D.ows.drop (2 * (a.a.j0 + g.jj))) := by
      rw [hshl]
      conv => lhs; rw [← List.take_append_drop (2 * (a.a.j0 + g.jj)) D.ows]
      rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left (by lia)]
    have hdl : 1 < (List.drop (2 * (a.a.j0 + g.jj)) D.ows).length := by
      rw [List.length_drop]; lia
    have hrsub : RdOK (D.ob + s.regs.rbx.toBitVec <<< 4) 16 := by
      refine hrob.within ?_
      rw [hshl, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      lia
    rw [hsow]
    xstep 3
    have hoffv : (BitVec.setWidth 64 (BitVec.setWidth 32
        ((List.drop (2 * (a.a.j0 + g.jj)) D.ows).getD 1 0#64 >>> 32))).toNat
          = D.off (a.a.j0 + g.jj) := by
      rw [hi32_toNat, getD_drop]; rfl
    have hbnd : (BitVec.setWidth 64 (BitVec.setWidth 32
        ((List.drop (2 * (a.a.j0 + g.jj)) D.ows).getD 1 0#64 >>> 32))).toNat < D.rws.length := by
      rw [hoffv]; lia
    xrun hk
    ·
      have heq6 : (D.rws.getD (D.off (a.a.j0 + g.jj)) 0#64).setWidth 8 = 6#8 := by
        rw [← hoffv]; assumption
      have hr : isRec a.a.cs[g.jj] := by
        refine hkind.mp ?_
        have h := congrArg BitVec.toNat heq6
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
        lia
      obtain ⟨cvF2, mI, rP, kk, rulesF2, hcse⟩ :
          ∃ cvF2 mI rP k rulesF2, a.a.cs[g.jj] = CInfoH.recInfo cvF2 mI rP k rulesF2 := by
        generalize hgc : a.a.cs[g.jj] = ciF2 at hr ⊢
        cases ciF2 <;> first
          | exact ⟨_, _, _, _, _, rfl⟩
          | exact False.elim hr
      rw [hcse] at hcrec hrules
      obtain ⟨hnrules, hrule⟩ := hrules cvF2 mI rP kk rulesF2 rfl
      have hc12 : D.rb + BitVec.setWidth 64 (BitVec.setWidth 32
          ((List.drop (2 * (a.a.j0 + g.jj)) D.ows).getD 1 0#64 >>> 32)) * 8#64
            = D.rb + BitVec.ofNat 64 (8 * D.off (a.a.j0 + g.jj)) := by
        congr 1
        refine BitVec.eq_of_toNat_eq ?_
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoffv]
        lia
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have hb := harea.below (n := 64) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
      refine wpS_callKW T (F := ?F1) (by xtgt) hio
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
          ⟨D.rb + BitVec.ofNat 64 (8 * D.off (a.a.j0 + g.jj)), .recInfo cvF2 mI rP kk rulesF2⟩⟩ : IArgs T IR)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
        ?hret ?hend
      case hmem =>
        simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, IbRoom, sigIR]
        try dsimp only
        rw [hxenv, hcells, ← hS', hsow]
        xent
      case h14 => exact hS'
      case h15 => rw [h15]; exact hB
      case hregs => exact hc12
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (80 + nd1) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hw =>
        have hl0 := hw.2.2.2.1 (a.a.cs[g.jj]'hjlt) (List.getElem_mem hjlt)
        rw [hcse] at hl0
        exact ⟨by rw [hxenv]; exact hcrec, ⟨cvF2, mI, rP, kk, rulesF2, rfl⟩, hw.2.1, LiveE.ext hext hl0⟩
      case hacc => exact hka
      case hracc => exact hra
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s'' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s'') ?_ ?_ ?_ hkept ?_))
        · exact hg'
        · first | exact h14 | (rw [F7.callEntry_r14]; exact h14)
        · first | exact h15 | (rw [F7.callEntry_r15]; exact h15)
        · simp only [← sepConj_assoc] at hm'
          exact any_frame hm'
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hv1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1' hroom1' henv1
        have hM1' : @iotaRecOfF2 RState T.I cvF2 mI rP g.σ = .ok (v, σ1) := hM1
        have hv1' : (s1.regs.rax.toBitVec = 0#64 ↔ v = none) := hv1
        have hcs? : a.a.cs[g.jj]? = some (CInfoH.recInfo cvF2 mI rP kk rulesF2) := by
          rw [List.getElem?_eq_getElem hjlt, hcse]
        have hrlen : rulesF2.length < 2 ^ 32 := by
          rw [← hnrules]; exact Nat.mod_lt _ (by decide)
        have hMod : (@recsReadF2 RState T.I a.fe a.a.cs) a.σ =
            ((do if ← @rulesReadF2 RState T.I a.fe cvF2 v mI rP (rulesF2.drop 0) 0 then
                @recsReadF2 RState T.I a.fe (a.a.cs.drop (g.jj + 1)) else pure false) : AM RState Bool) σ1 := by
          rw [hM, List.drop_eq_getElem_cons hjlt, hcse]
          exact recsRead_rec (I := T.I) _ hM1'
        simp only [IAt, sigIR, IbRoom, emp_sepConj, X86WP.afterCall]
        try dsimp only
        cases v with
        | none =>
          dsimp only
          refine wpS_pure (φ := rt1 = a.rt) (by xent) (fun hrtEq => ?_)
          have hz : s1.regs.rax.toBitVec = 0#64 := hv1'.mpr rfl
          rw [pure_sepConj_of_true hrtEq]
          xrun hk
          xcut (.rules ⟨g.jj, σ1, x1, φ1, rt1, s1.regs.rax.toBitVec, none, [], 0, cvF2, mI, rP, kk, rulesF2⟩)
          case pre =>
            refine ⟨⟨htsp, h14, h15, ?_, ?_, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hrbx, hrbp, hrep1,
              igeom_trans T hgeo hgeo1, henv1.trans hxenv, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1,
              Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hjlt, hcs?, hc12, ?_, Nat.zero_le _, hroom1', ?_, ⟨hz, rfl⟩, nofun, nofun, hMod⟩
            · first | rfl | exact hdf | assumption
            · first | exact hkept | assumption
            · first | rfl | decide
            · rw [hrtEq]; simp
          case mem =>
            simp only [LoopMem, IbRoom, pointsToWords64_nil, emp_sepConj]
            first | xsep hm | (rw [← hS']; xsep hm)
          case meas => lia
        | some rr =>
          simp only [RoomWords, sepExists_sepConj_left, sepExists_sepConj_right]
          refine wpS_sepExists (fun ws => ?_)
          refine wpS_pure (φ := IotaRecIn a.rt ws s1.regs.rax.toBitVec.toNat rr) (by xent) (fun hin => ?_)
          refine wpS_pure (φ := rt1.toNat = a.rt.toNat + 8 * ws.length) (by xent) (fun hwl => ?_)
          have hnz : s1.regs.rax.toBitVec ≠ 0#64 := fun h0 => by
            have := hv1'.mp h0
            exact absurd this (by simp)
          rw [pure_sepConj_of_true hin, pure_sepConj_of_true hwl]
          xrun hk
          xcut (.rules ⟨g.jj, σ1, x1, φ1, rt1, s1.regs.rax.toBitVec, some rr, ws, 0, cvF2, mI, rP, kk, rulesF2⟩)
          case pre =>
            refine ⟨⟨htsp, h14, h15, ?_, ?_, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hrbx, hrbp, hrep1,
              igeom_trans T hgeo hgeo1, henv1.trans hxenv, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1,
              Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hjlt, hcs?, hc12, ?_, Nat.zero_le _, hroom1', hwl, ⟨hnz, hin⟩, ?_, ?_, hMod⟩
            · first | rfl | exact hdf | assumption
            · first | exact hkept | assumption
            · first | rfl | decide
            ·
              intro r0 h0
              obtain rfl := Option.some.inj h0
              have hl0 := hw.2.2.2.1 (a.a.cs[g.jj]'hjlt) (List.getElem_mem hjlt)
              rw [hcse] at hl0
              exact ConLecheX86.F2.Prove.F11.Iota.RecOfMinors.iotaRecOf_facts' (I := T.I) T.store_eq (fun s st => by rw [T.setStore_eq, T.store_eq])
                T.store_bumpGen hrep.1.wf (LiveE.ext hext hl0) hM1'
            ·
              intro r0 h0
              obtain rfl := Option.some.inj h0
              have hl0 := hw.2.2.2.1 (a.a.cs[g.jj]'hjlt) (List.getElem_mem hjlt)
              rw [hcse] at hl0
              exact ConLecheX86.F2.Prove.F11.Iota.RecOfUs.iotaRecOf_us_lt' (I := T.I) T.store_eq hrep.1.wf (LiveE.ext hext hl0) hM1'
          case mem =>
            simp only [LoopMem, IbRoom]
            first | xsep hm | (rw [← hS']; xsep hm)
          case meas => lia
    ·
      have hne : ((D.rws.getD (D.off (a.a.j0 + g.jj)) 0#64).setWidth 8 == 6#8) = false := by
        rw [← hoffv]; assumption
      have hnr : ¬ isRec a.a.cs[g.jj] := by
        intro hr
        have h6 : (D.rws.getD (D.off (a.a.j0 + g.jj)) 0#64).setWidth 8 = 6#8 := by
          refine BitVec.eq_of_toNat_eq ?_
          have h := hkind.mpr hr
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        rw [h6] at hne
        exact absurd hne (by decide)
      have hbx1 : (s.regs.rbx.toBitVec + 1#64).toNat = a.a.j0 + (g.jj + 1) := by
        have := s.regs.rbp.toBitVec.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      xcut (.loop ⟨g.jj + 1, g.σ, g.x, g.φ⟩)
      case pre =>
        refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hbx1, hrbp, hrep, hgeo,
          hxenv, hka, hext, hφ, hext_pk⟩, by lia, ?_⟩
        rw [hM, List.drop_eq_getElem_cons hjlt]
        exact recsRead_nonrec (I := T.I) _ g.σ hnr
      case mem =>
        simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, IbRoom, pointsToWords64_nil, emp_sepConj]
        rw [hxenv, hcells, ← hS', hsow]
        xsep hm
      case meas =>
        have := s.regs.rbp.toBitVec.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
  ·
    have hge : s.regs.rbx.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
    have hjeq : g.jj = a.a.cs.length := by have h := ult_false hge; lia
    have hres : (@recsReadF2 RState T.I a.fe a.a.cs) a.σ = .ok (true, g.σ) := by
      rw [hM, hjeq, List.drop_eq_nil_of_le (Nat.le_refl _)]
      exact recsRead_nil (I := T.I) a.fe g.σ
    xend
    refine ConLecheX86.F2.Prove.F11.ibKW.out_ret (T := T) (sig := sigBR nd) (m := fun x fe => @recsReadF2 RState T.I fe x.cs)
      true g.σ g.x g.φ a.rt ?_ hdf
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption) hkept
      ⟨⟨hres, rfl, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩, hxenv⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    dsimp only
    simp only [sigBR, ConLecheX86.F2.Prove.F7.KCells, IbRoom, emp_sepConj, pure_true_sepConj]
    rw [hxenv, hcells, ← hS', htsp,
      frame7s (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
    xsep hm

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
