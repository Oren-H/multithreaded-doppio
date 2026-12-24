import ConLecheX86.F2.Prove.F11.Iota.BlockReadsTop
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsRoom
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC ibKW IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads

/-- **`PALive` only grows with the store**: its three parts - `LiveE` of the constructor's type, the
decodability of its level parameters and `FireLive` of the rule - are each monotone under `Store.Ext`. -/
theorem PALive_ext {st st' : ConLecheX86.Model.Store} (hx : st.Ext st') {cij : CInfoH} {rl : RecRuleH}
    (h : PALive st cij rl) : PALive st' cij rl :=
  ⟨LiveE.ext hx h.1, fun n hn => ConLecheX86.Link.isSome_decodeN_ext hx (h.2.1 n hn),
    ConLecheX86.Prove.F7.FireLive.ext hx h.2.2⟩

theorem rd_low' [XHost] {Q F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : Q ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((ws.getD j 0#64).setWidth w.bits) := by
  subst haddr
  rw [ConLecheX86.Prove.Store.words_cell a ws j hj, SepProp.sepConj_assoc] at hq
  exact MemRd.of_pts64_low hq

theorem wpS_rdl' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (hq : P ⊢ (a ↦₆₄* ws) ∗ F) (j : Nat)
    (hj : j < ws.length) (w : Width) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((ws.getD j 0#64).setWidth w.bits) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k (rd_low' hq j hj w haddr)

/-- A pure factor of the memory assertion is a fact. -/
theorem sat_pureR [XHost] {Q F : SepProp} {m : Mem 64} {p : Prop} (hq : Q ⊢ ⌜p⌝ ∗ F) (hm : m ⊨ Q) : p := by
  obtain ⟨hp, hh, -⟩ := hm
  obtain ⟨-, -, -, -, ⟨-, hpp⟩, -⟩ := hq hp hh
  exact hpp

/-- The record words of the room are plain bytes again (`words_region` inside the assertion). -/
theorem sat_words_region [XHost] {Q F : SepProp} {m : Mem 64} {ad : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    (hq : Q ⊢ (ad ↦₆₄* ws) ∗ F) (hn : n = 8 * ws.length) (hb : 8 * ws.length ≤ 2 ^ 64) (hm : m ⊨ Q) :
    m ⊨ memRegion ad n ∗ F := by
  subst hn
  exact SepProp.Satisfies.mono
    (SepProp.entails_trans hq (SepProp.sepConj_mono_left (words_region _ _ hb))) hm

/-- A pure factor of the precondition is a fact of the continuation (`wpS` is `∀ m, M m → ...`). -/
theorem wpS_pureR [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : Prop} (hq : P ⊢ ⌜φ⌝ ∗ F)
    (kk : φ → X86WP.wpS p Q E s (SepProp.Satisfies P)) : X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  by_cases hφ : φ
  · exact kk hφ
  · intro m hm; exact absurd (sat_pureR hq hm) hφ

/-- A true pure factor on the right is dropped. -/
theorem sepConj_pure_eqR [XHost] {φ : Prop} (hφ : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_pure]
  ext hh
  exact ⟨fun x => x.1, fun x => ⟨x, hφ⟩⟩

/-- **The frame at the return**, from the loop's `rsp` `p` (the entry's `p + 56`), split in eight. -/
theorem frame7s' [XHost] {lo p : BitVec 64} (hh : lo.toNat + 56 ≤ (p + 56#64).toNat) :
    memRegion lo ((p + 56#64).toNat - lo.toNat) = memRegion (p + 48#64) 8 ∗ memRegion (p + 40#64) 8 ∗
      memRegion (p + 32#64) 8 ∗ memRegion (p + 24#64) 8 ∗ memRegion (p + 16#64) 8 ∗
      memRegion (p + 8#64) 8 ∗ memRegion p 8 ∗ memRegion lo (p.toNat - lo.toNat) := by
  rw [frame7 hh]
  have e1 : p + 56#64 - 8#64 = p + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : p + 56#64 - 16#64 = p + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : p + 56#64 - 24#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : p + 56#64 - 32#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : p + 56#64 - 40#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : p + 56#64 - 48#64 = p + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : p + 56#64 - 56#64 = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

variable (T : TierI) [XHost]

set_option maxHeartbeats 4000000 in
theorem r_rules {k : Nat} (hk : XInfixAt BlockReads.code k) (L : EnvLink T.V) (nd nd2 : Nat) (h2 : 80 + nd2 ≤ nd)
    (hrr : (ruleReadsC T L nd2).Meets 0 (Kraken.Labels.label! "ib_rule_reads")) (D : OD)
    (a : IArgs T BR) (R : SepProp) (ra : Int64) (t : MachineData) (h : H T) :
    (cuts2 T (crecV T L) nd D a R ra t).Region
      ((blockReadsC T (crecV T L) nd).Outcome 0 a R ra t) (.rules h) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hrbx, hrbp, hrep, hgeo, hxenv,
    hka, hext, hφ, hext_pk⟩, hjj, hcs, hr12, hr13, hile, hroom1, hrt1, hrrm, hmin, hus, hM⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi⟩, hrep0, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hrtlt := h.rt1.isLt
  have hD' := hD
  obtain ⟨hcells, hrob, hrrb, hob, hrbb, hlen, hent⟩ := hD'
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hstate : WrOK a.S 4096 := hka.1.1
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS']; exact hra.2.1
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
  have hr1392 : RdOK (s.regs.r14.toBitVec + 1392#64) 8 := by
    rw [hS']; exact RdOK.of_wr (hstate.sub 1392 8 (by decide))
  have hr1400 : RdOK (s.regs.r14.toBitVec + 1400#64) 8 := by
    rw [hS']; exact RdOK.of_wr (hstate.sub 1400 8 (by decide))
  have hcse : a.a.cs[h.jj]'hjj = .recInfo h.cv h.mI h.rP h.k h.rules := by
    rw [List.getElem?_eq_getElem hjj] at hcs; exact Option.some.inj hcs
  obtain ⟨hoff5, hcrec, hkind, hrecf⟩ := hent h.jj hjj
  rw [hcse] at hcrec hkind hrecf
  obtain ⟨hnr, hrule⟩ := hrecf h.cv h.mI h.rP h.k h.rules rfl
  have hle2 : h.rt1.toNat ≤ a.rl.toNat := hroom1.le2
  have hle1 : a.rt.toNat ≤ h.rt1.toNat := by lia
  have hr12' : s.regs.r12.toBitVec + 32#64 = D.rb + BitVec.ofNat 64 (8 * (D.off (a.a.j0 + h.jj) + 4)) := by
    rw [hr12, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hrd32 : RdOK (s.regs.r12.toBitVec + 32#64) 4 := by
    rw [hr12']
    exact RdOK.within hrrb (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia)
  simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, IbRoom]
  rw [hxenv, hcells, ← hS']
  refine wpS_rdl' (a := D.rb) (ws := D.rws) (by xent) (D.off (a.a.j0 + h.jj) + 4) (by lia) .W32
    (addr := s.regs.r12.toBitVec + 32#64) hr12' (fun hrd => ?_)
  xrun hk
  ·
    have hc : s.regs.r13.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64))) = true := by
      assumption
    simp only [BitVec.ult, decide_eq_true_eq] at hc
    have hnR : (BitVec.setWidth 64 (BitVec.setWidth 32
        (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64))).toNat = h.rules.length := by
      rw [← hnr]
      simp only [BitVec.toNat_setWidth]
      have := (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64).isLt
      lia
    have hi : h.i < h.rules.length := by lia
    have hrlen : h.rules.length < 2 ^ 32 := by
      rw [← hnr]; exact Nat.mod_lt _ (by decide)
    have hxa : RdOK a.rt (8 * h.ws.length) :=
      RdOK.within_wr hra.2.2.2 (by
        have e : a.rt - a.rt = 0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e]; simp only [BitVec.toNat_ofNat]; lia)
    refine wpS_callKW T (F := ?F1) (by xtgt) hrr
      (⟨a.S, a.B, a.fe, h.x, h.σ, h.φ, a.lo, a.lim, a.rb, h.rt1, a.rl,
        ⟨D.rb + BitVec.ofNat 64 (8 * D.off (a.a.j0 + h.jj)), D.rb, a.rt, h.ws, h.Rv.toNat, h.rr,
          .recInfo h.cv h.mI h.rP h.k h.rules, h.i, h.rules[h.i]⟩⟩ : IArgs T RR)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [IAt, ConLecheX86.F2.Prove.F7.KCells, IbRoom, sigRR]
      try dsimp only
      rw [hxenv, hcells, ← hS']
      xent
    case h14 => exact hS'
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨hr12, rfl, rfl, hr13, ?_, ?_⟩
      · revert hrrm hus
        cases h.rr with
        | none =>
          intro hrrm _
          show h.Rv.toNat = 0
          rw [hrrm.1]; rfl
        | some r =>
          intro hrrm hus
          exact ⟨fun hz => hrrm.1 (BitVec.eq_of_toNat_eq (by simpa using hz)), hrrm.2, hus r rfl⟩
      ·
        have hmm : h.rules[h.i] ∈ recRules (a.a.cs[h.jj]'hjj) := by
          rw [hcse]; exact List.getElem_mem hi
        obtain ⟨vv, hvv⟩ := hw.2.2.1 (a.a.cs[h.jj]'hjj) (List.getElem_mem hjj) h.rules[h.i] hmm
        exact ⟨vv, hext.node? hvv⟩
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd2 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1
    case hw =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hxenv]
        exact hrule h.i hi
      · show 0 < h.rt1.toNat
        exact Nat.lt_of_lt_of_le hw.2.1 hle1
      ·
        exact hmin
      ·
        show a.rt.toNat % 8 = 0
        exact hroom.al_top
      ·
        show a.rt.toNat + 8 * h.ws.length ≤ 2 ^ 64
        lia
      ·
        show RbSize T _
        exact hw.2.2.2.2.1
      ·
        show h.ws.length ≤ 2 ^ 32
        have hr2 := hroom1.le2
        exact RuleReadsRoom.ws_len_of_room hw.2.2.2.2.1 hroom.le1 (by lia)
      ·
        intro cij cc b hfc hc
        rw [ConLecheX86.F2.Prove.Env.findV_stable (L.ok _ _ _ _ hrep0.2.2.1) (L.ok _ _ _ _ hrep.2.2.1) _] at hfc
        refine PALive_ext hext (hw.2.2.2.2.2 (a.a.cs[h.jj]'hjj) (List.getElem_mem hjj) h.rules[h.i] ?_ cij cc
          hfc ⟨b, by rw [hxenv] at hc; exact hc⟩)
        rw [hcse]; exact List.getElem_mem hi
      ·
        have hty := hw.2.2.2.1 (a.a.cs[h.jj]'hjj) (List.getElem_mem hjj)
        rw [hcse] at hty
        exact LiveE.ext hext hty
    case hacc => exact hka
    case hracc => exact room_acc_mono hra hle1 hle2
    case hxacc => exact hxa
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
      have hv1' : s1.regs.rax.toBitVec.toNat = v.toNat := hv1
      have hM1' : @ruleReadsF2 RState T.I a.fe h.cv h.rr h.mI h.rP h.i h.rules[h.i] h.σ = .ok (v, σ1) := hM1
      simp only [IAt, sigRR, IbRoom]
      try dsimp only
      refine wpS_pureR (φ := rt1 = h.rt1) (by xent) (fun hrtEq => ?_)
      subst hrtEq
      rw [sepConj_pure_eqR (show h.rt1 = h.rt1 from rfl), ← hS']
      xrun hk
      ·
        have hne : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have hvt : v = true := by
          cases v
          · exfalso
            have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hv1']; rfl)
            rw [h0] at hne; cases hne
          · rfl
        subst hvt
        have hr13n : (s.regs.r13.toBitVec + 1#64).toNat = h.i + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        xcut (.rules ⟨h.jj, σ1, x1, φ1, h.rt1, h.Rv, h.rr, h.ws, h.i + 1, h.cv, h.mI, h.rP, h.k, h.rules⟩)
        case pre =>
          refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hrbx, hrbp, hrep1,
            igeom_trans T hgeo hgeo1, henv1.trans hxenv, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩,
            hjj, hcs, hr12, hr13n, by lia, hroom1, hrt1, hrrm, ?_, hus, ?_⟩
          · first | rfl | exact hdf | assumption
          ·
            intro r0 h0
            obtain ⟨hq, hd⟩ := hmin r0 h0
            exact ⟨hq, fun d hdm => LiveE.ext hext1 (hd d hdm)⟩
          · rw [hM, rules_step (I := T.I) hi _ hM1']
            first | rfl | simp
        case mem =>
          simp only [LoopMem, IbRoom]
          rw [← hS']
          xsep hm
        case meas =>
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
      ·
        have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        have hvf : v = false := by
          cases v
          · rfl
          · exfalso
            have h1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 1 := by
              rw [BitVec.toNat_setWidth, hv1']; rfl
            rw [hz] at h1; exact absurd h1 (by decide)
        subst hvf
        xend
        refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T false σ1 x1 φ1 a.rt ?_ (by first | rfl | exact hdf | assumption)
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨⟨?_, ?_, hrep1, igeom_trans T hgeo hgeo1, hka1, ConLecheX86.Model.Store.Ext.trans hext hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            Nat.le_refl _, hroom⟩, henv1.trans hxenv⟩ ?_
        · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hM, rules_step (I := T.I) hi _ hM1']
          first | rfl | simp
        · show s1.regs.rax.toBitVec.toNat = 0
          rw [hv1']; rfl
        · have hmw := sat_words_region (ws := h.ws) (n := h.rt1.toNat - a.rt.toNat)
            (by xent) (by lia) (by lia) hm
          simp only [sigBR, IbRoom, pure_true, emp_sepConj]
          rw [htsp, frame7s' (lo := a.lo) (p := s.regs.rsp.toBitVec) (by rw [← htsp]; lia),
            ← junk_join hle1 hle2, ← hS']
          xsep hmw
  ·
    have hc : s.regs.r13.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64))) = false := by
      assumption
    simp only [BitVec.ult, decide_eq_false_iff_not] at hc
    have hnR : (BitVec.setWidth 64 (BitVec.setWidth 32
        (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64))).toNat = h.rules.length := by
      rw [← hnr]
      simp only [BitVec.toNat_setWidth]
      have := (D.rws.getD (D.off (a.a.j0 + h.jj) + 4) 0#64).isLt
      lia
    have hieq : h.i = h.rules.length := by lia
    have hbx1 : (s.regs.rbx.toBitVec + 1#64).toNat = a.a.j0 + (h.jj + 1) := by
      have := s.regs.rbp.toBitVec.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    xcut (.loop ⟨h.jj + 1, h.σ, h.x, h.φ⟩)
    case pre =>
      refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hD, hbx1, hrbp, hrep, hgeo,
        hxenv, hka, hext, hφ, hext_pk⟩, by lia, ?_⟩
      rw [hM, rules_done (I := T.I) (Nat.le_of_eq hieq.symm)]
    case mem =>
      have hmw := sat_words_region (ws := h.ws) (n := h.rt1.toNat - a.rt.toNat)
        (by xent) (by lia) (by lia) hm
      simp only [LoopMem, ConLecheX86.F2.Prove.F7.KCells, IbRoom, pointsToWords64_nil, emp_sepConj]
      rw [hxenv, hcells, ← hS',
        ← junk_join hle1 hle2]
      xsep hmw
    case meas =>
      have := s.regs.rbp.toBitVec.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
