import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfAcc
import ConLecheX86.F2.Prove.F11.Iota.PartsOfNone
import ConLecheX86.F2.Prove.F11.Iota.PartsOfIdxExit198
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.Prove.F11.Iota.PartsOfIdx
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32)

/-! ## List facts of the in-place write -/

variable [XHost] (T : TierI)

theorem DoneAll_step {a : IArgs T PO} {fds : List Handle} {tt : Nat × Handle} {args : List Handle} {j : Nat}
    {outI : List Handle} {σk σ1 σ2 : RState} {v0 d e : Handle}
    (hd : DoneAll T a fds tt args j outI σk)
    (hv : (args.take a.a.nIdx).drop j = v0 :: (args.take a.a.nIdx).drop (j + 1))
    (hb : @exprDropVarsF2 RState T.I tt.1 v0 σk = .ok (d, σ1))
    (hc : @liftLooseBVarsFastF2 RState T.I coreWalkFuel (amtOf a) (nFOf a) d σ1 = .ok (e, σ2)) :
    DoneAll T a fds tt args (j + 1) (outI ++ [e]) σ2 := by
  intro r σ' h
  have h2 := hd (e :: r) σ' (by
    rw [hv, @liftIdxArgsF2.eq_2 RState T.I, RM.bind_ok hb, RM.bind_ok hc, RM.bind_ok h]
    rfl)
  simpa using h2

/-! ## The region of the index loop's head -/

set_option maxHeartbeats 1000000 in
theorem r_idx {k : Nat} (hk : XInfixAt PartsOfT.code k) (nd : Nat)
    (hdv : (dropVarsK T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars"))
    (hll : (liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose"))
    (a : IArgs T PO) (R : SepProp) (ra : Int64) (t : MachineData)
    (tys : List Handle) (inner : Handle) (fds : List Handle) (tt : Nat × Handle) (args : List Handle)
    (j : Nat) (outI : List Handle) (σk : RState) (xk : KImg T.V) (φk : Nat) :
    (cuts2 T nd a R ra t).Region ((iotaPartsOfC T nd).Outcome 0 a R ra t)
      (.idx tys inner fds tt args j outI σk xk φk) := by
  xenter hk
  obtain ⟨⟨hsp0, hdf, hkept, h14, h15, hal16, s0, hs0, hs014, hs015, hr12, hr13, hargs, hacc⟩, hstrip,
    hrbx, hrbp, hjle, houtl, hfdl, hdone, hlv, ⟨hrep, hgeo, hext, hφ, hext_pk, hka⟩, hroomok, hgeoI, htt,
    hfdsL, houtL⟩ := hpre
  obtain ⟨⟨hS0, hB0, ⟨-, hsi, hdx, -, -, hnF, -, -, -, -, -⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, -, harea0⟩ := id hacc
  rw [hs0] at hneed harea0
  have hgeoF : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat := by lia
  have hrdN : RdOK (P0 a + 24#64) 8 := (po_rec_acc24 T hra hgeoF).1
  have hrdI : RdOK (P0 a + 16#64) 8 := (po_rec_acc16 T hra hgeoF).1
  have hacell : ∀ i, i < args.length →
      RdOK (rtF a + BitVec.ofNat 64 (4 * i)) 4 ∧ WrOK (rtF a + BitVec.ofNat 64 (4 * i)) 4 :=
    po_idx_cell_acc T args hra hgeoI
  have hTlt := t.regs.rsp.toBitVec.isLt
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsnat : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have e : s.regs.rsp.toBitVec.toNat = (2 ^ 64 - 72 % 2 ^ 64 + t.regs.rsp.toBitVec.toNat) % 2 ^ 64 := by
      rw [hsp0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; all_goals lia
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := harea0.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14, ← hs014]; exact hS0
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15, ← hs015]; exact hB0
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hnd8 : a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hwf : σk.store.WF := hrep.1.wf
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea0.guard (by lia)
  rw [← hsp0] at hsr hsw
  have hrdN' : RdOK (s.regs.rbx.toBitVec + 24#64) 8 := by rw [hrbx]; exact hrdN
  have hrdI' : RdOK (s.regs.rbx.toBitVec + 16#64) 8 := by rw [hrbx]; exact hrdI
  rw [← hsp0]
  simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomIdx, RoomS]
  rw [← hrbx]
  have hcl1 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hcl2 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hcl3 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hcl4 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hcl1, hcl2, hcl3, hcl4]
  xrun hk stops ["ib_iota_parts_of__idxdone"]
  ·
    exact PO198.idx_exit T hk nd a R ra t s s0 tys inner fds tt args j outI σk xk φk hsp0 hdf hkept h14 h15
      hal16 hs0 hs014 hs015 hr12 hr13 hargs hacc hstrip hrbx hrbp hjle houtl hfdl hdone hlv hroomok hgeoI htt
      hrep hgeo hext hφ hext_pk hka (by assumption) hfdsL houtL
  ·
    clear hmem
    have hlt0 : s.regs.rbp.toBitVec.ult (BitVec.ofNat 64 (min args.length a.a.nIdx)) = true := by assumption
    have hlt : j < min args.length a.a.nIdx := by
      have h := BitVec.ult_iff_toNat_lt.mp hlt0
      rw [BitVec.toNat_ofNat] at h
      lia
    have hjl : j < args.length := by lia
    have hjn : j < a.a.nIdx := by lia
    have hv2 : args.drop j = args[j] :: args.drop (j + 1) := List.drop_eq_getElem_cons hjl
    have hjA : j < (args.take a.a.nIdx).length := by rw [List.length_take]; lia
    have hv1 : (args.take a.a.nIdx).drop j = args[j] :: (args.take a.a.nIdx).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjA]
      congr 1
      simp [List.getElem_take]
    have hvlive : LiveE σk.store args[j] := hlv _ (List.getElem_mem hjl)
    have hv32 : args[j] < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hvlive
    have hlen : (cells32 outI).length = j := by rw [ConLecheX86.Prove.F11.Iota.PartsOf.cells32_length, houtl]
    have hdr : cells32 (args.drop j) = BitVec.ofNat 32 args[j] :: cells32 (args.drop (j + 1)) := by
      rw [hv2]; rfl
    have hvslen : (cells32 outI ++ cells32 (args.drop j)).length = args.length := by
      rw [List.length_append, ConLecheX86.Prove.F11.Iota.PartsOf.cells32_length, ConLecheX86.Prove.F11.Iota.PartsOf.cells32_length, List.length_drop, houtl]; lia
    have hcomb : (IbList (rtF a) (cells32 outI) ∗
          (IbList (rtF a + BitVec.ofNat 64 (4 * j)) (cells32 (args.drop j)) ∗
            memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
              (round8 (4 * args.length) - 4 * args.length))) =
        (IbList (rtF a) (cells32 outI ++ cells32 (args.drop j)) ∗
          memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
            (round8 (4 * args.length) - 4 * args.length)) := by
      rw [ConLecheX86.Prove.F11.Iota.PartsOf.ib_append, hlen, sepConj_assoc]
    have hgetv : (cells32 outI ++ cells32 (args.drop j)).getD j 0#32 = BitVec.ofNat 32 args[j] := by
      have h := ConLecheX86.Prove.F11.Iota.PartsOf.getD_mid (cells32 outI) (BitVec.ofNat 32 args[j]) (cells32 (args.drop (j + 1)))
      rw [hlen] at h
      rw [hdr]
      exact h
    have hix : rtF a + s.regs.rbp.toBitVec * 4#64 = rtF a + BitVec.ofNat 64 (4 * j) := by
      rw [X86WP.Heap.WordList.ix4_addr0, hrbp]
    have hrdc : RdOK (rtF a + s.regs.rbp.toBitVec * 4#64) 4 := by rw [hix]; exact (hacell j hjl).1
    have hwrc : WrOK (rtF a + s.regs.rbp.toBitVec * 4#64) 4 := by rw [hix]; exact (hacell j hjl).2
    have hrdc' : RdOK (rtF a + BitVec.ofNat 64 (4 * j)) 4 := (hacell j hjl).1
    have hwrc' : WrOK (rtF a + BitVec.ofNat 64 (4 * j)) 4 := (hacell j hjl).2
    rw [hcomb]
    clear hcomb
    refine ConLecheX86.Prove.F11.Iota.PartsOf.wpS_rd32 (a := rtF a) (vs := cells32 outI ++ cells32 (args.drop j)) j (by xent)
      (by rw [hvslen]; exact hjl) hix fun hrdj => ?_
    xstep 1
    xstep 1
    rw [ConLecheX86.Prove.F11.Iota.PartsOf.knot_front]
    refine F2.Prove.F7.wpS_callK _ (F := ?FB1) (by exact X86WP.tgt_label) hdv
      (⟨a.S, a.B, a.fe, xk, σk, φk, false, a.lo, a.lim, (⟨tt.1, args[j]⟩ : DVA)⟩ : KArgs T.V DVA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨?_, ?_, hvlive⟩
      · show (BitVec.ofNat 64 tt.1).toNat = tt.1
        rw [BitVec.toNat_ofNat]; lia
      ·
        show (BitVec.setWidth 64 ((cells32 outI ++ cells32 (args.drop j)).getD j 0#32)).toNat = args[j]
        rw [hgetv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        first
          | lia
          | (rw [Nat.mod_eq_of_lt hv32]
             exact Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide)))
          | (simp only [Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
             done)
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s') hg' ?_ ?_ hkept ?_))
      · first | exact h14 | (rw [F7.callEntry_r14]; exact h14)
      · first | exact h15 | (rw [F7.callEntry_r15]; exact h15)
      · simp only [← sepConj_assoc] at hm'
        exact ConLecheX86.Prove.F11.Iota.PartsOf.po_any hm'
    case hret =>
      intro s1 d σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      have hd32 : d < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      have hrax1 : s1.regs.rax.toBitVec.toNat = d := hres1.1
      have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
      have hφ1' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
      xstep 1
      xstep 1
      xstep 1
      xcallK hll with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
        (⟨d, amtOf a, nFOf a⟩ : LLA)⟩ : KArgs T.V LLA) (frame := FB2)
      case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs =>
        refine ⟨?_, ?_, ?_, hres1.2⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = d
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax1, Nat.mod_eq_of_lt hd32]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))
        · show (BitVec.ofNat 64 (amtOf a)).toNat = amtOf a
          rw [BitVec.toNat_ofNat]
          have : amtOf a ≤ a.a.rP := Nat.sub_le _ _
          have := s0.regs.rsi.toBitVec.isLt
          lia
        · show (BitVec.ofNat 64 (nFOf a)).toNat = nFOf a
          rw [BitVec.toNat_ofNat]
          simp only [nFOf]
          lia
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1' hφt
      case htop => exact Nat.le_trans hφ1' hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T (st := s') hg' ?_ ?_ hkept ?_))
        · first | exact h14 | (rw [F7.callEntry_r14]; exact h14)
        · first | exact h15 | (rw [F7.callEntry_r15]; exact h15)
        · simp only [← sepConj_assoc] at hm'
          exact ConLecheX86.Prove.F11.Iota.PartsOf.po_any hm'
      case hret =>
        intro s2 e σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        have he32 : e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hres2.2
        have hrax2 : s2.regs.rax.toBitVec.toNat = e := hres2.1
        have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2
        have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1'
        have hext2' : σk.store.Ext σ2.store := Store.Ext.trans hext1 hext2
        have hext2'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hvlit : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 e := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax2]
        have hlen2 : (cells32 (outI ++ [e])).length = j + 1 := by
          rw [ConLecheX86.Prove.F11.Iota.PartsOf.cells32_length, List.length_append, houtl]
          rfl
        have hsetl : (cells32 outI ++ cells32 (args.drop j)).set j (BitVec.ofNat 32 e)
            = cells32 (outI ++ [e]) ++ cells32 (args.drop (j + 1)) := by
          have h := ConLecheX86.Prove.F11.Iota.PartsOf.cells_set (cells32 outI) (BitVec.ofNat 32 e) (BitVec.ofNat 32 args[j])
            (cells32 (args.drop (j + 1)))
          rw [hlen] at h
          rw [hdr, h, ConLecheX86.Prove.F11.Iota.PartsOf.cells32_append]
          rfl
        have hwsplit :
            (IbList (rtF a) (cells32 (outI ++ [e])) ∗
              (IbList (rtF a + BitVec.ofNat 64 (4 * (j + 1))) (cells32 (args.drop (j + 1))) ∗
                memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                  (round8 (4 * args.length) - 4 * args.length))) =
            (IbList (rtF a) ((cells32 outI ++ cells32 (args.drop j)).set j (BitVec.ofNat 32 e)) ∗
              memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
                (round8 (4 * args.length) - 4 * args.length)) := by
          rw [hsetl, ConLecheX86.Prove.F11.Iota.PartsOf.ib_append, hlen2, sepConj_assoc]
        have hbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = j + 1 := by
          have := s.regs.rbp.toBitVec.isLt
          have := s0.regs.rdx.toBitVec.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
        xstep 1
        refine ConLecheX86.Prove.F11.Iota.PartsOf.wpS_wr32 (a := rtF a) (vs := cells32 outI ++ cells32 (args.drop j)) j
          (BitVec.setWidth 32 s2.regs.rax.toBitVec) (by xent) (by rw [hvslen]; exact hjl) hix
          fun hwrj => ?_
        xstep 1
        xstep 1
        xstep 1
        xcut (.idx tys inner fds tt args (j + 1) (outI ++ [e]) σ2 x2 φ2)
        case pre =>
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, hal16, s0, hs0, hs014, hs015, ?_, ?_, hargs, hacc⟩,
            hstrip, ?_, ?_, by lia,
            ?_, hfdl, ?_, ?_, ⟨hrep2, ConLecheX86.F2.Prove.F7.KGeom.trans hgeo (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2), ?_, hφ2',
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2' hext_pk hext2'_pk, hka2⟩,
            hroomok, hgeoI, htt, ?_, ?_⟩
          · first | exact hsp0 | assumption
          · first | rfl | exact hdf | assumption
          · first | exact hkept | assumption
          · first | exact h14 | assumption
          · first | exact h15 | assumption
          · first | exact hr12 | assumption
          · first | exact hr13 | assumption
          · first | exact hrbx | assumption
          · rw [hbp1]
          · rw [List.length_append, houtl]
            rfl
          · exact DoneAll_step T hdone hv1 hM1 hM2
          · exact fun h hh => LiveE.ext hext2' (hlv h hh)
          · exact Store.Ext.trans hext hext2'
          · exact fun h hh => LiveE.ext hext2' (hfdsL h hh)
          · intro h hh
            rcases List.mem_append.mp hh with h1 | h1
            · exact LiveE.ext hext2' (houtL h h1)
            · rw [List.mem_singleton.mp h1]; exact hres2.2
        case mem =>
          simp only [ConLecheX86.Prove.F11.Iota.PartsOf.FrameP, RoomIdx, RoomS]
          rw [← hsp0, hcl1, hcl2, hcl3, hcl4, ← hrbx, hwsplit, ← hvlit]
          xsep hm
        case meas => lia

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
