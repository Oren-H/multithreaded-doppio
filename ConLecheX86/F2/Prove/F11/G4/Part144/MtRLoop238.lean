import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.G4.Part144.MtNone238
import ConLecheX86.F2.Prove.F11.G4.Part144.MtGiveBack238
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRConclB
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRLoopB
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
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
import ConLecheX86.Prove.F11.G4.Part144.MtRLoop
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)
set_option maxHeartbeats 4000000 in
/-- **The field loop's body**: one field, with the seven calls of a recursive one, back to the loop head at
`i + 1`, or out at `concl` when every field is done, or to `ret` on `ib_gen_ih_parts`'s `none`. -/
theorem r_loop_part238 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GH T) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hbx, h12, h13r, hbp, hile, hlrec, hihl, hfvsl, hwsl, htmat, hglive, h14s, h15s, hdf, hkept, hS, hB,
    ⟨s0, hs0, hargs, hacc⟩, halg, hopen, hdone, hrep, hgeo, hka, hext, hphi, hext_pk, hrtle, hroom,
    haddr⟩ := hpre
  rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
    sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun cw => ?_
  simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_pure fun hcct => ?_
  obtain ⟨hcok, hrd, hrdk⟩ := hcct
  rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩]
  match cw, hcok.len with
  | [w0, w1, w2], _ =>
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
    have hrdX : RdOK a.a.X 24 := hrd
    rw [← h12] at hrd
    rw [← h12, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
    have hn : (BitVec.extractLsb' 32 32 w0).toNat = a.a.x.nF := by
      first
      | exact hcok.nf
      | simpa [BitVec.extractLsb', hi32] using hcok.nf
    have hlt := (BitVec.extractLsb' 32 32 w0).isLt
    xrun hk
    case _ =>
      rename_i heq
      have hi : g.i = a.a.x.nF := by
        rw [← h13r, heq]
        simp only [BitVec.toNat_setWidth]
        lia
      xcut (Cut.concl g)
      · exact ⟨⟨htsp, hbx, h12, h13r, hbp, hile, hlrec, hihl, hfvsl, hwsl, htmat, hglive, h14s, h15s, hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, halg, hopen, hdone, hrep, hgeo, hka, hext, hphi, hext_pk, hrtle, hroom, haddr⟩, hi⟩
      ·
        rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
          sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
          sepExists_sepConj_right, ← h12]
        refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
        simp only [CctROw]
        rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
          pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
          ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
        exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
      · lia
    case _ =>
      rename_i hne _hsf _hzf _haf _hpf
      have hne' : s.regs.r13.toBitVec ≠ BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w0) := by
        simpa using hne
      have hiLt : g.i < a.a.x.nF := by
        rcases Nat.lt_or_ge g.i a.a.x.nF with h | h
        · exact h
        · exact absurd (BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_setWidth, h13r]; lia)) hne'
      have hkl : (a.a.x.kinds.map kindWord).length = a.a.x.nF := by
        rw [List.length_map]; exact hcok.nkinds
      have hdrop : (a.a.x.kinds.map kindWord).drop g.i
          = kindWord (a.a.x.kinds.getD g.i .ordinary) :: (a.a.x.kinds.map kindWord).drop (g.i + 1) := by
        have hj : g.i < (a.a.x.kinds.map kindWord).length := by lia
        rw [List.drop_eq_getElem_cons hj]
        congr 1
        rw [List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [← List.length_map (f := kindWord)]; lia)]
        rfl
      have hw2 : cctKinds [w0, w1, w2] = w2 := rfl
      have hrdk2 : RdOK w2 (8 * a.a.x.nF) := by
        have h := hrdk
        rw [hw2, hcok.nkinds] at h
        exact h
      have hkb : ∀ t n, a.a.x.kinds.getD g.i .ordinary = .recursive t n →
          t + 1 < 2 ^ 32 ∧ n < 2 ^ 32 := by
        intro t n hkk
        have hmem : a.a.x.kinds.getD g.i ClassField.ordinary ∈ a.a.x.kinds := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hcok.nkinds]; lia)]
          exact List.getElem_mem _
        have hb := hcok.kinds _ hmem
        rw [hkk] at hb
        exact hb
      have h8 : s.regs.r13.toBitVec * 8#64 = BitVec.ofNat 64 (8 * g.i) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h13r]
        lia
      have hrd8 : RdOK (w2 + s.regs.r13.toBitVec * 8#64) 8 := by
        refine hrdk2.within ?_
        rw [bv_add_sub_cancel_left, h8, BitVec.toNat_ofNat]
        lia
      have hfold : (w2 ↦₆₄ᵣ* (a.a.x.kinds.map kindWord))
          = ((w2 ↦₆₄ᵣ* List.take g.i (a.a.x.kinds.map kindWord)) ∗
              (((w2 + s.regs.r13.toBitVec * 8#64) ↦₃₂ᵣ
                  BitVec.extractLsb' 0 32 (kindWord (a.a.x.kinds.getD g.i .ordinary))) ∗
                ((w2 + s.regs.r13.toBitVec * 8#64 + 4#64) ↦₃₂ᵣ
                  BitVec.extractLsb' 32 32 (kindWord (a.a.x.kinds.getD g.i .ordinary)))) ∗
              ((w2 + s.regs.r13.toBitVec * 8#64 + 8#64) ↦₆₄ᵣ*
                List.drop (g.i + 1) (a.a.x.kinds.map kindWord))) := by
        rw [wordsRO_split w2 (a.a.x.kinds.map kindWord) g.i, List.length_take,
          Nat.min_eq_left (by lia), hdrop, pointsToWords64RO_cons,
          ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves (w2 + BitVec.ofNat 64 (8 * g.i)), ← h8]
      rw [hw2, hfold]
      xrun hk
      case _ =>
        rename_i _af hne
        obtain ⟨tt, tele, hkk⟩ : ∃ tt tele, a.a.x.kinds.getD g.i .ordinary = .recursive tt tele := by
          cases hk2 : a.a.x.kinds.getD g.i ClassField.ordinary with
          | ordinary =>
            refine absurd ?_ (by simpa using hne)
            exact BitVec.eq_of_toNat_eq ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_lo_toNat_eq_zero_iff hkb).mpr hk2)
          | recursive tt n => exact ⟨tt, n, rfl⟩
        have hbnd := hkb tt tele hkk
        obtain ⟨-, -, -, harea⟩ := id hacc
        obtain ⟨-, -, hsregs, -, hftop, hlim, hneed, -⟩ := id hargs
        have hd2 : a.a.d + 2 * a.a.x.nF < 2 ^ 64 := by
          have h := hsregs
          have h32 : a.a.d + 2 * a.a.x.nF < 2 ^ 32 := by
            first
            | exact h.2.2.2.2.1
            | (dsimp only [mtSig] at h; exact h.2.2.2.2.1)
            | (simp only [mtSig] at h; exact h.2.2.2.2.1)
          lia
        have hlle : g.l ≤ a.a.x.nF :=
          Nat.le_trans (hlrec ▸ ConLecheX86.Prove.F11.G4.Part144.MinorTy.recsUpto_length_le a.a.x g.i) hile
        rw [hs0] at harea hneed
        have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
        have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by lia)
        rw [hts] at hsr hsw
        have htspN : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
          rw [← hts, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := t.regs.rsp.toBitVec.isLt
          lia
        have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
        have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := s.regs.rsp.toBitVec.isLt
          lia
        unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots LoopSlots RoomRecs IbList
        rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cellsDown6]
        have h4 : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * g.i) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h13r]
          lia
        have hjw : g.i < (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws).length := by
          rw [List.length_map]; lia
        have hwsLo : a.rt.toNat ≤ g.wsA.toNat := by
          have h1 := rt_le_tmTop T htmat
          have h2 := haddr.fvs1
          have h3 := haddr.fvs2
          lia
        have hwsHi : g.wsA.toNat + 4 * g.ws.length ≤ a.rl.toNat := by
          have h1 := haddr.ws2
          have h2 := haddr.ihs2
          have h3 := hroom.le2
          lia
        have hwsp : (g.wsA + s.regs.r13.toBitVec * 4#64).toNat = g.wsA.toNat + 4 * g.i := by
          rw [h4, ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := a.rl.isLt; lia)]
        have hrdws : RdOK (g.wsA + s.regs.r13.toBitVec * 4#64) 4 :=
          room_rd T hacc (by lia) (by lia)
        rw [X86WP.Heap.WordList.words32_cell g.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws) g.i hjw, ← h4]
        xstep 11
        xcallI hih with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
            ⟨a.a.G, a.a.g, a.a.q, tt, tele, g.ws.getD g.i 0, a.a.d + a.a.x.nF + g.l⟩⟩ :
          IArgs T P2.IhA) (frame := F1)
        case hmem => delta IAt P2.ihSig; dsimp only; xent
        case h14 => rw [h14s]; exact hS
        case h15 => rw [h15s]; exact hB
        case hrep => exact hrep
        case hroom => exact hroom
        case hacc => exact hka
        case hxacc => trivial
        case hdf => exact hdf
        case htop => exact Nat.le_trans hphi hftop
        case hlo => exact hlim
        case hracc => exact hacc.2.1.mono hrtle hroom.le2
        case hneed =>
          simp only [show (P2.ihSig nd).need = nd + 64 from rfl, hsub8]
          lia
        case hal => exact halS
        case harea =>
          have h144 := harea.below (n := 144) (by lia)
          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
            rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
        case hregs =>
          delta P2.ihSig
          dsimp only
          rw [hkk]
          have hmemws : g.ws.getD g.i 0 ∈ g.ws := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
            exact List.getElem_mem _
          have hlw : LiveE g.σ.store (g.ws.getD g.i 0) := hglive.2.2.1 _ hmemws
          have hlt32 : g.ws.getD g.i 0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlw
          have hlt32' : (g.ws.getD g.i 0 : Nat) < 4294967296 :=
            Nat.lt_of_lt_of_le hlt32 (by decide)
          have hmap : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws).getD g.i 0#32 = BitVec.ofNat 32 (g.ws.getD g.i 0) := by
            simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (show g.i < g.ws.length by lia), Option.map_some,
              Option.getD_some]
          refine ⟨hbx, ?_, ?_, ?_, ?_, ?_⟩
          ·
            show (BitVec.setWidth 64
              (BitVec.extractLsb' 0 32 (kindWord (ClassField.recursive tt tele)) - 1#32)).toNat = tt
            rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
              ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_lo_recursive hbnd.1 hbnd.2]
            lia
          ·
            show (BitVec.setWidth 64
              (BitVec.extractLsb' 32 32 (kindWord (ClassField.recursive tt tele)))).toNat = tele
            rw [BitVec.toNat_setWidth, ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_hi_recursive hbnd.1 hbnd.2]
            lia
          ·
            show (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws).getD g.i 0#32)).toNat = g.ws.getD g.i 0
            rw [hmap, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
              Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide))]
          ·
            show (s.regs.rbp.toBitVec + (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w0)
              + BitVec.ofNat 64 a.a.d)).toNat = a.a.d + a.a.x.nF + g.l
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hn,
              hbp]
            lia
          ·
            exact hlw
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14s
          · rw [F7.callEntry_r15]; exact h15s
          · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
        case hret =>
          intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          delta IAt
          dsimp only
          cases v2 with
          | none =>
            have hz : (afterCall _ s2).regs.rax.toBitVec.toNat = 0 := hres2
            have hz0 : s2.regs.rax.toBitVec = (0#64 : BitVec 64) :=
              BitVec.eq_of_toNat_eq hz
            letI : IndCtx RState := T.I
            obtain ⟨σa, σb, hop1, hop2, hop3⟩ := id hopen
            have hwrun : (@exprGetDF2 RState T.I g.ws g.i).run g.σ
                = .ok (g.ws.getD g.i 0, g.σ) :=
              @Mt.exprGetD_run RState T.I g.ws g.i (by rw [hwsl]; exact hiLt) g.σ
            have hent : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf a.a.x)[g.l]? = some (g.i, tt, tele) := by
              rw [hlrec]
              exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.recsOf_getElem_of_recursive hiLt hkk
            have hstop := Mt.IDone.stop hent hdone hwrun hM2
            have hmodel := Mt.minorTy_none_of hop1 hop2 hop3 hstop
            xstep 2
            all_goals try (rename_i af hne
                           exact absurd hz0 (by
                             first
                             | exact hne
                             | simpa using hne
                             | (simp only [beq_eq_false_iff_ne, bne_iff_ne, ne_eq,
                                 Bool.not_eq_true] at hne; exact hne)))
            xrun hk
            xcut (Cut.ret { g with σ := σ2, x := x2, φ := φ2, rt := rt2 } none)
            · exact ⟨htsp.symm, h14s, h15s, rfl, hkept, ⟨s0, hs0, hargs, hacc⟩, rfl, hmodel,
                hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo2, hka2, hext.trans hext2,
                Nat.le_trans hφ2 hphi, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk,
                Nat.le_trans hrtle hrt2, hroom2⟩
            ·
              rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
                sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
                sepExists_sepConj_right, ← h12]
              refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
              simp only [CctROw]
              rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
                pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
                ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves, hw2, hfold, ← ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join hrtle hrt2]
              have e16 : s.regs.r12.toBitVec + 8#64 + 8#64 = s.regs.r12.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              rw [e16]
              refine Satisfies.mono ?_ hm
              delta P2.ihSig ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots
              dsimp only
              refine part238_none_mem ?_
              have hlnF : 4 * g.l ≤ 4 * a.a.x.nF := by
                have h1 : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto a.a.x g.i).length ≤ g.i := by
                  first
                  | simpa [ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto] using List.length_filterMap_le (l := List.range g.i)
                  | simpa [ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto, List.length_range] using
                      List.length_filterMap_le (l := List.range g.i)
                  | (unfold ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto
                     exact Nat.le_trans (List.length_filterMap_le _ _) (by simp))
                lia
              rw [h4, ← X86WP.Heap.WordList.words32_cell g.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws) g.i hjw]
              first
              | exact sepConj_mono (roomRecs_memRegion T htmat haddr hihl hlnF hroom.le2)
                  (Entails.refl _)
              | exact Entails.trans
                  (sepConj_mono (roomRecs_memRegion T htmat haddr hihl hlnF hroom.le2)
                    (Entails.refl _))
                  (span_join' hrtle hrt2)
            · lia
          | some pr =>
            obtain ⟨xs, idx⟩ := pr
            obtain ⟨hxsLive, hidxLive⟩ := id hres2
            delta P2.ihSig
            dsimp only
            refine part238_wpS_sat_pure (by
              conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
              exact Entails.refl _) (fun hxsn => ?_)
            simp only [P2.IhpOwn, sepExists_sepConj, sepConj_sepExists]
            refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun iw => ?_
            refine part238_wpS_sat_pure (by
              conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
              exact Entails.refl _) (fun hihp => ?_)
            obtain ⟨hok, hrdihp, hinr, hinxs, hinidx⟩ := id hihp
            simp only [P2.RoomHas, sepExists_sepConj, sepConj_sepExists]
            refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun J => ?_
            refine part238_wpS_sat_pure (by
              conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
              exact Entails.refl _) (fun hJ => ?_)
            match iw, hok.len with
            | [i0, i1, i2], _ =>
              simp only [P2.IhpAt, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
              rw [memRegion_eight (s.regs.rsp.toBitVec + 56#64)]
              simp only [sepExists_sepConj, sepConj_sepExists]
              refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun u56 => ?_
              have hjf : g.i < (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).length := by
                rw [List.length_map]; lia
              have hfvLo : a.rt.toNat ≤ g.fvsA.toNat := by
                have h1 := rt_le_tmTop T htmat
                have h2 := haddr.fvs1
                lia
              have hfvHi : g.fvsA.toNat + 4 * g.fvs.length ≤ a.rl.toNat := by
                have h1 := haddr.fvs2
                have h2 := haddr.ws2
                have h3 := haddr.ihs2
                have h5 := hroom.le2
                lia
              have hfvp : (g.fvsA + s.regs.r13.toBitVec * 4#64).toNat = g.fvsA.toNat + 4 * g.i := by
                rw [h4, ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := a.rl.isLt; lia)]
              have hrdfv : RdOK (g.fvsA + s.regs.r13.toBitVec * 4#64) 4 :=
                room_rd T hacc (by lia) (by lia)
              have hrt4 : 4 ≤ g.rt.toNat := by
                have h3 := haddr.ihs2
                lia
              have hrax4 : 4 ≤ s2.regs.rax.toBitVec.toNat := Nat.le_trans hrt4 hinr.1
              have hrdi : RdOK s2.regs.rax.toBitVec 24 := hrdihp
              rw [X86WP.Heap.WordList.words32_cell g.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs) g.i hjf, ← h4]
              xstep 9
              all_goals try (rename_i hzz
                             rw [hzz] at hrax4
                             simp at hrax4)
              have hmemfv : g.fvs.getD g.i 0 ∈ g.fvs := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
                exact List.getElem_mem _
              have hlf : LiveE g.σ.store (g.fvs.getD g.i 0) := hglive.2.1 _ hmemfv
              have hlf32 : g.fvs.getD g.i 0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlf
              have hmapf : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD g.i 0#32 = BitVec.ofNat 32 (g.fvs.getD g.i 0) := by
                simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (show g.i < g.fvs.length by lia), Option.map_some,
                  Option.getD_some]
              have hrdxs : RdOK (ihpXs [i0, i1, i2]) (4 * xs.length) := by
                refine room_rd T hacc ?_ ?_
                · have h1 := hinxs.1; lia
                · have h2 := hinxs.2; have h3 := hroom2.le2; lia
              refine ConclB.cb_wpS_callK_lend T (F := ?F2) (by xtgt) han
                (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
                    ⟨g.fvs.getD g.i 0, ihpXs [i0, i1, i2], 0, xs⟩⟩ : KArgs T.V AnA)
                (P1.HsOut (ihpXs [i0, i1, i2]) xs) _ SepProp.emp
                (part238_lends_hsOut (ihpXs [i0, i1, i2]) xs)
                ?hx2 ?hdup2 ?hmem2 ?h14b ?h15b ?hregs2 ?hrepb ?hn2 ?htop2 ?hlo2 ?hneed2 ?hacc2 ?hxacc2
                ?harea2 ?hal2 ?hdf2 ?hret2 ?hend2
              case hx2 =>
                dsimp only
                rw [ConclB.cb_base_zero, sepConj_emp]
                exact Entails.refl _
              case hdup2 => rw [emp_sepConj]; exact Entails.refl _
              case hmem2 =>
                first
                | (simp only [KAt, sepConj_emp]; xent)
                | (simp only [KAt]; xent)
              case h14b => rw [h14s]; exact hS
              case h15b => rw [h15s]; exact hB
              case hrepb => exact hrep2
              case hn2 => exact Nat.le_trans hφ2 (Nat.le_trans hphi hftop)
              case htop2 => exact Nat.le_trans hφ2 (Nat.le_trans hphi hftop)
              case hlo2 => exact hlim
              case hneed2 =>
                show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
                lia
              case hacc2 => exact hka2
              case hxacc2 => trivial
              case harea2 =>
                have h144 := harea.below (n := 144) (by lia)
                rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
                  rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
              case hal2 => exact halS
              case hdf2 => first | rfl | exact hdf
              case hregs2 =>
                dsimp only
                rw [hkk]
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                ·
                  show (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD g.i 0#32)).toNat = g.fvs.getD g.i 0
                  rw [hmapf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlf32,
                    Nat.mod_eq_of_lt (Nat.lt_trans hlf32 (by decide))]
                ·
                  first
                  | rfl
                  | simp only [ihpXs, List.getD_cons_zero]
                ·
                  first
                  | rfl
                  | simp
                  | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                ·
                  rw [ConclB.cb_callEntry_rcx, ConclB.cb_callEntry_rdx]
                  show xs.length = (BitVec.setWidth 64
                      (BitVec.extractLsb' 32 32 (kindWord (ClassField.recursive tt tele)))).toNat
                    - (0#64 : BitVec 64).toNat
                  have hz0' : (0#64 : BitVec 64).toNat = 0 := by simp
                  rw [hz0', hxsn, BitVec.toNat_setWidth, ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_hi_recursive hbnd.1 hbnd.2]
                  lia
                · exact LiveE.ext hext2 hlf
                · exact hxsLive
              case hend2 =>
                intro ra' a' s' hg hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; exact h14s
                · rw [F7.callEntry_r15]; exact h15s
                · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
              case hret2 =>
                intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
                obtain ⟨hrax3, hlive3⟩ := hres3
                delta KAt
                dsimp only
                simp only [afterCall]
                rw [memRegion_eight (s.regs.rsp.toBitVec + 72#64),
                  memRegion_eight (s.regs.rsp.toBitVec + 80#64)]
                simp only [sepExists_sepConj, sepConj_sepExists]
                refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun w72 => ?_
                refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun w80 => ?_
                refine wpS_mov (OpRdM.of_rm RdM.reg32) (WrM.mem AddrEq.base_disp
                  (MemWr.of_pts64_in (a := s.regs.rsp.toBitVec + 72#64) (off := 0) (w := .W32) (by xent)
                    (congrArg BitVec.toNat (BitVec.sub_self (s.regs.rsp.toBitVec + 72#64))) (by decide))
                  (hsw.sub 72 4 (by decide))) ?_
                xstep 2
                have hrt2a : a.rt.toNat ≤ rt2.toNat := Nat.le_trans hrtle hrt2
                xcallI hmv with (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt2, a.rl,
                    ⟨a.a.G, a.a.g, a.a.q, tt⟩⟩ : IArgs T P1.GA) (frame := F3)
                case hmem => delta IAt P1.motVarSig; dsimp only; xent
                case h14 => rw [h14s]; exact hS
                case h15 => rw [h15s]; exact hB
                case hrep => exact hrep3
                case hroom => exact hroom2
                case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka2 hgeo3
                case hxacc => trivial
                case hdf => first | rfl | exact hdf
                case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hphi hftop))
                case hlo => exact hlim
                case hracc => exact hacc.2.1.mono hrt2a hroom2.le2
                case hneed =>
                  simp only [show (P1.motVarSig nd).need = nd + 16 from rfl, hsub8]
                  lia
                case hal => exact halS
                case harea =>
                  have h144 := harea.below (n := 144) (by lia)
                  rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
                    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
                case hregs =>
                  delta P1.motVarSig
                  dsimp only
                  rw [hkk]
                  refine ⟨?_, ?_⟩
                  · show s.regs.rbx.toBitVec = a.a.G
                    exact hbx
                  ·
                    show (BitVec.setWidth 64
                      (BitVec.extractLsb' 0 32 (kindWord (ClassField.recursive tt tele)) - 1#32)).toNat = tt
                    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
                      ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_lo_recursive hbnd.1 hbnd.2]
                    lia
                case hend =>
                  intro ra' a' s' hg hm'
                  refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                  · rw [F7.callEntry_r14]; exact h14s
                  · rw [F7.callEntry_r15]; exact h15s
                  · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
                case hret =>
                  intro s4 v4 σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
                  dsimp only at hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
                  delta IAt P1.motVarSig
                  dsimp only
                  obtain ⟨hraxv4, hlv4⟩ := hres4
                  have hv432 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlv4
                  have hraxv4' : s4.regs.rax.toBitVec.toNat = v4 := hraxv4
                  have hd4 : (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v4 := by
                    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxv4',
                      Nat.mod_eq_of_lt hv432, Nat.mod_eq_of_lt (Nat.lt_trans hv432 (by decide))]
                  have hrdidx : RdOK (ihpIdx [i0, i1, i2]) (4 * idx.length) := by
                    refine room_rd T hacc ?_ ?_
                    · have h1 := hinidx.1; lia
                    · have h2 := hinidx.2; have h3 := hroom2.le2; lia
                  xstep 5
                  refine ConclB.cb_wpS_callK_lend T (F := ?F4) (by xtgt) han
                    (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim,
                        ⟨v4, ihpIdx [i0, i1, i2], 0, idx⟩⟩ : KArgs T.V AnA)
                    (P1.HsOut (ihpIdx [i0, i1, i2]) idx) _ SepProp.emp
                    (part238_lends_hsOut (ihpIdx [i0, i1, i2]) idx)
                    ?hx4 ?hdup4 ?hmem4 ?h14d ?h15d ?hregs4 ?hrepd ?hn4 ?htop4 ?hlo4 ?hneed4 ?hacc4
                    ?hxacc4 ?harea4 ?hal4 ?hdf4 ?hret4 ?hend4
                  case hx4 =>
                    dsimp only
                    rw [ConclB.cb_base_zero, sepConj_emp]
                    exact Entails.refl _
                  case hdup4 => rw [emp_sepConj]; exact Entails.refl _
                  case hmem4 =>
                    first
                    | (simp only [KAt, sepConj_emp]; xent)
                    | (simp only [KAt]; xent)
                  case h14d => rw [h14s]; exact hS
                  case h15d => rw [h15s]; exact hB
                  case hrepd => exact hrep4
                  case hn4 =>
                    exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hphi hftop)))
                  case htop4 =>
                    exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hphi hftop)))
                  case hlo4 => exact hlim
                  case hneed4 =>
                    show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
                    lia
                  case hacc4 => exact hka4
                  case hxacc4 => trivial
                  case harea4 =>
                    have h144 := harea.below (n := 144) (by lia)
                    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
                      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
                  case hal4 => exact halS
                  case hdf4 => first | rfl | exact hdf
                  case hregs4 =>
                    dsimp only
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                    ·
                      first
                      | exact hd4
                      | (rw [ConclB.cb_callEntry_rdi]; exact hd4)
                    ·
                      first
                      | rfl
                      | simp only [ihpIdx, List.getD_cons_succ, List.getD_cons_zero]
                    · first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                    ·
                      first
                      | (rw [ConclB.cb_callEntry_rcx, ConclB.cb_callEntry_rdx]
                         show idx.length = i2.toNat - (0#64 : BitVec 64).toNat
                         have hz2 : (0#64 : BitVec 64).toNat = 0 := by simp
                         rw [hz2, ← hok.nidx]
                         first | rfl | simp)
                    · exact hlv4
                    · exact fun c hc => LiveE.ext (hext3.trans hext4) (hidxLive c hc)
                  case hend4 =>
                    intro ra' a' s' hg hm'
                    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                    · rw [F7.callEntry_r14]; exact h14s
                    · rw [F7.callEntry_r15]; exact h15s
                    · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
                  case hret4 =>
                    intro s5 v5 σ5 x5 φ5 hM5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                    obtain ⟨hraxv5, hlv5⟩ := hres5
                    have hraxv5' : s5.regs.rax.toBitVec.toNat = v5 := hraxv5
                    have hv532 : v5 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep5.1.wf2 hlv5
                    have hrax3' : s3.regs.rax.toBitVec.toNat = v3 := hrax3
                    have hv332 : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlive3
                    delta KAt
                    dsimp only
                    xstep 2
                    have hput : BitVec.setWidth 32 (putW w80 0 Width.W32
                        (BitVec.setWidth 32 s3.regs.rax.toBitVec))
                        = BitVec.setWidth 32 s3.regs.rax.toBitVec := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_setWidth, X86WP.Heap.toNat_putW _ _ _ _ (by decide)]
                      have h1 := (BitVec.setWidth 32 s3.regs.rax.toBitVec).isLt
                      simp
                      lia
                    refine ConclB.cb_wpS_callK_lend T (F := ?F5) (by xtgt) hap
                      (⟨a.S, a.B, a.fe, x5, σ5, φ5, false, a.lo, a.lim, ⟨v5, v3⟩⟩ :
                        KArgs T.V ConLecheX86.Prove.F7.HH)
                      SepProp.emp _ SepProp.emp Lends.emp
                      ?hx5 ?hdup5 ?hmem5 ?h14e ?h15e ?hregs5 ?hrep5 ?hn5 ?htop5 ?hlo5 ?hneed5 ?hacc5
                      ?hxacc5 ?harea5 ?hal5 ?hdf5 ?hret5 ?hend5
                    case hx5 => rw [emp_sepConj]; exact Entails.refl _
                    case hdup5 => rw [emp_sepConj]; exact Entails.refl _
                    case hmem5 =>
                      first
                      | (simp only [KAt, sepConj_emp]; xent)
                      | (simp only [KAt]; xent)
                    case h14e => rw [h14s]; exact hS
                    case h15e => rw [h15s]; exact hB
                    case hrep5 => exact hrep5
                    case hn5 =>
                      exact Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3
                        (Nat.le_trans hφ2 (Nat.le_trans hphi hftop))))
                    case htop5 =>
                      exact Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3
                        (Nat.le_trans hφ2 (Nat.le_trans hphi hftop))))
                    case hlo5 => exact hlim
                    case hneed5 =>
                      show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
                      lia
                    case hacc5 => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka4 hgeo5
                    case hxacc5 => trivial
                    case harea5 =>
                      have h144 := harea.below (n := 144) (by lia)
                      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
                        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
                    case hal5 => exact halS
                    case hdf5 => first | rfl | exact hdf
                    case hregs5 =>
                      dsimp only
                      refine ⟨?_, ?_, hlv5, LiveE.ext (hext4.trans hext5) hlive3⟩
                      ·
                        show (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)).toNat = v5
                        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxv5',
                          Nat.mod_eq_of_lt hv532, Nat.mod_eq_of_lt (Nat.lt_trans hv532 (by decide))]
                      ·
                        show (BitVec.setWidth 64 (BitVec.setWidth 32 (putW w80 0 Width.W32
                          (BitVec.setWidth 32 s3.regs.rax.toBitVec)))).toNat = v3
                        rw [hput, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax3',
                          Nat.mod_eq_of_lt hv332, Nat.mod_eq_of_lt (Nat.lt_trans hv332 (by decide))]
                    case hend5 =>
                      intro ra' a' s' hg hm'
                      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                      · rw [F7.callEntry_r14]; exact h14s
                      · rw [F7.callEntry_r15]; exact h15s
                      · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
                    case hret5 =>
                      intro s6 body σ6 x6 φ6 hM6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                      obtain ⟨hraxb, hlb⟩ := hres6
                      delta KAt
                      dsimp only
                      refine wpS_mov (OpRdM.of_rm RdM.reg32) (WrM.mem AddrEq.base_disp
                        (MemWr.of_pts64_in (a := s.regs.rsp.toBitVec + 80#64) (off := 0) (w := .W32) (by xent)
                          (congrArg BitVec.toNat (BitVec.sub_self (s.regs.rsp.toBitVec + 80#64))) (by decide))
                        (hsw.sub 80 4 (by decide))) ?_
                      xstep 3
                      refine wpS_callI_lend T (F := ?F6) LoopB.lb_bindSig_out_noRO (by xtgt) hbd
                        (⟨a.S, a.B, a.fe, x6, σ6, φ6, a.lo, a.lim, a.rb, rt4, a.rl,
                            ⟨ihpXs [i0, i1, i2], xs⟩⟩ : IArgs T P1.BindA)
                        (P1.HsOut (ihpXs [i0, i1, i2]) xs) _ SepProp.emp
                        (part238_lends_hsOut (ihpXs [i0, i1, i2]) xs)
                        ?hx6 ?hdup6 ?hmem6 ?h14f ?h15f ?hregs6 ?hrep6 ?htop6 ?hlo6 ?hneed6 ?hroom6 ?hacc6
                        ?hracc6 ?hxacc6 ?harea6 ?hal6 ?hdf6 ?hret6 ?hend6
                      case hx6 =>
                        dsimp only
                        rw [sepConj_emp]
                        exact Entails.refl _
                      case hdup6 => rw [emp_sepConj]; exact Entails.refl _
                      case hmem6 =>
                        delta IAt P1.bindSig
                        dsimp only
                        xent
                      case h14f => rw [h14s]; exact hS
                      case h15f => rw [h15s]; exact hB
                      case hrep6 => exact hrep6
                      case htop6 =>
                        exact Nat.le_trans hφ6 (Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3
                          (Nat.le_trans hφ2 (Nat.le_trans hphi hftop)))))
                      case hlo6 => exact hlim
                      case hneed6 =>
                        show a.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat
                        lia
                      case hroom6 => exact hroom4
                      case hacc6 =>
                        exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) (ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka4 hgeo5) hgeo6
                      case hracc6 =>
                        exact hacc.2.1.mono (Nat.le_trans hrt2a hrt4) hroom4.le2
                      case hxacc6 => trivial
                      case harea6 =>
                        have h144 := harea.below (n := 144) (by lia)
                        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
                          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
                      case hal6 => exact halS
                      case hdf6 => first | rfl | exact hdf
                      case hregs6 =>
                        delta P1.bindSig
                        dsimp only
                        rw [hkk]
                        refine ⟨?_, ?_, ?_, ?_⟩
                        ·
                          first
                          | rfl
                          | simp only [ihpXs, List.getD_cons_zero]
                        ·
                          show (BitVec.setWidth 64
                            (BitVec.extractLsb' 32 32 (kindWord (ClassField.recursive tt tele)))).toNat
                            = xs.length
                          rw [hxsn, BitVec.toNat_setWidth, ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_hi_recursive hbnd.1 hbnd.2]
                          lia
                        · rw [hxsn]; exact hbnd.2
                        · exact fun c hc =>
                            LiveE.ext (hext3.trans (hext4.trans (hext5.trans hext6))) (hxsLive c hc)
                      case hend6 =>
                        intro ra' a' s' hg hm'
                        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                        · rw [F7.callEntry_r14]; exact h14s
                        · rw [F7.callEntry_r15]; exact h15s
                        · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
                      case hret6 =>
                        intro s7 bs σ7 x7 φ7 rt7 hM7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7
                        dsimp only at hM7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7
                        delta IAt P1.bindSig
                        dsimp only
                        have hbsl : bs.length = xs.length := part238_mapM_length _ xs σ6 σ7 bs hM7
                        refine part238_wpS_sat_pure (by
                          conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
                          exact Entails.refl _) (fun hout7 => ?_)
                        obtain ⟨hrax7, hrt7eq⟩ := hout7
                        have hrax7' : s7.regs.rax.toBitVec = rt4 := hrax7
                        have hbody' : s6.regs.rax.toBitVec.toNat = body := hraxb
                        have hvb32 : body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep6.1.wf2 hlb
                        have hput7 : BitVec.setWidth 32 (putW w72 0 Width.W32
                            (BitVec.setWidth 32 s6.regs.rax.toBitVec))
                            = BitVec.setWidth 32 s6.regs.rax.toBitVec := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_setWidth, X86WP.Heap.toNat_putW _ _ _ _ (by decide)]
                          have h1 := (BitVec.setWidth 32 s6.regs.rax.toBitVec).isLt
                          simp
                          lia
                        xstep 4
                        refine wpS_callI_lend T (F := ?FG) LoopB.lb_memRegion_out_noRO (by xtgt) hct
                          (⟨a.S, a.B, a.fe, x7, σ7, φ7, a.lo, a.lim, a.rb, rt7, a.rl,
                              ⟨rt4, bs, a.a.d + a.a.x.nF + g.l, body⟩⟩ : IArgs T CtA)
                          (P1.HsOut rt4 bs) _ SepProp.emp (part238_lends_hsOut rt4 bs)
                          ?hxG ?hdupG ?hmemG ?h14G ?h15G ?hregsG ?hrepG ?htopG ?hloG ?hneedG ?hroomG ?haccG
                          ?hraccG ?hxaccG ?hareaG ?halG ?hdfG ?hretG ?hendG
                        case hxG =>
                          show HsRO rt4 bs ∗ emp ⊢ HsRO rt4 bs
                          rw [sepConj_emp]
                          exact Entails.refl _
                        case hdupG => rw [emp_sepConj]; exact Entails.refl _
                        case hmemG =>
                          delta IAt
                          dsimp only
                          xent
                        case h14G => rw [h14s]; exact hS
                        case h15G => rw [h15s]; exact hB
                        case hrepG => exact hrep7
                        case htopG =>
                          exact Nat.le_trans hφ7 (Nat.le_trans hφ6 (Nat.le_trans hφ5 (Nat.le_trans hφ4
                            (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hphi hftop))))))
                        case hloG => exact hlim
                        case hneedG =>
                          show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
                          lia
                        case hroomG => exact hroom7
                        case haccG => exact hka7
                        case hraccG =>
                          first
                          | exact hacc.2.1.mono
                              (Nat.le_trans (Nat.le_trans hrt2a hrt4) hrt7) hroom7.le2
                        case hxaccG => trivial
                        case hareaG =>
                          have h144 := harea.below (n := 144) (by lia)
                          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144
                              = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
                        case halG => exact halS
                        case hdfG => first | rfl | exact hdf
                        case hregsG =>
                          dsimp only
                          rw [hkk]
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          ·
                            first
                            | exact hrax7'
                            | (show _ = rt4; exact hrax7')
                          ·
                            first
                            | (show (BitVec.setWidth 64 (BitVec.extractLsb' 32 32
                                  (kindWord (ClassField.recursive tt tele)))).toNat = bs.length
                               rw [hbsl, hxsn, BitVec.toNat_setWidth,
                                 ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_hi_recursive hbnd.1 hbnd.2]
                               lia)
                          ·
                            first
                            | (show (s.regs.rbp.toBitVec + (BitVec.setWidth 64
                                  (BitVec.extractLsb' 32 32 w0) + BitVec.ofNat 64 a.a.d)).toNat
                                  = a.a.d + a.a.x.nF + g.l
                               rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
                                 BitVec.toNat_ofNat, hn, hbp]
                               lia)
                          ·
                            first
                            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (putW w72 0 Width.W32
                                  (BitVec.setWidth 32 s6.regs.rax.toBitVec)))).toNat = body
                               rw [hput7, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbody',
                                 Nat.mod_eq_of_lt hvb32,
                                 Nat.mod_eq_of_lt (Nat.lt_trans hvb32 (by decide))])
                          · rw [hbsl, hxsn]; exact hbnd.2
                          · exact F7.LiveE.ext hext7 hlb
                          · exact hres7
                        case hendG =>
                          intro ra' a' s' hg hm'
                          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                          · rw [F7.callEntry_r14]; exact h14s
                          · rw [F7.callEntry_r15]; exact h15s
                          · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtL hm' (by xent)
                        case hretG =>
                          intro s8 ih σ8 x8 φ8 rt8 hM8 hres8 hrep8 hgeo8 hka8 hext8 hφ8 hext8_pk hrt8 hroom8
                          dsimp only at hM8 hres8 hrep8 hgeo8 hka8 hext8 hφ8 hext8_pk hrt8 hroom8
                          delta IAt
                          dsimp only
                          obtain ⟨hraxih, hlih⟩ := id hres8
                          have hraxih' : s8.regs.rax.toBitVec.toNat = ih := hraxih
                          have hih32 : ih < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep8.1.wf2 hlih
                          letI : IndCtx RState := T.I
                          have hwrun : (@exprGetDF2 RState T.I g.ws g.i).run g.σ
                              = .ok (g.ws.getD g.i 0, g.σ) :=
                            @Mt.exprGetD_run RState T.I g.ws g.i (by rw [hwsl]; exact hiLt) g.σ
                          have hfrun : (@exprGetDF2 RState T.I g.fvs g.i).run σ2
                              = .ok (g.fvs.getD g.i 0, σ2) :=
                            @Mt.exprGetD_run RState T.I g.fvs g.i (by rw [hfvsl]; exact hiLt) σ2
                          have hent : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf a.a.x)[g.l]? = some (g.i, tt, tele) := by
                            rw [hlrec]
                            exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.recsOf_getElem_of_recursive hiLt hkk
                          have hM6' : (@internEF2 RState T.I (NodeE.app v5 v3)).run σ5 = .ok (body, σ6) := by
                            dsimp only at hM6
                            first
                            | exact ConclB.cb_mkAppH_run T hM6
                            | exact cb_mkAppH_run T hM6
                            | exact hM6
                          have hbody : (@mkAppNF2 RState T.I v4 (idx ++ [v3])).run σ4 = .ok (body, σ6) :=
                            @LoopB.lb_mkAppN_snoc RState T.I v3 idx v4 v5 body σ4 σ5 σ6 hM5 hM6'
                          have hbs : (xs.mapM (@ClassGen.binder RState T.I a.a.g)).run σ6 = .ok (bs, σ7) :=
                            @LoopB.lb_mapM_binder RState T.I a.a.g xs σ6 σ7 bs hM7
                          have hstepD : @Mt.IDone RState T.I a.a.g a.a.x a.a.d g.fvs g.ws g.σ0 (g.l + 1) σ8
                              (g.ihs ++ [ih]) :=
                            Mt.IDone.step hent hdone hwrun hM2 hfrun hM3 hM4 hbody hbs hM8
                          have hextA : g.σ.store.Ext σ8.store :=
                            hext2.trans (hext3.trans (hext4.trans (hext5.trans (hext6.trans
                              (hext7.trans hext8)))))
                          have hextA_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans (hext4.trans (hext5.trans (hext6.trans (hext7.trans hext8))))) hext2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext4.trans (hext5.trans (hext6.trans (hext7.trans hext8)))) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 (hext5.trans (hext6.trans (hext7.trans hext8))) hext4_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5 (hext6.trans (hext7.trans hext8)) hext5_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext6 (hext7.trans hext8) hext6_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext7 hext8 hext7_pk hext8_pk))))))
                          have hgeoA : IGeom T g.x x8 :=
                            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)
                              (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo4 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo5)
                                (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo6)
                                  (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo7 hgeo8)))))
                          have hφA : φ8 ≤ g.φ :=
                            Nat.le_trans hφ8 (Nat.le_trans hφ7 (Nat.le_trans hφ6 (Nat.le_trans hφ5
                              (Nat.le_trans hφ4 (Nat.le_trans hφ3 hφ2)))))
                          have hrtA : g.rt.toNat ≤ rt8.toNat :=
                            Nat.le_trans hrt2 (Nat.le_trans hrt4 (Nat.le_trans hrt7 hrt8))
                          have hllt : g.l < a.a.x.nF :=
                            Nat.lt_of_le_of_lt (hlrec ▸ ConLecheX86.Prove.F11.G4.Part144.MinorTy.recsUpto_length_le a.a.x g.i) hiLt
                          have hb4 : 4 * a.a.x.nF ≤ 2 ^ 64 := by
                            have h1 := haddr.ihs2
                            have h2 := g.rt.isLt
                            lia
                          have hihLo : a.rt.toNat ≤ g.ihsA.toNat := by
                            have h1 := rt_le_tmTop T htmat
                            have h2 := haddr.fvs1
                            have h3 := haddr.fvs2
                            have h5 := haddr.ws2
                            lia
                          have hihHi : g.ihsA.toNat + 4 * a.a.x.nF ≤ a.rl.toNat := by
                            have h1 := haddr.ihs2
                            have h2 := hroom.le2
                            lia
                          have h4l : s.regs.rbp.toBitVec * 4#64 = BitVec.ofNat 64 (4 * g.l) := by
                            apply BitVec.eq_of_toNat_eq
                            simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hbp]
                            lia
                          have hihp : (g.ihsA + s.regs.rbp.toBitVec * 4#64).toNat
                              = g.ihsA.toNat + 4 * g.l := by
                            rw [h4l, ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := a.rl.isLt; lia)]
                          have hwrih : WrOK (g.ihsA + s.regs.rbp.toBitVec * 4#64) 4 :=
                            room_wr T hacc (by lia) (by lia)
                          have hcellv : BitVec.setWidth 32 s8.regs.rax.toBitVec = BitVec.ofNat 32 ih := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hraxih',
                              Nat.mod_eq_of_lt hih32]
                          rw [region_cell_split g.ihsA g.l a.a.x.nF hllt hb4, ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_four]
                          simp only [sepExists_sepConj, sepConj_sepExists]
                          refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun vcell => ?_
                          rw [show g.ihsA + BitVec.ofNat 64 (4 * g.l)
                              = g.ihsA + s.regs.rbp.toBitVec * 4#64 from by rw [h4l]]
                          xstep 3
                          xrun hk
                          xcut (Cut.loop { g with
                            i := g.i + 1, l := g.l + 1, ihs := g.ihs ++ [ih], σ := σ8, x := x8,
                            φ := φ8, rt := rt8 })
                          ·
                            refine ⟨htsp, hbx, h12, ?_, ?_, ?_, ?_, ?_, hfvsl, hwsl, htmat, ?_,
                              h14s, h15s, (by first | rfl | exact hdf),
                              hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hopen,
                              hstepD, hrep8, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeoA, hka8, hext.trans hextA,
                              Nat.le_trans hφA hphi, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hextA hext_pk hextA_pk,
                              Nat.le_trans hrtle hrtA, hroom8, ?_⟩
                            ·
                              show (s.regs.r13.toBitVec + 1#64).toNat = g.i + 1
                              rw [BitVec.toNat_add, h13r, BitVec.toNat_ofNat]
                              lia
                            ·
                              show (s.regs.rbp.toBitVec + 1#64).toNat = g.l + 1
                              rw [BitVec.toNat_add, hbp, BitVec.toNat_ofNat]
                              lia
                            · exact hiLt
                            ·
                              first
                              | (rw [ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto_succ, hkk]; simp [← hlrec])
                              | (rw [ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto_succ, hkk, List.length_append, ← hlrec]; rfl)
                            · show (g.ihs ++ [ih]).length = g.l + 1
                              rw [List.length_append, hihl]
                              rfl
                            ·
                              refine ⟨F7.LiveE.ext hextA hglive.1,
                                fun h hh => F7.LiveE.ext hextA (hglive.2.1 h hh),
                                fun h hh => F7.LiveE.ext hextA (hglive.2.2.1 h hh), ?_,
                                ⟨G4.P2.isSome_decodeN_ext hextA hglive.2.2.2.2.1.1,
                                 G4.P2.isSome_decodeLs_ext hextA hglive.2.2.2.2.1.2⟩,
                                fun h hh => F7.LiveE.ext hextA (hglive.2.2.2.2.2 h hh)⟩
                              intro h hh
                              rcases List.mem_append.mp hh with h1 | h1
                              · exact F7.LiveE.ext hextA (hglive.2.2.2.1 h h1)
                              · first
                                | (rw [List.mem_singleton.mp h1]; exact hlih)
                                | (cases h1 with
                                   | head => exact hlih
                                   | tail _ hx => exact absurd hx (by simp))
                            ·
                              exact ⟨haddr.fvs1, haddr.fvs2, haddr.ws2,
                                Nat.le_trans haddr.ihs2 hrtA⟩
                          ·
                            rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left,
                              sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
                              sepExists_sepConj_right, sepExists_sepConj_right, ← h12]
                            refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
                            simp only [CctROw]
                            rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
                              pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil,
                              sepConj_emp, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves, hw2, hfold]
                            have e16 : s.regs.r12.toBitVec + 8#64 + 8#64
                                = s.regs.r12.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                            rw [e16]
                            unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots LoopSlots RoomRecs IbList
                            rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.cellsDown6]
                            refine Satisfies.mono ?_ hm
                            have hiul : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ihs).length = g.l := by
                              simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.length_map]; exact hihl
                            rw [show ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (g.ihs ++ [ih]) = ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ihs ++ [BitVec.ofNat 32 ih] from by
                                simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.map_append, List.map_cons, List.map_nil],
                              ConLecheX86.Prove.F11.G4.Part144.MinorTy.words32_snoc, hiul, ← h4l, ← hcellv]
                            have hfvE := Entails.of_eq
                              (X86WP.Heap.WordList.words32_cell g.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs) g.i hjf).symm
                            have hwsE := Entails.of_eq
                              (X86WP.Heap.WordList.words32_cell g.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.ws) g.i hjw).symm
                            rw [← h4] at hfvE hwsE
                            have hihs2 := haddr.ihs2
                            have hbaseN : (g.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat
                                = g.ihsA.toNat + 4 * a.a.x.nF :=
                              ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by have := g.rt.isLt; lia)
                            exact part238_loop_mem hfvE hwsE
                              (part238_junk_join hJ hbaseN hbsl hrt7eq (by lia) hrt2 hrt4 hrt8)
                          · lia
      case _ =>
        rename_i _af hz
        have hord : a.a.x.kinds.getD g.i ClassField.ordinary = .ordinary :=
          (ConLecheX86.Prove.F11.G4.Part144.MinorTy.kind_lo_toNat_eq_zero_iff hkb).mp (by rw [hz]; rfl)
        have h13n : (s.regs.r13.toBitVec + 1#64).toNat = g.i + 1 := by
          rw [BitVec.toNat_add, h13r, BitVec.toNat_ofNat]
          lia
        xcut (Cut.loop { g with i := g.i + 1 })
        · exact ⟨htsp, hbx, h12, h13n, hbp, show g.i + 1 ≤ a.a.x.nF from hiLt,
            by rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.recsUpto_ordinary hord]; exact hlrec, hihl, hfvsl, hwsl, htmat, hglive,
            h14s, h15s, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, halg, hopen, hdone,
            hrep, hgeo, hka, hext, hphi, hext_pk, hrtle, hroom, haddr⟩
        ·
          rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
            sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
            sepExists_sepConj_right, ← h12]
          refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
          simp only [CctROw]
          rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
            pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
            ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves, hw2, hfold]
          exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
        · lia

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
