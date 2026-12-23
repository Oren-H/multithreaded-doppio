import ConLecheX86.F2.Prove.F11.G4.Part144.CbcCuts
import ConLecheX86.Prove.F11.G4.Part144.CbcSlotAux
import ConLecheX86.Prove.F11.G4.Part144.CbcDsLend
import ConLecheX86.Prove.F11.G4T.MajorNfs
import ConLecheX86.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P4BlockSpec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DmatchLvls
import ConLecheX86.M4b.Proof.Records
import ConLecheX86.Prove.F11.Nest.LendWE
import ConLecheX86.F2.Prove.F11.Nest.LendWE
import ConLecheX86.F2.Prove.F11.G4.P4SpecE
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.Cbc

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G4.P4
open_if_ns ConLecheX86.F2.Prove.F11.G4.P4
open ConLecheX86.Prove.F11.G4T.MajorNfs (roomOK_alloc end_any' callEntry_r14' callEntry_r15'
  callEntry_rdi callEntry_rdi')

variable (T : TierI) [XHost]

theorem pure_eq_emp {φ : Prop} (h : φ) : (⌜φ⌝ : SepProp) = emp := by
  ext hp
  exact ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩

theorem keyArr_snoc {K r12 : BitVec 64} {kw : List (BitVec 64)} {nOut nCls : Nat}
    (hkw : kw.length = 3 * nOut) (hr : r12 = K + BitVec.ofNat 64 (24 * nOut))
    (w0 w1 w2 : BitVec 64) :
    keyArr K (kw ++ [w0, w1, w2]) nCls
      = ((K ↦₆₄* kw) ∗ (r12 ↦₆₄ w0) ∗ ((r12 + 8#64) ↦₆₄ w1) ∗ ((r12 + 16#64) ↦₆₄ w2) ∗
        memRegion (r12 + 24#64) (24 * nCls - 24 * nOut - 24)) := by
  have e1 : K + BitVec.ofNat 64 (24 * nOut + 8) = r12 + 8#64 := by rw [hr, SlotAux.addr_add]
  have e2 : K + BitVec.ofNat 64 (24 * nOut + 16) = r12 + 16#64 := by rw [hr, SlotAux.addr_add]
  have e3 : K + BitVec.ofNat 64 (24 * nOut + 24) = r12 + 24#64 := by rw [hr, SlotAux.addr_add]
  simp only [keyArr, SlotAux.key_record_close, List.length_append, List.length_cons,
    List.length_nil, hkw]
  rw [show 8 * (3 * nOut) = 24 * nOut from by omega,
    show 8 * (3 * nOut + 3) = 24 * nOut + 24 from by omega, ← hr, e1, e2, e3,
    show 24 * nCls - (24 * nOut + 24) = 24 * nCls - 24 * nOut - 24 from by omega,
    sepConj_assoc, sepConj_assoc, sepConj_assoc]

set_option maxHeartbeats 4000000 in
theorem r_slot_gen {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmj : (mjEC T L nd).Meets 0 (Kraken.Labels.label! "ib_class_majors"))
    (a : IArgs T CbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : SG T)
    (P : Cut T → MachineData → Prop)
    (hdown : ∀ s, P (.slot g) s → (cuts T L nd a R ra t).pre (.slot g) s)
    (hup_slot : ∀ g' s, (cuts T L nd a R ra t).pre (.slot g') s → P (.slot g') s)
    (hup_canon : ∀ g' s, (cuts T L nd a R ra t).pre (.canon g') s → P (.canon g') s)
    (hup_member : ∀ g' s, (cuts T L nd a R ra t).pre (.member g') s →
      L.img g'.x.env = g'.E → P (.member g') s)
    (post : MachineState → Prop)
    (hend_of : ∀ {t' st : MachineData} {pc : Int64}, ConLecheX86.Prove.Exit.GiveUpAt t' pc st →
      t'.regs.r14 = t.regs.r14 → t'.regs.r15 = t.regs.r15 → Kept t t' →
      st.dmem ⊨ anyHeap ∗ R → post ⟨st, pc⟩) :
    ({ cuts T L nd a R ra t with pre := P }).Region post (.slot g) := by
  xenter hk
  replace hpre := hdown _ hpre
  obtain ⟨⟨hbase, hsle, houtlen, hkwlen, hkeysok, hrbp, hr12, hranread, hdone, hrtRD, hrtq1, hq1K,
    hKrt, hlivA, hlivO, hRDrt, hRDq1, hRDSA', hshape⟩, hrbx⟩ := hpre
  obtain ⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka, hext,
    hφ, hext_pk, hrt, hroom⟩ := hbase
  xrun hk
  ·
    have hne : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) (beq_eq_false_iff_ne.1 hne)
      · exact h
    have hslt : g.s < g.rd.slots.length := by omega
    have hfits : ∀ sl ∈ g.rd.slots, G4T.MinorSlot.SlotFits sl := by
      have hm2 := hmem
      simp only [CMem, SMade, ReadMadeAt, sepConj_assoc] at hm2
      obtain ⟨hx, hh⟩ := SlotAux.holds_of_sat hm2
      iterate 10 obtain ⟨hx, hh⟩ := SlotAux.holds_right hh
      obtain ⟨hx, hh⟩ := SlotAux.holds_left hh
      exact SlotAux.slotsReg_fits hh
    simp only [CMem, SMade, ReadMadeAt, Dread.SlotsReg, sepConj_assoc]
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine SlotAux.wpS_exists_front (fun Ps => ?_)
    iterate rw [sepConj_pure_left_comm]
    refine SlotAux.wpS_pure_front (fun hRead => ?_)
    simp only [sepConj_assoc]
    iterate rw [sepConj_pure_left_comm]
    refine SlotAux.wpS_pure_front (fun hSlots => ?_)
    obtain ⟨hPlen, hMeq, hMw, hnsl⟩ := hSlots
    obtain ⟨hRDSA, hRCq1, hmp, hrcls⟩ := hRead
    have hMlt := g.M.isLt
    have hrllt := a.rl.isLt
    have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
    have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
    have hrbxN : s.regs.rbx.toBitVec.toNat = g.SA.toNat + 24 * g.s := by
      rw [hrbx, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hbxlt := s.regs.rbx.toBitVec.isLt
    have hbxlo : a.rt.toNat + 32 ≤ s.regs.rbx.toBitVec.toNat := by omega
    have hbxhi : s.regs.rbx.toBitVec.toNat + 24 ≤ a.rl.toNat := by omega
    have hrdbx : RdOK s.regs.rbx.toBitVec 24 := by
      refine RdOK.within_wr hwr ?_
      have hsub : (s.regs.rbx.toBitVec - a.rt).toNat
          = s.regs.rbx.toBitVec.toNat - a.rt.toNat := by
        rw [BitVec.toNat_sub]
        omega
      rw [hsub]
      omega
    rw [SlotAux.slotArr_split g.SA g.rd.slots Ps g.s hslt hPlen, ← hrbx]
    rcases hsl : g.rd.slots[g.s]'hslt with k | ⟨c, cn, ihs⟩
    ·
      have hfit := hfits _ (List.getElem_mem hslt)
      rw [hsl] at hfit
      simp only [G4T.MinorSlot.SlotFits] at hfit
      obtain ⟨hind, hlvls, hnds, hdsall⟩ := hfit
      have hout_lt : g.out.length < nCls g.rd := by
        have h1 := SlotAux.classes_take_le g.rd.slots (g.s + 1)
        rw [CbcM.classes_take_succ g.rd.slots hslt, hsl] at h1
        simp only [CbcM.slotKey, List.length_append, List.length_cons, List.length_nil] at h1
        show g.out.length < (ClassRead.classes g.rd.slots).length
        omega
      have hrtlt := g.rt.isLt
      have hr12lt := s.regs.r12.toBitVec.isLt
      have hr12N : s.regs.r12.toBitVec.toNat = g.K.toNat + 24 * g.out.length := by
        rw [hr12, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hwr12 : WrOK s.regs.r12.toBitVec 24 := by
        refine WrOK.within hwr ?_
        have hsub : (s.regs.r12.toBitVec - a.rt).toNat
            = s.regs.r12.toBitVec.toNat - a.rt.toNat := by
          rw [BitVec.toNat_sub]
          omega
        rw [hsub]
        omega
      have h24 : 24 ≤ 24 * nCls g.rd - 24 * g.out.length := by omega
      have hn64 : 24 * nCls g.rd - 24 * g.out.length ≤ 2 ^ 64 := by omega
      simp only [keyArr, hkwlen]
      rw [show 8 * (3 * g.out.length) = 24 * g.out.length from by omega, ← hr12,
        SlotAux.region_split_key s.regs.r12.toBitVec _ h24 hn64]
      simp only [Dread.slotCells, Dread.SlotCells]
      obtain ⟨-, hra, -, harea⟩ := id hacc
      obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := id hargs
      rw [hs0] at hneed harea
      have hneed' : a.lo.toNat + (nd + 96 + 144) ≤ t.regs.rsp.toBitVec.toNat := hneed
      have hsplt := s.regs.rsp.toBitVec.isLt
      have hlolt := a.lo.isLt
      have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 136 := by
        have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
          rw [htsp, BitVec.toNat_add]; rfl
        omega
      have hlo' : s.regs.rsp.toBitVec -
          BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have h1 := harea.below (n := 144) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat]
          omega] at h1
      xrun hk
      xcallRe halloc with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs)
      case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
      case hroom => omega
      case hD => omega
      case hmem =>
        simp only [Reg64s.get64, ibAllocC, callEntry_r14']
        rw [hlo', h14e, hS]
        xent
      case hal => exact hal
      case hdf => first | rfl | exact hdf
      case hargs => exact hroom
      case hacc =>
        show IbRoomAcc _ _ _
        rw [callEntry_r14', h14e, hS]
        exact hra.mono hrt hroom.le2
      case hstk =>
        simp only [Reg64s.get64]
        refine harea8.guard (slack := 0) ?_
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14, h14e]
        · rw [F7.callEntry_r15, h15e]
        · exact end_any' hm' (by xent)
      case hret =>
        intro s' hres
        obtain ⟨hrax, hrdi⟩ := hres
        have hdsN : (BitVec.setWidth 64 (BitVec.ofNat 32 k.ds.length)).toNat = k.ds.length := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnds,
            Nat.mod_eq_of_lt (by omega : k.ds.length < 2 ^ 64)]
        have hrdiN : (BitVec.setWidth 64 (BitVec.ofNat 32 k.ds.length) <<< 2).toNat
            = 4 * k.ds.length := by
          rw [BitVec.toNat_shiftLeft, hdsN, Nat.shiftLeft_eq]
          have : k.ds.length * 2 ^ 2 < 2 ^ 64 := by omega
          omega
        simp only [ibAllocC, callEntry_r14', callEntry_rdi', Reg64s.get64,
          MachineData.noMem, sepConj_assoc]
        iterate rw [sepConj_pure_left_comm]
        refine SlotAux.wpS_pure_front (fun hal2 => ?_)
        obtain ⟨hfit0, -⟩ := hal2
        rw [hrdiN] at hfit0
        have hn8 : round8 (4 * k.ds.length) % 8 = 0 := SlotAux.round8_mod8 _
        have hfit : round8 (4 * k.ds.length) ≤ a.rl.toNat - g.rt.toNat := by
          refine SlotAux.round8_le_of_le _ _ hfit0 ?_
          have h1 := hroom.al_top
          have h2 := hroom.al_lim
          have h3 := hroom.le2
          omega
        obtain ⟨hroom', hrtN⟩ := roomOK_alloc hroom hfit hn8
        xrun hk
        xcut (.canon
          { rd := g.rd, RD := g.RD, SA := g.SA, M := g.M, RC := g.RC, q1 := g.q1, K := g.K,
            kw := g.kw, out := g.out, s := g.s, key := k, A := g.rt, q := g.rt, ds := [], j := 0,
            σ1 := g.σ1, σ2 := g.σ, σ3 := g.σ, σ := g.σ, x := g.x, φ := g.φ,
            rt := g.rt + BitVec.ofNat 64 (round8 (4 * k.ds.length)) })
        case pre =>
          refine hup_canon _ _ ?_
          dsimp only [cuts]
          have hkmem : k ∈ ClassRead.classes g.rd.slots := by
            have hsplit : ClassRead.classes g.rd.slots
                = ClassRead.classes (g.rd.slots.take (g.s + 1))
                  ++ ClassRead.classes (g.rd.slots.drop (g.s + 1)) := by
              unfold ClassRead.classes
              rw [← List.filterMap_append, List.take_append_drop]
            rw [hsplit, CbcM.classes_take_succ g.rd.slots hslt, hsl]
            simp [CbcM.slotKey]
          refine ⟨⟨⟨htsp, h14e, h15e, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo,
              hka, hext, hφ, hext_pk, ?_, hroom'⟩,
            hslt, ?_, houtlen, hkwlen, hkeysok, hrbp, hr12, ?_, Nat.zero_le _, hranread, hdone,
            Nat.le_refl _, ?_, hrtRD, hrtq1, hq1K, hKrt, ?_, hlivA, hlivO, ?_, ?_, hRDrt, hRDq1,
            hRDSA', hshape⟩, hrbx, rfl, CbcM.MDone.zero _ _ _⟩
          · first
            | exact hdf
            | rfl
          · show a.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * k.ds.length))).toNat
            omega
          · rw [← hsl]
            exact getElem!_pos g.rd.slots g.s hslt
          · show (0#64 : BitVec 64).toNat = 0
            rfl
          · show g.rt.toNat + round8 (4 * k.ds.length)
              ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * k.ds.length))).toNat
            omega
          · intro d hd
            simp at hd
          · exact hlivA k hkmem
          · intro d hd
            simp at hd
        case mem =>
          rw [hrdiN] at hm
          rw [SlotAux.region_peel g.rt (g.rt + BitVec.ofNat 64 (4 * k.ds.length))
            (4 * k.ds.length) (round8 (4 * k.ds.length)) (SlotAux.round8_ge _) (by omega) rfl] at hm
          have hrax' : s'.regs.rax.toBitVec = g.rt := hrax
          rw [hlo'] at hm
          rw [h14e, hS] at hm
          rw [hrax'] at hm
          simp only [CMem, KMade, ReadMadeAt, Dread.SlotsReg, sepConj_assoc]
          simp only [sepExists_sepConj, sepConj_sepExists]
          refine SlotAux.sat_exists_intro Ps ?_
          iterate rw [sepConj_pure_left_comm]
          refine SlotAux.sat_pure_intro ⟨hRDSA, hRCq1, hmp, hrcls⟩ ?_
          simp only [sepConj_assoc]
          iterate rw [sepConj_pure_left_comm]
          refine SlotAux.sat_pure_intro ⟨hPlen, hMeq, hMw, hnsl⟩ ?_
          rw [SlotAux.slotArr_split g.SA g.rd.slots Ps g.s hslt hPlen, ← hrbx, hsl]
          simp only [Dread.slotCells, Dread.SlotCells]
          have e20 : s.regs.r12.toBitVec + 16#64 + 4#64 = s.regs.r12.toBitVec + 20#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          rw [keyArr_snoc hkwlen hr12, ← SlotAux.key_word0_close _ k.ind k.lvls hind,
            ← SlotAux.key_word2_close _ k.ds.length hnds, e20]
          simp only [List.map_nil, List.length_nil, Nat.sub_self, Nat.sub_zero, Nat.mul_zero, hrtN]
          rw [memRegion_zero, show g.rt + BitVec.ofNat 64 0 = g.rt from by
            apply BitVec.eq_of_toNat_eq; simp, show IbList g.rt [] = SepProp.emp from rfl]
          simp only [emp_sepConj, sepConj_emp]
          rw [show g.rt.toNat + round8 (4 * k.ds.length) - g.rt.toNat - 4 * k.ds.length
            = round8 (4 * k.ds.length) - 4 * k.ds.length from by omega]
          xsep hm
        case meas =>
          have hB : BIG = 2 ^ 33 + 8 := rfl
          show (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (k.ds.length - 0)
            + k.ds.length + 2 < (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (BIG - 1)
          rw [hB]
          omega
    ·
      simp only [Dread.slotCells, Dread.SlotCells]
      xrun hk
      xcut (.slot { g with s := g.s + 1 })
      case pre =>
        refine hup_slot _ _ ?_
        dsimp only [cuts]
        refine ⟨⟨⟨htsp, h14e, h15e, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, hka,
          hext, hφ, hext_pk, hrt, hroom⟩, by show g.s + 1 ≤ g.rd.slots.length; omega, ?_, hkwlen, hkeysok, ?_,
          hr12, hranread, hdone, hrtRD, hrtq1, hq1K, hKrt, hlivA, hlivO, hRDrt, hRDq1, hRDSA',
          ?_⟩, ?_⟩
        · rw [CbcM.classes_take_succ g.rd.slots hslt, hsl]
          simp only [CbcM.slotKey, List.length_append, List.length_nil, Nat.add_zero]
          exact houtlen
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        ·
          show KeyShape g.out (ClassRead.classes (List.take (g.s + 1) g.rd.slots))
          rw [CbcM.classes_take_succ g.rd.slots hslt, hsl]
          simp only [CbcM.slotKey, List.append_nil]
          exact hshape
        · show s.regs.rbx.toBitVec + 24#64 = _
          rw [hrbx, SlotAux.addr_add, show 24 * g.s + 24 = 24 * (g.s + 1) from by omega]
      case mem =>
        simp only [CMem, SMade, ReadMadeAt, Dread.SlotsReg, sepConj_assoc]
        simp only [sepExists_sepConj, sepConj_sepExists]
        refine SlotAux.sat_exists_intro Ps ?_
        iterate rw [sepConj_pure_left_comm]
        refine SlotAux.sat_pure_intro ⟨hRDSA, hRCq1, hmp, hrcls⟩ ?_
        simp only [sepConj_assoc]
        iterate rw [sepConj_pure_left_comm]
        refine SlotAux.sat_pure_intro ⟨hPlen, hMeq, hMw, hnsl⟩ ?_
        rw [SlotAux.slotArr_split g.SA g.rd.slots Ps g.s hslt hPlen, ← hrbx, hsl]
        simp only [Dread.slotCells, Dread.SlotCells]
        xsep hm
      case meas =>
        have hlt : g.rd.slots.length - (g.s + 1) < g.rd.slots.length - g.s := by omega
        have hb : 0 < BIG := by show 0 < 2 ^ 33 + 8; omega
        have h2 : (g.rd.slots.length - (g.s + 1)) * BIG < (g.rd.slots.length - g.s) * BIG :=
          Nat.mul_lt_mul_of_pos_right hlt hb
        omega
  ·
    have hz : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hsall : g.s = g.rd.slots.length := by
      have h0 : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz]; rfl
      omega
    obtain ⟨-, hra, -, harea⟩ := id hacc
    obtain ⟨⟨-, -, -, -, -, -, hneed, -⟩, -⟩ := id hargs
    rw [hs0] at hneed harea
    have hneed' : a.lo.toNat + (nd + 96 + 144) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hsplt := s.regs.rsp.toBitVec.isLt
    have hrllt := a.rl.isLt
    have hrl : g.rt.toNat ≤ a.rl.toNat := hroom.le2
    have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
    have hts : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 136 := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      omega
    have htsub : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
    rw [htsub] at hsr hsw
    have hlolt := a.lo.isLt
    have hlo' : s.regs.rsp.toBitVec -
        BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := 144) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]
        omega] at h1
    have hrdrd : RdOK (g.RD + 4#64) 4 := by
      refine RdOK.within_wr hwr ?_
      have e : g.RD + 4#64 - a.rt = 4#64 := by
        rw [hRDrt]
        bv_omega
      rw [e]
      show 4 + 4 ≤ a.rl.toNat - a.rt.toNat
      omega
    simp only [CMem, SMade, ReadMadeAt, FrameW, sepConj_assoc]
    iterate rw [sepConj_pure_left_comm]
    refine SlotAux.wpS_pure_front (fun hRead => ?_)
    obtain ⟨hRDSA, hRCq1, hmp, hrcls⟩ := hRead
    simp only [Dread.RdCells]
    have hmot : (Dread.motPosOf g.rd.slots).length = nCls g.rd :=
      SlotAux.motPos_length_eq g.rd.slots
    xrun hk
    xcallRe halloc with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, callEntry_r14']
      rw [hlo', h14e, hS]
      xent
    case hal => exact hal
    case hdf => first | rfl | exact hdf
    case hargs => exact hroom
    case hacc =>
      show IbRoomAcc _ _ _
      rw [callEntry_r14', h14e, hS]
      exact hra.mono hrt hroom.le2
    case hstk =>
      simp only [Reg64s.get64]
      refine harea8.guard (slack := 0) ?_
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14, h14e]
      · rw [F7.callEntry_r15, h15e]
      · exact end_any' hm' (by xent)
    case hret =>
      intro s' hres
      obtain ⟨hrax, hrdi⟩ := hres
      have hmotN : (BitVec.setWidth 64 (BitVec.ofNat 32 (Dread.motPosOf g.rd.slots).length)).toNat
          = (Dread.motPosOf g.rd.slots).length := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp,
          Nat.mod_eq_of_lt (by omega : (Dread.motPosOf g.rd.slots).length < 2 ^ 64)]
      have hrdiN : (BitVec.setWidth 64 (BitVec.ofNat 32 (Dread.motPosOf g.rd.slots).length) <<< 6).toNat
          = 64 * nCls g.rd := by
        rw [BitVec.toNat_shiftLeft, hmotN, Nat.shiftLeft_eq, hmot]
        have : nCls g.rd * 2 ^ 6 < 2 ^ 64 := by omega
        omega
      have hround : round8 (64 * nCls g.rd) = 64 * nCls g.rd :=
        SlotAux.round8_of_mod8 _ (by omega)
      simp only [ibAllocC, callEntry_r14', callEntry_rdi, callEntry_rdi', Reg64s.get64,
        MachineData.noMem, sepConj_assoc]
      iterate rw [sepConj_pure_left_comm]
      refine SlotAux.wpS_pure_front (fun hal2 => ?_)
      obtain ⟨hfit0, -⟩ := hal2
      rw [hrdiN] at hfit0
      rw [hrdiN, hround]
      have hraxN : s'.regs.rax.toBitVec = g.rt := hrax
      have hn8m : (64 * nCls g.rd) % 8 = 0 := by omega
      obtain ⟨hroomM, hrtM⟩ := roomOK_alloc hroom hfit0 hn8m
      xstep 8
      xcallIWEL (SlotAux.noRO_mjOut : ∀ (x : MjA) (v : List TargetMajor) (s : MachineData)
          (rt rt' : BitVec 64), (ISig.out (mjSig nd) x v s rt rt').NoRO) hmj with
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb,
          g.rt + BitVec.ofNat 64 (64 * nCls g.rd), a.rl,
          a.a.mj (L.img g.x.env) g.K g.out g.kw g.rt⟩ : IArgs T MjA)
        ((g.K ↦₆₄* g.kw) ∗ SlotAux.dsOwn g.kw g.out)
        ((g.K ↦₆₄ᵣ* g.kw) ∗ SlotAux.dsRO g.kw g.out)
        (G4T.IbTargetMajorOf.cells ((a.a.mj (L.img g.x.env) g.K g.out g.kw g.rt).ma 0))
        (frame := F7f)
      case hl =>
        exact Lends.sepConj (Lends.pointsToWords64 _ _) (SlotAux.lends_dsOwn _ _)
      case hdup =>
        refine Lend.dup ?_
        show ROPlain ((_ ↦₆₄ᵣ* _) ∗ (_ ↦₆₄ᵣ* _) ∗ HsRO _ _)
        exact (ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
          (ConLecheX86.Prove.F11.G4T.MajorNfs.ROPlain.hsRO _ _))
      case hx =>
        have hds : SlotAux.dsFacts g.kw g.out := by
          obtain ⟨hp, hh⟩ := SlotAux.holds_of_sat hmem
          simp only [CMem, SMade, sepConj_assoc] at hh
          iterate 11 obtain ⟨_, hh⟩ := SlotAux.holds_right hh
          obtain ⟨hp2, hh2⟩ := SlotAux.holds_left hh
          refine CbcDs.keySegs_dsFacts_room g.kw g.out _ _ a.rt a.rl hp2 hkwlen hh2 hra.2.2.2 ?_
            hroom.le2
          show a.rt.toNat ≤ (g.K + BitVec.ofNat 64 (24 * nCls g.rd)).toNat
          have := g.rt.isLt
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        refine entails_trans (sepConj_mono_left (sepConj_mono_right
          (SlotAux.dsRO_keyDsRO g.kw g.out hds))) ?_
        simp only [mjSig, G4T.IbTargetMajorOf.cells, CbA.mj, MjA.ma]
        xent
      case hmem =>
        have houtN : g.out.length = nCls g.rd := by
          rw [houtlen, hsall, List.take_length]
        have hS' : s.regs.r14.toBitVec = a.S := by rw [h14e]; exact hS
        have hlo' : a.lo.toNat + (nd + 96) + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
        have elo : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat)
            = a.lo := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := a.lo.isLt
          omega
        rw [SlotAux.keySegs_eq g.kw g.out _ _ hkwlen]
        simp only [keyArr, hkwlen, houtN]
        rw [show 8 * (3 * nCls g.rd) = 24 * nCls g.rd from by omega, Nat.sub_self, memRegion_zero]
        delta IAt CMem
        dsimp only
        simp only [G4T.IbTargetMajorOf.cells, CbA.mj, MjA.ma, cbcSig, sepConj_assoc, emp_sepConj,
          sepConj_emp]
        rw [hS', elo, show 64 * nCls g.rd = 64 * g.out.length from by omega]
        xent
      case h14 =>
        show s.regs.r14.toBitVec = a.S
        rw [h14e]; exact hS
      case h15 =>
        show s.regs.r15.toBitVec = a.B
        rw [h15e]; exact hB
      case hregs =>
        obtain ⟨-, -, -, hshp, -, hmsn, hmsi, hmsc, -, -, hnP, hnpl, -, hplv, hdec⟩ := hargs.1.2.2.1
        have houtN : g.out.length = nCls g.rd := by
          rw [houtlen, hsall, List.take_length]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hshp, hmsn, hmsi, hmsc, hnP, hnpl, ConLecheX86.Prove.F11.ParamLvlsAt.ext hplv hext, ?_,
          hkeysok, hlivO, ?_⟩
        · rfl
        · rfl
        · show (BitVec.ofNat 64 a.a.params.length).toNat = a.a.params.length
          rw [BitVec.toNat_ofNat]
          omega
        · rfl
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (Dread.motPosOf g.rd.slots).length)).toNat
            = g.out.length
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp,
            Nat.mod_eq_of_lt (by omega : (Dread.motPosOf g.rd.slots).length < 2 ^ 64), hmot, houtN]
        · exact hraxN
        ·
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hdec.1
          show (g.σ.store.decodeL a.a.p.resSort).isSome
          rw [ConLecheX86.Link.Ind.denoteL_ext' hu hext]
          rfl
        ·
          refine ⟨?_, ?_⟩
          · show g.rt.toNat + 64 * g.out.length ≤ 2 ^ 64
            have hrtlt := g.rt.isLt
            have hrllt := a.rl.isLt
            rw [houtN]
            omega
          · exact hdec.2
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hargs.1.2.2.2.2.1
      case hlo => exact hargs.1.2.2.2.2.2.1
      case hneed => show a.lo.toNat + (nd + 96) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom => exact hroomM
      case hw =>
        rfl
      case hacc => exact hka
      case hracc =>
        refine hra.mono ?_ hroomM.le2
        show a.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (64 * nCls g.rd)).toNat
        omega
      case hxacc =>
        have hxa := (id hacc).2.2.1
        have hKlt := g.K.isLt
        have hrtlt := g.rt.isLt
        have hncls : nCls g.rd = (ClassRead.classes g.rd.slots).length := rfl
        have houtN : g.out.length = nCls g.rd := by
          rw [houtlen, hsall, List.take_length]
        refine ⟨⟨hxa.1, hxa.2.1⟩, ?_, ?_⟩
        · show RdOK g.K (8 * g.kw.length)
          refine RdOK.within_wr hwr ?_
          have e : (g.K - a.rt).toNat = g.K.toNat - a.rt.toNat := by
            rw [BitVec.toNat_sub]; omega
          rw [e, hkwlen, houtN]
          omega
        · show WrOK g.rt (64 * g.out.length)
          refine WrOK.within hwr ?_
          have e : (g.rt - a.rt).toNat = g.rt.toNat - a.rt.toNat := by
            rw [BitVec.toNat_sub]; omega
          rw [e, houtN]
          omega
      case harea => exact harea8
      case hal => exact hal
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s2 hg hm'
        refine Runs.done (Or.inl (hend_of hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14, h14e]
        · rw [F7.callEntry_r15, h15e]
        · exact end_any' hm' (by xent)
      case hret =>
        intro s2 v σ2 x2 φ2 rt2 hM hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hxp
        delta IAt
        dsimp only
        simp only [mjSig, mjOut, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
        have houtN : g.out.length = nCls g.rd := by
          rw [houtlen, hsall, List.take_length]
        refine SlotAux.wpS_exists_front fun ws => ?_
        refine SlotAux.wpS_exists_front fun tms => ?_
        refine SlotAux.wpS_fact_front
          (φ := tms.length = g.out.length ∧ v.length = g.out.length) (fun hp hh => ?_)
          (fun hlens => ?_)
        ·
          iterate 6 obtain ⟨_, hh⟩ := SlotAux.holds_right hh
          exact SlotAux.pure_of_holds hh
        obtain ⟨htmsN, hvN⟩ := hlens
        refine SlotAux.wpS_fact_front
          (φ := ∀ (i : Nat) (hi : i < v.length), TmOK v[i] (tms.getD i [])) (fun hp hh => ?_)
          (fun htm => ?_)
        ·
          iterate 8 obtain ⟨_, hh⟩ := SlotAux.holds_right hh
          obtain ⟨hp2, hh2⟩ := SlotAux.holds_left hh
          exact (SlotAux.tmOK_of_majSegs _ v tms _ _ hp2 hh2).2
        have hxa2 := (id hacc).2.2.1
        have hrdpA : RdOK a.a.pA 4 := by
          refine hxa2.1.within ?_
          rw [show a.a.pA - a.a.pA = 0#64 from by bv_omega]
          show 0 + 4 ≤ 8 * a.a.hdr.length
          obtain ⟨-, -, -, hshp2, -⟩ := hargs.1.2.2.1
          have := hshp2.1
          unfold ConLecheX86.Prove.F11.shWords at this
          omega
        simp only [G4T.IbTargetMajorOf.cells, CbA.mj, MjA.ma, HsRO, sepExists_sepConj_left,
          sepExists_sepConj_right, sepConj_assoc]
        refine SlotAux.wpS_exists_front fun pvs => ?_
        obtain ⟨w0, hdrt, hhdr⟩ : ∃ w ws, a.a.hdr = w :: ws := by
          obtain ⟨-, -, -, hshp3, -⟩ := hargs.1.2.2.1
          have h9 := hshp3.1
          match hmatch : a.a.hdr with
          | [] =>
            rw [hmatch] at h9
            simp only [List.length_nil, ConLecheX86.Prove.F11.shWords] at h9
            exact absurd h9 (by decide)
          | w :: ws => exact ⟨w, ws, rfl⟩
        rw [hhdr, pointsToWords64RO_cons]
        have hprobe : RdOK a.a.pA 4 := hrdpA
        xstep 3
        xrun hk
        have hcl : (ClassRead.classes g.rd.slots).length = g.out.length := by rw [houtN]
        have hdoneN := hdone
        rw [← hcl] at hdoneN
        have hkeysran : RanKeys T a g.rd g.out g.σ :=
          ⟨g.σ1, hranread, CbcM.MDone.last hdoneN⟩
        have hmaj : RanMajors T a g.rd g.out v σ2 := ⟨g.σ, hkeysran, hM⟩
        xcut (.member
          { rd := g.rd, RD := g.RD, SA := g.SA, M := g.M, RC := g.RC, q1 := g.q1, K := g.K,
            q2 := g.rt, O := g.rt, kw := g.kw, keys := g.out, ms := v, tms := tms,
            σ := σ2, x := x2, φ := φ2, rt := rt2, t := 0, i := 0, cnt := 0,
            E := L.img g.x.env })
        case pre =>
          refine hup_member _ _ ?_ hxp
          dsimp only [cuts]
          obtain ⟨-, -, -, hshp, -⟩ := hargs.1.2.2.1
          have hgeo2' : IGeom T g.x x2 := hgeo2
          have hext2' : g.σ.store.Ext σ2.store := hext2
          have hext2'_pk := hext2_pk
          have hφ2' : φ2 ≤ g.φ := hφ2
          have hrt2' : (g.rt + BitVec.ofNat 64 (64 * nCls g.rd)).toNat ≤ rt2.toNat := hrt2
          have hrtB : a.rt.toNat ≤ rt2.toNat := by omega
          have hmsrt : g.rt.toNat + 64 * v.length ≤ rt2.toNat := by
            rw [hvN, houtN]
            omega
          have hnc : nCls g.rd < 2 ^ 32 := by
            rw [← hmot]
            exact hmp
          have hShK : (BitVec.setWidth 32 w0).toNat = a.a.p.k := by
            have h : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hshp.2.1
            rw [hhdr] at h
            exact h
          have hkb : a.a.p.k < 2 ^ 32 := by
            rw [← hShK]
            exact BitVec.isLt _
          have hKq2 : g.K.toNat + 24 * g.out.length ≤ g.rt.toNat := by
            rw [houtN]
            exact hKrt
          have hshapeN : KeyShape g.out (ClassRead.classes g.rd.slots) := by
            rw [hsall, List.take_length] at hshape
            exact hshape
          refine ⟨⟨⟨htsp, h14e, h15e, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep2,
              ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo2', hka2, hext.trans hext2', Nat.le_trans hφ2' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2' hext_pk hext2'_pk),
              hrtB, hroom2⟩,
            hmaj, hvN, htmsN, htm, houtN, hnc, hkb, Nat.zero_le _,
            fun t' ht' => absurd ht' (Nat.not_lt_zero t'), ?_, ?_, hrt, hmsrt, hRDrt,
            hRDq1, hq1K, hKq2, Nat.le_refl _, hkeysok, hshapeN, hres2⟩, ?_, ?_⟩
          · first | exact hdf | rfl
          ·
            show (BitVec.setWidth 64 (BitVec.setWidth 32 w0)).toNat = a.a.p.k
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hShK]
          · first | rfl | trivial
          · first | rfl | trivial
          · first | rfl | trivial
        case mem =>
          rw [hraxN] at hm
          simp only [sepConj_assoc] at hm
          simp only [CMem, MMade, FrameW, cbcSig, G4T.IbTargetMajorOf.cells, CbA.mj, MjA.ma, HsRO,
            ReadMadeAt, Dread.RdCells, sepConj_assoc]
          rw [hhdr, Nat.sub_self, memRegion_zero, SlotAux.keySegs_eq g.kw g.out _ _ hkwlen, houtN]
          simp only [pointsToWords64RO_cons, sepExists_sepConj_left, sepExists_sepConj_right,
            emp_sepConj, sepConj_assoc]
          refine SlotAux.sat_exists_intro ws (SlotAux.sat_exists_intro pvs ?_)
          have hrd4 : (g.RD + 32#64).toNat ≤ g.SA.toNat ∧
              g.RC.toNat + 4 * g.rd.recCls.length ≤ g.q1.toNat ∧
              (Dread.motPosOf g.rd.slots).length < 2 ^ 32 ∧
              (∀ c : Nat, c ∈ g.rd.recCls → c < 2 ^ 32) := ⟨hRDSA, hRCq1, hmp, hrcls⟩
          have hcnt : tms.length = g.out.length ∧ v.length = g.out.length := ⟨htmsN, hvN⟩
          rw [pure_eq_emp hrd4]
          rw [pure_eq_emp hcnt] at hm
          simp only [emp_sepConj]
          simp only [emp_sepConj] at hm
          xsep hm
        case meas =>
          have hb : 0 < BIG := by unfold BIG; omega
          have hstep : (a.a.p.k + 1) * BIG = (a.a.p.k - 0) * BIG + BIG := by
            rw [Nat.add_mul, Nat.one_mul, Nat.sub_zero]
          show (a.a.p.k - 0) * BIG + (BIG - 1)
            < (a.a.p.k + 1) * BIG + (g.rd.slots.length - g.s) * BIG + (BIG - 1)
          rw [hsall, Nat.sub_self, Nat.zero_mul]
          omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Cbc
