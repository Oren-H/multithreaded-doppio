import ConLecheX86.F2.Prove.F11.Iota.PartsRelCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsRelModel
import ConLecheX86.F2.Prove.F11.Iota.PartsRelYes243
import ConLecheX86.F2.Prove.F11.Iota.PartsRelTail
import ConLecheX86.Prove.F11.Iota.LpsSeg
import ConLecheX86.Prove.F11.Iota.LpsSeg2
import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.F11.Iota.ListLvlEq (split40 add40_sub8 add40_sub16 add40_sub24 add40_sub32 add40_sub40
  sub40_add40 sub40_add32 sub40_add24 sub40_add16 sub40_add8 toNat_sub_k)
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_r15'
  callEntry_rdi callEntry_rdi' end_any' roomOK_alloc memRegion_words32 words32_memRegion)

namespace ConLecheX86.F2.Prove.F11.Iota.PartsRel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

/-- A call of an `ibKW` callee: the cases in the order
`hmem h14 h15 hregs hrep htop hlo hneed hroom hw hacc hracc hxacc harea hal hdf hret hend`. -/
syntax "xcallKW " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKW $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callKW _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

variable [XHost] (T : TierI)

omit [XHost] in
/-- A 64-bit load of a word of the records' segment, at an address whose offset in the segment is known. -/
theorem seg_rd {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hk : (ea - a).toNat = o) (hal : o % 8 = 0) (hin : o / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD ((ea - a).toNat / 8) 0#64) :=
  X86WP.Heap.MemRd.of_words64_in h rfl (by rw [hk]; exact hal) (by rw [hk]; exact hin)

omit [XHost] in
/-- The low half of such a word. -/
theorem seg_rd32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hk : (ea - a).toNat = o) (hal : o % 8 = 0) (hin : o / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD ((ea - a).toNat / 8) 0#64).setWidth 32) :=
  X86WP.Heap.MemRd.of_words64_in_low (w := .W32) h rfl (by rw [hk]; exact hal) (by rw [hk]; exact hin)

set_option maxHeartbeats 1600000 in
theorem r_entry {k : Nat} (hk : XInfixAt IotaPartsRel.code k) (L : EnvLink T.V) (nd : Nat)
    (hlps : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hll : (listLvlEqCA T 0).Meets 0 (Kraken.Labels.label! "ib_list_lvl_eq"))
    (hsps : (@F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T (32 + nd)).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L (80 + nd) a R ra t).Region ((iotaPartsRelCA T L (80 + nd)).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hcx, hr8, hcn32, hP', hP⟩, ⟨hb8, hwl⟩, ⟨hpb8, hpwl⟩, ⟨hlive', hlive, hpdl⟩,
      ⟨hus', hus⟩, hcvl⟩, hrep, hφt, hlim, hneed, hroom⟩, hslot⟩ := id hargs
  obtain ⟨hka, hra, ⟨hxa, hpxa⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + (80 + nd)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h48 : a.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [split40 (show a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat by omega)]
  have hw64 : 8 * a.a.ws.length ≤ 2 ^ 64 := by omega
  have hpw64 : 8 * a.a.pws.length ≤ 2 ^ 64 := by omega
  have hRQ' : SegRec a.a.base a.a.ws a.a.Q' 9 := hP'.1
  have hRQ : SegRec a.a.base a.a.ws a.a.Q 9 := hP.1
  have k16' : (s.regs.rdx.toBitVec + 16#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 16 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
  have k24' : (s.regs.rdx.toBitVec + 24#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 24 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
  have k16 : (s.regs.rcx.toBitVec + 16#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 16 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
  have k24 : (s.regs.rcx.toBitVec + 24#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 24 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
  have al16' : (a.a.Q' - a.a.base.toNat + 16) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
  have al24' : (a.a.Q' - a.a.base.toNat + 24) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
  have al16 : (a.a.Q - a.a.base.toNat + 16) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
  have al24 : (a.a.Q - a.a.base.toNat + 24) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
  have in16' : (a.a.Q' - a.a.base.toNat + 16) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
  have in24' : (a.a.Q' - a.a.base.toNat + 24) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
  have in16 : (a.a.Q - a.a.base.toNat + 16) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
  have in24 : (a.a.Q - a.a.base.toNat + 24) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
  have rd16' : RdOK (s.regs.rdx.toBitVec + 16#64) 8 := RdOK.within hxa (by rw [k16']; omega)
  have rd24' : RdOK (s.regs.rdx.toBitVec + 24#64) 8 := RdOK.within hxa (by rw [k24']; omega)
  have rd16 : RdOK (s.regs.rcx.toBitVec + 16#64) 8 := RdOK.within hxa (by rw [k16]; omega)
  have rd24 : RdOK (s.regs.rcx.toBitVec + 24#64) 8 := RdOK.within hxa (by rw [k24]; omega)
  xstep 11
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
    (ea := s.regs.rdx.toBitVec + 16#64) (by xent) k16' al16' in16') rd16')) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
    (ea := s.regs.rdx.toBitVec + 24#64) (by xent) k24' al24' in24') rd24')) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
    (ea := s.regs.rcx.toBitVec + 16#64) (by xent) k16 al16 in16) rd16)) WrM.reg64 ?_
  xnorm
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
    (ea := s.regs.rcx.toBitVec + 24#64) (by xent) k24 al24 in24) rd24)) WrM.reg64 ?_
  xnorm
  have sgI' : SegList a.a.base a.a.ws (segW a.a.base a.a.ws (a.a.Q' + 16)) a.a.p'.idx := hP'.2.2.2.2.1
  have sgI : SegList a.a.base a.a.ws (segW a.a.base a.a.ws (a.a.Q + 16)) a.a.p.idx := hP.2.2.2.2.1
  have nI' : a.a.p'.idx.length < 2 ^ 60 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.seg_len_lt sgI' hwl
  have nI : a.a.p.idx.length < 2 ^ 60 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.seg_len_lt sgI hwl
  have vI' : (a.a.ws.getD ((s.regs.rdx.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws (a.a.Q' + 16) := by
    rw [k16']; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega)
  have vI : (a.a.ws.getD ((s.regs.rcx.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws (a.a.Q + 16) := by
    rw [k16]; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega)
  have lI' : a.a.ws.getD ((s.regs.rdx.toBitVec + 24#64 - a.a.base).toNat / 8) 0#64 =
      BitVec.ofNat 64 a.a.p'.idx.length := by
    apply BitVec.eq_of_toNat_eq
    rw [k24', ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega), hP'.2.2.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have lI : a.a.ws.getD ((s.regs.rcx.toBitVec + 24#64 - a.a.base).toNat / 8) 0#64 =
      BitVec.ofNat 64 a.a.p.idx.length := by
    apply BitVec.eq_of_toNat_eq
    rw [k24, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega), hP.2.2.2.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hlo40 : s.regs.rsp.toBitVec - 40#64 -
      BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, toNat_sub_k (by decide) (by omega)]
    have := s.regs.rsp.toBitVec.isLt
    have := a.lo.isLt
    omega
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 :=
    toNat_sub_k (by decide) (by omega)
  xcallRe (LpsSeg.seg_meets hlps) with
    (⟨a.a.base, a.a.ws,
      a.a.ws.getD ((s.regs.rdx.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64,
      ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx a.a.base (segW a.a.base a.a.ws (a.a.Q' + 16)) a.a.p'.idx, a.a.p'.idx.length,
      a.a.ws.getD ((s.regs.rcx.toBitVec + 16#64 - a.a.base).toNat / 8) 0#64,
      ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx a.a.base (segW a.a.base a.a.ws (a.a.Q + 16)) a.a.p.idx, a.a.p.idx.length⟩ : LpsSeg.LS)
  case room => exact (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat
  case hroom => rw [hr40]; omega
  case hD => have := s.regs.rsp.toBitVec.isLt; rw [hr40]; omega
  case hmem =>
    simp only [Reg64s.get64, LpsSeg.segC, lendC, sepConj_emp]
    rw [hlo40]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; omega
  case hdf => exact hdf
  case hargs =>
    exact ⟨rfl, lI', rfl, lI, fun h => ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_addr sgI' hb8 hw64 vI' h,
      fun h => ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_addr sgI hb8 hw64 vI h, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_bound sgI',
      ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_bound sgI, nI', nI⟩
  case hacc =>
    exact ⟨ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_rd sgI' hb8 hw64 vI' hxa, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_rd sgI hb8 hw64 vI hxa⟩
  case hstk =>
    have hb := (harea.below (n := 48) (by omega)).guard (slack := 0) (by
      rw [toNat_sub_k (by decide) (by omega)]; omega)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 from sub40_sub8 _]
  case hend => intro ra' a' s' he hm'; exact he.elim
  case hret =>
    intro s1 hres
    obtain ⟨hrax1, -⟩ := hres
    simp only [LpsSeg.LS.a, LpsSeg.LS.b, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_eq_iff sgI' sgI hb8] at hrax1
    have hvI := congrArg BitVec.toNat hrax1
    rw [ite_toNat] at hvI
    have k32' : (s.regs.rdx.toBitVec + 32#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 32 :=
      ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
    have k32 : (s.regs.rcx.toBitVec + 32#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 32 :=
      ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
    have al32' : (a.a.Q' - a.a.base.toNat + 32) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
    have al32 : (a.a.Q - a.a.base.toNat + 32) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
    have in32' : (a.a.Q' - a.a.base.toNat + 32) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
    have in32 : (a.a.Q - a.a.base.toNat + 32) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
    have rd32' : RdOK (s.regs.rdx.toBitVec + 32#64) 8 := RdOK.within hxa (by rw [k32']; omega)
    have rd32 : RdOK (s.regs.rcx.toBitVec + 32#64) 8 := RdOK.within hxa (by rw [k32]; omega)
    have rd32'4 : RdOK (s.regs.rdx.toBitVec + 32#64) 4 := RdOK.within hxa (by rw [k32']; omega)
    have rd324 : RdOK (s.regs.rcx.toBitVec + 32#64) 4 := RdOK.within hxa (by rw [k32]; omega)
    have vU' : (a.a.ws.getD ((s.regs.rdx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64).toNat = a.a.p'.us := by
      rw [k32', ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega), hP'.2.2.2.2.2.1]
    have vU : (a.a.ws.getD ((s.regs.rcx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64).toNat = a.a.p.us := by
      rw [k32, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega), hP.2.2.2.2.2.1]
    xstep 2
    rotate_left 1
    ·
      have hieq : a.a.p'.idx = a.a.p.idx := of_decide_eq_true (resB_true hvI (by assumption))
      have hbeqI : (a.a.p'.idx == a.a.p.idx) = true := by
        first
          | simpa using hieq
          | exact decide_eq_true hieq
      clear hvI hrax1
      have k40' : (s.regs.rdx.toBitVec + 40#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 40 :=
        ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
      have k48' : (s.regs.rdx.toBitVec + 48#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 48 :=
        ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
      have k40 : (s.regs.rcx.toBitVec + 40#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 40 :=
        ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
      have k48 : (s.regs.rcx.toBitVec + 48#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 48 :=
        ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
      have al40' : (a.a.Q' - a.a.base.toNat + 40) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
      have al48' : (a.a.Q' - a.a.base.toNat + 48) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
      have al40 : (a.a.Q - a.a.base.toNat + 40) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
      have al48 : (a.a.Q - a.a.base.toNat + 48) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
      have in40' : (a.a.Q' - a.a.base.toNat + 40) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
      have in48' : (a.a.Q' - a.a.base.toNat + 48) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
      have in40 : (a.a.Q - a.a.base.toNat + 40) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
      have in48 : (a.a.Q - a.a.base.toNat + 48) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
      have rd40' : RdOK (s.regs.rdx.toBitVec + 40#64) 8 := RdOK.within hxa (by rw [k40']; omega)
      have rd48' : RdOK (s.regs.rdx.toBitVec + 48#64) 8 := RdOK.within hxa (by rw [k48']; omega)
      have rd40 : RdOK (s.regs.rcx.toBitVec + 40#64) 8 := RdOK.within hxa (by rw [k40]; omega)
      have rd48 : RdOK (s.regs.rcx.toBitVec + 48#64) 8 := RdOK.within hxa (by rw [k48]; omega)
      have sgP' : SegList a.a.pbase a.a.pws (segW a.a.base a.a.ws (a.a.Q' + 40)) a.a.p'.params :=
        hP'.2.2.2.2.2.2.2.1
      have sgP : SegList a.a.base a.a.ws (segW a.a.base a.a.ws (a.a.Q + 40)) a.a.p.params :=
        hP.2.2.2.2.2.2.2.1
      have nP' : a.a.p'.params.length < 2 ^ 60 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.seg_len_lt sgP' hpwl
      have nP : a.a.p.params.length < 2 ^ 60 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.seg_len_lt sgP hwl
      have vP' : (a.a.ws.getD ((s.regs.rdx.toBitVec + 40#64 - a.a.base).toNat / 8) 0#64).toNat =
          segW a.a.base a.a.ws (a.a.Q' + 40) := by
        rw [k40']; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega)
      have vP : (a.a.ws.getD ((s.regs.rcx.toBitVec + 40#64 - a.a.base).toNat / 8) 0#64).toNat =
          segW a.a.base a.a.ws (a.a.Q + 40) := by
        rw [k40]; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega)
      have lP' : a.a.ws.getD ((s.regs.rdx.toBitVec + 48#64 - a.a.base).toNat / 8) 0#64 =
          BitVec.ofNat 64 a.a.p'.params.length := by
        apply BitVec.eq_of_toNat_eq
        rw [k48', ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega), hP'.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have lP : a.a.ws.getD ((s.regs.rcx.toBitVec + 48#64 - a.a.base).toNat / 8) 0#64 =
          BitVec.ofNat 64 a.a.p.params.length := by
        apply BitVec.eq_of_toNat_eq
        rw [k48, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega), hP.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      simp only [LpsSeg.segC, lendC, sepConj_emp]
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd32 (a := a.a.base) (ws := a.a.ws)
        (ea := s.regs.rdx.toBitVec + 32#64) (by xent) k32' al32' in32') rd32'4)) WrM.reg32 ?_
      xnorm
      refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd32 (a := a.a.base) (ws := a.a.ws)
        (ea := s.regs.rcx.toBitVec + 32#64) (by xent) k32 al32 in32) rd324)) ?_
      xstep 1
      ·
        have hbeqU : (a.a.p'.us == a.a.p.us) = false := by
          have h32 : (BitVec.setWidth 32 (a.a.ws.getD ((s.regs.rdx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64) ==
              BitVec.setWidth 32 (a.a.ws.getD ((s.regs.rcx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64)) =
              false := by assumption
          rw [beq_eq_false_iff_ne] at h32 ⊢
          exact fun h => h32 ((ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.us_iff vU' vU hus' hus).mpr h)
        xrun hk
        xend
        refine pr_ret T (s.regs.rsp.toBitVec - 40#64) false a.σ a.x a.φ a.rt
          (by rw [← hsp, sub40_add40]) (by rw [sub40_add48]) (by first | rfl | exact hdf | assumption)
          ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩
          hkept (by rw [← hsp]; omega)
          (ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_us hbeqI hbeqU a.σ) rfl hrep (ConLecheX86.F2.Prove.F11.IGeom.refl T _) hka
          (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) (Nat.le_refl _) hroom rfl
          (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.r12.toBitVec)
          (w4 := s.regs.r13.toBitVec) (w5 := s.regs.r8.toBitVec) ?_
        rw [Nat.sub_self, memRegion_zero, emp_sepConj, sub40_add40, sub40_add32, sub40_add24, sub40_add16,
          sub40_add8]
        rw [hlo40] at hm
        xsep hm
      ·
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
          (ea := s.regs.rdx.toBitVec + 40#64) (by xent) k40' al40' in40') rd40')) WrM.reg64 ?_
        xnorm
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
          (ea := s.regs.rdx.toBitVec + 48#64) (by xent) k48' al48' in48') rd48')) WrM.reg64 ?_
        xnorm
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
          (ea := s.regs.rcx.toBitVec + 40#64) (by xent) k40 al40 in40) rd40)) WrM.reg64 ?_
        xnorm
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (seg_rd (a := a.a.base) (ws := a.a.ws)
          (ea := s.regs.rcx.toBitVec + 48#64) (by xent) k48 al48 in48) rd48)) WrM.reg64 ?_
        xnorm
        have hbeqU : (a.a.p'.us == a.a.p.us) = true := by
          have h32 : BitVec.setWidth 32 (a.a.ws.getD ((s.regs.rdx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64) =
              BitVec.setWidth 32 (a.a.ws.getD ((s.regs.rcx.toBitVec + 32#64 - a.a.base).toNat / 8) 0#64) := by
            assumption
          exact beq_iff_eq.mpr ((ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.us_iff vU' vU hus' hus).mp h32)
        clear k16' k24' k16 k24 al16' al24' al16 al24 in16' in24' in16 in24 rd16' rd24' rd16 rd24
        clear vI' vI lI' lI nI' nI sgI' sgI
        clear k32' k32 al32' al32 in32' in32 rd32' rd32 rd32'4 rd324 vU' vU hmem
        xstep
        xcallRe (LpsSeg.seg2_meets hlps) with
          (⟨a.a.pbase, a.a.pws,
            a.a.ws.getD ((s.regs.rdx.toBitVec + 40#64 - a.a.base).toNat / 8) 0#64,
            ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx a.a.pbase (segW a.a.base a.a.ws (a.a.Q' + 40)) a.a.p'.params,
            a.a.p'.params.length,
            a.a.base, a.a.ws,
            a.a.ws.getD ((s.regs.rcx.toBitVec + 40#64 - a.a.base).toNat / 8) 0#64,
            ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx a.a.base (segW a.a.base a.a.ws (a.a.Q + 40)) a.a.p.params,
            a.a.p.params.length⟩ : LpsSeg.LS2)
        case room => exact (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat
        case hroom => rw [hr40]; omega
        case hD => have := s.regs.rsp.toBitVec.isLt; rw [hr40]; omega
        case hmem =>
          simp only [Reg64s.get64, LpsSeg.segC2, lendC, sepConj_emp]
          first
            | xent
            | (rw [hlo40]; xent)
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; omega
        case hdf => first | rfl | exact hdf | assumption
        case hargs =>
          exact ⟨rfl, lP', rfl, lP, fun h => ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_addr sgP' hpb8 hpw64 vP' h,
            fun h => ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_addr sgP hb8 hw64 vP h, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_bound sgP',
            ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_bound sgP, nP', nP⟩
        case hacc =>
          exact ⟨ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_rd sgP' hpb8 hpw64 vP' hpxa, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_rd sgP hb8 hw64 vP hxa⟩
        case hstk =>
          have hb := (harea.below (n := 48) (by omega)).guard (slack := 0) (by
            rw [toNat_sub_k (by decide) (by omega)]; omega)
          simp only [Reg64s.get64]
          rwa [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48
            from sub40_sub8 _]
        case hend => intro ra' a' s' he hm'; exact he.elim
        case hret =>
          intro s2 hres2
          obtain ⟨hrax2, -⟩ := hres2
          simp only [LpsSeg.LS2.a, LpsSeg.LS2.b,
            ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.segIx_eq_iff2 sgP' sgP hpb8 hb8] at hrax2
          have hvP := congrArg BitVec.toNat hrax2
          rw [ite_toNat] at hvP
          xstep
          ·
            have hpeq : ¬ a.a.p'.params = a.a.p.params := of_decide_eq_false (resB_false hvP (by assumption))
            have hbeqP : (a.a.p'.params == a.a.p.params) = false := by
              first
                | simpa using hpeq
                | (simp only [beq_eq_false_iff_ne]; exact hpeq)
                | exact decide_eq_false hpeq
            clear hvP hrax2
            xrun hk
            xend
            refine pr_ret T (s.regs.rsp.toBitVec - 40#64) false a.σ a.x a.φ a.rt
              (by rw [← hsp, sub40_add40]) (by rw [sub40_add48]) (by first | rfl | exact hdf | assumption)
              ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩
              hkept (by rw [← hsp]; omega)
              (ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_par hbeqI hbeqU hbeqP a.σ) rfl hrep (ConLecheX86.F2.Prove.F11.IGeom.refl T _) hka
              (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) (Nat.le_refl _) hroom rfl
              (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.r12.toBitVec)
              (w4 := s.regs.r13.toBitVec) (w5 := s.regs.r8.toBitVec) ?_
            rw [Nat.sub_self, memRegion_zero, emp_sepConj, sub40_add40, sub40_add32, sub40_add24, sub40_add16,
              sub40_add8]
            rw [hlo40] at hm
            simp only [LpsSeg.segC2, lendC, sepConj_emp] at hm
            xsep hm
          ·
            have hpeq : a.a.p'.params = a.a.p.params := of_decide_eq_true (resB_true hvP (by assumption))
            have hbeqP : (a.a.p'.params == a.a.p.params) = true := by
              first
                | simpa using hpeq
                | exact decide_eq_true hpeq
            clear hvP hrax2
            clear k40' k48' k40 k48 al40' al48' al40 al48 in40' in48' in40 in48 rd40' rd48' rd40 rd48
            clear vP' vP lP' lP nP' nP sgP' sgP
            have k0'z : (s.regs.rdx.toBitVec - a.a.base).toNat = a.a.Q' - a.a.base.toNat :=
              ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off0 hRQ' hw64 hdx
            have k0z : (s.regs.rcx.toBitVec - a.a.base).toNat = a.a.Q - a.a.base.toNat :=
              ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off0 hRQ hw64 hcx
            have k8' : (s.regs.rdx.toBitVec + 8#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 8 :=
              ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hdx (by omega)
            have k8 : (s.regs.rcx.toBitVec + 8#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 8 :=
              ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hcx (by omega)
            have al0' : (a.a.Q' - a.a.base.toNat) % 8 = 0 := by
              obtain ⟨hba1, hal1, -⟩ := hRQ'; omega
            have al0 : (a.a.Q - a.a.base.toNat) % 8 = 0 := by
              obtain ⟨hba1, hal1, -⟩ := hRQ; omega
            have al8' : (a.a.Q' - a.a.base.toNat + 8) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by omega)
            have al8 : (a.a.Q - a.a.base.toNat + 8) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by omega)
            have in0' : (a.a.Q' - a.a.base.toNat) / 8 < a.a.ws.length := by
              obtain ⟨hba1, -, hin1⟩ := hRQ'; omega
            have in0 : (a.a.Q - a.a.base.toNat) / 8 < a.a.ws.length := by
              obtain ⟨hba1, -, hin1⟩ := hRQ; omega
            have in8' : (a.a.Q' - a.a.base.toNat + 8) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by omega)
            have in8 : (a.a.Q - a.a.base.toNat + 8) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by omega)
            have rd0' : RdOK s.regs.rdx.toBitVec 8 := RdOK.within hxa (by rw [k0'z]; omega)
            have rd0 : RdOK s.regs.rcx.toBitVec 8 := RdOK.within hxa (by rw [k0z]; omega)
            have rd8' : RdOK (s.regs.rdx.toBitVec + 8#64) 8 := RdOK.within hxa (by rw [k8']; omega)
            have rd8 : RdOK (s.regs.rcx.toBitVec + 8#64) 8 := RdOK.within hxa (by rw [k8]; omega)
            have sgF' : SegList a.a.base a.a.ws (segW a.a.base a.a.ws a.a.Q') a.a.p'.fieldDoms := hP'.2.2.1
            have sgF : SegList a.a.base a.a.ws (segW a.a.base a.a.ws a.a.Q) a.a.p.fieldDoms := hP.2.2.1
            have vF' : (a.a.ws.getD ((s.regs.rdx.toBitVec - a.a.base).toNat / 8) 0#64).toNat =
                segW a.a.base a.a.ws a.a.Q' := by rw [k0'z]; rfl
            have vF : (a.a.ws.getD ((s.regs.rcx.toBitVec - a.a.base).toNat / 8) 0#64).toNat =
                segW a.a.base a.a.ws a.a.Q := by rw [k0z]; rfl
            have lF' : (a.a.ws.getD ((s.regs.rdx.toBitVec + 8#64 - a.a.base).toNat / 8) 0#64).toNat =
                a.a.p'.fieldDoms.length := by
              rw [k8', ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by omega), hP'.2.1]
            have lF : (a.a.ws.getD ((s.regs.rcx.toBitVec + 8#64 - a.a.base).toNat / 8) 0#64).toNat =
                a.a.p.fieldDoms.length := by
              rw [k8, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by omega), hP.2.1]
            simp only [LpsSeg.segC2, lendC, sepConj_emp]
            xstep
            xcallKW hll with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
                ⟨a.a.base, a.a.ws, segW a.a.base a.a.ws a.a.Q', segW a.a.base a.a.ws a.a.Q,
                  a.a.p'.fieldDoms, a.a.p.fieldDoms⟩⟩ : IArgs T LL) (frame := F1)
            case hmem =>
              delta IAt sigLLA
              dsimp only
              first
                | xent
                | (rw [hlo40]; xent)
            case h14 => first | exact h14 | (rw [h14])
            case h15 => first | exact h15 | (rw [h15])
            case hregs => exact ⟨⟨vF', lF', vF, lF, sgF', sgF, hlive', hlive⟩, hb8, hw64⟩
            case hrep => exact hrep
            case htop => exact hφt
            case hlo => exact hlim
            case hneed =>
              show a.lo.toNat + (48 + 0) + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
              rw [hr40]; omega
            case hroom => exact hroom
            case hw => trivial
            case hacc => exact hka
            case hracc => exact hra
            case hxacc => exact hxa
            case harea =>
              have hb := harea.below (n := 48) (by omega)
              simp only [Reg64s.get64]
              rwa [show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48
                from sub40_sub8 _]
            case hal =>
              show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
              rw [hr40]; omega
            case hdf => first | rfl | exact hdf | assumption
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
              · first
                  | exact hsaved.2.2.2.2.1
                  | exact hsaved.2.2.2.2.1.symm
                  | (rw [callEntry_r14']; first | exact hsaved.2.2.2.2.1 | exact hsaved.2.2.2.2.1.symm)
              · first
                  | exact hsaved.2.2.2.2.2
                  | exact hsaved.2.2.2.2.2.symm
                  | (rw [callEntry_r15']; first | exact hsaved.2.2.2.2.2 | exact hsaved.2.2.2.2.2.symm)
              · exact end_any' hm' (by xent)
            case hret =>
              intro s3 v3 σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
              refine wpS_sat_pure (by
                conv =>
                  lhs
                  delta IAt sigLLA
                  dsimp only
                  simp only [sepConj_assoc, sepConj_pure_left_comm]
                exact entails_refl _) (fun hrt3e => ?_)
              subst hrt3e
              cases v3
              case true =>
                xstep 2
                all_goals first
                  | exact absurd (resB_false hres3 (by assumption)) (by decide)
                  | (xrun hk
                     xend
                     refine ConLecheX86.F2.Prove.F11.Iota.PR243.yes_ret T (s.regs.rsp.toBitVec - 40#64) σ3 x3 φ3 a.rt
                       (by rw [← hsp, sub40_add40]) (by rw [sub40_add48])
                       (by first | rfl | exact hdf | assumption)
                       ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
                         hsaved.2.2.2.2.2⟩
                       hkept (by rw [← hsp]; omega) hbeqI hbeqU hbeqP hM3 rfl
                       hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
                       (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.r12.toBitVec)
                       (w4 := s.regs.r13.toBitVec) (w5 := s.regs.r8.toBitVec) ?_
                     rw [Nat.sub_self, memRegion_zero, emp_sepConj, sub40_add40, sub40_add32,
                       sub40_add24, sub40_add16, sub40_add8]
                     xsep hm)
              case false =>
                xstep 2
                all_goals first
                  | exact absurd (resB_true hres3 (by assumption)) (by decide)
                  | (refine wpS_sat_ent ?_ (PartsRelTail.pr_fire_flat T hk L (80 + nd) (32 + nd) (32 + nd)
                      (nd48 nd) (nd48 nd) hsps hlaR hla a R ra t
                      hcn32 hP' hP hb8 hwl hlive' hlive hpdl hcvl hslot hφt hlim
                      (by rw [← hsp]; exact hneed') hroom hra hxa (by rw [← hsp]; exact harea)
                      (by rw [← hsp]; exact hal)
                      hbeqI hbeqU hbeqP σ3 hM3 x3 φ3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk henv3
                      s _ hsaved (by rw [hsp]) (by first | rfl | assumption) hr8
                      (by first | exact hdx | assumption) (by first | exact hcx | assumption)
                      (by first | exact hdi | assumption) (by first | exact hsi | assumption)
                      (by first | exact h14 | assumption) (by first | exact h15 | assumption)
                      (by first | exact hsaved.2.2.2.2.1 | exact hsaved.2.2.2.2.1.symm)
                      (by first | exact hsaved.2.2.2.2.2 | exact hsaved.2.2.2.2.2.symm)
                      (by first | rfl | exact hdf | simpa using hdf)
                      (by first | exact hkept | assumption))
                     xent)
    ·
      xrun hk
      have hieq : ¬ a.a.p'.idx = a.a.p.idx := of_decide_eq_false (resB_false hvI (by assumption))
      have hbeq : (a.a.p'.idx == a.a.p.idx) = false := by
        first
          | simpa using hieq
          | (simp only [beq_eq_false_iff_ne]; exact hieq)
          | exact decide_eq_false hieq
      xend
      refine pr_ret T (s.regs.rsp.toBitVec - 40#64) false a.σ a.x a.φ a.rt
        (by rw [← hsp, sub40_add40]) (by rw [sub40_add48]) (by first | rfl | exact hdf | assumption)
        ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩
        hkept (by rw [← hsp]; omega)
        (ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_idx hbeq a.σ) rfl hrep (ConLecheX86.F2.Prove.F11.IGeom.refl T _) hka
        (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) (Nat.le_refl _) hroom rfl
        (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) (w3 := s.regs.r12.toBitVec)
        (w4 := s.regs.r13.toBitVec) (w5 := s.regs.r8.toBitVec) ?_
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, sub40_add40, sub40_add32, sub40_add24, sub40_add16,
        sub40_add8]
      rw [hlo40] at hm
      simp only [LpsSeg.segC, LpsSeg.segC2, lendC, sepConj_emp] at hm
      xsep hm

end ConLecheX86.F2.Prove.F11.Iota.PartsRel
