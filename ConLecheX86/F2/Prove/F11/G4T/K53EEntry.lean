import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F11.G4T.K53Entry
import ConLecheX86.F2.Prove.F11.G4T.K53ECuts
import ConLecheX86.F2.Prove.F11.G4T.K53EMacros
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.Prove.F11.G4T.K53EntryH
import ConLecheX86.F2.Prove.F11.G4T.K53EntryS
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4T.K53EntryD
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf (spine_model)
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (app_fn_gap)

section EntryEE

variable [XHost] (T : TierI)

set_option hygiene false in
local notation "kQ" => (fun s' : MachineData => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0)) s'
  ((cutsE T nd x R ra t).Tgt ((k53EC T nd).Outcome 0 x R ra t) (2 ^ 64)))

set_option hygiene false in
local notation "kE" => (fun (a : Int64) (s' : MachineData) => Runs a s'
  ((cutsE T nd x R ra t).Tgt ((k53EC T nd).Outcome 0 x R ra t) (2 ^ 64)))

set_option maxHeartbeats 16000000 in
theorem e_fillE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat}
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (tp : BitVec 64) (w : FrW)
    (lw lh I' us' : Handle) (la ma : List Handle) (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t) (hnd : 160 ≤ nd)
    (hmodel : model T x.a x.fe x.σ = kD T x.a x.fe I' us' la ma σ2)
    (himg : ImgOK T x σ2 x2 φ2) (htop : TopOK T x tp)
    (hhead : σ2.store.viewE? lh = some (.const I' us'))
    (hlw : LiveE σ2.store lw) (hmd : LiveE σ2.store x.a.majDom)
    (hnl : Red.numArgsS σ2.store lw 0 = some la.length) (hAl : Red.appArgsAccS σ2.store lw [] = some la)
    (hnm : Red.numArgsS σ2.store x.a.majDom 0 = some ma.length)
    (hAm : Red.appArgsAccS σ2.store x.a.majDom [] = some ma)
    (hlen : la.length = ma.length) (hc32 : la.length < 2 ^ 32)
    (hliveA : AllLiveH σ2.store la) (hliveM : AllLiveH σ2.store ma)
    (hw40 : w.f40.toNat = lw) (hw56 : w.f56.toNat = lh) (hw64 : w.f64.toNat = la.length)
    (hrdi : s.regs.rdi.toBitVec.toNat = 4 * la.length) (henv : x2.env = x.x.env) :
    wpS (List.drop 55 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0) kQ kE s
      (MemC T x t ra R s.regs.rsp.toBitVec x2 φ2 tp (memRegion x.rt (tp.toNat - x.rt.toNat)) w).Satisfies := by
  conv in List.drop 55 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0, List.drop]
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
  have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
        0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
  have hwf : σ2.store.WF2 := himg.rep.1.wf2
  have hrlx := x.rl.isLt
  have htpl := htop.1.le2
  have hrd8 : RdOK (s.regs.rbp.toBitVec + 8#64) 4 := by rw [hbp]; exact RdOK.sub hfix.cok.2.2 8 4 (by decide)
  simp only [MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, CellsU]
  rw [memRegion_split_below h8, ← h14', ← h15', ← hbp]
  xrun hk
  xcallHe hal with (⟨x.rb, tp, x.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
    xnormt
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hargs => exact htop.1
  case hacc =>
    show IbRoomAcc s.regs.r14.toBitVec tp x.rl
    rw [h14']; exact hfix.racc.mono htop.2 htop.1.le2
  case hstk => exact hstk
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept (e_any (by xent) hm')))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = tp := hres1.1
    simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun ⟨hle4, _⟩ => ?_
    rw [hrdi] at hle4 ⊢
    have htal := htop.1.al_top
    have hral := htop.1.al_lim
    have hal8 : (x.rl.toNat - tp.toNat) % 8 = 0 := by lia
    have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
    have hfit1 : tp.toNat + round8 (4 * la.length) ≤ x.rl.toNat := by
      have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.round8_le hle4 hal8; lia
    obtain ⟨hroom1, hrt1⟩ := e_room (n := 4 * la.length) htop.1 hle4
    have hracc1 : IbRoomAcc x.S tp x.rl := hfix.racc.mono htop.2 htop.1.le2
    rw [e_split tp la.length (by lia)]
    refine e_ibl (a := tp) (n := la.length) (by lia) (by xent) (fun old hold => ?_)
    xrun hk
    xcallHe hsf with (⟨⟨σ2.store, x2.img, lw⟩, tp, la.length, old⟩ : ConLecheX86.F2.Prove.F5.Spine.FillArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs =>
      simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨himg.rep.1, hlw, hw40, hrax1, hw64, hnl, hold, by lia⟩
    case hacc =>
      simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h15']
      refine ⟨himg.acc.1.2.1, ?_⟩
      exact hracc1.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    case hstk => exact hstk
    case hend => intro ra' a' s' hg' _; exact hg'.elim
    case hret =>
      intro s4 _
      refine e_takeEx fun args hA4 => ?_
      simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj] at hA4 ⊢
      have hla : args = la := by rw [hAl] at hA4; exact (Option.some.inj hA4).symm
      rw [hla]
      xrun hk
      have hw4 : (w.f64 <<< 2).toNat = 4 * la.length := by
        rw [BitVec.toNat_shiftLeft, hw64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]; lia
      xcallHe hal with (⟨x.rb, tp + BitVec.ofNat 64 (round8 (4 * la.length)), x.rl⟩ : AllocArgs) (frame := F3)
      case hd => decide
      case hmem =>
        simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
        xnormt
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => rfl
      case hargs => exact hroom1
      case hacc =>
        show IbRoomAcc s.regs.r14.toBitVec (tp + BitVec.ofNat 64 (round8 (4 * la.length))) x.rl
        rw [h14']; exact hfix.racc.mono (by rw [hrt1]; have := htop.2; lia) hroom1.le2
      case hstk => exact hstk
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept (e_any (by xent) hm')))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s5 hres5
        have hrax5 : s5.regs.rax.toBitVec = tp + BitVec.ofNat 64 (round8 (4 * la.length)) := hres5.1
        simp only [ibAllocC, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_r14, ConLecheX86.F2.Prove.F11.G4T.K53Erase.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm]
        refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_pureL fun ⟨hle5, _⟩ => ?_
        have hw4' : BitVec.toNat (w.f64 <<< 2) = 4 * la.length := hw4
        rw [hw4'] at hle5 ⊢
        obtain ⟨hroom2, hrt2⟩ := e_room (n := 4 * la.length) hroom1 hle5
        have hracc2 : IbRoomAcc x.S (tp + BitVec.ofNat 64 (round8 (4 * la.length))) x.rl :=
          hfix.racc.mono (by rw [hrt1]; have := htop.2; lia) hroom1.le2
        rw [e_split (tp + BitVec.ofNat 64 (round8 (4 * la.length))) la.length (by lia)]
        refine e_ibl (a := tp + BitVec.ofNat 64 (round8 (4 * la.length))) (n := la.length) (by lia) (by xent)
          (fun old2 hold2 => ?_)
        xrun hk
        have hmd' := hfix.regs.2.2.2.2.2.2.1
        xcallHe hsf with (⟨⟨σ2.store, x2.img, x.a.majDom⟩, tp + BitVec.ofNat 64 (round8 (4 * la.length)), la.length,
          old2⟩ : ConLecheX86.F2.Prove.F5.Spine.FillArgs) (frame := F4)
        case hd => decide
        case hmem =>
          simp only [F5.Spine.spineFillC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hargs =>
          simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨himg.rep.1, hmd, ?_, hrax5, hw64, by rw [hlen]; exact hnm, hold2, by lia⟩
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hmd'
        case hacc =>
          simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h15']
          refine ⟨himg.acc.1.2.1, ?_⟩
          exact hracc2.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
        case hstk => exact hstk
        case hend => intro ra' a' s' hg' _; exact hg'.elim
        case hret =>
          intro s6 _
          refine e_takeEx fun args2 hA6 => ?_
          simp only [F5.Spine.spineFillC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            memRegion_zero, emp_sepConj] at hA6 ⊢
          have hma : args2 = ma := by rw [hAm] at hA6; exact (Option.some.inj hA6).symm
          rw [hma]
          have htm1 : 1 < x.a.tm.length := by rw [hfix.cok.2.1.len]; decide
          have hr1' : s1.regs.rax.toBitVec = tp := hrax1
          have hr5' : s5.regs.rax.toBitVec = tp + BitVec.ofNat 64 (round8 (4 * la.length)) := hrax5
          have hdok : DOK T x σ2 x2 φ2 lh I' us' la ma tp
              { w with f80 := tp, f112 := nx tp la.length } := by
            refine ⟨hmodel, himg, hhead, hw56, hlen, hw64, hc32, hliveA, hliveM, rfl, rfl, ⟨hroom2, ?_⟩, ?_,
              htop.2, htal⟩
            · have := htop.2; rw [hrt2, hrt1]; lia
            · have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.round8_mod (4 * la.length)
              have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.round8_le hle5 (by rw [hrt1]; lia); rw [hrt1] at this hle5; lia
          have hnpc : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.tm.getD 1 0#64 >>> 0))).toNat = x.a.Mc.nPc := by
            have := hfix.cok.2.1.npc
            simp only [TmNPc, lo32] at this
            rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, this]
            have : x.a.Mc.nPc < 2 ^ 32 := by rw [← this]; exact BitVec.isLt _
            lia
          xrun hk
          ·
            rename_i hge
            xcut (.d σ2 x2 φ2 lh I' us' la ma tp { w with f80 := tp, f112 := nx tp la.length })
            · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, hdok, ?_, henv⟩
              simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge
              rw [hnpc, hw64] at hge
              rw [hnpc]; lia
            · rw [hr1', hr5', h14', h15', hbp] at hm
              simp only [DMem, MemC, Fr, Lst, IbRoom, IbList, CellsU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, G0.cells32,
                List.length_map, nx] at hm ⊢
              rw [memRegion_split_below h8, ← hlen]
              xsep hm
          ·
            rename_i hlt
            xcut (.d σ2 x2 φ2 lh I' us' la ma tp { w with f80 := tp, f112 := nx tp la.length })
            · refine ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix, hdok, ?_, henv⟩
              simp only [BitVec.ult, decide_eq_true_eq] at hlt
              rw [hnpc, hw64] at hlt
              rw [hw64]; lia
            · rw [hr1', hr5', h14', h15', hbp] at hm
              simp only [DMem, MemC, Fr, Lst, IbRoom, IbList, CellsU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, G0.cells32,
                List.length_map, nx] at hm ⊢
              rw [memRegion_split_below h8, ← hlen]
              xsep hm

set_option maxHeartbeats 16000000 in
theorem e_spineE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat}
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ1 σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (tp : BitVec 64) (w : FrW)
    (tys ew : List Handle) (lw : Handle) (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t) (hnd : 160 ≤ nd)
    (hs : @stripPis RState T.I x.a.tele.length x.a.f x.σ = .ok (some (tys, lw), x.σ))
    (h1 : tys.mapM (fun b => @eraseFVarTysF2 RState T.I b) x.σ = .ok (ew, σ1))
    (h2 : x.a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (ew, σ2))
    (himg : ImgOK T x σ2 x2 φ2) (htop : TopOK T x tp)
    (hlw : LiveE σ2.store lw) (hw40 : w.f40.toNat = lw) (henv : x2.env = x.x.env) :
    wpS (List.drop 35 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0) kQ kE s
      (MemC T x t ra R s.regs.rsp.toBitVec x2 φ2 tp (memRegion x.rt (tp.toNat - x.rt.toNat)) w).Satisfies := by
  conv in List.drop 35 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0, List.drop]
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
  have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
        0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
  have hwf : σ2.store.WF2 := himg.rep.1.wf2
  obtain ⟨-, -, -, -, -, -, hmd32, -, -, -, -, -, hmd0, -⟩ := hfix.regs
  have hmd : LiveE σ2.store x.a.majDom := hmd0.ext himg.ext
  simp only [MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [memRegion_split_below h8, ← h14', ← h15']
  xrun hk
  xcallHe hsl with (⟨σ2.store, x2.img, lw⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hargs =>
    simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨himg.rep.1, hlw, hw40⟩
  case hacc =>
    simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h15']; exact himg.acc.1.2.1
  case hstk => exact hstk
  case hend => intro ra' a' s' hg' _; exact hg'.elim
  case hret =>
    intro s2 hres2
    simp only [F5.Spine.spineLenC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, emp_sepConj] at hres2 ⊢
    obtain ⟨k2, lh, hk2, hh2, hax2, hdx2, hv2⟩ := hres2
    xrun hk
    xcallHe hsl with (⟨σ2.store, x2.img, x.a.majDom⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hargs =>
      simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨himg.rep.1, hmd, ?_⟩
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hmd32
    case hacc =>
      simp only [F5.Spine.spineLenC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h15']; exact himg.acc.1.2.1
    case hstk => exact hstk
    case hend => intro ra' a' s' hg' _; exact hg'.elim
    case hret =>
      intro s3 hres3
      simp only [F5.Spine.spineLenC2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj] at hres3 ⊢
      obtain ⟨k3, mh, hk3, hh3, hax3, hdx3, hv3⟩ := hres3
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hv2
      obtain ⟨vm, hvm⟩ := Option.isSome_iff_exists.mp hv3
      have hlfl := ConLecheX86.F2.Prove.F5.Spine.live_facts himg.rep.1 hvl
      have hlfm := ConLecheX86.F2.Prove.F5.Spine.live_facts himg.rep.1 hvm
      have htl : ConLecheX86.Prove.Store.fld (hdrAt x2.img.us lh) 0 8 = ConLecheX86.Prove.Store.tagOf (.e vl) :=
        hlfl.1
      have htm : ConLecheX86.Prove.Store.fld (hdrAt x2.img.us mh) 0 8 = ConLecheX86.Prove.Store.tagOf (.e vm) :=
        hlfm.1
      have hlw32 : lw < 2 ^ 32 := hlw.lt32 hwf.toWF
      have hmdl : x.a.majDom < 2 ^ 32 := hmd.lt32 hwf.toWF
      obtain ⟨la, hAl⟩ := appArgs_of_numArgs (lw + 1) [] (Nat.lt_succ_self _) hk2
      obtain ⟨ma, hAm⟩ := appArgs_of_numArgs (x.a.majDom + 1) [] (Nat.lt_succ_self _) hk3
      obtain ⟨hgal, hgfl, hlal⟩ := spine_model T hwf.toWF hlw32 hk2 hh2 hAl
      obtain ⟨hgam, hgfm, hlam⟩ := spine_model T hwf.toWF hmdl hk3 hh3 hAm
      have hidl : s2.regs.rdx.toBitVec.toNat < x2.img.us.length := by rw [hdx2]; lia
      have hidl1 : s2.regs.rdx.toBitVec.toNat + 2 < x2.img.us.length := by rw [hdx2]; lia
      have hidm : s3.regs.rdx.toBitVec.toNat < x2.img.us.length := by rw [hdx3]; lia
      have hidm1 : s3.regs.rdx.toBitVec.toNat + 2 < x2.img.us.length := by rw [hdx3]; lia
      have hacc' : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
        rw [h15']; exact himg.acc.1.2.1
      have hc2 : k2 < 2 ^ 32 := by
        have : k2 ≤ lw := by simpa using e_numArgs_le hwf (lw + 1) (Nat.lt_succ_self _) hk2
        exact Nat.lt_of_le_of_lt this hlw32
      have hliveA : AllLiveH σ2.store la :=
        e_args_live hwf (lw + 1) (Nat.lt_succ_self _) (by simp) hAl
      have hliveM : AllLiveH σ2.store ma :=
        e_args_live hwf (x.a.majDom + 1) (Nat.lt_succ_self _) (by simp) hAm
      xstep 2
      have aL : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64) 1 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR0 hacc' (by lia)
      have aM : RdOK (s.regs.r15.toBitVec + s3.regs.rdx.toBitVec * 4#64) 1 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR0 hacc' (by lia)
      have aL2 : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64 + 8#64) 4 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR (c := 8) hacc' (by lia) (by decide)
      have aM2 : RdOK (s.regs.r15.toBitVec + s3.regs.rdx.toBitVec * 4#64 + 8#64) 4 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR (c := 8) hacc' (by lia) (by decide)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s2.regs.rdx.toBitVec) (us := x2.img.us) (by xent) hidl) (fun rdL => ?_)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s3.regs.rdx.toBitVec) (us := x2.img.us) (by xent) hidm) (fun rdM => ?_)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s2.regs.rdx.toBitVec) (us := x2.img.us) (c := 8) (j := s2.regs.rdx.toBitVec.toNat + 2) (by xent) rfl rfl hidl1) (fun rdL2 => ?_)
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s3.regs.rdx.toBitVec) (us := x2.img.us) (c := 8) (j := s3.regs.rdx.toBitVec.toNat + 2) (by xent) rfl rfl hidm1) (fun rdM2 => ?_)
      xrun hk
      all_goals clear rdL rdM rdL2 rdM2 aL aM aL2 aM2
      ·
        rename_i hne
        rw [hdx2] at hne
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        rw [e_tag, htl] at hne
        xcut (.fls σ2 x2 φ2 tp
          { w with f56 := s2.regs.rdx.toBitVec, f64 := s2.regs.rax.toBitVec, f72 := s3.regs.rdx.toBitVec })
        · exact ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix,
            ⟨model_tag_ne T hs h1 h2 hgfl hgfm hvl hvm (fun h => hne h.1), himg, htop⟩, henv⟩
        · rw [h14', h15'] at hm
          simp only [EMem, MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hm ⊢
          rw [memRegion_split_below h8]
          xsep hm
      ·
        rename_i h4l hne
        rw [hdx3] at hne
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        rw [e_tag, htm] at hne
        xcut (.fls σ2 x2 φ2 tp
          { w with f56 := s2.regs.rdx.toBitVec, f64 := s2.regs.rax.toBitVec, f72 := s3.regs.rdx.toBitVec })
        · exact ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix,
            ⟨model_tag_ne T hs h1 h2 hgfl hgfm hvl hvm (fun h => hne h.2), himg, htop⟩, henv⟩
        · rw [h14', h15'] at hm
          simp only [EMem, MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hm ⊢
          rw [memRegion_split_below h8]
          xsep hm
      ·
        rename_i h4l h4m hne
        rw [hdx2, e_tag, htl] at h4l
        rw [hdx3, e_tag, htm] at h4m
        obtain ⟨I', us', rfl⟩ : ∃ I us, vl = .const I us := by
          cases vl <;> simp [ConLecheX86.Prove.Store.tagOf] at h4l ⊢
        obtain ⟨I, us, rfl⟩ : ∃ I us, vm = .const I us := by
          cases vm <;> simp [ConLecheX86.Prove.Store.tagOf] at h4m ⊢
        have hwl0 : u64At x2.img.us (lh + 2) = pack I' us' := hlfl.2.1
        have hwm0 : u64At x2.img.us (mh + 2) = pack I us := hlfm.2.1
        obtain ⟨hIl, hul⟩ := e_const_kids hwf hvl
        obtain ⟨hIm, hum⟩ := e_const_kids hwf hvm
        have hwl : x2.img.us.getD (lh + 2) 0#32 = BitVec.ofNat 32 I' := unit_lo32 hwl0 (by lia) (by lia)
        have hwm : x2.img.us.getD (mh + 2) 0#32 = BitVec.ofNat 32 I := unit_lo32 hwm0 (by lia) (by lia)
        rw [hdx2, hdx3, hwl, hwm] at hne
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        rw [e_name32 (by lia) (by lia)] at hne
        xcut (.fls σ2 x2 φ2 tp
          { w with f56 := s2.regs.rdx.toBitVec, f64 := s2.regs.rax.toBitVec, f72 := s3.regs.rdx.toBitVec })
        · exact ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix,
            ⟨model_head_ne T hs h1 h2 hgfl hgfm hvl hvm hgal hgam (fun h => hne h.1), himg, htop⟩, henv⟩
        · rw [h14', h15'] at hm
          simp only [EMem, MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hm ⊢
          rw [memRegion_split_below h8]
          xsep hm
      ·
        rename_i h4l h4m heqn hne
        rw [hdx2, e_tag, htl] at h4l
        rw [hdx3, e_tag, htm] at h4m
        obtain ⟨I', us', rfl⟩ : ∃ I us, vl = .const I us := by
          cases vl <;> simp [ConLecheX86.Prove.Store.tagOf] at h4l ⊢
        obtain ⟨I, us, rfl⟩ : ∃ I us, vm = .const I us := by
          cases vm <;> simp [ConLecheX86.Prove.Store.tagOf] at h4m ⊢
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        have hne' : la.length ≠ ma.length := by
          intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [hax2, hax3]; lia
        xcut (.fls σ2 x2 φ2 tp
          { w with f56 := s2.regs.rdx.toBitVec, f64 := s2.regs.rax.toBitVec, f72 := s3.regs.rdx.toBitVec })
        · exact ⟨⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩, hfix,
            ⟨model_head_ne T hs h1 h2 hgfl hgfm hvl hvm hgal hgam (fun h => hne' h.2), himg, htop⟩, henv⟩
        · rw [h14', h15'] at hm
          simp only [EMem, MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hm ⊢
          rw [memRegion_split_below h8]
          xsep hm
      ·
        rename_i h4l h4m heqn heqk
        rw [hdx2, e_tag, htl] at h4l
        rw [hdx3, e_tag, htm] at h4m
        obtain ⟨I', us', rfl⟩ : ∃ I us, vl = .const I us := by
          cases vl <;> simp [ConLecheX86.Prove.Store.tagOf] at h4l ⊢
        obtain ⟨I, us, rfl⟩ : ∃ I us, vm = .const I us := by
          cases vm <;> simp [ConLecheX86.Prove.Store.tagOf] at h4m ⊢
        have hwl0 : u64At x2.img.us (lh + 2) = pack I' us' := hlfl.2.1
        have hwm0 : u64At x2.img.us (mh + 2) = pack I us := hlfm.2.1
        obtain ⟨hIl, hul⟩ := e_const_kids hwf hvl
        obtain ⟨hIm, hum⟩ := e_const_kids hwf hvm
        have hwl : x2.img.us.getD (lh + 2) 0#32 = BitVec.ofNat 32 I' := unit_lo32 hwl0 (by lia) (by lia)
        have hwm : x2.img.us.getD (mh + 2) 0#32 = BitVec.ofNat 32 I := unit_lo32 hwm0 (by lia) (by lia)
        rw [hdx2, hdx3, hwl, hwm, e_name32 (by lia) (by lia)] at heqn
        subst heqn
        have hk23 : k3 = k2 := by have := congrArg BitVec.toNat heqk; rw [hax2, hax3] at this; exact this
        have hlen : la.length = ma.length := by lia
        refine wpS_conseq (fun m hm => ?_) (e_fillE T hk hsf hal x R ra t σ2 x2 φ2 tp
          { w with f56 := s2.regs.rdx.toBitVec, f64 := s2.regs.rax.toBitVec, f72 := s3.regs.rdx.toBitVec }
          lw lh I' us' la ma _ ⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩ hfix hnd
          (model_kD T hs h1 h2 hgfl hgfm hvl hvm hgal hgam hlen) himg htop hvl hlw hmd (hlal ▸ hk2) hAl
          (hlam ▸ hk3) hAm hlen (by lia) hliveA hliveM hw40 hdx2 (by rw [hax2]; lia) ?_ henv)
        · rw [h14', h15'] at hm
          simp only [MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [memRegion_split_below h8]
          xsep hm
        · show (s3.regs.rax.toBitVec * 4#64).toNat = 4 * la.length
          rw [BitVec.toNat_mul, hax3]; simp only [BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 16000000 in
/-- **The test of `lps_eq`'s answer** (from instruction 33 of `b0`, `testl %eax, %eax`): `rax` = 1 exactly when the
two erasures' u32 lists are equal; slot 40 the leaf. -/
theorem e_tstE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat} (hnd : 160 ≤ nd)
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (w : FrW)
    (tys ew et : List Handle) (lw : Handle) (σ1 σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (rt1 rt2 : BitVec 64)
    (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t)
    (hs : @stripPis RState T.I x.a.tele.length x.a.f x.σ = .ok (some (tys, lw), x.σ))
    (h1 : tys.mapM (fun b => @eraseFVarTysF2 RState T.I b) x.σ = .ok (ew, σ1))
    (h2 : x.a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (et, σ2))
    (himg : ImgOK T x σ2 x2 φ2) (htop : TopOK T x rt2)
    (htl : tys.length = x.a.tele.length) (hew : ew.length = tys.length) (het : et.length = x.a.tele.length)
    (hlew : ∀ h ∈ ew, LiveE σ2.store h) (hlet : ∀ h ∈ et, LiveE σ2.store h) (hlw : LiveE σ2.store lw)
    (hnx : (nx x.rt tys.length).toNat = x.rt.toNat + round8 (4 * tys.length))
    (hrt1 : rt1.toNat = (nx x.rt tys.length).toNat + round8 (4 * tys.length))
    (hrt2 : rt2.toNat = rt1.toNat + round8 (4 * x.a.tele.length))
    (hrax : s.regs.rax.toBitVec = if G0.cells32 ew = G0.cells32 et then 1#64 else 0#64)
    (hw40 : w.f40.toNat = lw) (henv : x2.env = x.x.env) :
    wpS (List.drop 33 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0) kQ kE s
      (MemC T x t ra R s.regs.rsp.toBitVec x2 φ2 rt2
        (Lst x.rt (G0.cells32 tys) ∗ Lst (nx x.rt tys.length) (G0.cells32 ew) ∗ Lst rt1 (G0.cells32 et))
        w).Satisfies := by
  conv in List.drop 33 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0, List.drop]
  have hwf : σ2.store.WF2 := himg.rep.1.wf2
  have hj : Lst x.rt (G0.cells32 tys) ∗ Lst (nx x.rt tys.length) (G0.cells32 ew) ∗ Lst rt1 (G0.cells32 et) ⊢
      memRegion x.rt (rt2.toNat - x.rt.toNat) :=
    e_join3 rfl rfl (by simp only [G0.cells32, List.length_map]; exact hnx)
      (by simp only [G0.cells32, List.length_map]; rw [hew]; exact hrt1)
      (by simp only [G0.cells32, List.length_map]; rw [het]; exact hrt2)
  simp only [MemC]
  refine e_sat_conv (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hj))))) ?_
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  by_cases heq : G0.cells32 ew = G0.cells32 et
  · have het' : et = ew := (e_cells32_inj hwf.toWF hwf.toWF hlew hlet heq).symm
    rw [if_pos heq] at hrax
    xstep 2
    · rename_i hz
      rw [hrax] at hz
      exact absurd hz (by decide)
    · rename_i hnz
      refine wpS_conseq (fun m hm => ?_) (e_spineE T hk hsl hsf hal x R ra t σ1 σ2 x2 φ2 rt2 w tys ew lw _
        ⟨hsp, hbx, hbp, h14, h15, (by first | rfl | exact hdf), hkept⟩ hfix hnd hs h1 (het' ▸ h2) himg htop hlw hw40 henv)
      simp only [MemC, Fr] at hm ⊢
      xsep hm
  · rw [if_neg heq] at hrax
    have hne : ew ≠ et := fun h => heq (h ▸ rfl)
    xstep 2
    · rename_i hz
      xcut (.fls σ2 x2 φ2 rt2 w)
      · exact ⟨⟨hsp, hbx, hbp, h14, h15, (by first | rfl | exact hdf), hkept⟩, hfix,
          ⟨model_erase_ne T hs h1 h2 hne, himg, htop⟩, henv⟩
      · simp only [EMem, MemC, Fr] at hm ⊢
        xsep hm
    · rename_i hnz
      rw [hrax] at hnz
      exact absurd hnz (by decide)

set_option maxHeartbeats 16000000 in
/-- **The comparison** (from instruction 28 of `b0`, `movq %rax, %rdx`, after both erasures): `rax` = `rt1`, the
telescope erasure's list; slot 48 the strip erasure's list `nx x.rt |tys|`; slot 40 the leaf. -/
theorem e_cmpE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd : Nat} (hnd : 160 ≤ nd)
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (w : FrW)
    (tys ew et : List Handle) (lw : Handle) (σ1 σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (rt1 rt2 : BitVec 64)
    (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t)
    (hs : @stripPis RState T.I x.a.tele.length x.a.f x.σ = .ok (some (tys, lw), x.σ))
    (h1 : tys.mapM (fun b => @eraseFVarTysF2 RState T.I b) x.σ = .ok (ew, σ1))
    (h2 : x.a.tele.mapM (fun b => @eraseFVarTysF2 RState T.I b) σ1 = .ok (et, σ2))
    (himg : ImgOK T x σ2 x2 φ2) (htop : TopOK T x rt2)
    (htl : tys.length = x.a.tele.length) (hew : ew.length = tys.length) (het : et.length = x.a.tele.length)
    (hlew : ∀ h ∈ ew, LiveE σ2.store h) (hlet : ∀ h ∈ et, LiveE σ2.store h) (hlw : LiveE σ2.store lw)
    (hnx : (nx x.rt tys.length).toNat = x.rt.toNat + round8 (4 * tys.length))
    (hrt1 : rt1.toNat = (nx x.rt tys.length).toNat + round8 (4 * tys.length))
    (hrt2 : rt2.toNat = rt1.toNat + round8 (4 * x.a.tele.length))
    (hrax : s.regs.rax.toBitVec = rt1) (hw40 : w.f40.toNat = lw) (hw48 : w.f48 = nx x.rt tys.length) (henv : x2.env = x.x.env) :
    wpS (List.drop 28 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0) kQ kE s
      (MemC T x t ra R s.regs.rsp.toBitVec x2 φ2 rt2
        (Lst x.rt (G0.cells32 tys) ∗ Lst (nx x.rt tys.length) (G0.cells32 ew) ∗ Lst rt1 (G0.cells32 et))
        w).Satisfies := by
  conv in List.drop 28 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0, List.drop]
  have hc0 := hc
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
  have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
        0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
  obtain ⟨-, -, -, -, hr8, htl32, -⟩ := hfix.regs
  have hrtl := x.rt.isLt
  have hrt2l := rt2.isLt
  have hle2 := htop.1.le2
  have hrt2' := htop.2
  have hr1 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * tys.length)
  have hr2 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * x.a.tele.length)
  have hr8e : t.regs.r8.toBitVec = BitVec.ofNat 64 (G0.cells32 ew).length := by
    apply BitVec.eq_of_toNat_eq
    simp only [G0.cells32, List.length_map, BitVec.toNat_ofNat]
    rw [hr8]; lia
  have hr8t : t.regs.r8.toBitVec = BitVec.ofNat 64 (G0.cells32 et).length := by
    apply BitVec.eq_of_toNat_eq
    simp only [G0.cells32, List.length_map, BitVec.toNat_ofNat]
    rw [hr8]; lia
  simp only [MemC, Fr, Lst, IbList]
  rw [memRegion_split_below h8]
  xrun hk
  xcallHe (e_lps hle) with (⟨nx x.rt tys.length, rt1, G0.cells32 ew, G0.cells32 et⟩ :
      ConLecheX86.Prove.F9.LpsEq.Args) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [lendC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_emp]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hargs =>
    simp only [lendC, ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | exact hw48 | exact hr8e | exact hrax | exact hr8t |
      (simp only [G0.cells32, List.length_map]; lia)
  case hacc =>
    simp only [lendC, ConLecheX86.Prove.F9.LpsEq.lpsEqC]
    have hra := hfix.racc.2.2.2
    refine ⟨RdOK.within_wr hra ?_, RdOK.within_wr hra ?_⟩
    · rw [BitVec.toNat_sub, hnx]; simp only [G0.cells32, List.length_map]; lia
    · rw [BitVec.toNat_sub, hrt1, hnx]; simp only [G0.cells32, List.length_map]; lia
  case hstk => exact hstk
  case hend => intro ra' a' s' hg' _; exact hg'.elim
  case hret =>
    intro s2 hres2
    simp only [lendC, ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, afterCall, MachineData.noMem,
      Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj, sepConj_emp] at hres2 ⊢
    refine wpS_conseq (fun m hm => ?_) (e_tstE T hk hnd hsl hsf hal x R ra t w tys ew et lw σ1 σ2 x2 φ2 rt1 rt2 _
      ⟨hsp, hbx, hbp, h14, h15, (by first | rfl | exact hdf), hkept⟩ hfix hs h1 h2 himg htop htl hew het hlew hlet
      hlw hnx hrt1 hrt2 hres2.1 hw40 henv)
    simp only [MemC, Fr, Lst, IbList]
    rw [memRegion_split_below h8]
    xsep hm

set_option maxHeartbeats 16000000 in
/-- **The erasures** (from instruction 20 of `b0`, `movq %rax, 40(%rsp)`): the state right after `ib_strip_pis`
answered `some (tys, lw)`. The memory is the cut table's `MemC` with the room's top after the strip's list
(`nx x.rt |tys|`) and the list itself (with its pad) as the used part; the image and the knot's fuel as at the
entry; the slots 40..112 any (`w`). `hrep` is the entry's `KRep` (`Fix` does not keep it); `hfit` says that the
strip's list fits below the room's limit without wrapping (G0's `IbOut` gives only `IbRoomOK` at the new top). -/
theorem e_eraseE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd nde : Nat} (hne : 160 + nde ≤ nd)
    (her : (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nde).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase"))
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (w : FrW)
    (tys : List Handle) (lw : Handle) (s : MachineData)
    (hc : CRegs T x t s) (hfix : Fix T nd x t) (hrep : KRep T.V x.fe x.x x.σ)
    (hs : @stripPis RState T.I x.a.tele.length x.a.f x.σ = .ok (some (tys, lw), x.σ))
    (htl : tys.length = x.a.tele.length) (hlt : AllLiveH x.σ.store tys) (hlw : LiveE x.σ.store lw)
    (hfit : x.rt.toNat + round8 (4 * tys.length) ≤ x.rl.toNat)
    (hrax : s.regs.rax.toBitVec.toNat = lw) (hrdx : s.regs.rdx.toBitVec = x.rt) :
    wpS (List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0) kQ kE s
      (MemC T x t ra R s.regs.rsp.toBitVec x.x x.φ (nx x.rt tys.length) (Lst x.rt (G0.cells32 tys)) w).Satisfies := by
  conv in List.drop 20 ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 => dsimp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0, List.drop]
  obtain ⟨hsp, hbx, hbp, h14, h15, hdf, hkept⟩ := hc
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hneed := hfix.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hal16 := hfix.al
  have h152 : (t.regs.rsp.toBitVec - 152#64).toNat = t.regs.rsp.toBitVec.toNat - 152 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs152 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 152 := by rw [hsp]; exact h152
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr2, hsw2⟩ := hfix.area.guard (slack := 160) (by lia)
  have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
    have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 160) =
        0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr2.within (by rw [e0]; simp), hsw2.within (by rw [e0]; simp)⟩
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 160) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hwf : x.σ.store.WF2 := hrep.1.wf2
  obtain ⟨-, -, -, hrcx, hr8, htl32, -, -, -, -, -, -, -, -, hlt0, -⟩ := hfix.regs
  have hrt := x.rt.isLt
  have hrll := x.rl.isLt
  have hroom0 := hfix.room
  have hr8n : round8 (4 * tys.length) = round8 (4 * x.a.tele.length) := by rw [htl]
  have hnx : (nx x.rt tys.length).toNat = x.rt.toNat + round8 (4 * tys.length) := nx_toNat (by lia)
  have hroom : IbRoomOK x.rb (nx x.rt tys.length) x.rl := by
    obtain ⟨h1, h2, h3, h4⟩ := hroom0
    refine ⟨by rw [hnx]; lia, by rw [hnx]; lia, ?_, h4⟩
    rw [hnx]; unfold round8; lia
  simp only [MemC, Fr, Lst]
  xrun hk
  refine ConLecheX86.F2.Prove.F11.wpS_callIE_lend _ (F := ?F1)
    (fun _ _ _ _ _ => (SepProp.NoRO.pure _).sepConj ((words32_noRO _ _).sepConj (SepProp.NoRO.memRegion _ _)))
    ?htgt her (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, nx x.rt tys.length, x.rl, ⟨x.rt, tys⟩⟩ :
      IArgs T K53Erase.Args) (IbList x.rt (G0.cells32 tys)) (pointsToWords32RO x.rt (G0.cells32 tys)) emp
    ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
    ?hdf ?hret ?hend
  case htgt => xtgt
  case hxargs => trivial
  case hl => exact lends_words32 _ _
  case hx =>
    rw [sepConj_emp]
    refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.hsRO_intro (e_cells32_map hwf.toWF hlt) ?_
    refine RdOK.within_wr hfix.racc.2.2.2 ?_
    simp only [G0.cells32, List.length_map, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]
    have := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * tys.length)
    lia
  case hdup => rw [sepConj_emp]; exact SepProp.entails_refl _
  case hmem =>
    delta IAt
    simp only [sepConj_emp]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    simp only [K53Erase.sig, K53Erase.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrdx, by rw [hr8, htl], by rw [htl]; exact htl32, hlt⟩
  case hrep => exact hrep
  case htop => exact hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + nde + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hfix.acc
  case hracc => exact hfix.racc.mono (by rw [hnx]; lia) (by rw [hnx]; lia)
  case hxacc => trivial
  case harea => exact harea
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (e_any (by xent) hm')))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
    have hx1' : x1.env = x.x.env := hx1
    refine e_sat_pure (by
      conv =>
        lhs
        delta IAt
        simp only [K53Erase.sig, K53Erase.out, sepConj_emp, sepConj_assoc, sepConj_pure_left_comm]
      exact SepProp.entails_refl _) (fun hp1 => ?_)
    obtain ⟨hrax1, hvl, hrt1e⟩ := hp1
    dsimp only [ConLecheX86.F2.Prove.F11.G4T.K53Erase.model, K53Erase.sig, K53Erase.res] at hrax1 hvl hrt1e hrt1 hroom1 hφ1 hrep1
    dsimp only [ConLecheX86.F2.Prove.F11.G4T.K53Erase.model, K53Erase.sig, K53Erase.res] at hgeo1 hka1 hext1 hM1 hres1
    have hrt1n : rt1.toNat = x.rt.toNat + 2 * round8 (4 * tys.length) := by rw [hrt1e, hnx]; lia
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrax1 ⊢
    xrun hk
    refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) her
      (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.lo, x.lim, x.rb, rt1, x.rl, ⟨x.a.teleA, x.a.tele⟩⟩ : IArgs T K53Erase.Args)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem =>
      delta IAt
      simp only [CellsU, K53Erase.sig, K53Erase.cells]
      xent
    case h14 => exact h14'
    case h15 => exact h15'
    case hregs =>
      simp only [K53Erase.sig, K53Erase.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hrcx, hr8, htl32, fun a ha => (hlt0 a ha).ext hext1⟩
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + nde + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hfix.racc.mono (show x.rt.toNat ≤ rt1.toNat by lia) hroom1.le2
    case hxacc => trivial
    case harea => exact harea
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (e_any (by xent) hm')))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s2 et σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hx2
      have henv2 : x2.env = x.x.env := (show x2.env = x1.env from hx2).trans hx1'
      refine e_sat_pure (by
        conv =>
          lhs
          delta IAt
          simp only [K53Erase.sig, K53Erase.out, K53Erase.cells, sepConj_assoc, sepConj_pure_left_comm]
        exact SepProp.entails_refl _) (fun hp2 => ?_)
      obtain ⟨hrax2, het, hrt2e⟩ := hp2
      dsimp only [ConLecheX86.F2.Prove.F11.G4T.K53Erase.model, K53Erase.sig, K53Erase.res] at hrax2 het hrt2e hrt2 hroom2 hφ2 hrep2
      dsimp only [ConLecheX86.F2.Prove.F11.G4T.K53Erase.model, K53Erase.sig, K53Erase.res] at hgeo2 hka2 hext2 hM2 hres2
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrax2 ⊢
      have himg : ImgOK T x σ2 x2 φ2 :=
        ⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2, ConLecheX86.Model.Store.Ext.trans hext1 hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)⟩
      have htop : TopOK T x rt2 := ⟨hroom2, by lia⟩
      have hlw2 : LiveE σ2.store lw := hlw.ext (ConLecheX86.Model.Store.Ext.trans hext1 hext2)
      refine wpS_conseq (fun m hm => ?_) (e_cmpE T hk (by lia) hle hsl hsf hal x R ra t
        { w with f40 := s.regs.rax.toBitVec, f48 := s1.regs.rax.toBitVec } tys v et lw σ1 σ2 x2 φ2 rt1 rt2 _
        ⟨hsp, hbx, hbp, h14, h15, rfl, hkept⟩ hfix hs hM1 hM2 himg htop htl hvl het
        (fun a ha => (hres1 a ha).ext hext2) hres2 hlw2 hnx hrt1e hrt2e hrax2 hrax hrax1 henv2)
      simp only [MemC, Fr, Lst, CellsU, G0.cells32, List.length_map, hvl, het] at hm ⊢
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entryE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd nde : Nat} (hne : 160 + nde ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (her : (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nde).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase"))
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T nd x R ra t).Region ((k53EC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hsaved, hdf, hkept, hal16, hargs, hacc, -⟩ := hpre
  subst hst
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  rw [k53_pre_eq, cells_open]
  obtain ⟨hdi, hsi, hdx, hcx, hr8, htl32, hr9lo, hr9hi, hshape, hfts, hplv, hlvls, hmd, hf, htele, hftsl,
    hpfvs, hds⟩ := id hregs
  have hnd160 : 160 ≤ nd := by lia
  have h152 : x.lo.toNat + 152 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hr64 := s.regs.rsp.toBitVec.isLt
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 160) (by lia)
  refine wpS_pure_x' (φ := CellsOK x.a) (by xent) (fun hcok => ?_)
  have hlo160 : memRegion x.lo ((s.regs.rsp.toBitVec - 152#64).toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 160#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 160#64).toNat - x.lo.toNat) := by
    have hs1 : (s.regs.rsp.toBitVec - 152#64).toNat = s.regs.rsp.toBitVec.toNat - 152 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hs2 : (s.regs.rsp.toBitVec - 160#64).toNat = s.regs.rsp.toBitVec.toNat - 160 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [memRegion_split_below (n := 8) (by lia), hs1, hs2,
      show s.regs.rsp.toBitVec - 152#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec.toNat - 152 - 8 - x.lo.toNat = s.regs.rsp.toBitVec.toNat - 160 - x.lo.toNat by lia]
  rw [show (s.noMem.regs.rsp.toBitVec.toNat - x.lo.toNat) = (s.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl,
    frame19 h152, hlo160,
    memRegion_eight (s.regs.rsp.toBitVec - 112#64), memRegion_eight (s.regs.rsp.toBitVec - 104#64),
    memRegion_eight (s.regs.rsp.toBitVec - 96#64), memRegion_eight (s.regs.rsp.toBitVec - 88#64),
    memRegion_eight (s.regs.rsp.toBitVec - 80#64), memRegion_eight (s.regs.rsp.toBitVec - 72#64),
    memRegion_eight (s.regs.rsp.toBitVec - 64#64), memRegion_eight (s.regs.rsp.toBitVec - 56#64),
    memRegion_eight (s.regs.rsp.toBitVec - 48#64), memRegion_eight (s.regs.rsp.toBitVec - 40#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v40 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v48 =>
    ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v56 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v64 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v72 =>
    ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v80 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v88 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v96 =>
    ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v104 => ConLecheX86.F2.Prove.F11.G4T.K53Erase.wpS_sepExists fun v112 => ?_
  have hrd944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  simp only [IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← h14, ← h15]
  xrun hk
  have hwf : x.σ.store.WF2 := hrep.1.wf2
  have hwfI : (@IndCtx.store RState T.I x.σ).WF2 := by rw [T.store_eq]; exact hwf
  have hfI : ((@IndCtx.store RState T.I x.σ).viewE? x.a.f).isSome := by rw [T.store_eq]; exact hf
  xcallHe hsp with (⟨x.σ, x.x.img, x.rb, x.rt, x.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero, IbRoom]
    rw [show s.regs.rsp.toBitVec - 152#64 - 8 = s.regs.rsp.toBitVec - 160#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 152#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hwfI, by rw [T.store_eq]; exact hrep.1.arena⟩, by rw [hr9hi]; exact hfI, hroom⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [h15]; exact hka.1.2.1, by rw [h14]; exact hra⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 152#64 - 8)
    have e0 : s.regs.rsp.toBitVec - 152#64 - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - 160#64) =
        0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (sat_end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]
    · rw [F7.callEntry_r15]
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      memRegion_zero, emp_sepConj] at hres1 ⊢
    obtain ⟨r, hr, hrax, hrdx⟩ := hres1
    rw [hr8, hr9hi] at hr
    refine wpS_ex2' (fun r' => ?_)
    refine wpS_pure_x' (by xent) (fun hr' => ?_)
    rw [hr8, hr9hi, hr] at hr'
    have hre : r' = r := by simp only [Except.ok.injEq, Prod.mk.injEq] at hr'; exact hr'.1.symm
    obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e152⟩ := fr_addr s.regs.rsp.toBitVec
    cases hsp' : r with
    | none =>
      have hrax0 : s1.regs.rax.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hrax, hsp']; rfl
      rw [hre, hsp']
      simp only [G0.StripOut]
      xrun hk
      xcut (.fls x.σ x.x x.φ x.rt ⟨v112, v104, v96, v88, v80, v72, v64, v56, v48, v40⟩)
      · exact ⟨⟨rfl, hdi, hdx, rfl, rfl, by first | rfl | exact hdf, by first | exact hkept | rfl⟩,
          ⟨h14, h15, hregs, hφ, hlim, hneed', hroom, hka, hra, harea, hal16, hcok, hsaved⟩,
          ⟨model_none T (by rw [← hsp']; exact hr), ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩,
            ⟨hroom, Nat.le_refl _⟩⟩, rfl⟩
      · simp only [EMem, MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, ConLecheX86.F2.Prove.F11.G0.Arena, Nat.sub_self, memRegion_zero,
          emp_sepConj]
        simp only [ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom] at hm
        rw [e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e152, hlo160, ← h14, ← h15]
        xsep hm
    | some p =>
      obtain ⟨tys, lw⟩ := p
      have hs : @stripPis RState T.I x.a.tele.length x.a.f x.σ = .ok (some (tys, lw), x.σ) := by
        rw [← hsp']; exact hr
      have hsm := @G0.StripModel.stripPis_ok RState T.I x.σ hwfI.toWF x.a.tele.length x.a.f hfI
      rw [T.store_eq] at hsm
      have hP : G0.StripModel.stripP x.σ.store 7 x.a.tele.length x.a.f = some (tys, lw) := by
        rw [hs] at hsm; simp only [Except.ok.injEq, Prod.mk.injEq] at hsm; exact hsm.1.symm
      obtain ⟨htl, hlt⟩ := stripP_facts hwf _ hf hP
      have hlw : LiveE x.σ.store lw := G0.StripModel.stripP_body_view hwf.toWF _ hf hP
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hlw
      obtain ⟨-, -, hl1, -, hl32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvl
      have hrax' : s1.regs.rax.toBitVec.toNat = lw := by rw [hrax, hsp']; rfl
      have hraxnz : s1.regs.rax.toBitVec ≠ 0#64 := by
        intro h; rw [h] at hrax'; simp only [BitVec.toNat_zero] at hrax'; lia
      have hrdx' : s1.regs.rdx.toBitVec = x.rt := hrdx (by rw [hsp']; rfl)
      rw [hre, hsp']
      simp only [G0.StripOut, G0.IbOut]
      refine wpS_pure_x' (by xent) (fun hroom1 => ?_)
      refine wpS_of_sat' (φ := x.rt.toNat + round8 (4 * tys.length) < 2 ^ 64) (fun m hm => ?_) (fun hnw => ?_)
      · exact strip_nowrap' (by lia) hroom.le2 (Satisfies.mono (by xent) hm)
      have hfit : x.rt.toNat + round8 (4 * tys.length) ≤ x.rl.toNat := by
        have h1 := hroom1.le2
        have e := nx_toNat (a := x.rt) (n := tys.length) hnw
        simp only [nx] at e
        rw [e] at h1; exact h1
      xstep 2
      case ht =>
        exfalso
        rename_i hz
        exact hraxnz (by simpa using hz)
      refine wpS_conseq (fun m hm => ?_) (e_eraseE T hk hne her hle hsl hsf hal x R ra s
        ⟨v112, v104, v96, v88, v80, v72, v64, v56, v48, v40⟩ tys lw _
        ⟨rfl, hdi, hdx, rfl, rfl, by first | rfl | exact hdf, by first | exact hkept | rfl⟩
        ⟨h14, h15, hregs, hφ, hlim, hneed', hroom, hka, hra, harea, hal16, hcok, hsaved⟩ hrep hs htl hlt hlw hfit
        hrax' hrdx')
      have hl : (G0.cells32 tys).length = tys.length := by simp [G0.cells32]
      simp only [MemC, Fr, IbRoom, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Lst, nx, ConLecheX86.F2.Prove.F11.G0.Arena]
      simp only [ConLecheX86.F2.Prove.F11.G0.Arena, IbRoom] at hm
      rw [hl, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120, e128, e136, e144, e152, hlo160, ← h14, ← h15]
      xsep hm

theorem reg_entryE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.K53Erase.k53Code k) {nd nde : Nat} (hne : 160 + nde ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (her : (ConLecheX86.F2.Prove.F11.G4T.K53Erase.eraseEC T nde).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase"))
    (hle : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hsl : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    RegEntryE T nd :=
  fun x R ra t => r_entryE T hk hne hsp her hle hsl hsf hal x R ra t

end EntryEE

end ConLecheX86.F2.Prove.F11.G4T.K53
