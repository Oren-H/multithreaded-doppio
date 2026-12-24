import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsFill

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.Prove.F11.Dread.SlotsModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots (code)

set_option linter.unusedVariables false

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_npc {k : Nat} (hk : XInfixAt F2.Prove.F11.Code.IbClassReadSlots.code k) {nd : Nat} (hnd : 144 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T)
    (dom body mdom nm us : Handle) (npc : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.npc i dom body mdom nm us npc g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, ok, fx, ⟨hjn, hinv, hve, hg48, hg56⟩,
    ⟨⟨u, hpr⟩, hlast, hml, hfn, hg64, hg72, hg80⟩, hrax, hnpc⟩ := hpre
  have hS : s.regs.r14.toBitVec = a.S := by rw [h14]; exact fx.S
  have hB : s.regs.r15.toBitVec = a.B := by rw [h15]; exact fx.B
  have hneed := fx.need
  have ht136 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := fx.area.guard (slack := 144) (by lia)
  have e144 : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e144] at hsr hsw
  simp only [MemI, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom]
  rw [← hsp, ← hS]
  xnormt
  xrun hk
  have hwf : i.σ.store.WF := ok.rep.1.wf
  obtain ⟨-, -, -, -, hm32⟩ := sl_live ok.rep.1 hml
  have hkl := appArgsP_length hwf mdom hml
  have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by have := fx.slack; lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by have := fx.al; lia
  have hrt := ok.top
  have hrl := a.rl.isLt
  have htl := ok.room.le2
  xcallHe hal with (⟨a.rb, i.top, a.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, memRegion_zero, emp_sepConj, IbRoom]
    rw [memRegion_split_below (n := 8) h8]
    xnormt
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs => exact ok.room
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec i.top a.rl
    rw [F7.callEntry_r14]; exact ConLecheX86.Prove.F11.Dread.SlotsProof.racc_mono (hS ▸ fx.racc) (by lia) htl
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    have e0 : s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - 8#64) = 0#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.Dread.SlotsProof.sl_end hm' (by xent)
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = i.top := hres1.1
    simp only [ibAllocC, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_r14, ConLecheX86.Prove.F11.Dread.SlotsProof.callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_pureL fun ⟨hle, _⟩ => ?_
    simp only [IbRoom]
    xnormt
    have hK32 : (appArgsP i.σ.store mdom).length < 2 ^ 32 := by lia
    have hk4 : (g.c72 <<< 2).toNat = 4 * (appArgsP i.σ.store mdom).length := by
      rw [hg72, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by lia : (appArgsP i.σ.store mdom).length < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by lia)]; lia
    rw [hk4] at hle
    have hrl8 := ok.room.al_lim
    have htp8 := ok.room.al_top
    have hr8le : round8 (4 * (appArgsP i.σ.store mdom).length) ≤ a.rl.toNat - i.top.toNat :=
      ConLecheX86.Prove.F11.Dread.SlotsProof.round8_le hle (by lia)
    xrun hk
    case ht =>
      rename_i hz
      have hk0 : (appArgsP i.σ.store mdom).length = 0 := by
        have h1 := congrArg BitVec.toNat (hg72.symm.trans hz)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h1
        exact h1
      have hnil : appArgsP i.σ.store mdom = [] := List.length_eq_zero_iff.mp hk0
      xcut (.filled i dom body mdom nm us npc { g with c88 := s.regs.rax.toBitVec, c96 := i.top })
      · refine ⟨⟨hsp, ?_, hkept, h14, h15, hbx, h12, h13⟩, ok, fx, ⟨hjn, hinv, hve, hg48, hg56⟩,
          ⟨⟨u, hpr⟩, hlast, hml, hfn, hg64, hg72, hg80⟩, hrax, rfl, hnpc, ?_, ?_⟩
        · first | rfl | exact hdf
        · rw [hk0]; simpa [round8] using ok.room
        · rw [hk0]; simp only [round8]; lia
      · rw [hk4, hk0, hrax1] at hm
        simp only [MemF, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom, sA, sM]
        rw [hnil]
        simp only [List.length_nil, Nat.mul_zero, show round8 0 = 0 from rfl, u32s, List.map_nil, IbList,
          X86WP.Heap.pointsToWords32_nil, memRegion_zero, emp_sepConj, sepConj_emp, Nat.sub_zero, BitVec.add_zero,
          sA, sM] at hm ⊢
        rw [← hsp, ← hS, memRegion_split_below (n := 8) h8]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia
    rename_i hnz
    have hbnd : i.top.toNat + round8 (4 * (appArgsP i.σ.store mdom).length) ≤ 2 ^ 64 := by lia
    rw [hk4, ConLecheX86.Prove.F11.Dread.SlotsProof.alloc_open i.top _ hbnd]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun ws => ?_
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_pureL fun hws => ?_
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := fx.area.below (n := 144) (by lia)
      rwa [e144] at this
    have hracc : IbRoomAcc a.S i.top a.rl := ConLecheX86.Prove.F11.Dread.SlotsProof.racc_mono fx.racc (by lia) htl
    refine F2.Prove.F7.wpS_callSpineFill T.V (F := ?F) (by xtgt) hsf
      (⟨a.S, a.B, a.fe, i.x, i.σ, i.φ, false, a.lo, a.lim, ()⟩ : KArgs T.V Unit) i.x i.σ i.φ emp mdom i.top
      (appArgsP i.σ.store mdom).length ws ?hmem ?h14 ?h15 ?hrdi ?hrsi ?hrdx ?he ?hk ?hold ?hbuf ?hwr ?hrep ?hacc
      ?harea ?hlo8 ?hal ?hdf ?hret
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
      rw [memRegion_split_below (n := 8) h8, ← hS]
      xnormt
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hrdi =>
      show g.c64.toNat = mdom
      rw [hg64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    case hrsi => exact hrax1
    case hrdx =>
      show g.c72.toNat = _
      rw [hg72, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    case he => exact hml
    case hk => simpa using numArgsS_eq hwf mdom hml 0
    case hold => exact hws
    case hbuf => lia
    case hwr => exact hracc.2.2.2.within (by simp; lia)
    case hrep => exact ok.rep
    case hacc => exact ok.acc
    case harea => exact harea8
    case hlo8 => exact h8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hret =>
      intro s2 args hargs
      rw [appArgsAccS_eq hwf mdom hml, List.append_nil] at hargs
      obtain rfl := Option.some.inj hargs
      simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
      xrun hk
      xcut (.filled i dom body mdom nm us npc { g with c88 := s.regs.rax.toBitVec, c96 := i.top })
      · refine ⟨⟨hsp, rfl, hkept, h14, h15, hbx, h12, h13⟩, ok, fx, ⟨hjn, hinv, hve, hg48, hg56⟩,
          ⟨⟨u, hpr⟩, hlast, hml, hfn, hg64, hg72, hg80⟩, hrax, rfl, hnpc, ?_, by lia⟩
        have e := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (a := i.top) (i := round8 (4 * (appArgsP i.σ.store mdom).length)) (by lia)
        have := ConLecheX86.Prove.F11.Dread.SlotsProof.round8_mod (4 * (appArgsP i.σ.store mdom).length)
        have := ok.room.le1
        exact ⟨by rw [e]; lia, by rw [e]; lia, by rw [e]; lia, ok.room.al_lim⟩
      · rw [hrax1, hS] at hm
        simp only [MemF, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom, sA, sM, IbList, u32s, p32_eq] at hm ⊢
        rw [← hsp]
        xnormt
        xsep hm
      · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

set_option maxHeartbeats 8000000 in
theorem r_filled {k : Nat} (hk : XInfixAt F2.Prove.F11.Code.IbClassReadSlots.code k) {nd : Nat}
    (hnd : 144 ≤ nd)
    (a : IArgs T SlotsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : It T)
    (dom body mdom nm us : Handle) (npc : Nat) (g : ConLecheX86.Prove.F11.Dread.SlotsProof.VC) :
    (cuts T nd a R ra t).Region ((slotsC T nd).Outcome 0 a R ra t) (.filled i dom body mdom nm us npc g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h12, h13⟩, ok, fx, ⟨hjn, hinv, hve, hg48, hg56⟩,
    ⟨⟨u, hpr⟩, hlast, hml, hfn, hg64, hg72, hg80⟩, hg88, hg96, hnpc, hroom', htop'⟩ := hpre
  have hS : s.regs.r14.toBitVec = a.S := by rw [h14]; exact fx.S
  have hneed := fx.need
  have ht136 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := fx.area.guard (slack := 144) (by lia)
  have e144 : t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e144] at hsr hsw
  have hlen := ok.len
  have hplen := ok.plen
  have hrt := ok.top
  have hrl := a.rl.isLt
  have htl := ok.room.le2
  have hcj := motPosOf_length_le i.sls
  have hr13 : s.regs.r13.toBitVec.toNat = a.rt.toNat + 24 * i.j := by
    rw [h13]; exact ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
  have hw13 : WrOK s.regs.r13.toBitVec 24 := by
    refine fx.racc.2.2.2.within ?_
    have := fx.room2
    simp only [BitVec.toNat_sub]; lia
  have hc32 : (motPosOf i.sls).length < 2 ^ 32 := by have := fx.n32; lia
  have hq4 : BitVec.ofNat 64 (4 * (motPosOf i.sls).length) = s.regs.r12.toBitVec * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hr8 := ConLecheX86.Prove.F11.Dread.SlotsProof.le_round8 (4 * a.a.n)
  have hq : (a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64).toNat =
      a.rt.toNat + 24 * a.a.n + 4 * (motPosOf i.sls).length := by
    rw [← hq4, ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)]; lia), ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)]
  have hqr : (a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64 - a.rt).toNat =
      24 * a.a.n + 4 * (motPosOf i.sls).length := by
    rw [BitVec.toNat_sub, hq, show 2 ^ 64 - a.rt.toNat + (a.rt.toNat + 24 * a.a.n + 4 * (motPosOf i.sls).length) =
      24 * a.a.n + 4 * (motPosOf i.sls).length + 2 ^ 64 by lia, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  have hwq : WrOK (a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64) 4 := by
    refine fx.racc.2.2.2.within ?_
    have := fx.room2
    rw [hqr]; lia
  have hwf : i.σ.store.WF := ok.rep.1.wf
  obtain ⟨-, -, -, -, hm32⟩ := sl_live ok.rep.1 hml
  have hkl := appArgsP_length hwf mdom hml
  have hK32 : (appArgsP i.σ.store mdom).length < 2 ^ 32 := by lia
  obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hwf hve (Or.inr (Or.inr rfl))
  obtain ⟨-, -, -, -, hd32⟩ := sl_live ok.rep.1 hdl
  have hfl : LiveE i.σ.store (appFnP i.σ.store mdom) := by
    show (i.σ.store.viewE? (appFnP i.σ.store mdom)).isSome; rw [hfn]; rfl
  obtain ⟨-, -, -, -, hf32⟩ := sl_live ok.rep.1 hfl
  have hnm : @LT.lt Nat _ nm (appFnP i.σ.store mdom) :=
    hwf.kids_lt (node_of_viewE hfn) nm (by simp [Node.kids])
  have hus : @LT.lt Nat _ us (appFnP i.σ.store mdom) :=
    hwf.kids_lt (node_of_viewE hfn) us (by simp [Node.kids])
  have hnm32 : @LT.lt Nat _ nm (2 ^ 32) := by lia
  have hus32 : @LT.lt Nat _ us (2 ^ 32) := by lia
  have hfits : SlotFits (.motive ⟨nm, us, (appArgsP i.σ.store mdom).take npc⟩) := by
    refine ⟨hnm32, hus32, by rw [List.length_take]; lia, fun h hh => ?_⟩
    exact Nat.lt_trans (appArgsP_live hwf mdom hml h (List.mem_of_mem_take hh)).2 hm32
  have hwf' : (T.I.store i.σ).WF := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hwf
  have hdl' : LiveX (T.I.store i.σ) dom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hdl
  have hpr' : (T.I.store i.σ).viewE? (piResP (T.I.store i.σ) dom) = some (.sort u) := by
    rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hpr
  have hlast' : (piTysP (T.I.store i.σ) dom).getLast? = some mdom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hlast
  have hml' : LiveX (T.I.store i.σ) mdom := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hml
  have hfn' : (T.I.store i.σ).viewE? (appFnP (T.I.store i.σ) mdom) = some (.const nm us) := by
    rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hfn
  have hve' : (T.I.store i.σ).viewE? i.e = some (.forallE dom body) := by rw [ConLecheX86.F2.Prove.F11.TierI.store_eq]; exact hve
  have hslot := @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.slot_motive RState T.I a.a.p a.fe a.a.p.nP (motPosOf i.sls) (a.a.p.nP + i.j) dom i.σ hwf' hdl'
    hd32 u hpr' mdom hlast' hml' hm32 nm us hfn' npc hnpc
  rw [ConLecheX86.F2.Prove.F11.TierI.store_eq] at hslot
  have hg72n : g.c72.toNat = (appArgsP i.σ.store mdom).length := by
    rw [hg72, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have cx1 : g.c72.ult g.c88 = false →
      BitVec.setWidth 32 g.c88 = BitVec.ofNat 32 (min npc (appArgsP i.σ.store mdom).length) := by
    intro h
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hg88]
    rw [hg72n, hg88] at h
    lia
  have cx2 : g.c72.ult g.c88 = true →
      BitVec.setWidth 32 g.c72 = BitVec.ofNat 32 (min npc (appArgsP i.σ.store mdom).length) := by
    intro h
    simp only [BitVec.ult, decide_eq_true_eq] at h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hg72n]
    rw [hg72n, hg88] at h
    lia
  have hnm' : BitVec.setWidth 32 g.c80 = BitVec.ofNat 32 nm := by
    rw [hg80]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hus' : BitVec.setWidth 32 (g.c80 >>> 32) = BitVec.ofNat 32 us := by
    rw [hg80]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  have hbx32 : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.ofNat 32 i.j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hbx, BitVec.toNat_ofNat]
  have e1 : a.rt + BitVec.ofNat 64 (24 * (i.j + 1)) = s.regs.r13.toBitVec + 24#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (a := a.rt) (i := 24 * (i.j + 1)) (by lia), BitVec.toNat_add, hr13, BitVec.toNat_ofNat]
    lia
  have e2 : a.rt + BitVec.ofNat 64 (24 * a.a.n) + BitVec.ofNat 64 (4 * ((motPosOf i.sls).length + 1)) =
      a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64 + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add (a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64), hq,
      ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by rw [ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)]; lia), ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia), BitVec.toNat_ofNat]
    lia
  have htw : (i.top + BitVec.ofNat 64 (round8 (4 * (appArgsP i.σ.store mdom).length))).toNat =
      i.top.toNat + round8 (4 * (appArgsP i.σ.store mdom).length) := ConLecheX86.Prove.F11.Dread.SlotsProof.ofNat_toNat_add (by lia)
  have hbnd : i.top.toNat + round8 (4 * (appArgsP i.σ.store mdom).length) ≤ 2 ^ 64 := by lia
  have hPs : i.Ps.length = i.sls.length := by rw [hplen, hlen]
  simp only [MemF, Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom, ConLecheX86.Prove.F11.Dread.SlotsProof.RoomS, sA, sM]
  rw [hq4, show round8 (4 * a.a.n) - 4 * (motPosOf i.sls).length =
      4 + (round8 (4 * a.a.n) - 4 * ((motPosOf i.sls).length + 1)) by lia,
    memRegion_split _ 4 _ (by lia), ConLecheX86.Prove.F11.Dread.SlotsProof.mem4_eq (a.rt + BitVec.ofNat 64 (24 * a.a.n) + s.regs.r12.toBitVec * 4#64)]
  rw [← hsp, ← hS, show 24 * a.a.n - 24 * i.j = 24 + (24 * a.a.n - 24 * (i.j + 1)) by lia, ← h13,
    ConLecheX86.Prove.F11.Dread.SlotsProof.slot_split _ _ (by lia), ConLecheX86.Prove.F11.Dread.SlotsProof.mem4_eq s.regs.r13.toBitVec, ConLecheX86.Prove.F11.Dread.SlotsProof.mem4_eq (s.regs.r13.toBitVec + 4#64),
    ConLecheX86.Prove.F11.Dread.SlotsProof.mem4_eq (s.regs.r13.toBitVec + 8#64), ConLecheX86.Prove.F11.Dread.SlotsProof.mem4_eq (s.regs.r13.toBitVec + 12#64),
    ConLecheX86.Prove.F11.Dread.SlotsProof.mem8_eq (s.regs.r13.toBitVec + 16#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v0 => ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v1 => ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v2 => ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v3 =>
    ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v4 => ConLecheX86.Prove.F11.Dread.SlotsProof.wpS_sepExists fun v5 => ?_
  simp only [sepConj_assoc]
  xnormt
  xrun hk
  all_goals rename_i hcmp _ _
  all_goals first
    | rw [cx1 hcmp]
    | rw [cx2 hcmp]
  all_goals
    xcut (.next ⟨i.j + 1, i.sls ++ [.motive ⟨nm, us, (appArgsP i.σ.store mdom).take npc⟩], i.Ps ++ [i.top], i.σ,
      i.x, i.φ, i.top + BitVec.ofNat 64 (round8 (4 * (appArgsP i.σ.store mdom).length)), i.e⟩ dom body g)
    · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ok.rep, ok.geo, ok.acc, ok.ext, ok.φle, ok.ext_pk, hroom', ?_⟩, fx, Nat.succ_pos _, hjn, ?_, hdl, hbl,
        hg48, hg56⟩
      · show s.regs.rbx.toBitVec.toNat = i.j + 1 - 1
        rw [hbx]; rfl
      · show (s.regs.r12.toBitVec + 1#64).toNat = (motPosOf (i.sls ++ [ClassSlot.motive _])).length
        rw [motPosOf_snoc_motive, List.length_append, List.length_singleton, BitVec.toNat_add, h12,
          BitVec.toNat_ofNat]
        lia
      · show s.regs.r13.toBitVec = a.rt + BitVec.ofNat 64 (24 * (i.j + 1 - 1))
        rw [Nat.add_sub_cancel]; exact h13
      · show (i.sls ++ [ClassSlot.motive _]).length = i.j + 1
        rw [List.length_append, hlen]; rfl
      · show (i.Ps ++ [i.top]).length = i.j + 1
        rw [List.length_append, hplen]; rfl
      · show a.rt.toNat + 24 * a.a.n + round8 (4 * a.a.n) ≤ _
        rw [htw]; lia
      · intro fv b22 σ2 σ3 h2 h3
        have h2' : (@internFVarEF2 RState T.I (a.a.p.nP + i.j) dom).run i.σ = .ok (fv, σ2) := by
          have e : a.a.p.nP + (i.j + 1 - 1) = a.a.p.nP + i.j := by rw [Nat.add_sub_cancel]
          rw [← e]; exact h2
        exact @ConLecheX86.F2.Prove.F11.Dread.SlotsModel.inv_step RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hjn hlen hve' hslot h2' h3
    · simp only [MemI]
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (ConLecheX86.Prove.F11.Dread.SlotsProof.roomS_fill (sA T a) (sM T a) a.a.n i.j i.sls i.Ps i.top _
          ⟨nm, us, (appArgsP i.σ.store mdom).take npc⟩ (appArgsP i.σ.store mdom) npc rfl hPs hlen htw hbnd
          hfits))))) ?_
      simp only [Fr, ConLecheX86.Prove.F11.Dread.SlotsProof.Vars, Core, IbRoom, sA, sM, slotCells, SlotCells, List.length_take]
      rw [e1, e2, hq4, ← h13, ← hsp, ← hS]
      simp only [hg96, hbx32, hnm', hus'] at hm ⊢
      xnormt
      xsep hm
    · simp only [ConLecheX86.Prove.F11.Dread.SlotsProof.wK, ConLecheX86.Prove.F11.Dread.SlotsProof.wW]; lia

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof
