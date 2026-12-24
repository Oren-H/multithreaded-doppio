import ConLecheX86.F2.Prove.F11.G4T.FieldsOf
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf.EC
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

abbrev fieldsOfE [XHost] (T : TierI) (nd : Nat) : Contract (IArgs T Args) :=
  ibEC T (sig nd) (model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

section Out

variable [XHost] (T : TierI)

/-- **A give-up** of an `ibEC` function (`ibC.out_end`'s proof; `ibEC`'s `ends` are `ibC`'s). -/
theorem outE_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end Out

section Regions

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_entryE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((fieldsOfE T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hhl, hshk, hms, hnf, hni, hq, hlive⟩, hrep, hφ, hlim, hneed,
    hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv =>
      lhs
      simp only [fieldsOfC, sig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [ConLecheX86.Prove.F11.G4T.FieldsOf.cells, ShapeRO, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hsh => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv => lhs; simp only [IhRO, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hih => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_ex (by
    conv => lhs; simp only [HsRO, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun vs => ?_)
  refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hvs => ?_)
  obtain ⟨hvs, hrfv⟩ := hvs
  have hvs' : vs = fvw T a := by
    show vs = a.a.fvs.map _
    rw [← hvs, List.map_map]
    conv => lhs; rw [← List.map_id vs]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, id, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hf32 : ∀ f ∈ a.a.fvs, f < 2 ^ 32 := by
    intro f hf; rw [← hvs] at hf; obtain ⟨v, _, rfl⟩ := List.mem_map.1 hf; exact v.isLt
  have hvl : vs.length = nF T a := by show vs.length = a.a.fvs.length; rw [← hvs, List.length_map]
  rw [hvl] at hrfv
  rw [hvs', ← hsp, frame11 h88]
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hni' : nI T a < 2 ^ 32 := hni
  obtain ⟨hrpA, hrmw⟩ := hsh
  have hhl' : a.a.hdr.length = 9 := hhl
  have h8bv : s.regs.r8.toBitVec = BitVec.ofNat 64 (nF T a) := by
    apply BitVec.eq_of_toNat_eq; rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hdxbv : s.regs.rdx.toBitVec = BitVec.ofNat 64 (nI T a) := by
    apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hn8 : (BitVec.ofNat 64 (nF T a) * 8#64).toNat = 8 * nF T a := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hr8 : round8 (8 * nF T a) = 8 * nF T a := by unfold round8; lia
  have hr88 : (s.regs.rsp.toBitVec - 88#64).toNat = s.regs.rsp.toBitVec.toNat - 88 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr88]; lia
  rw [hdi, hsi, hcx, h8bv, hdxbv]
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat
  case hroom => rw [hr88]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hr88]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 96) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 96 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact ConLecheX86.Prove.F11.G4T.FieldsOf.end_any' hm' (by xent)
  case hret =>
    intro s1 hres1
    obtain ⟨hrax1, -⟩ := hres1
    have hrax1' : s1.regs.rax.toBitVec = a.rt := hrax1
    refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14', ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_rdi', hn8, hr8] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    obtain ⟨hroom1, ht1⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.roomOK_alloc hroom hal1.1 (by lia)
    have hk32 : nK T a < 2 ^ 32 := by
      have := hshk; unfold ShK lo32 at this; show a.a.p.k < _; rw [← this]; exact BitVec.isLt _
    have hK : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = nK T a := by
      rw [ConLecheX86.Prove.F11.G4T.FieldsOf.lo_toNat]; have := hshk; unfold ShK lo32 at this; show _ = a.a.p.k; rw [← this, BitVec.toNat_setWidth]
    have hK4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat = 4 * nK T a := by
      rw [BitVec.toNat_shiftLeft, hK, Nat.shiftLeft_eq]; lia
    have hlo2 : s.regs.rsp.toBitVec - 88#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) =
        a.lo := hlo'
    xcallRe hal0 with (⟨a.rb, a.rt + BitVec.ofNat 64 (8 * nF T a), a.rl⟩ : AllocArgs)
    case room => exact (s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat
    case hroom => rw [hr88]; lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']
      rw [hlo2, h14]
      xent
    case hal => show (s.regs.rsp.toBitVec - 88#64).toNat % 16 = 0; rw [hr88]; lia
    case hdf => rfl
    case hargs => exact hroom1
    case hacc =>
      show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec (a.rt + BitVec.ofNat 64 (8 * nF T a)) a.rl
      rw [ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14']; rw [h14]
      have hal1' : 8 * nF T a ≤ a.rl.toNat - a.rt.toNat := hal1.1
      exact ConLecheX86.Prove.F11.G4T.FieldsOf.roomAcc_up hra (by have := hroom.le2; lia)
    case hstk =>
      have := (harea.below (n := 96) (by lia)).guard (slack := 0) (by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 88#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 96 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact ConLecheX86.Prove.F11.G4T.FieldsOf.end_any' hm' (by xent)
    case hret =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      have hrax2' : s2.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (8 * nF T a) := hrax2
      refine ConLecheX86.Prove.F11.G4T.FieldsOf.wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal2 => ?_)
      simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_r14', ConLecheX86.Prove.F11.G4T.FieldsOf.callEntry_rdi', hK4] at hal2 ⊢
      rw [hlo2, h14]
      xrun hk
      have hal2' : 4 * nK T a ≤ a.rl.toNat - (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat := hal2.1
      have hr48 : round8 (4 * nK T a) ≤ a.rl.toNat - (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat := by
        have h1 := hroom1.al_top; have h2 := hroom1.al_lim; have h3 := hroom1.le2
        unfold round8; lia
      obtain ⟨hroom2, ht2⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.roomOK_alloc hroom1 hr48 (by unfold round8; lia)
      obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      xcut (.names 0)
      · refine ⟨⟨?_, h14', h15', rfl, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
          ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hrpA, hrmw, hih, hrfv, by rw [← ht1, ← ht2]; exact hroom2.le2,
          hf32⟩,
          Nat.zero_le _, ?_, hrax2', hK, ?_, hroom2⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 88#64 + 88#64
          rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show (BitVec.setWidth 64 (0#32 : BitVec 32)).toNat = 0
          rfl
        · show a.a.hdr.getD 6 0#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * 0)
          simp
      · rw [hrax2', hrax1', hbx, hbp, h12, h13] at hm
        simp only [namesMem, frameM, ro, MinorSlot.IhCellsRO, List.take_zero, Nat.mul_zero, BitVec.add_zero,
          Nat.sub_zero, IbList, X86WP.Heap.pointsToWords32_nil, emp_sepConj, nA, top2] at hm ⊢
        xnormt
        xsep hm
      · show _ < (nF T a + 1) * (nI T a + 5) + nK T a + 2
        lia

set_option maxHeartbeats 4000000 in
theorem r_namesE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts T nd a R ra t).Region ((fieldsOfE T nd).Outcome 0 a R ra t) (.names j) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩, hj, h8,
    hax, hcx, hsi, hroom2⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, hrep, hφ, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hmwl : a.a.mw.length = 5 * nK T a := hms.1
  have hrl64 := a.rl.isLt
  simp only [namesMem, frameM, ro] at hmem ⊢
  have hK4 : 4 * nK T a ≤ round8 (4 * nK T a) := ConLecheX86.Prove.F11.G4T.FieldsOf.round8_ge' _
  xrun hk
  ·
    rename_i hne
    have hjK : j < nK T a := by
      have : s.regs.r8.toBitVec ≠ s.regs.rcx.toBitVec := by simpa using hne
      have : j ≠ nK T a := fun h => this (BitVec.eq_of_toNat_eq (by rw [h8, hcx, h]))
      lia
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have haddr : nA T a + BitVec.ofNat 64 (4 * j) = s.regs.rax.toBitVec + s.regs.r8.toBitVec * 4#64 := by
      rw [hax]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    have hmaddr : shMembers a.a.hdr + BitVec.ofNat 64 (5 * j) * 8#64 = s.regs.rsi.toBitVec := by
      rw [hsi, ConLecheX86.WordArrays.ofNat_mul8, show 8 * (5 * j) = 40 * j by lia]
    have hrd : RdOK s.regs.rsi.toBitVec 8 := by
      rw [hsi]; exact hrmw.sub (40 * j) 8 (by lia)
    have hwr : WrOK (s.regs.rax.toBitVec + s.regs.r8.toBitVec * 4#64) 4 := by
      rw [← haddr]
      have := hra.2.2.2.sub (8 * nF T a + 4 * j) 4 (by lia)
      rwa [show a.rt + BitVec.ofNat 64 (8 * nF T a + 4 * j) = nA T a + BitVec.ofNat 64 (4 * j) by
        rw [BitVec.add_assoc, BitVec.ofNat_add]] at this
    rw [ConLecheX86.WordArrays.wordsRO_split (shMembers a.a.hdr) a.a.mw (5 * j) (by lia), hmaddr,
      ConLecheX86.Prove.F11.G4T.FieldsOf.split4' (a := nA T a + BitVec.ofNat 64 (4 * j)) (by lia) (by lia), haddr]
    xrun hk
    xcut (.names (j + 1))
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩, hjK,
        ?_, hax, hcx, ?_, hroom2⟩
      · show (s.regs.r8.toBitVec + 1#64).toNat = j + 1
        rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; lia
      · show s.regs.rsi.toBitVec + 40#64 = _
        rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    · rw [← haddr, ← hmaddr, ← ConLecheX86.WordArrays.wordsRO_split _ _ _ (by lia)] at hm
      simp only [namesMem, frameM, ro]
      have e1 : nA T a + BitVec.ofNat 64 (4 * (j + 1)) = nA T a + BitVec.ofNat 64 (4 * j) + 4#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      rw [names_snoc T a j hjK, e1, show round8 (4 * nK T a) - 4 * (j + 1) = round8 (4 * nK T a) - 4 * j - 4 by lia]
      simp only [lo32]
      xsep hm
    · show (nF T a + 1) * (nI T a + 5) + (nK T a - (j + 1)) + 1 < (nF T a + 1) * (nI T a + 5) + (nK T a - j) + 1
      lia
  ·
    rename_i heq _
    have hjK : j = nK T a := by rw [← h8, ← hcx, heq]
    subst hjK
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have ht2 : (top2 T a).toNat = (nA T a).toNat + round8 (4 * nK T a) := by
      show (nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * nK T a)) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    xcut (.loop ⟨0, a.σ, a.x, a.φ, [], top2 T a⟩)
    · have hbase : Base T nd a t s := ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw,
        hih, hrfv, hrl, hf32⟩
      refine ⟨hbase, Nat.zero_le _, rfl, ?_, rfl, ?_, ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_zero _ _ _ _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hroom2, Nat.le_refl _⟩
      · intro k h; simp at h
      · show a.rt = _; simp
    · simp only [loopMem, frameM, ro, List.map_nil, Env.Halves.halves, X86WP.Heap.pointsToWords32_nil, emp_sepConj,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      rw [List.take_of_length_le (Nat.le_of_eq (names_length T a))] at hm
      rw [show (top2 T a).toNat - (nA T a).toNat - 4 * nK T a = round8 (4 * nK T a) - 4 * nK T a by lia]
      xnormt
      xsep hm
    · show (nF T a - 0) * (nI T a + 5) + nI T a + 4 < (nF T a + 1) * (nI T a + 5) + (nK T a - nK T a) + 1
      rw [Nat.sub_zero, Nat.sub_self, Nat.succ_mul]; lia

set_option maxHeartbeats 4000000 in
theorem r_loopE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((fieldsOfE T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩ := hpre
  have hbase0 := hbase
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
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hrl64 := a.rl.isLt
  simp only [loopMem, frameM, ro] at hmem ⊢
  xrun hk
  ·
    rename_i hne
    have hiF : g.i < nF T a := by
      have : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 (nF T a) := by simpa using hne
      have : g.i ≠ nF T a := fun h => this (BitVec.eq_of_toNat_eq (by
        rw [hbx, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]))
      lia
    have hfl : (fvw T a).length = nF T a := List.length_map _
    have hiF' : g.i < a.a.fvs.length := hiF
    have hfmem : a.a.fvs.getD g.i 0 ∈ a.a.fvs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF', Option.getD_some]; exact List.getElem_mem _
    have hfi : (fvw T a).getD s.regs.rbx.toBitVec.toNat 0#32 = BitVec.ofNat 32 (a.a.fvs.getD g.i 0) := by
      rw [hbx]
      show (a.a.fvs.map (BitVec.ofNat 32)).getD g.i 0#32 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiF', Option.map_some,
        Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF', Option.getD_some]
    have hf32' : a.a.fvs.getD g.i 0 < 2 ^ 32 := hf32 _ hfmem
    have hlf : LiveE g.σ.store (a.a.fvs.getD g.i 0) := LiveE.ext hext (hlive _ hfmem)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlf
    have hwf := hrep.1.wf2
    have har := hrep.1.arena
    obtain ⟨htag, hfld, hh1, hh3, hlen⟩ := node_facts' hwf har hv
    have hB' : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
      rw [h15, hB]; exact (hka.of_geom hgeo).1.2.1
    have hrd : RdOK (a.a.fvA + s.regs.rbx.toBitVec * 4#64) 4 := by
      have := hrfv.sub (4 * g.i) 4 (by lia)
      rwa [show a.a.fvA + BitVec.ofNat 64 (4 * g.i) = a.a.fvA + s.regs.rbx.toBitVec * 4#64 by
        congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hbx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        lia] at this
    have hr13v : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat = a.a.fvs.getD g.i 0 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hh3' := ConLecheX86.Prove.F11.G4T.FieldsOf.nat_le3' hh3
    have hidx2 : a.a.fvs.getD g.i 0 < g.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hh3'
    have hidx3 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat < g.x.img.us.length := by
      rw [hr13v]; exact hidx2
    have hidx4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 1 < g.x.img.us.length := by
      rw [hr13v]; lia
    rw [ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF), hfi]
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hB, ← h15]
    have hv' : (T.I.store g.σ).viewE? (a.a.fvs.getD g.i 0) = some v := by rw [T.store_eq]; exact hv
    have hlen' : nF T a - g.i = (nF T a - (g.i + 1)) + 1 := by lia
    xstep 3
    ·
      rename_i hz
      rw [hr13v] at hz
      have hnf2 : ConLecheX86.Prove.F11.G4T.FieldsOf.fvTy v (a.a.fvs.getD g.i 0) = a.a.fvs.getD g.i 0 := by
        cases v with
        | fvar i0 ty =>
          exfalso
          have h8 : BitVec.setWidth 8 (g.x.img.us.getD (a.a.fvs.getD g.i 0) 0#32) = 2#8 := by
            apply BitVec.eq_of_toNat_eq; rw [tag_byte32']; exact htag
          rw [h8] at hz; exact absurd hz (by decide)
        | _ => rfl
      xcut (.w g (a.a.fvs.getD g.i 0))
      · refine ⟨⟨hbase0, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, hr13v, ?_, hlf⟩
        rw [ConLecheX86.Prove.F11.G4T.FieldsOf.fvarTypeD_run hv', hnf2]
      · rw [h15, hB, ← hfi,
          ← ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF)]
          at hm
        simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xsep hm
      · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 4
        lia
    ·
      rename_i hz
      rw [hr13v] at hz
      have h2 : ConLecheX86.Prove.Store.tagOf (.e v) = 2 := by
        rw [← htag]; have := congrArg BitVec.toNat hz; rw [tag_byte32'] at this; exact this
      obtain ⟨i0, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
        cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h2 ⊢
      have hw1 : u64At g.x.img.us (a.a.fvs.getD g.i 0 + 2) = pack i0 ty := hfld
      have hi0 := fvar_i_lt hwf hv
      obtain ⟨hlty, hty3⟩ := echildF hwf.toWF hv
      have hty3' := ConLecheX86.Prove.F11.G4T.FieldsOf.nat_le3' hty3
      have hty : (BitVec.setWidth 64 (g.x.img.us.getD (a.a.fvs.getD g.i 0 + 3) 0#32)).toNat = ty :=
        hi_unit' hw1 hi0 (by lia)
      have hsp := ConLecheX86.F2.Prove.F11.viewE_span hwf har hv
      have hu4 : 4 ≤ (Node.e (.fvar i0 ty)).units := by
        have := ConLecheX86.Prove.F11.words_e_ge (.fvar i0 ty)
        show 4 ≤ 2 * (Node.e (.fvar i0 ty)).words
        lia
      have h5 : a.a.fvs.getD g.i 0 + 4 ≤ g.x.img.us.length := Nat.le_trans (Nat.add_le_add_left hu4 _) hsp.2
      have hidx5 : (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 3 < g.x.img.us.length := by
        rw [hr13v]; exact h5
      xrun hk
      xcut (.w g ty)
      · refine ⟨⟨hbase0, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, ?_, ?_, hlty⟩
        · show (BitVec.setWidth 64 (g.x.img.us.getD
            ((BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.fvs.getD g.i 0))).toNat + 3) 0#32)).toNat = ty
          rw [hr13v]; exact hty
        · rw [ConLecheX86.Prove.F11.G4T.FieldsOf.fvarTypeD_run hv']; rfl
      · rw [h15, hB, ← hfi,
          ← ConLecheX86.Prove.F9.words32RO_splitB a.a.fvA s.regs.rbx.toBitVec (fvw T a) (by rw [hbx, hfl]; exact hiF)]
          at hm
        simp only [loopMem, frameM, ro, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xsep hm
      · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 4
        lia
  ·
    rename_i hz
    have hiF : g.i = nF T a := by
      have := congrArg BitVec.toNat hz; rw [hbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this; exact this
    xend
    rw [hiF] at hpfx
    have hnA : (nA T a).toNat = a.rt.toNat + 8 * nF T a := by
      show (a.rt + BitVec.ofNat 64 (8 * nF T a)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * nF T a) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have ht2 : (top2 T a).toNat = (nA T a).toNat + round8 (4 * nK T a) := by
      show (nA T a + BitVec.ofNat 64 (round8 (4 * nK T a))).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := round8 (4 * nK T a)) (by lia),
        Nat.mod_eq_of_lt (by lia)]
    have hK4 : 4 * nK T a ≤ round8 (4 * nK T a) := ConLecheX86.Prove.F11.G4T.FieldsOf.round8_ge' _
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.ks g.σ g.x g.φ g.top ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.Prove.F11.G4T.FieldsOf.prefix_done hpfx, trivial, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, hka.of_geom hgeo, hext, hφ, hext_pk, by lia, hroom⟩
      hgeo.2.2.1 ?_
    · simp only [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have hlo88 : a.lo.toNat + 88 ≤ (s.regs.rsp.toBitVec + 88#64).toNat := by rw [← htsp]; lia
      rw [htsp, frame11s (lo := a.lo) (r := s.regs.rsp.toBitVec) hlo88]
      show m ⊨ _
      dsimp only [sig, ConLecheX86.Prove.F11.G4T.FieldsOf.cells, out, ShapeRO, IhRO, HsRO, MachineData.noMem]
      simp only [sepExists_sepConj, sepConj_sepExists]
      refine SepProp.Satisfies.mono (sepExists_intro (fvw T a)) ?_
      have hfl : (fvw T a).length = nF T a := List.length_map _
      have hfm : (fvw T a).map BitVec.toNat = a.a.fvs := by
        show (a.a.fvs.map (BitVec.ofNat 32)).map BitVec.toNat = _
        rw [List.map_map]
        conv => rhs; rw [← List.map_id a.a.fvs]
        apply List.map_congr_left
        intro f hf
        simp only [Function.comp, id, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (hf32 f hf)
      rw [pure_sepConj_of_true ⟨hrpA, hrmw⟩, pure_sepConj_of_true hih, pure_sepConj_of_true ⟨hfm, by rw [hfl]; exact hrfv⟩,
        pure_sepConj_of_true ⟨trivial, by rw [hksl, hiF], hks, by show a.rt.toNat + 8 * nF T a ≤ g.top.toNat; lia⟩]
      simp only [MinorSlot.IhCellsRO]
      rw [Env.Halves.words_halves,
        show g.top.toNat - a.rt.toNat - 8 * a.a.fvs.length = 4 * nK T a + (g.top.toNat - (nA T a).toNat - 4 * nK T a)
          by show g.top.toNat - a.rt.toNat - 8 * nF T a = _; lia,
        memRegion_split (nA T a) (4 * nK T a) _ (by have := g.top.isLt; lia)]
      rw [hiF, Nat.sub_self, Nat.mul_zero, memRegion_zero] at hm
      have hm1 := ConLecheX86.Prove.F11.G4T.FieldsOf.sat_swap hm (A := IbList (nA T a) (names T a)) (by xent)
        (ConLecheX86.Prove.F11.G4T.FieldsOf.words32_memRegion' (names T a) (nA T a) (by rw [names_length]; lia))
      rw [names_length] at hm1
      have hm2 := ConLecheX86.Prove.F11.G4T.FieldsOf.sat_swap hm1 (A := ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ nA T a) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 (nF T a)) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.a.fvA) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 (nI T a)) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.ihA) ∗
        (s.regs.rsp.toBitVec ↦₆₄ a.a.pA)) (by xent) (ConLecheX86.Prove.F11.G4T.FieldsOf.pts12_mr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      xsep hm2

end Regions

section RegionsW

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **Region `w`**: `ib_nest_occ` on the field's walked type, then the ih scan's start. -/
theorem r_wE {k : Nat} (hk : XInfixAt code k) (nd ndN : Nat) (hnd : 96 + ndN ≤ nd)
    (hno : (nestOccROK T ndN).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (w : Handle) :
    (cuts T nd a R ra t).Region ((fieldsOfE T nd).Outcome 0 a R ra t) (.w g w) := by
  xenter hk
  obtain ⟨⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, h13, hfw, hlw⟩ := hpre
  have hbase0 := hbase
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
    lia
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hhl' : a.a.hdr.length = 9 := hhl
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hrl64 := a.rl.isLt
  have hk32 : nK T a < 2 ^ 32 := by
    have := hshk; unfold ShK lo32 at this; show a.a.p.k < _; rw [← this]; exact BitVec.isLt _
  have hK : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = nK T a := by
    rw [ConLecheX86.Prove.F11.G4T.FieldsOf.lo_toNat]; have := hshk; unfold ShK lo32 at this; show _ = a.a.p.k; rw [← this, BitVec.toNat_setWidth]
  have hw32 := ConLecheX86.Prove.F11.G4T.FieldsOf.nat_lt' (show w < 2 ^ 32 by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlw
    obtain ⟨-, -, -, h3, hl⟩ := node_facts' hrep.1.wf2 hrep.1.arena hv
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (ConLecheX86.Prove.F11.G4T.FieldsOf.nat_le3' h3)) hl)
  have h13' := h13
  have hxacc : RdOK (nA T a) (4 * (names T a).length) := by
    rw [names_length]
    have := hra.2.2.2.sub (8 * nF T a) (4 * nK T a) (by have := ConLecheX86.Prove.F11.G4T.FieldsOf.round8_ge' (4 * nK T a); lia)
    exact RdOK.of_wr this
  simp only [loopMem, frameM, ro] at hmem ⊢
  xrun hk
  xcallKrok T.cells_noRO hno with
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨nA T a, names T a, 0, 0, w⟩⟩ :
        KArgs T.V NestOccRArgs) (IbList (nA T a) (names T a))
      (ConLecheX86.Prove.F9.pointsToWords32RO (nA T a) (names T a)) emp (frame := F1)
  case hl => exact lends_words32 _ _
  case hx => exact ConLecheX86.Prove.F11.G4T.FieldsOf.hsRO_of_words_rok rfl hxacc
  case hdup => rw [sepConj_emp]; exact entails_refl _
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt, sepConj_emp]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14, hS]
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15, hB]
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, hlw, ?_⟩
    · rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = (names T a).length
      rw [hK, names_length]
    · rfl
    · rfl
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = w
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13]; lia
    · show (names T a).length < 2 ^ 60
      rw [names_length]; lia
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ndN + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka.of_geom hgeo
  case hxacc => exact hxacc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.G4T.FieldsOf.end_any' hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    have hocc : @nestOcc RState T.I a.a.p.memberNames 0 0 w g.σ = .ok (v1, σ1) := by
      have := hm1; rw [show IbList.hs (names T a) = a.a.p.memberNames from names_hs T a hms] at this; exact this
    have hrax1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
    xcut (.hits g ⟨w, v1, σ1, x1, φ1⟩ 0)
    · refine ⟨⟨⟨htsp, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw,
        hih, hrfv, hrl, hf32⟩, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩, hiF, h13, hfw, hocc,
        hrep1, hgeo1, hext1, hφ1, hext1_pk, LiveE.ext hext1 hlw, ?_, Nat.zero_le _, ?_, ?_, rfl, rfl⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1.toNat
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax1]; cases v1 <;> rfl
      · show a.a.ihA = a.a.ihA + BitVec.ofNat 64 (8 * 0); simp
      · show (BitVec.ofNat 64 (nI T a)).toNat = nI T a - 0
        rw [BitVec.toNat_ofNat]; have := hni; simp only [nI]; lia
    · simp only [loopMem, frameM, ro]
      xsep hm
    · show _ < (nF T a - g.i) * (nI T a + 5) + nI T a + 3
      lia

end RegionsW

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf.EC
