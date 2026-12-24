import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsESpec
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchModel
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Prove.F11.CrestIpwOwn
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.MajorNfs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.MajorNfs

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs (code)
open ConLecheX86.WordArrays (wordsRO_splitB)

variable [XHost] (T : TierI)

/-- A 32-bit load at the lower or the upper half of a word of a read-only list, stated before the step that makes it. -/
theorem wpS_ro32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} (i o : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (8 * i + o))
    (hi : i < ws.length) (ho : o + 4 ≤ 8) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o))) → RdOK ea 4 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := o) h ho
  rw [wordOfBytes_bytesW64 _ _ _ ho] at h1
  rwa [he, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]

/-- A 64-bit load of a word of a read-only list, stated before the step that makes it. -/
theorem wpS_ro64 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} (i : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (8 * i))
    (hi : i < ws.length) (hacc : RdOK ea 8)
    (k : MemRd (Satisfies P) ea .W64 (ws.getD i 0#64) → RdOK ea 8 → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  rw [he]
  exact MemRd.of_pts64RO h

/-- A 32-bit load at the lower or the upper half of a word of a read-only list, stated before the jump to the block that makes it. -/
theorem exitS_ro32 {l : Int64} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} (i o : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (8 * i + o))
    (hi : i < ws.length) (ho : o + 4 ≤ 8) (hacc : RdOK ea 4)
    (k : MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD i 0#64 >>> (8 * o))) → RdOK ea 4 → ExitS E l s (Satisfies P)) :
    ExitS E l s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  have h1 := MemRd.of_pts64RO_at (w := .W32) (off := o) h ho
  rw [wordOfBytes_bytesW64 _ _ _ ho] at h1
  rwa [he, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]

/-- A 64-bit load of a word of a read-only list, stated before the jump to the block that makes it. -/
theorem exitS_ro64 {l : Int64} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {a ea : BitVec 64} {ws : List (BitVec 64)} (i : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : ea = a + BitVec.ofNat 64 (8 * i))
    (hi : i < ws.length) (hacc : RdOK ea 8)
    (k : MemRd (Satisfies P) ea .W64 (ws.getD i 0#64) → RdOK ea 8 → ExitS E l s (Satisfies P)) :
    ExitS E l s (Satisfies P) := by
  refine k ?_ hacc
  rw [ConLecheX86.WordArrays.wordsRO_split a ws i hi, ConLecheX86.WordArrays.ofNat_mul8, SepProp.sepConj_left_comm, sepConj_assoc] at h
  rw [he]
  exact MemRd.of_pts64RO h

def cutsE (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_target_major_nfs" | .loop _ => "ib_target_major_nfs__loop"
      | .any .. => "ib_target_major_nfs__any"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (majorNfsC T nd).args a s ∧ (majorNfsC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g ∧ g.x.env = a.x.env ∧ s.regs.r12.toBitVec.toNat = g.i
    | .any g j nw cw => fun s => LoopRegs T nd a t s g ∧ g.x.env = a.x.env ∧ AnyRegs T nd a t s g j nw cw
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((majorNfsC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
    | .any g _ nw cw => fun s => SepProp.Satisfies (anyMem T a R ra t s g nw cw)
  meas
    | .entry => fun _ => (a.a.M.ctors.length + 2) * (a.a.es.length + 1)
    | .loop g => fun _ => (a.a.M.ctors.length + 2) * g.i
    | .any g j _ _ => fun _ => (a.a.M.ctors.length + 2) * (g.i - 1) + (a.a.M.ctors.length + 1 - j)

theorem r_entryE {k : Nat} (hk : XInfixAt code k) (nd ndT : Nat) (hnd : 64 + ndT ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T nd a R ra t).Region ((majorNfsEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hn61, hrest⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [majorNfsC, sig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [ConLecheX86.Prove.F11.G4T.MajorNfs.cells, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun htas => ?_)
  obtain ⟨htl, htr⟩ := htas
  rw [← hsp, frame7 h56]
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hn8 : (s.regs.r8.toBitVec * 8#64).toNat = 8 * a.a.es.length := by
    rw [BitVec.toNat_mul, h8, BitVec.toNat_ofNat]; lia
  have hr8 : round8 (8 * a.a.es.length) = 8 * a.a.es.length := by unfold round8; lia
  have h8bv : s.regs.r8.toBitVec * 8#64 = BitVec.ofNat 64 (8 * a.a.es.length) := by
    apply BitVec.eq_of_toNat_eq; rw [hn8, BitVec.toNat_ofNat]; lia
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo' : s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr56]; lia
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat
  case hroom => rw [hr56]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [hr56]; lia
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14']; rw [h14]; exact hra
  case hstk =>
    have := (harea.below (n := 64) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn8, hr8] at hal1 ⊢
    rw [hlo', h14]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hal1.1 (by lia)
    xcut (.loop ⟨a.a.es.length, a.σ, a.x, a.φ, [], []⟩)
    · unfold LoopRegs
      refine ⟨⟨?_, hdi, hdx, ?_, Nat.le_refl _, by simp, rfl, h14', h15', rfl, hkept, by rw [← h14']; exact h14,
        by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, ?_, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ?_, hroom8, htl, htl ▸ htr, List.nil_sublist _⟩, rfl, h8⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show s'.regs.rax.toBitVec + s.regs.r8.toBitVec * 8#64 = _
        rw [hrax', h8bv]; simp
      · rw [List.drop_length]; rfl
      · have := hroom.le2; lia
    · rw [hrax', h8bv, hbx, hbp, h12, h13, hcx, hsi] at hm
      simp only [loopMem, List.length_nil, Nat.sub_zero, pointsToWords64_nil, nfsCellsRO, top8, emp_sepConj]
      xnormt
      xsep hm
    · show _ < (a.a.M.ctors.length + 2) * (a.a.es.length + 1)
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by lia)

set_option maxHeartbeats 4000000 in
theorem r_loopE {k : Nat} (hk : XInfixAt code k) (nd ndT : Nat) (hnd : 64 + ndT ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((majorNfsEC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, hi, hri, has, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrl, hroom8, htl, htr, hsub⟩, henv, h12⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hn61, hrest⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  simp only [loopMem] at hmem ⊢
  xstep 5
  rotate_right 1
  all_goals try (show X86WP.ExitS _ _ _ _; xrun hk)
  ·
    rename_i hnz
    have hne : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < g.i := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos g.i with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h12, h]; rfl)) this
      · exact h
    have hr12' : (s.regs.r12.toBitVec - 1#64).toNat = g.i - 1 := by
      rw [BitVec.toNat_sub, h12]; simp only [BitVec.toNat_ofNat]; lia
    have hc : g.i - 1 < a.a.es.length := by lia
    refine wpS_sat_pure (by
      conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun htmok => ?_)
    obtain ⟨htmok, hmA⟩ := htmok
    refine wpS_sat_ex (by
      conv => lhs; simp only [CsRO, sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun cw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hcs => ?_)
    obtain ⟨hcsrep, -, hcsrd⟩ := hcs
    rw [nfsCells_split a.a.tas a.a.es (g.i - 1) hc htl]
    refine wpS_sat_ex (by
      conv => lhs; simp only [NfsRO, sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun nw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hnw => ?_)
    obtain ⟨hnwok, hnwrd⟩ := hnw
    have hsplit := wordsRO_splitB a.a.tA (s.regs.r12.toBitVec - 1#64) a.a.tas (by rw [hr12', htl]; exact hc)
    rw [hr12'] at hsplit
    rw [hsplit, ← hrbp]
    have html : a.a.tm.length = 8 := htmok.len
    have hnwl : nw.length = 5 := hnwok.len
    have hrd1 : RdOK (a.a.tA + (s.regs.r12.toBitVec - 1#64) * 8#64) 8 := by
      have := htr.sub (8 * (g.i - 1)) 8 (by lia)
      rwa [show a.a.tA + BitVec.ofNat 64 (8 * (g.i - 1)) = a.a.tA + (s.regs.r12.toBitVec - 1#64) * 8#64 by
        congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hr12']; simp only [BitVec.toNat_ofNat]; lia]
        at this
    have hmA' : RdOK s.regs.rbp.toBitVec 64 := by rw [hrbp]; exact hmA
    xstep 1
    refine wpS_ro32 (a := (a.a.tas.getD (g.i - 1) 0#64)) (ws := nw) (ea := a.a.tas.getD (g.i - 1) 0#64 + 8#64) 1 0 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) (RdOK.within hnwrd (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
    refine wpS_ro64 (a := s.regs.rbp.toBitVec) (ws := a.a.tm) (ea := s.regs.rbp.toBitVec + 32#64) 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (RdOK.within hmA' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
    refine wpS_ro32 (a := s.regs.rbp.toBitVec) (ws := a.a.tm) (ea := s.regs.rbp.toBitVec + 56#64) 7 0 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) (RdOK.within hmA' (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
    xstep 3
    xrun hk
    xcut (.any g 0 nw cw)
    · refine ⟨⟨htsp, hrbx, hrbp, hr13, hi, hri, has, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
        hrep, hgeo, hka, hext, hφ, hext_pk, hrl, hroom8, htl, htr, hsub⟩, henv, hpos, hr12', hc, rfl, ?_, ?_, ?_, Nat.zero_le _,
        fun _ _ h => absurd h (Nat.not_lt_zero _), hnwok, hnwrd, htmok, hmA, hcsrep, hcsrd⟩
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_zero, lo32]
        rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide)]
      · simp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.tm.getD 7 0#64 >>> 0))).toNat = _
        have := htmok.nctors
        simp only [TmNCtors, lo32] at this
        rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
          this, Nat.sub_zero]
    · rw [hrbp, ← hsplit, show g.i - 1 + 1 = g.i by lia] at hm
      simp only [anyMem]
      have hgd : a.a.es.getD (g.i - 1) default = a.a.es[g.i - 1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      rw [hgd]
      xsep hm
    · have e : (a.a.M.ctors.length + 2) * g.i = (a.a.M.ctors.length + 2) * (g.i - 1) + (a.a.M.ctors.length + 2) := by
        rw [← Nat.mul_succ]; congr 1; lia
      show _ < (a.a.M.ctors.length + 2) * g.i
      lia
  ·
    rename_i hz
    have hz' : s.regs.r12.toBitVec = 0#64 := by assumption
    have hi0 : g.i = 0 := by rw [← h12, hz']; rfl
    xend
    have hrl64 : a.rt.toNat + 8 * a.a.es.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrl a.rl.isLt
    have ht8 : (top8 T a).toNat = a.rt.toNat + 8 * a.a.es.length := by
      show (a.rt + BitVec.ofNat 64 (8 * a.a.es.length)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * a.a.es.length) (by lia),
        Nat.mod_eq_of_lt hrl64]
    have hr13n : s.regs.r13.toBitVec.toNat = a.rt.toNat + 8 * (a.a.es.length - g.rest.length) := by
      rw [hr13, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (a.a.es.length - g.rest.length))
        (by lia), Nat.mod_eq_of_lt (by lia)]
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.rest g.σ g.x g.φ (top8 T a) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, ?_, hrep, hgeo, hka, hext, hφ, hext_pk, by rw [ht8]; lia, hroom8⟩ henv ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have := htm; rw [hi0, List.drop_zero] at this; exact this
    · show ((top8 T a - s.regs.r13.toBitVec) >>> 3).toNat = g.rest.length
      exact rdx_count hrl64 (by lia) hr13
    · rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; lia)]
      show m ⊨ _
      have hX : ((a.a.tA ↦₆₄ᵣ* a.a.tas) ∗ nfsCellsRO a.a.tas a.a.es) ⊢
          ⌜a.a.tas.length = a.a.es.length ∧ RdOK a.a.tA (8 * a.a.tas.length)⌝ ∗ (a.a.tA ↦₆₄ᵣ* a.a.tas) ∗
            nfsCellsRO a.a.tas a.a.es := by
        rw [pure_sepConj_of_true ⟨htl, by rw [htl]; exact htr⟩]
        exact entails_refl _
      have hsub0 := hsub
      rw [hi0, List.drop_zero, List.drop_zero] at hsub0
      have hY : ∀ X : MachineData, X.regs.rax.toBitVec = s.regs.r13.toBitVec →
          (memRegion a.rt (8 * (a.a.es.length - g.rest.length)) ∗ (s.regs.r13.toBitVec ↦₆₄* g.as)) ⊢
            out a.a g.rest X a.rt (top8 T a) := by
        intro X hX
        unfold out
        refine entails_trans ?_ (sepExists_intro g.as)
        rw [hX, pure_sepConj_of_true ⟨ht8, hr13n, has, hsub0⟩]
        exact entails_refl _
      refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hX)))
          (sepConj_mono_left (hY _ rfl)))))))) ?_
      have h1 := sat_pts_mr (s.regs.rsp.toBitVec + 56#64) ra.toBitVec hm (by xent)
      have h2 := sat_pts_mr (s.regs.rsp.toBitVec + 48#64) t.regs.rbx.toBitVec h1 (by xent)
      have h3 := sat_pts_mr (s.regs.rsp.toBitVec + 40#64) t.regs.rbp.toBitVec h2 (by xent)
      have h4 := sat_pts_mr (s.regs.rsp.toBitVec + 32#64) t.regs.r12.toBitVec h3 (by xent)
      have h5 := sat_pts_mr (s.regs.rsp.toBitVec + 24#64) t.regs.r13.toBitVec h4 (by xent)
      have h6 := sat_pts_mr (s.regs.rsp.toBitVec + 16#64) (top8 T a) h5 (by xent)
      have h7 := sat_pts_mr (s.regs.rsp.toBitVec + 8#64) a.a.tA h6 (by xent)
      have h8 := sat_pts_mr s.regs.rsp.toBitVec a.a.ftA h7 (by xent)
      xsep h8

set_option maxHeartbeats 8000000 in
theorem r_anyE {k : Nat} (hk : XInfixAt code k) (nd ndT : Nat) (hnd : 64 + ndT ≤ nd)
    (htcm : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndT).Meets 0 (Kraken.Labels.label! "ib_target_class_match"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (j : Nat) (nw cw : List (BitVec 64)) :
    (cutsE T nd a R ra t).Region ((majorNfsEC T nd).Outcome 0 a R ra t) (.any g j nw cw) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, hi, hri, has, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrl, hroom8, htl, htr, hsub⟩, henv, hpos, h12, hc, hrdx, hrcx, hrsi, hrdi, hj, hnot, hnwok, hnwrd,
    htmok, hmA, hcsrep, hcsrd⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hn61, hrest⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hgd : a.a.es.getD (g.i - 1) default = a.a.es[g.i - 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  simp only [anyMem] at hmem ⊢
  rw [hgd]
  have hjoin : (nfsCellsRO (a.a.tas.take (g.i - 1)) (a.a.es.take (g.i - 1)) ∗
      (NfsRO (a.a.tas.getD (g.i - 1) 0#64) a.a.es[g.i - 1] ∗ nfsCellsRO (a.a.tas.drop g.i) (a.a.es.drop g.i))) ⊢
      nfsCellsRO a.a.tas a.a.es := by
    have := join_cells hc htl; rwa [show g.i - 1 + 1 = g.i by lia] at this
  have hdrop : a.a.es.drop (g.i - 1) = a.a.es[g.i - 1] :: a.a.es.drop g.i := by
    rw [List.drop_eq_getElem_cons hc, show g.i - 1 + 1 = g.i by lia]
  xstep 3
  case ht =>
    rename_i hz
    have hz' : s.regs.rdi.toBitVec = 0#64 := by assumption
    have hjK : j = a.a.M.ctors.length := by
      have : s.regs.rdi.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    have hskip := tm_skip (T := T) (a := a.a) (fe := a.fe) (e := a.a.es[g.i - 1]) htm
      (any_false fun j' hj' => hnot j' hj' (hjK ▸ hj'))
    xcut (.loop ⟨g.i - 1, g.σ, g.x, g.φ, g.rest, g.as⟩)
    · exact ⟨⟨htsp, hrbx, hrbp, hr13, Nat.le_trans (Nat.sub_le _ _) hi,
        (show g.rest.length + (g.i - 1) ≤ a.a.es.length by lia), has, h14, h15, hdf, hkept, hS, hB,
        ⟨s0, hs0, hargs, hacc⟩, hal, by rw [hdrop]; exact hskip, hrep, hgeo, hka, hext, hφ, hext_pk, hrl, hroom8, htl, htr,
        mn_sub_skip hpos hc htl hsub⟩, henv, h12⟩
    · have h1 := sat_conv hm (by xent) (close_cell (c := a.a.tas.getD (g.i - 1) 0#64) hnwok hnwrd)
      have h2 := sat_conv h1 (by xent) hjoin
      have h3 := sat_conv h2 (by xent) (close_cs hcsrep hcsrd)
      have h4 := sat_conv h3 (by xent) (close_tmaj htmok hmA)
      simp only [loopMem]
      xsep h4
    · show _ < (a.a.M.ctors.length + 2) * (g.i - 1) + (a.a.M.ctors.length + 1 - j)
      lia
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hjK : j < a.a.M.ctors.length := by
      have h0 := beq_eq_false_iff_ne.1 hne
      have : s.regs.rdi.toBitVec.toNat ≠ 0 := fun h' => h0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
      lia
    have h3j : 3 * j < cw.length := by rw [hcsrep.1]; lia
    rw [wordsRO_at (C := tmCtors a.a.tm) (r := s.regs.rsi.toBitVec) h3j hrsi]
    have hrdc : RdOK s.regs.rsi.toBitVec 8 := by
      have := hcsrd.sub (8 * (3 * j)) 8 (by lia)
      rwa [← hrsi] at this
    have hcj : ((tmCtors a.a.tm ↦₆₄ᵣ* cw.take (3 * j)) ∗ ((s.regs.rsi.toBitVec ↦₆₄ᵣ cw.getD (3 * j) 0#64) ∗
        ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ᵣ* cw.drop (3 * j + 1)))) ⊢ (tmCtors a.a.tm ↦₆₄ᵣ* cw) := by
      rw [wordsRO_at (C := tmCtors a.a.tm) (r := s.regs.rsi.toBitVec) h3j hrsi]; exact entails_refl _
    have hname : ∀ (hj : j < a.a.M.ctors.length),
        BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.setWidth 32 (cw.getD (3 * j) 0#64) ↔
          (a.a.M.ctors[j]).1.name = (a.a.es[g.i - 1]).ctor := by
      intro hj
      rw [hrcx, ← hnwok.ctor, ← (hcsrep.2 j hj).1]
      exact ⟨fun h => by rw [h], fun h => (BitVec.eq_of_toNat_eq h).symm⟩
    xstep 2
    rotate_right 1
    ·
      xrun hk
      rename_i hneq
      have hneq' : (BitVec.setWidth 32 s.regs.rcx.toBitVec == BitVec.setWidth 32 (cw.getD (3 * j) 0#64)) = false := by
        assumption
      have hne2 : (a.a.M.ctors[j]).1.name ≠ (a.a.es[g.i - 1]).ctor := fun h =>
        by rw [(hname hjK).2 h] at hneq'; simp at hneq'
      xcut (.any g (j + 1) nw cw)
      · refine ⟨⟨htsp, hrbx, hrbp, hr13, hi, hri, has, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm,
          hrep, hgeo, hka, hext, hφ, hext_pk, hrl, hroom8, htl, htr, hsub⟩, henv, hpos, h12, hc, hrdx, hrcx, ?_, ?_, hjK, ?_, hnwok, hnwrd,
          htmok, hmA, hcsrep, hcsrd⟩
        · show s.regs.rsi.toBitVec + 24#64 = _
          rw [hrsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show (s.regs.rdi.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rdi.toBitVec.isLt
          lia
        · intro j' hj' hlt
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
          · exact hnot j' hj' h
          · subst h; exact hne2
      · have h1 := sat_conv hm (by xent) hcj
        simp only [anyMem]
        rw [hgd]
        xsep h1
      · lia
    ·
      rename_i heq
      have heq' : BitVec.setWidth 32 s.regs.rcx.toBitVec = BitVec.setWidth 32 (cw.getD (3 * j) 0#64) := by
        assumption
      have hnm := (hname hjK).1 heq'
      have hany := any_true hjK hnm
      have hnwl : nw.length = 5 := hnwok.len
      have hrdn : RdOK s.regs.rdx.toBitVec 40 := by rw [hrdx]; exact hnwrd
      obtain ⟨hhl, hshk, hshl, hms, hftl, hpl, hdl, hlf, hlp, hld, hle⟩ := hrest
      have hemem : a.a.es[g.i - 1] ∈ a.a.es := List.getElem_mem hc
      have hrl64 : a.rt.toNat + 8 * a.a.es.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrl a.rl.isLt
      have ht8 : (top8 T a).toNat = a.rt.toNat + 8 * a.a.es.length := by
        show (a.rt + BitVec.ofNat 64 (8 * a.a.es.length)).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * a.a.es.length) (by lia),
          Nat.mod_eq_of_lt hrl64]
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 64) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          at this
      rw [← hrdx]
      refine exitS_ro32 (a := s.regs.rdx.toBitVec) (ws := nw) (ea := s.regs.rdx.toBitVec + 12#64) 1 4 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) (RdOK.within hrdn (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
      refine exitS_ro64 (a := s.regs.rdx.toBitVec) (ws := nw) (ea := s.regs.rdx.toBitVec + 16#64) 2 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (RdOK.within hrdn (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
      refine exitS_ro32 (a := s.regs.rdx.toBitVec) (ws := nw) (ea := s.regs.rdx.toBitVec + 24#64) 3 0 (by xent) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia) (by decide) (RdOK.within hrdn (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun _ _ => ?_)
      xrun hk
      refine mn_pure_part (A := ShapeRO a.a.pA a.a.hdr a.a.mw) (by xent) (mn_shape_pure _ _ _) (fun hsh => ?_)
      refine ConLecheX86.F2.Prove.F11.wpS_callIE_lend _ (F := ?F1) (fun _ _ _ _ _ => SepProp.NoRO.pure _) ?htgt htcm (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb,
          top8 T a, a.rl, tcmA a.a a.a.es[g.i - 1] (nw.getD 2 0#64)⟩ : IArgs T ConLecheX86.Prove.F11.TargetClassMatch.Args)
          SepProp.emp SepProp.emp
          (ShapeRO a.a.pA a.a.hdr a.a.mw ∗ HsRO a.a.ftA a.a.fts ∗ TmajROw a.a.mA a.a.M a.a.tm ∗
            HsRO (nw.getD 2 0#64) (a.a.es[g.i - 1]).ds)
          ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
          ?hdf ?hret ?hend
      case htgt => xtgt
      case hxargs => trivial
      case hl => exact Lends.emp
      case hx =>
        show _ ⊢ ConLecheX86.Prove.F11.TargetClassMatch.cells _
        unfold ConLecheX86.Prove.F11.TargetClassMatch.cells TmajRO ShapeRO
        dsimp only [tcmA]
        refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (Entails.sepExists_right a.a.tm (SepProp.entails_refl _))))))
        try dsimp only
        rw [pure_sepConj_of_true hsh]
        xent
      case hdup =>
        exact Lend.dup ((mn_ro_shape _ _ _).sepConj ((mn_ro_hs _ _).sepConj ((mn_ro_tmajw _ _ _ _).sepConj
          (mn_ro_hs _ _))))
      case hmem =>
        refine entails_trans (ent_conv (by xent) hcj) ?_
        refine entails_trans (ent_conv (by xent) (close_cs hcsrep hcsrd)) ?_
        refine entails_trans (ent_conv (by xent) (close_tmaj htmok hmA)) ?_
        delta IAt
        dsimp only
        simp only [emp_sepConj]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨hrbx, rfl, hrbp, ?_, rfl, ?_, ⟨hhl, hshk, hshl, hms⟩, hftl, ParamLvlsAt.ext hext hpl,
          decodeLs_some_ext hext hdl, decodeLs_some_ext hext (hle _ hemem).1, AllLiveH.ext hext hlf,
          AllLiveH.ext hext hlp, AllLiveH.ext hext hld, AllLiveH.ext hext (hle _ hemem).2⟩
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (nw.getD 1 0#64 >>> 32)))).toNat =
            (a.a.es[g.i - 1]).lvls
          rw [← hnwok.lvls]
          simp only [BitVec.toNat_setWidth, hi32]
          have hmm : ∀ y : Nat, y % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = y % 2 ^ 32 := fun y => by
            rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt y (by decide : 2 ^ 32 > 0)) (by decide : 2 ^ 32 < 2 ^ 64)),
              Nat.mod_mod]
          exact hmm _
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (nw.getD 3 0#64 >>> 0))).toNat = (a.a.es[g.i - 1]).ds.length
          rw [← hnwok.nds]
          simp only [BitVec.toNat_setWidth, lo32, BitVec.ushiftRight_zero]
          rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + ndT + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom8
      case hacc => exact hka
      case hracc => exact hra.mono (by rw [ht8]; lia) (by rw [ht8]; lia)
      case hxacc => exact hsh
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any' hm' (by xent)
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
        have henv : x1.env = a.x.env := (show x1.env = g.x.env from hx1).trans henv
        have hrax1 : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
        refine wpS_sat_pure (by
          conv =>
            lhs
            delta IAt ConLecheX86.Prove.F11.TargetClassMatch.sig
            dsimp only
            simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hrt => ?_)
        subst hrt
        have hrdn' : RdOK s.regs.rdx.toBitVec 40 := hrdn
        have hm1 : g.i - 1 < a.a.es.length := hc
        have hgeo' := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1
        have hext' := ConLecheX86.Model.Store.Ext.trans hext hext1
        have hext'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
        have hφ' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
        xstep 5
        case ht =>
          rename_i hz
          have hz' : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
          have hv : v = false := by
            cases v
            · rfl
            · exfalso
              have h0 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 0 := by rw [hz']; rfl
              rw [BitVec.toNat_setWidth, hrax1] at h0
              simp at h0
          subst hv
          have htm' := tm_match htm hany hM1
          xcut (.loop ⟨g.i - 1, σ1, x1, φ1, g.rest, g.as⟩)
          · exact ⟨⟨htsp, hrbx, hrbp, hr13, Nat.le_trans (Nat.sub_le _ _) hi,
              (show g.rest.length + (g.i - 1) ≤ a.a.es.length by lia), has, h14, h15, rfl, hkept, hS, hB,
              ⟨s0, hs0, hargs, hacc⟩, hal, by rw [hdrop]; exact htm', hrep1, hgeo', hka1, hext', hφ', hext'_pk, hrl, hroom8,
              htl, htr, mn_sub_skip hpos hc htl hsub⟩, henv, h12⟩
          · have h1 := sat_conv hm (by xent) (close_cell (c := s.regs.rdx.toBitVec) hnwok hrdn')
            rw [hrdx] at h1
            have h2 := sat_conv h1 (by xent) hjoin
            simp only [loopMem]
            xsep h2
          · show _ < (a.a.M.ctors.length + 2) * (g.i - 1) + (a.a.M.ctors.length + 1 - j)
            lia
        case h.hf.h.h.h =>
          rename_i hnz
          have hnz' : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
          have hv : v = true := by
            cases v
            · exfalso
              have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax1]; rfl)
              rw [h0] at hnz'
              simp at hnz'
            · rfl
          subst hv
          have htm' := tm_match htm hany hM1
          have hlr : g.rest.length + 1 ≤ a.a.es.length := by lia
          have ha : a.rt + BitVec.ofNat 64 (8 * (a.a.es.length - (g.rest.length + 1))) =
              s.regs.r13.toBitVec - 8#64 := by
            rw [hr13]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            lia
          have hsplit : memRegion a.rt (8 * (a.a.es.length - g.rest.length)) ⊢
              memRegion a.rt (8 * (a.a.es.length - (g.rest.length + 1))) ∗
                memRegion (s.regs.r13.toBitVec - 8#64) 8 := by
            have hsp := memRegion_split a.rt (8 * (a.a.es.length - (g.rest.length + 1))) 8 (by lia)
            rw [show 8 * (a.a.es.length - (g.rest.length + 1)) + 8 = 8 * (a.a.es.length - g.rest.length) by lia,
              ha] at hsp
            rw [hsp]
            exact entails_refl _
          have hw13 : WrOK (s.regs.r13.toBitVec - 8#64) 8 := by
            have := hra.2.2.2.sub (8 * (a.a.es.length - (g.rest.length + 1))) 8 (by lia)
            rwa [ha] at this
          refine wpS_sat_conv (ent_conv (by xent) hsplit) ?_
          xrun hk
          xcut (.loop ⟨g.i - 1, σ1, x1, φ1, a.a.es[g.i - 1] :: g.rest, a.a.tas.getD (g.i - 1) 0#64 :: g.as⟩)
          · refine ⟨⟨htsp, hrbx, hrbp, ?_, Nat.le_trans (Nat.sub_le _ _) hi,
              (show (g.rest.length + 1) + (g.i - 1) ≤ a.a.es.length by lia), ?_, h14, h15, rfl, hkept, hS, hB,
              ⟨s0, hs0, hargs, hacc⟩, hal, by rw [hdrop]; exact htm', hrep1, hgeo', hka1, hext', hφ', hext'_pk, hrl, hroom8,
              htl, htr, mn_sub_keep hpos hc htl hsub⟩, henv, h12⟩
            · show s.regs.r13.toBitVec - 8#64 = _
              rw [List.length_cons, ha]
            · show (a.a.tas.getD (g.i - 1) 0#64 :: g.as).length = (a.a.es[g.i - 1] :: g.rest).length
              simp only [List.length_cons, has]
          · have h0 := hm
            rw [h12] at h0
            have h1 := sat_conv h0 (by xent) (close_cell (c := s.regs.rdx.toBitVec) hnwok hrdn')
            rw [hrdx] at h1
            have h2 := sat_conv h1 (by xent) hjoin
            simp only [loopMem, List.length_cons, pointsToWords64_cons, BitVec.sub_add_cancel]
            xsep h2
          · show _ < (a.a.M.ctors.length + 2) * (g.i - 1) + (a.a.M.ctors.length + 1 - j)
            lia

/-! ## The result -/

theorem majorNfs_meets_codeE {k : Nat} (hk : XInfixAt code k) (nd ndT : Nat) (hnd : 64 + ndT ≤ nd)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htcm : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T ndT).Meets 0 (Kraken.Labels.label! "ib_target_class_match")) :
    (majorNfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T nd x R ra t).runs_label
    (fun | .entry => r_entryE T hk nd ndT hnd hal0 x R ra t | .loop g => r_loopE T hk nd ndT hnd x R ra t g
         | .any g j nw cw => r_anyE T hk nd ndT hnd htcm x R ra t g j nw cw)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4T.MajorNfs
