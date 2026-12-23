import ConLecheX86.F2.Prove.F11.PiDomsProof
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_split)

namespace ConLecheX86.F2.Prove.F11.G4.PiDomsProofE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.PiDomsProof
open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs PdArgs.regs pdRes pdOut)
open ConLecheX86.F2.Prove.F11.G4T.ACallees (piDomsC piDomsEC)

variable (T : TierI)

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem pde_entry {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 64 ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T PdArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((piDomsEC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hle, hlive, h62⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [pre_eq]
  unfold HsRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun ws => wpS_pureL fun ⟨hws1, hws2⟩ => ?_
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) (by omega)
  have h56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by omega
  have hra0 := hra
  rw [← hsp', frame56 (by omega), memRegion_split_below h8, room_at h14]
  rw [← h14] at hra
  have h944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hra.2.1
  xnormt
  xrun hk
  have hsaved' := hsaved
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved'
  have hrdi : (s.regs.rsi.toBitVec * 4#64).toNat = 4 * x.a.xs.length := by
    rw [BitVec.toNat_mul, hsi]; simp only [BitVec.toNat_ofNat]; omega
  have hst : StackAt 0 (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) :=
    (harea.below (n := 64) (by omega)).guard (slack := 0) (by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e64 : s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 := by
    rw [BitVec.sub_sub]; rfl
  xcallHe ha with (⟨x.rb, x.rt, x.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, IbRoom, callEntry_regs_r14, memRegion_zero, emp_sepConj]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [h56]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec x.rt x.rl
    rw [F7.callEntry_r14]; exact hra
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
    rw [e64]; exact hst
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · absorb_to2 hm'
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = x.rt := hres1.1
    simp only [ibAllocC, callEntry_regs_r14, callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_pureL fun ⟨hle4, _⟩ => ?_
    xnormt
    xrun hk
    have hle' : 4 * x.a.xs.length ≤ x.rl.toNat - x.rt.toNat := by rw [← hrdi]; exact hle4
    have hal8 : (x.rl.toNat - x.rt.toNat) % 8 = 0 := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; omega
    have hroom' : x.rt.toNat + round8 (4 * x.a.xs.length) ≤ x.rl.toNat := by
      have := round8_le hle' hal8; have := hroom.le2; omega
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrl := x.rl.isLt
    have he32 : x.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle
    xcut (.loop [] x.a.e x.σ x.x x.φ ws)
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, h140, h150, rfl, hkept⟩,
        ⟨@Run.zero RState T.I _ _ _, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
          Nat.le_refl _, fun _ _ _ => rfl, fun _ hh => by simp at hh, hle⟩,
        ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, hlive, hws1, hws2, h62, hφ, hlim,
          hsp' ▸ hneed', hroom, hroom', hka, hra0, hsp' ▸ harea, hsp' ▸ hal⟩⟩
      · show s.regs.rsp.toBitVec - 56#64 = t.regs.rsp.toBitVec - 56#64
        rw [hsp']
      · show s.regs.rdi.toBitVec = _
        rw [hdi, List.length_nil, Nat.mul_zero]; simp
      · show s.regs.rsi.toBitVec.toNat = _
        rw [hsi, List.length_nil, Nat.sub_zero]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = _
        exact zx32 hdx he32
      · show s1.regs.rax.toBitVec = _
        rw [hrax1, List.length_nil, Nat.mul_zero]; simp
    · rw [hrdi] at hm
      have hsplit : memRegion x.rt (round8 (4 * x.a.xs.length)) = memRegion x.rt (4 * x.a.xs.length) ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.xs.length)) (round8 (4 * x.a.xs.length) - 4 * x.a.xs.length) := by
        rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
      rw [hsplit, hrax1] at hm
      simp only [LoopMem, List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, IbList,
        X86WP.Heap.pointsToWords32_nil, emp_sepConj, memRegion_zero]
      rw [← hsp', ← h130, ← h120, ← hbp0, ← hbx0, memRegion_split_below h8, room_at h14]
      simp only [IbRoom] at hm
      xnormt
      xsep hm
    · rw [List.length_nil, Nat.sub_zero]; omega

/-! ## The loop -/

set_option maxHeartbeats 8000000 in
theorem pde_loop {k : Nat} (hk : XInfixAt code k) {nd dI : Nat} (hnd : 64 + dI ≤ nd)
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (x : IArgs T PdArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ds : List Handle) (ej : Handle)
    (σj : RState) (xj : KImg T.V) (φj : Nat) (src : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((piDomsEC T nd).Outcome 0 x R ra t) (.loop ds ej σj xj φj src) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix⟩ := hpre
  have hsrcl : src.length = x.a.xs.length := by rw [← hfix.srcEq, List.length_map]
  have hvle := hok.le
  have hneed := hfix.need
  have htl := t.regs.rsp.toBitVec.isLt
  have h56 : (t.regs.rsp.toBitVec - 56#64).toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp, h56]
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have ht56 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hacc := hfix.acc.of_geom hok.geo
  have hBw : WrOK s.regs.r15.toBitVec (4 * xj.img.us.length) := hB' ▸ hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (σj.store.viewE? ej).isSome = true from hok.cur)
  have hsp3 : ej + 3 ≤ xj.img.us.length := viewE_span hok.rep.1 hv
  have hr12 : s.regs.r12.toBitVec.toNat + 3 ≤ xj.img.us.length := by rw [h12]; exact hsp3
  have h944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hS' ▸ hfix.racc.2.1
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by omega)
  have e56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := hsp.symm
  rw [e56] at hsr hsw
  have hwf := hok.rep.1.wf
  simp only [LoopMem]
  rw [kcells_at T.V xj hB', room_at hS', ht56]
  xnormt
  xrun hk
  case h.hf.h.h.hf.h.h =>
    rename_i hne h7
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : ds.length < x.a.xs.length := by omega
    have hj : ds.length < src.length := by omega
    have htag : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = ConLecheX86.Prove.Store.tagOf (.e v) :=
      viewE_tag8 hok.rep.1 hv
    have h7' : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = 7 := by
      rw [← h12]
      have := congrArg BitVec.toNat h7
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
      omega
    rw [h7'] at htag
    obtain ⟨d, b, rfl⟩ := (tag7_iff v).1 htag.symm
    obtain ⟨hw1lo, hw1hi, hld, hlb, hd32, hb32⟩ := pi_word1 hok.rep.1 hv
    have hsrcj : (src.getD ds.length 0#32).toNat = x.a.xs[ds.length] := by
      have e1 : x.a.xs[ds.length] = (src.map BitVec.toNat)[ds.length]'(by rw [List.length_map]; omega) := by
        simp only [hfix.srcEq]
      rw [e1, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hcell : x.a.xa + BitVec.ofNat 64 ds.length * 4#64 = s.regs.rbx.toBitVec := by
      rw [ConLecheX86.Prove.F9.ofNat_mul4, hbx]
    have hrd : RdOK s.regs.rbx.toBitVec 4 := by
      rw [hbx]; exact hfix.rdsrc.sub _ _ (by omega)
    have hroom' := hfix.room'
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrl := x.rl.isLt
    have hwr : WrOK s.regs.r13.toBitVec 4 := by
      rw [h13]; exact hfix.racc.2.2.2.sub _ _ (by omega)
    have hsplit : memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length)) (4 * x.a.xs.length - 4 * ds.length) =
        memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length)) 4 ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length) + BitVec.ofNat 64 4)
            (4 * x.a.xs.length - 4 * ds.length - 4) := by
      rw [← memRegion_split _ 4 _ (by omega)]; congr 1; omega
    rw [words32RO_split x.a.xa src ds.length hj, hcell, hsplit, ← h13]
    xrun hk
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp, BitVec.sub_sub]; rfl] at this
    xcallK hi with (⟨x.S, x.B, x.fe, xj, σj, φj, false, x.lo, x.lim,
        ⟨b, x.a.xs[ds.length], 0⟩⟩ : KArgs T.V HHN) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      rw [kcells_at T.V xj hB']
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; exact hS'
    case h15 => show s.regs.r15.toBitVec = x.B; exact hB'
    case hregs =>
      refine ⟨?_, ?_, rfl, hlb, (hfix.live _ (List.getElem_mem hlt)).ext hok.ext⟩
      · show (BitVec.setWidth 64 (xj.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [h12, hw1hi, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
          Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide))]
      · show (BitVec.setWidth 64 (src.getD ds.length 0#32)).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hsrcj
    case hrep => exact hok.rep
    case hn => exact Nat.le_trans hok.φle hfix.top
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + dI + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · absorb_to2 hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax, hlv1⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
      have hv32 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
      have hgeo1' : KGeom T.V xj x1 := hgeo1
      have hext1' : σj.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φj := hφ1
      have hm1' : @instantiate1FastF2 RState T.I coreWalkFuel b x.a.xs[ds.length] 0 σj = .ok (v1, σ1) := hm1
      have hvI : (@IndCtx.store RState T.I σj).viewE? ej = some (.forallE d b) := by rw [T.store_eq]; exact hv
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.loop (ds ++ [d]) v1 σ1 x1 φ1 src)
      · refine ⟨⟨hsp, ?_, ?_, ?_, ?_, h14, h15, rfl, hkept⟩,
          ⟨@Run.step RState T.I _ _ _ _ _ _ _ _ _ _ hlt hok.run hvI hm1', ?_, hrep1, hok.geo.trans hgeo1',
            hok.ext.trans hext1', Nat.le_trans hφ1' hok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk), ?_, hlv1⟩, hfix⟩
        · show s.regs.rbx.toBitVec + 4#64 = _
          rw [hbx, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub, List.length_append, List.length_singleton]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
          exact zx32 hrax' hv32
        · show s.regs.r13.toBitVec + 4#64 = _
          rw [h13, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [List.length_append, List.length_singleton]; omega
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact ((hok.live h hh).ext hext1')
          · rw [List.mem_singleton.1 hh]; exact hld.ext hext1'
      · have hval : xj.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 d := by
          rw [h12, hw1lo]
        rw [hval, h13, ← hcell, ← words32RO_split x.a.xa src ds.length hj] at hm
        have hA : x.rt + BitVec.ofNat 64 (4 * (ds.length + 1)) = x.rt + BitVec.ofNat 64 (4 * ds.length) + 4#64 := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hN : 4 * x.a.xs.length - 4 * (ds.length + 1) = 4 * x.a.xs.length - 4 * ds.length - 4 := by omega
        simp only [LoopMem, List.length_append, List.length_singleton]
        rw [iblist_snoc, hA, hN, memRegion_zero, emp_sepConj, room_at hS', ht56,
          show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
        xnormt
        xsep hm
      · simp only [List.length_append, List.length_singleton]; omega
  case ht.h.h.h.h.h.h.h.h =>
    rename_i hz
    have hn : ds.length = x.a.xs.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz]; rfl
      omega
    xend
    have hroom' := hfix.room'
    have hrl := x.rl.isLt
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrun : @targetPiDomsWithF2 RState T.I x.a.xs x.a.e x.σ = .ok (some ds, σj) :=
      @Run.last RState T.I _ _ _ _ _ _ hn hok.run
    have hrt' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat =
        x.rt.toNat + round8 (4 * x.a.xs.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : round8 (4 * x.a.xs.length) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    have hal' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat % 8 = 0 := by
      rw [hrt']; have := hfix.room.al_top; have := round8_mod (4 * x.a.xs.length); omega
    have hd32 : ∀ d ∈ ds, d < 2 ^ 32 := fun d hd => ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.rep.1.wf2 (hok.live d hd)
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (some ds) σj xj φj (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))) ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, ⟨rfl, hok.live⟩, hok.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hok.geo, hacc, hok.ext, hok.φle, hok.ext_pk, by rw [hrt']; omega,
        ⟨by have := hfix.room.le1; omega, by omega, hal', hfix.room.al_lim⟩⟩ hok.geo.2.2.1 ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht56, BitVec.add_assoc]; rfl
    · rw [← kcells_at T.V xj hB', ← room_at hS'] at hm
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hsRO_intro hfix.srcEq hfix.rdsrc) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))))))))) hm
      rw [hn, Nat.sub_self, memRegion_zero, emp_sepConj] at hm2
      have hpure : True ∧ (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat =
          x.rt.toNat + round8 (4 * x.a.xs.length) ∧ ∀ d ∈ ds, d < 2 ^ 32 := ⟨trivial, hrt', hd32⟩
      dsimp only
      simp only [pdOut, ConLecheX86.Prove.F11.G4T.MinorSlot.u32s]
      rw [pure_sepConj_of_true hpure, hn, ht56, frame56 (lo := x.lo) (r := s.regs.rsp.toBitVec + 56#64) (by rw [← ht56]; omega),
        show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
      xnormt
      xsep hm2
  case ht.h.h.h.h.h.h.h.h.h.h =>
    rename_i hne h7 _ _
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : ds.length < x.a.xs.length := by omega
    have htag : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = ConLecheX86.Prove.Store.tagOf (.e v) :=
      viewE_tag8 hok.rep.1 hv
    have hnpi : ∀ d b, v ≠ .forallE d b := by
      intro d b hvd
      subst hvd
      have h7n : BitVec.setWidth 32 (BitVec.setWidth 8 (xj.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 7#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [h12]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htag ⊢
        rw [htag]; rfl
      rw [h7n] at h7
      exact absurd h7 (by decide)
    have hvI : (@IndCtx.store RState T.I σj).viewE? ej = some v := by rw [T.store_eq]; exact hv
    xend
    have hroom' := hfix.room'
    have hrl := x.rl.isLt
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrun : @targetPiDomsWithF2 RState T.I x.a.xs x.a.e x.σ = .ok (none, σj) :=
      @Run.none RState T.I _ _ _ _ _ _ _ hlt hok.run hvI hnpi
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T none σj xj φj x.rt ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, ⟨rfl, rfl⟩, hok.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hok.geo, hacc, hok.ext, hok.φle, hok.ext_pk, Nat.le_refl _,
        hfix.room⟩ hok.geo.2.2.1 ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht56, BitVec.add_assoc]; rfl
    · rw [← kcells_at T.V xj hB'] at hm
      have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hsRO_intro hfix.srcEq hfix.rdsrc) (sepConj_mono (iblist_region _ _ (by omega)) (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))))))))) hm
      dsimp only
      simp only [pdOut]
      rw [pure_sepConj_of_true trivial, room_at hS', room_split hvle hroom', ht56,
        frame56 (lo := x.lo) (r := s.regs.rsp.toBitVec + 56#64) (by rw [← ht56]; omega),
        show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
      xnormt
      xsep hm2

/-! ## The result -/

/-- **`ib_target_pi_doms_with` meets `piDomsEC T nd`** at every placement `k` of its blocks, whenever the code at
`ib_alloc` meets `ibAllocC` and the code at `inst1_m` meets `Leaf.inst1IK T dI`, with `64 + dI ≤ nd`. -/
theorem pde_meets_code {k : Nat} (hk : XInfixAt code k) {nd dI : Nat} (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (piDomsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => pde_entry T hk (by omega) ha x R ra t
      | .loop ds ej σj xj φj src => pde_loop T hk hnd hi x R ra t ds ej σj xj φj src)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc, hstk⟩ hmem

/-- **`ib_target_pi_doms_with` meets `piDomsEC T nd` (THE RESULT, the env-keeping second theorem).** The code the
reader reads from the pinned text `ib_target_pi_doms_with`, placed anywhere in any host program, meets
`piDomsC T nd`'s contract in the form `ibEC` with the exit fact `x'.env = a.x.env`: the statement of
`PiDomsProof.ib_target_pi_doms_with_meets` with the environment's image kept. Relative to `ibAllocC` at `ib_alloc`
and `Leaf.inst1IK T dI` at `inst1_m`, with `64 + dI ≤ nd`. -/
theorem ib_target_pi_doms_with_meetsE {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_pi_doms_with k)
    (T : TierI) (nd dI : Nat) (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") :=
  pde_meets_code T (code_eq_text ▸ hk) hnd ha hi

end ConLecheX86.F2.Prove.F11.G4.PiDomsProofE
