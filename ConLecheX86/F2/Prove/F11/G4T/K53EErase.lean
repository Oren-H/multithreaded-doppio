import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53Erase
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.K53Erase

open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_loopE {k : Nat} (hk : XInfixAt eraseCode k) {nd ndr : Nat} (hnd : 80 + ndr ≤ nd)
    (hr : (replaceEraseK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List Handle) (σi : RState)
    (xi : KImg T.V) (φi : Nat) (src : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((eraseEC T nd).Outcome 0 x R ra t) (.loop vs σi xi φi src) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix⟩ := hpre
  have hsrcl : src.length = x.a.hs.length := by rw [← hfix.srcEq, List.length_map]
  have hn32 := hfix.n32
  have hvle := hok.le
  have hneed := hfix.need
  have h72 : (t.regs.rsp.toBitVec - 72#64).toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [LoopMem]
  xrun hk
  case h.hf.h =>
    rename_i hne
    have hlt : vs.length < x.a.hs.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have : s.regs.r13.toBitVec.toNat ≠ s.regs.rbp.toBitVec.toNat := fun h => h1 (BitVec.eq_of_toNat_eq h)
      omega
    have hlt' : s.regs.r13.toBitVec.toNat < src.length := by omega
    have e4 : s.regs.r13.toBitVec * 4#64 = BitVec.ofNat 64 (4 * s.regs.r13.toBitVec.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrd : RdOK (s.regs.rbx.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
      rw [e4, hbx]; exact hfix.rdsrc.sub _ _ (by omega)
    rw [← hbx, words32RO_splitB s.regs.rbx.toBitVec s.regs.r13.toBitVec src hlt']
    xrun hk
    have hsrci : (src.getD s.regs.r13.toBitVec.toNat 0#32).toNat = x.a.hs[vs.length] := by
      have e1 : x.a.hs[vs.length] = (src.map BitVec.toNat)[vs.length]'(by rw [List.length_map]; omega) := by
        simp only [hfix.srcEq]
      rw [e1, List.getElem_map, h13, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    have hlive : LiveE σi.store x.a.hs[vs.length] := (hfix.live _ (List.getElem_mem hlt)).ext hok.ext
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 80) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
        at this
    have hr8 := le_round8 (4 * x.a.hs.length)
    have hroom' := hfix.room'
    have hwr : WrOK (s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64) 4 := by
      rw [e4, h12, h13]; exact hfix.racc.2.2.2.sub _ _ (by omega)
    have hxa : RdOK (t.regs.rsp.toBitVec - 72#64) 40 :=
      (hfix.area.guard (slack := 72) (by omega)).1.within (by simp)
    xcallK hr with (⟨x.S, x.B, x.fe, xi, σi, φi, false, x.lo, x.lim,
        ⟨t.regs.rsp.toBitVec - 72#64, emws, x.a.hs[vs.length]⟩⟩ : KArgs T.V RfeArgs) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, RfeArgs.cells]
      rw [hsp]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
    case hregs =>
      refine ⟨hsp, ?_, hlive, emws_ok⟩
      show (BitVec.setWidth 64 (src.getD s.regs.r13.toBitVec.toNat 0#32)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hsrci
    case hrep => exact hok.rep
    case hn => exact Nat.le_trans hok.φle hfix.top
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + ndr + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, h72]; omega
    case hacc => exact hfix.acc.of_geom hok.geo
    case hxacc => exact hxa
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp, h72]; have := hfix.al; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact any_absorb (any_absorb hm')
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax, hlv1⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
      have hv : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v1 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax']
      have ha : x.rt + BitVec.ofNat 64 (4 * vs.length) = s.regs.r12.toBitVec + s.regs.r13.toBitVec * 4#64 := by
        rw [h12, e4, h13]
      have hsplit : memRegion (x.rt + BitVec.ofNat 64 (4 * vs.length)) (4 * x.a.hs.length - 4 * vs.length) =
          memRegion (x.rt + BitVec.ofNat 64 (4 * vs.length)) 4 ∗
            memRegion (x.rt + BitVec.ofNat 64 (4 * vs.length) + BitVec.ofNat 64 4)
              (4 * x.a.hs.length - 4 * vs.length - 4) := by
        rw [← memRegion_split _ 4 _ (by omega)]; congr 1; omega
      simp only [ConLecheX86.F2.Prove.F7.KAt, RfeArgs.cells]
      rw [hsplit, ha]
      xrun hk
      have hgeo1' : KGeom T.V xi x1 := hgeo1
      have hext1' : σi.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φi := hφ1
      have hm1' : @eraseFVarTysF2 RState T.I x.a.hs[vs.length] σi = .ok (v1, σ1) := hm1
      xcut (.loop (vs ++ [v1]) σ1 x1 φ1 src)
      · refine ⟨⟨hsp, hbx, hbp, h12, ?_, h14, h15, rfl, hkept⟩, ⟨?_, ?_, hrep1, hok.geo.trans hgeo1',
          hok.ext.trans hext1', Nat.le_trans hφ1' hok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk), ?_⟩, hfix⟩
        · show (s.regs.r13.toBitVec + 1#64).toNat = _
          rw [BitVec.toNat_add, h13, List.length_append, List.length_singleton]
          simp only [BitVec.toNat_ofNat]; omega
        · rw [List.length_append, List.length_singleton]
          exact mapM_take_succ _ _ _ hlt hok.run hm1'
        · rw [List.length_append, List.length_singleton]; omega
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hok.live h hh).ext hext1'
          · rw [List.mem_singleton.1 hh]; exact hlv1
      · rw [hv, ← ha, ← words32RO_splitB _ _ src hlt', hbx, hsp] at hm
        have hA : x.rt + BitVec.ofNat 64 (4 * (vs.length + 1)) = x.rt + BitVec.ofNat 64 (4 * vs.length) + 4#64 := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hN : 4 * x.a.hs.length - 4 * (vs.length + 1) = 4 * x.a.hs.length - 4 * vs.length - 4 := by omega
        simp only [LoopMem, List.map_append, List.map_cons, List.map_nil, List.length_append,
          List.length_singleton]
        rw [ibList_snoc, List.length_map, hA, hN, memRegion_zero, emp_sepConj]
        xsep hm
      · simp only [List.length_append, List.length_singleton]; omega
  case ht.h.h =>
    rename_i heq
    have hn : vs.length = x.a.hs.length := by rw [← h13, ← hbp, heq]
    have ht72 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; bv_omega
    obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 72) (by omega)
    have hsr' : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsr
    rw [ht72]
    xnormt
    xrun hk
    xend
    have hroom' := hfix.room'
    have hrl := x.rl.isLt
    have hrun : ConLecheX86.F2.Prove.F11.G4T.K53Erase.model T x.a x.fe x.σ = .ok (vs, σi) := by
      have := hok.run; rwa [List.take_of_length_le (by omega)] at this
    have hrt' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.hs.length))).toNat =
        x.rt.toNat + round8 (4 * x.a.hs.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : round8 (4 * x.a.hs.length) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    have hal' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.hs.length))).toNat % 8 = 0 := by
      rw [hrt']; have := hfix.room.al_top; have := round8_mod (4 * x.a.hs.length); omega
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T vs σi xi φi (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.hs.length))) ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, hok.live, hok.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hok.geo, hfix.acc.of_geom hok.geo, hok.ext, hok.φle, hok.ext_pk, by omega,
        ⟨by have := hfix.room.le1; omega, by omega, hal', hfix.room.al_lim⟩⟩ hok.geo.2.2.1 ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht72]; bv_omega
    · rw [hn, Nat.sub_self, memRegion_zero, emp_sepConj] at hm
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hsRO_intro hfix.srcEq hfix.rdsrc)
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono (words64_region s.regs.rsp.toBitVec emws (by decide))
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
              (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))))))
        hm
      rw [show 8 * emws.length = 40 from rfl] at hm2
      have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht72]; bv_omega
      have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht72]; bv_omega
      have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [ht72]; bv_omega
      have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [ht72]; bv_omega
      have hpure : s.regs.r12.toBitVec = x.rt ∧ vs.length = x.a.hs.length ∧
          (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.hs.length))).toNat = x.rt.toNat + round8 (4 * x.a.hs.length) :=
        ⟨h12, hn, hrt'⟩
      simp only [K53Erase.sig, K53Erase.cells, K53Erase.out]
      rw [pure_sepConj_of_true hpure, frame72 (by omega), ← hsp, e32, e24, e16, e8, ht72]
      xsep hm2

/-! ## The entry -/

set_option maxHeartbeats 8000000 in
theorem r_entryE {k : Nat} (hk : XInfixAt eraseCode k) {nd : Nat} (hnd : 80 ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((eraseEC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hn32, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [pre_eq]
  unfold HsRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun ws => wpS_pureL fun ⟨hws1, hws2⟩ => ?_
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 80) (by omega)
  have h72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by omega
  rw [← hsp', frame72 (by omega), region40, memRegion_split_below h8]
  xnormt
  xrun hk
  have hsaved' := hsaved
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved'
  have hrdi : (s.regs.rsi.toBitVec * 4#64).toNat = 4 * x.a.hs.length := by
    rw [BitVec.toNat_mul, hsi]; simp only [BitVec.toNat_ofNat]; omega
  xcallHe ha with (⟨x.rb, x.rt, x.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry_regs_r14, memRegion_zero, emp_sepConj]
    rw [h14]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [h72]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec x.rt x.rl
    rw [F7.callEntry_r14]; exact h14 ▸ hra
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8)
    have e0 : s.regs.rsp.toBitVec - 72#64 - 8 - BitVec.ofNat 64 0 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 80) =
        0#64 := by bv_omega
    exact ⟨hsr.within (by rw [e0]; simp), hsw.within (by rw [e0]; simp)⟩
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · iterate 14 apply any_absorb
      exact hm'
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = x.rt := hres1.1
    simp only [ibAllocC, callEntry_regs_r14, callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_pureL fun ⟨hle, _⟩ => ?_
    rw [h14]
    xnormt
    xrun hk
    have hle' : 4 * x.a.hs.length ≤ x.rl.toNat - x.rt.toNat := by rw [← hrdi]; assumption
    have hal8 : (x.rl.toNat - x.rt.toNat) % 8 = 0 := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; omega
    have hroom' : x.rt.toNat + round8 (4 * x.a.hs.length) ≤ x.rl.toNat := by
      have := round8_le hle' hal8; have := hroom.le2; omega
    have hr8 := le_round8 (4 * x.a.hs.length)
    have hrl := x.rl.isLt
    xcut (.loop [] x.σ x.x x.φ ws)
    · refine ⟨⟨?_, hdi, hsi, hrax1, rfl, h140, h150, rfl, hkept⟩,
        ⟨mapM_take_zero _ _ _, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
          Nat.le_refl _, fun _ _ _ => rfl, fun _ hh => by simp at hh⟩,
        ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, hlive, hws1, hws2, hn32, hφ, hlim,
          hsp' ▸ hneed', hroom, hroom', hka, hra, hsp' ▸ harea, hsp' ▸ hal, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      show s.regs.rsp.toBitVec - 72#64 = t.regs.rsp.toBitVec - 72#64
      rw [hsp']
    · rw [hrdi] at hm
      have hsplit : memRegion x.rt (round8 (4 * x.a.hs.length)) = memRegion x.rt (4 * x.a.hs.length) ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.hs.length)) (round8 (4 * x.a.hs.length) - 4 * x.a.hs.length) := by
        rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
      rw [hsplit] at hm
      simp only [LoopMem, List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, IbList,
        X86WP.Heap.pointsToWords32_nil, emp_sepConj, memRegion_zero, emws, X86WP.Heap.pointsToWords64_cons,
        X86WP.Heap.pointsToWords64_nil, sepConj_emp]
      rw [← hsp', ← h130, ← h120, ← hbp0, ← hbx0, memRegion_split_below h8]
      xnormt
      xsep hm
    · rw [List.length_nil, Nat.sub_zero]; omega

/-! ## The result -/

/-- **`ib_target_k53_erase` meets `eraseEC T nd`** at every placement `k` of its blocks, whenever the code at
`ib_alloc` meets `ibAllocC` and the code at `ib_replace_fvars` meets `replaceEraseK T ndr`, with
`80 + ndr ≤ nd`. -/
theorem erase_meets_codeE {k : Nat} (hk : XInfixAt eraseCode k) {nd ndr : Nat} (hnd : 80 + ndr ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (replaceEraseK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (eraseEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entryE T hk (by omega) ha x R ra t
      | .loop vs σi xi φi src => r_loopE T hk hnd hr x R ra t vs σi xi φi src)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc, hstk⟩ hmem

theorem ib_target_k53_erase_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd ndr : Nat} (hnd : 80 + ndr ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (replaceEraseK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (eraseEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase") := by
  have h := code_eq_text ▸ hk
  rw [code_split] at h
  exact erase_meets_codeE T h.append_right.append_left hnd ha hr

end ConLecheX86.F2.Prove.F11.G4T.K53Erase
