import ConLecheX86.F2.Prove.F11.DreadReadAux
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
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
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code code_eq_text)

variable (T : TierI) [XHost]

theorem nn_end_of {F : SepProp} {ra : Int64} {t t' st : MachineData} {pc : Int64} (x : IArgs T ReadArgs)
    (nd : Nat) (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (readC T nd).Outcome 0 x F ra t ⟨st, pc⟩ := by
  unfold readC; rw [ibWC_outcome]; exact ConLecheX86.F2.Prove.F11.ibC.out_end_of T h h14 h15 hk hm

theorem nn_none_mem (x : IArgs T ReadArgs) (t : MachineData) (ra : Int64) (R : SepProp) (x' : KImg T.V)
    (φ' : Nat) (rt1 rt' b v56 : BitVec 64) (h1 : x.rt.toNat ≤ rt1.toNat) (h2 : rt1.toNat ≤ rt'.toNat) :
    Saved ra t b ∗ memRegion (b + 64#64) 8 ∗ ((b + 56#64) ↦₆₄ v56) ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
      ((b + 16#64) ↦₆₄ x.a.out) ∗ ((b + 8#64) ↦₆₄ x.a.pa) ∗ (b ↦₆₄ x.rt) ∗
      ((KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗ XC x.a ∗
        memRegion x.rt (rt1.toNat - x.rt.toNat) ∗ memRegion rt1 (rt'.toNat - rt1.toNat) ∗
        memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)
    ⊢ NoneMem T x t ra R x' φ' rt' b := by
  have hj : memRegion x.rt (rt1.toNat - x.rt.toNat) ∗ memRegion rt1 (rt'.toNat - rt1.toNat) ⊢
      memRegion x.rt (rt'.toNat - x.rt.toNat) := by
    have := region_join x.rt rt1 (rt1.toNat - x.rt.toNat) (rt'.toNat - rt1.toNat) (by omega)
      (by have := rt'.isLt; omega)
    rwa [show rt1.toNat - x.rt.toNat + (rt'.toNat - rt1.toNat) = rt'.toNat - x.rt.toNat by omega] at this
  simp only [NoneMem]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_right (sepConj_mono_left ?_))))))))))
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_)))
  rw [← sepConj_assoc]
  refine sepConj_mono hj ?_
  refine SepProp.entails_trans (by rw [sepConj_emp]; exact SepProp.entails_refl _)
    (sepConj_mono_right (entails_anyHeap emp))

theorem nn_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
theorem nn_callEntry_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem nn_callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- `movl 8(%rax), %edi; shlq $2, %rdi` on the SHAPE: `4 nR`. -/
theorem nn_rdi {hdr : List (BitVec 64)} {n : Nat} (h : (BitVec.setWidth 32 (hdr.getD 1 0#64)).toNat = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 0)) <<< 2).toNat = 4 * n := by
  have hn : n < 2 ^ 32 := by rw [← h]; exact BitVec.isLt _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, h, Nat.shiftLeft_eq]
  omega

/-- A zero-extended `movl` of a field below `2^32`. -/
theorem nn_zx {v : BitVec 32} {n : Nat} (h : v.toNat = n) : (BitVec.setWidth 64 v).toNat = n := by
  rw [BitVec.toNat_setWidth, h]; have := v.isLt; omega

/-- The slots' answer opened: the address fact, the payload addresses `Ps` and `SlotsReg`'s facts. -/
theorem nn_open {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {K KW IR X Rest : SepProp} {φ : Prop} {sls : List ClassSlot} {A M w : BitVec 64}
    (h : φ → ∀ Ps : List (BitVec 64), Ps.length = sls.length → M.toNat = A.toNat + 24 * sls.length →
      M.toNat + round8 (4 * sls.length) ≤ w.toNat → sls.length < 2 ^ 32 →
      wpS p Q E s (K ∗ KW ∗ IR ∗ (X ∗ (slotArr A sls Ps ∗ X86WP.Heap.pointsToWords32 M (u32s (motPosOf sls)) ∗
        memRegion (M + BitVec.ofNat 64 (4 * (motPosOf sls).length))
          (round8 (4 * sls.length) - 4 * (motPosOf sls).length) ∗
        chunks sls Ps (M + BitVec.ofNat 64 (round8 (4 * sls.length))) w)) ∗ Rest).Satisfies) :
    wpS p Q E s (K ∗ KW ∗ IR ∗ (X ∗ (⌜φ⌝ ∗ SlotsReg sls A M w)) ∗ Rest).Satisfies := by
  simp only [SlotsReg, sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun Ps => ?_
  rw [sepConj_pure_left_comm X φ, sepConj_pure_left_comm X, sepConj_assoc ⌜φ⌝, sepConj_assoc ⌜_⌝,
    sepConj_pure_left_comm IR, sepConj_pure_left_comm KW, sepConj_pure_left_comm K,
    sepConj_pure_left_comm IR, sepConj_pure_left_comm KW, sepConj_pure_left_comm K]
  exact wpS_pureL fun hφ => wpS_pureL fun ⟨h1, h2, h3, h4⟩ => h hφ Ps h1 h2 h3 h4

set_option maxHeartbeats 8000000 in
theorem r_n {k : Nat} (hk : XInfixAt code k) {ns nd : Nat} (hns : ns + 112 ≤ nd)
    (hsl : (slotsC T ns).Meets 0 (Kraken.Labels.label! "ib_class_read_slots"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) (rc0 : RecShape) (rs : List RecShape)
    (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64) (fvs : List Handle) (body : Handle) :
    (cuts T nd x R ra t).Region ((readC T nd).Outcome 0 x R ra t) (.n rc0 rs σ1 x1 φ1 rt1 fvs body) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hfix⟩, ⟨hrep, hgeo, hacc1, hext, hφ, hext_pk, hrt, hroom1⟩, hrecs, hdi, hsi, hax, hlb,
    hop1, hrt1⟩ := hpre
  obtain ⟨hdi0, hsi0, hhl, hshk, hshnr, hshnp, hmsn, hrsr, hlive⟩ := hfix.regs
  have hhl9 : x.a.hdr.length = 9 := hhl
  have hneed := hfix.need
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 104) (by omega)
  rw [← hsp] at hsr hsw
  have hpa : RdOK x.a.pa 72 := by have := hfix.xacc.1; rwa [hhl9] at this
  simp only [NMem, Saved]
  have h0 : 0 < x.a.p.recs.length := by rw [hrecs]; simp
  have hrP : (hi32 x.a.rs 1).toNat = rc0.rP := by
    have := (hrsr.2 0 h0).2.2
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [this]; simp [hrecs]
  have hrP32 : rc0.rP < 2 ^ 32 := by rw [← hrP]; exact BitVec.isLt _
  have hnP32 : x.a.p.nP < 2 ^ 32 := by rw [← hshnp]; exact BitVec.isLt _
  have hwf1 : σ1.store.WF2 := hrep.1.wf2
  have hb32 : body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1 hlb
  have ht104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by rw [hsp, ht104]
  have hal0 := hfix.al
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
      at this
  xrun hk
  xcallI hsl with (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.lo, x.lim, x.rb, rt1, x.rl,
      ⟨x.a.p, x.a.pa, x.a.hdr, x.a.mws, rc0.rP - x.a.p.nP, body⟩⟩ : IArgs T SlotsArgs) (frame := F1)
  case hmem =>
    simp only [IAt, XC, slotsSig]
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
  case hregs =>
    refine ⟨hdi, hsi, ?_, hlb, ?_, hhl, hshk, hshnp, hmsn, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = body
      exact zx32 hax hb32
    · show rc0.rP - x.a.p.nP < 2 ^ 32; omega
    · show x.a.p.nP + (rc0.rP - x.a.p.nP) ≤ 2 ^ 32; omega
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hfix.top
  case hlo => exact hfix.slack
  case hneed => show x.lo.toNat + ns + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom1
  case hacc => exact hacc1
  case hracc => exact racc_mono hfix.racc hrt hroom1.le2
  case hxacc => exact ⟨hfix.xacc.1, hfix.xacc.2.1⟩
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (nn_end_of T x nd (st := s') hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact nn_end_any hm' (by xent)
  case hret =>
    intro s1 v σ' x' φ' rt' hm1 hres1 hrep' hgeo' hacc' hext' hφ' hext'_pk hrt' hroom'
    have hm1' : @classReadSlotsF2 RState T.I x.a.p x.fe x.a.p.nP (rc0.rP - x.a.p.nP) [] x.a.p.nP body σ1 =
      .ok (v, σ') := hm1
    have hrep'' : KRep T.V x.fe x' σ' := hrep'
    have hgeo'' : IGeom T x1 x' := hgeo'
    have hacc'' : KAcc T.V x.S x.B x' := hacc'
    have hext'' : σ1.store.Ext σ'.store := hext'
    have hext''_pk := hext'_pk
    have hφ'' : φ' ≤ φ1 := hφ'
    have hrt'' : rt1.toNat ≤ rt'.toNat := hrt'
    have hroom'' : IbRoomOK x.rb rt' x.rl := hroom'
    simp only [IAt, slotsSig]
    cases v with
    | none =>
      have hres : s1.regs.rax.toBitVec = 0#64 := hres1.1
      simp only [slotsOut]
      xrun hk
      xcut (.none σ' x' φ' rt')
      · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hfix⟩, ⟨hrep'', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo'', hacc'',
          hext.trans hext'', Nat.le_trans hφ'' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext'' hext_pk hext''_pk), Nat.le_trans hrt hrt'', hroom''⟩, ?_⟩
        simp only [mR]
        rw [hrecs]
        exact @classRead_slots_none RState T.I _ _ _ _ _ _ _ _ _ _ hop1 hm1'
      · refine SepProp.Satisfies.mono (nn_none_mem T x t ra R x' φ' rt1 rt' s.regs.rsp.toBitVec
          s.regs.rsi.toBitVec hrt hrt'') ?_
        simp only [Saved, XC]
        xsep hm
      all_goals (try decide)
      all_goals (try omega)
    | some sls =>
      have hres : s1.regs.rcx.toBitVec.toNat = (motPosOf sls).length := hres1
      simp only [slotsOut]
      refine nn_open fun hax1 Ps hps hM hMw hn32 => ?_
      have hax1' : s1.regs.rax.toBitVec = rt1 := hax1
      have hrb0 := hfix.rb0
      have hrt1pos : rt1 ≠ 0#64 := by
        intro h0
        have := hfix.room.le1
        rw [h0] at hrt
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hrt
        omega
      have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
      have hnR : (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64)).toNat = x.a.p.recs.length := hshnr
      have hnR32 : x.a.p.recs.length < 2 ^ 32 := by rw [← hnR]; exact BitVec.isLt _
      have hrdi := nn_rdi hnR
      xrun hk
      case ht =>
        exfalso
        rename_i _ h0
        exact hrt1pos (hax1'.symm.trans h0)
      xcallHe hal with (⟨x.rb, rt', x.rl⟩ : AllocArgs) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [ibAllocC, nn_callEntry_r14, memRegion_zero, emp_sepConj]
        have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
        rw [hS, memRegion_split_below (n := 8) h8]
        xnormt
        xent
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hargs => exact hroom''
      case hacc =>
        show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec rt' x.rl
        rw [F7.callEntry_r14]
        show IbRoomAcc s.regs.r14.toBitVec rt' x.rl
        rw [hS]
        exact racc_mono hfix.racc (Nat.le_trans hrt hrt'') hroom''.le2
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
      case hend =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (nn_end_of T x nd (st := s') hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact nn_end_any hm' (by xent)
      case hret =>
        intro s2 hres2
        have hrax2 : s2.regs.rax.toBitVec = rt' := hres2.1
        simp only [ibAllocC, nn_callEntry_r14, nn_callEntry_rdi, memRegion_zero, emp_sepConj]
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm]
        refine wpS_pureL fun ⟨hle, _⟩ => ?_
        rw [hrdi] at hle
        rw [hS, hrdi]
        xnormt
        xrun hk
        have hlen0 : sls.length = rc0.rP - x.a.p.nP :=
          @classReadSlots_length RState T.I x.a.p x.fe x.a.p.nP _ _ _ _ _ _ _ hm1'
        have hr0 : x.a.p.recs[0]'h0 = rc0 := by simp [hrecs]
        have hnm := motPosOf_length_le sls
        have hrl := x.rl.isLt
        have hal8 : (x.rl.toNat - rt'.toNat) % 8 = 0 := by
          have := hroom''.al_top; have := hroom''.al_lim; have := hroom''.le2; omega
        have hroomle : rt'.toNat + round8 (4 * x.a.p.recs.length) ≤ x.rl.toNat := by
          have := round8_le hle hal8; have := hroom''.le2; omega
        have hr8 := le_round8 (4 * x.a.p.recs.length)
        have hrt2 : (rt' + BitVec.ofNat 64 (round8 (4 * x.a.p.recs.length))).toNat =
            rt'.toNat + round8 (4 * x.a.p.recs.length) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (show round8 (4 * x.a.p.recs.length) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
        have hroom2 : IbRoomOK x.rb (rt' + BitVec.ofNat 64 (round8 (4 * x.a.p.recs.length))) x.rl :=
          ⟨by have := hroom''.le1; omega, by omega,
            by rw [hrt2]; have := hroom''.al_top; have := round8_mod (4 * x.a.p.recs.length); omega, hroom''.al_lim⟩
        have hrsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 sls.length := by
          apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat, hlen0]; omega
        have hrcx' : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (motPosOf sls).length := by
          apply BitVec.eq_of_toNat_eq; rw [hres, BitVec.toNat_ofNat]; omega
        have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
        xcut (.loop ⟨sls, Ps, rt1, s1.regs.rdx.toBitVec, rt'⟩ [] σ' x' φ'
          (rt' + BitVec.ofNat 64 (round8 (4 * x.a.p.recs.length))))
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hfix⟩, ⟨hrep'', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo'',
            hacc'', hext.trans hext'', Nat.le_trans hφ'' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext'' hext_pk hext''_pk), by omega, hroom2⟩,
            ⟨h0, by rw [hr0]; exact hlen0, hps, hM, hMw, hn32, hrt⟩, ⟨?_, ?_, ?_, ?_⟩, Nat.zero_le _,
            fun c hc => absurd hc List.not_mem_nil, by omega, ?_⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64 >>> 0))).toNat =
              x.a.p.recs.length - [].length
            rw [BitVec.ushiftRight_zero, List.length_nil, Nat.sub_zero]
            exact nn_zx hnR
          · show x.a.hdr.getD 8 0#64 = shRecs x.a.hdr + BitVec.ofNat 64 (48 * [].length)
            simp [shRecs]
          · show s2.regs.rax.toBitVec = rt' + BitVec.ofNat 64 (4 * [].length)
            simp [hrax2]
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64 >>> 32))).toNat = x.a.p.nP
            exact nn_zx hshnp
          · simp only [mR, List.length_nil, List.drop_zero]
            rw [hrecs]
            exact @classRead_slots_some RState T.I _ _ _ _ _ _ _ _ _ _ _ hop1 hm1'
        · have hsplit : memRegion rt' (round8 (4 * x.a.p.recs.length)) =
              memRegion rt' (4 * x.a.p.recs.length) ∗
                memRegion (rt' + BitVec.ofNat 64 (4 * x.a.p.recs.length))
                  (round8 (4 * x.a.p.recs.length) - 4 * x.a.p.recs.length) := by
            rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
          rw [hax1', hrax2, hrsi', hrcx', hsplit] at hm
          simp only [LoopMem, Saved, XC, IbList, List.length_nil, Nat.mul_zero, Nat.sub_zero, List.map_nil,
            X86WP.Heap.pointsToWords32_nil, emp_sepConj, BitVec.add_zero]
          rw [hrt2, show rt'.toNat + round8 (4 * x.a.p.recs.length) - rt'.toNat - 4 * x.a.p.recs.length =
            round8 (4 * x.a.p.recs.length) - 4 * x.a.p.recs.length by omega, memRegion_split_below (n := 8) h8]
          xnormt
          xsep hm
        · simp only [List.length_nil, Nat.sub_zero]
          omega

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
