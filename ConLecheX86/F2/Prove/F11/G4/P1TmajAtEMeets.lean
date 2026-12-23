import ConLecheX86.F2.Prove.F11.G4.P1TmajAt
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)

variable [XHost] (T : TierI)

def cutsTE (nm : Nat) (a : IArgs T TmA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutT where
  lab | .entry => "ib_tmaj_at"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (tmajAtEC T nm).args a s ∧ (tmajAtEC T nm).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((tmajAtEC T nm).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

theorem tmajE_entry {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hna : (G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hll : (G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T TmA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsTE T nm a R ra t).Region ((tmajAtEC T nm).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nm + 48) ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) (by omega)
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within hsr (by
    rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - 48#64) = 48#64 by bv_omega]; decide)
  generalize hO : (tmajAtEC T nm).Outcome 0 a R ra t = O
  simp only [tmajAtEC, tmajAtSig]
  delta ibEC ibC MachineData.noMem
  dsimp only
  xrun hk
  case h.hf =>
    have hult : s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    have hiN : a.a.c < a.a.ms.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hult; omega
    xend
    rw [← hO]
    rw [hsp] at hm
    have hrax : s.regs.rdi.toBitVec + s.regs.rdx.toBitVec * 64#64 = a.a.MS + BitVec.ofNat 64 (64 * a.a.c) := by
      rw [hdi]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hdx]; omega
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T a.a.ms[a.a.c] a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
      ⟨?_, hlive _ (List.getElem_mem hiN), hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ rfl ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · show @targetMajorAtF2 RState T.I a.a.ms a.a.c a.σ = _
      simp only [targetMajorAtF2, List.getElem?_eq_getElem hiN]
      rfl
    · simp only [tmajAtSig, ite_cond_eq_true _ _ (eq_true hiN)]
      rw [pure_sepConj_of_true ⟨hrax, trivial⟩]
      exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  case ht =>
    have hge : s.regs.rdx.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hge' : a.a.ms.length ≤ a.a.c := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hsub16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hsub40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfr : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 40#64) 24 ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) := by
      rw [memRegion_split_below (n := 8) (by omega)]
      have e1 : s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat = (s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat := by
        rw [hsub8]
      rw [e1, memRegion_split_below (n := 8) (by rw [hsub8]; omega)]
      have e2 : (s.regs.rsp.toBitVec - 8#64).toNat - 8 - a.lo.toNat =
          (s.regs.rsp.toBitVec - 16#64).toNat - a.lo.toNat := by rw [hsub8, hsub16]; omega
      rw [e2, show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega,
        memRegion_split_below (n := 24) (by rw [hsub16]; omega)]
      have e3 : (s.regs.rsp.toBitVec - 16#64).toNat - 24 - a.lo.toNat =
          (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat := by rw [hsub16, hsub40]; omega
      rw [e3, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 40#64 by bv_omega]
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
    have hE0 : HsRO (s.regs.rsp.toBitVec - 40#64) [] = emp := by
      rw [hsRO_eq, pure_sepConj_of_true ⟨fun _ h => absurd h List.not_mem_nil, fun j hj => absurd hj (by simp)⟩]
      rfl
    rw [← hsp, hfr]
    xrun hk
    xcallK hna with (ConLecheX86.F2.Prove.F11.IArgs.k T a ()) (frame := F1)
    case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => trivial
    case hrep => exact hrep
    case hn => exact hφ
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [← hO]
      refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · repeat (first | exact hm' | apply any_absorb')
    case hret =>
      intro s1 an σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only [ConLecheX86.F2.Prove.F11.IArgs.k]
      xrun hk
      have hφ1' : φ1 ≤ a.φ := hφ1
      have han32 : an < 2 ^ 32 := decodeN_lt32 hrep1.1.wf hres1.2
      have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
      xcallK hll with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨s.regs.rsp.toBitVec - 40#64, []⟩⟩ :
        KArgs T.V G4.LlA) (frame := F2)
      case hmem => delta ConLecheX86.F2.Prove.F7.KAt; dsimp only; rw [hE0]; xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨rfl, rfl, fun u hu => absurd hu List.not_mem_nil⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1' hφ
      case htop => exact Nat.le_trans hφ1' hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; omega
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [← hO]
        refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
        · repeat (first | exact hm' | apply any_absorb')
      case hret =>
        intro s2 ls σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        rw [hE0]
        xrun hk
        have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1'
        have hls32 : ls < 2 ^ 32 := decodeLs_lt32 hrep2.1.wf hres2.2
        have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2
        have hlo' : s.regs.rsp.toBitVec - 40#64 -
            BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) = a.lo := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsub40]; omega
        xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
        case room => exact (s.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat
        case hroom => rw [hsub40]; omega
        case hD => omega
        case hmem =>
          simp only [Reg64s.get64, ibAllocC, callEntry_r14'']
          rw [hlo', h14]
          xent
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hargs => exact hroom
        case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14'', h14]; exact hra
        case hstk =>
          have := (harea.below (n := 48) (by omega)).guard (slack := 0) (by
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
          simp only [Reg64s.get64]
          rwa [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by bv_omega]
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl ?_)
          rw [← hO]
          refine ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_
          · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
          · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
          · repeat (first | exact hm' | apply any_absorb')
        case hret =>
          intro s3 hres3
          have hrax3 : s3.regs.rax.toBitVec = a.rt := hres3.1
          refine wpS_sat_pure' (by
            conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
            exact entails_refl _) (fun hal1 => ?_)
          have hr64 : round8 64 = 64 := by decide
          simp only [Reg64s.get64, callEntry_r14'', callEntry_rdi'', BitVec.toNat_ofNat, hr64] at hal1 ⊢
          rw [hlo', h14, region64_pieces, ← hrax3]
          have hw : WrOK s3.regs.rax.toBitVec (a.rl.toNat - a.rt.toNat) := hrax3 ▸ hra.2.2.2
          xrun hk
          xend
          rw [← hO]
          have hr1 : s1.regs.rax.toBitVec.toNat = an := hres1.1
          have hr2 : s2.regs.rax.toBitVec.toNat = ls := hres2.1
          have hv1 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 an := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr1, BitVec.toNat_ofNat]
          have hv2 : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 ls := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hr2, BitVec.toNat_ofNat]
          rw [hv1, hv2, hrax3] at hm
          have hext2' : σ1.store.Ext σ2.store := hext2
          have hext2'_pk := hext2_pk
          have hgeo : KGeom T.V a.x x2 := hgeo1.trans hgeo2
          have hn2 : (σ2.store.decodeN an).isSome := by
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hres1.2
            rw [ConLecheX86.Link.decodeN_ext hext2' hn]; rfl
          have h64 : 64 ≤ a.rl.toNat - a.rt.toNat := hal1.1
          have hrt64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 := by
            have := hroom.le2; have := a.rl.isLt
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hroom' : IbRoomOK a.rb (a.rt + 64#64) a.rl := by
            refine ⟨?_, ?_, ?_, hroom.al_lim⟩ <;> rw [hrt64]
            · have := hroom.le1; omega
            · omega
            · have := hroom.al_top; omega
          have hM1' : @internNNodeF2 RState T.I .anonymous a.σ = .ok (an, σ1) := hM1
          have hM2' : @internLsNodeMkF2 RState T.I [] σ1 = .ok (ls, σ2) := hM2
          refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (tmDefault an ls) σ2 x2 φ2 (a.rt + 64#64) ?_
            (by first | rfl | exact hdf) hsaved hkept
            ⟨?_, ⟨hn2, hres2.2⟩, hrep2, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo, hext1.trans hext2', hφ2', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2' hext1_pk hext2'_pk),
              by rw [hrt64]; omega, hroom'⟩ hgeo.2.2.1 ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
            rw [hsp]
          · show @targetMajorAtF2 RState T.I a.a.ms a.a.c a.σ = _
            simp only [targetMajorAtF2, List.getElem?_eq_none hge', targetMajorDefaultMkF2, pinEmptyLevelsMkF2, bind,
              StateT.bind, Except.bind, hM1', hM2']
            rfl
          · have hbig : an + ls * 2 ^ 32 < 2 ^ 64 :=
              calc an + ls * 2 ^ 32 < 2 ^ 32 + ls * 2 ^ 32 := Nat.add_lt_add_right han32 _
                _ = (ls + 1) * 2 ^ 32 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
                _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hls32
                _ = 2 ^ 64 := by rw [← Nat.pow_add]
            have hTm : TmOK (tmDefault an ls) (tmDefaultWords an ls) := by
              refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
              rotate_left 2
              all_goals try simp [TmNPc, TmNIdx, TmMember, TmNPfvs, TmNCtors, TmNNfs, tmDefault, tmDefaultWords,
                lo32, hi32]
              · show (BitVec.setWidth 32 (BitVec.ofNat 64 (an + ls * 2 ^ 32))).toNat = an
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt han32]
              · show (BitVec.setWidth 32 (BitVec.ofNat 64 (an + ls * 2 ^ 32) >>> 32)).toNat = ls
                rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig,
                  Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt han32,
                  Nat.zero_add, Nat.mod_eq_of_lt hls32]
            have e0 : (a.rt ↦₆₄ BitVec.ofNat 64 (an + ls * 2 ^ 32)) =
                ((a.rt ↦₃₂ BitVec.ofNat 32 an) ∗ ((a.rt + 4#64) ↦₃₂ BitVec.ofNat 32 ls)) := by
              rw [pts32_pair, append_ofNat32 _ _ han32 hls32]
            have e1 : ((a.rt + 8#64) ↦₆₄ 0#64) = (((a.rt + 8#64) ↦₃₂ 0#32) ∗ ((a.rt + 12#64) ↦₃₂ 0#32)) := by
              rw [show a.rt + 12#64 = a.rt + 8#64 + 4#64 by bv_omega, pts32_pair]; rfl
            have e2 : ((a.rt + 16#64) ↦₆₄ 4294967295#64) =
                (((a.rt + 16#64) ↦₃₂ 4294967295#32) ∗ ((a.rt + 20#64) ↦₃₂ 0#32)) := by
              rw [show a.rt + 20#64 = a.rt + 16#64 + 4#64 by bv_omega, pts32_pair]; rfl
            have e7 : ((a.rt + 56#64) ↦₆₄ 0#64) = (((a.rt + 56#64) ↦₃₂ 0#32) ∗ ((a.rt + 60#64) ↦₃₂ 0#32)) := by
              rw [show a.rt + 60#64 = a.rt + 56#64 + 4#64 by bv_omega, pts32_pair]; rfl
            have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))))))))))) hm
            simp only [tmajAtSig, tmDefault]
            rw [if_neg (Nat.not_lt.2 hge'), pure_sepConj_of_true ⟨hrax3, hrt64, hTm⟩]
            simp only [tmDefaultWords, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc,
              BitVec.reduceAdd]
            rw [e0, e1, e2, e7, ← hsp, hfr]
            xsep hm'

theorem tmajAtE_meets_code {k : Nat} (hk : XInfixAt code k) (nm : Nat)
    (hna : (G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hll : (G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsTE T nm x R ra t).runs_label (fun | .entry => tmajE_entry T hk nm hna hll hal0 x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_tmaj_at` meets `tmajAtEC T nm` (THE RESULT, the env-keeping form).** `ib_tmaj_at_meets`'s statement with
the exit fact that the return's image has the entry image's environment (`x'.env = a.x.env`): in range the image
is the entry's (`x' = a.x`); out of range it is the image after `st_mk_nanon` and `st_mk_llist`, two knot calls,
whose `KGeom` keeps the environment's image. The same callees' contracts as `ib_tmaj_at_meets`. -/
theorem ib_tmaj_at_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k) (nm : Nat)
    (hna : (G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon"))
    (hll : (G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") :=
  tmajAtE_meets_code T (code_eq_text ▸ hk) nm hna hll hal0

end ConLecheX86.F2.Prove.F11.G4.P1

example [X86WP.XHost] : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      X86WP.XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k → ∀ (nm : Nat),
      (ConLecheX86.F2.Prove.F11.G4.mkNAnonK T nm).Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
      (ConLecheX86.F2.Prove.F11.G4.mkLListK T nm).Meets 0 (Kraken.Labels.label! "st_mk_llist") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtEC T nm).Meets 0 (Kraken.Labels.label! "ib_tmaj_at") :=
  fun T _ hk nm hna hll hal0 => ConLecheX86.F2.Prove.F11.G4.P1.ib_tmaj_at_meetsE T hk nm hna hll hal0
