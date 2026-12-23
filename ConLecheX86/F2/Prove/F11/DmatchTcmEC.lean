import ConLecheX86.Prove.F11.DmatchModel
import ConLecheX86.Prove.F11.Code.IbTargetClassMatch
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DmatchTcm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Dmatch.TcmEC
open_if_ns ConLecheX86.Prove.F11.Dmatch.TcmEC

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch
open ConLecheX86.Prove.F11.Code.IbTargetClassMatch
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetClassMatch
open ConLecheX86.Prove.F11.TargetClassMatch (Args sig)
open_if_ns ConLecheX86.F2.Prove.F11.Dmatch.Tcm

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

noncomputable def tpdEC (np : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.TargetParamsDefeq.Args) :=
  ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.TargetParamsDefeq.sig np)
    (ConLecheX86.F2.Prove.F11.TargetParamsDefeq.model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

noncomputable def tcmEC (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.TargetClassMatch.Args) :=
  ConLecheX86.F2.Prove.F11.ibEC T (ConLecheX86.Prove.F11.TargetClassMatch.sig nd)
    (ConLecheX86.F2.Prove.F11.TargetClassMatch.model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

/-- The loop head's facts: `LoopRegs`, and the image's environment is the entry's. -/
def LoopRegsE (nd : Nat) (a : IArgs T Args) (t s : MachineData) (f : Fx) (g : G T) : Prop :=
  LoopRegs T nd a t s f g ∧ g.x.env = a.x.env

def cutsE (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_target_class_match" | .holes _ _ => "ib_target_class_match__holes"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (tcmC T nd).args a s ∧ (tcmC T nd).acc a s
    | .holes f g => fun s => LoopRegsE T nd a t s f g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((tcmC T nd).pre a t.noMem ∗ R))
    | .holes f g => fun s => SepProp.Satisfies (LoopMem T a R ra t f g s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .holes _ g => fun _ => a.a.p.k - g.i

/-! ## The regions -/

theorem r_entryE {k : Nat} (hk : XInfixAt code k) (nd nl : Nat) (hnd : 80 + nl ≤ nd)
    (hlv : (lvlEqListK T nl).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T nd a R ra t).Region ((tcmEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hshape, hfts, hplv, hdus, hdlv, hlft, hlpf, hlds, hleds⟩ := id hregs
  obtain ⟨hka, hra, ⟨hrp, hrm⟩, harea⟩ := id hacc
  intro m0 hm0
  have hm1 := SepProp.Satisfies.mono (entry_open T a R ra t s.regs.rsp.toBitVec) (by
    simpa only [tcmC, ibC, sig] using hm0)
  obtain ⟨hh, ⟨tm, ftv, hP⟩, hK⟩ := hm1
  obtain ⟨⟨htm, hrtm⟩, hm2⟩ := sat_pure ⟨hh, hP, hK⟩
  obtain ⟨⟨hftv, hrft⟩, hm2⟩ := sat_pure hm2
  refine (fun (H : wpS b0 _ _ s (SepProp.Satisfies (EntryMem T a R ra t tm ftv s.regs.rsp.toBitVec))) => H m0 hm2) ?_
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  unfold EntryMem
  rw [← hsp, frame9r h72, ← hdi, ← hdx]
  rw [← hdi] at hrp
  have htl : tm.length = 8 := htm.len
  have hrd : RdOK s.regs.rdx.toBitVec (8 * tm.length) := by rw [hdx, htl]; exact hrtm
  have htl0 : 0 < tm.length := by omega
  have htl2 : 2 < tm.length := by omega
  xrun hk
  have hb72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea72 : StackArea a.lo (s.regs.rsp.toBitVec - 72#64 - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by bv_omega] at this
  xcallK hlv with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨a.a.M.lvls, a.a.lvls⟩⟩ :
      KArgs T.V LLArgs) (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, hdus, hdlv⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact htm.lvls
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hcx
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nl + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat; rw [hb72]; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea72
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hb72]; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · iterate 16 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    case ht =>
      rename_i hne _
      have hv : v ≠ some true := by
        intro hv
        subst hv
        have h1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 1 := hres1
        have h2 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32 := BitVec.eq_of_toNat_eq h1
        simp [h2] at hne
      xend
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T false σ1 x1 φ1 a.rt ?_ ?_ ?_ ?_
        ⟨tcm_false T hm1 hv, rfl, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1, hka.of_geom hgeo1, hext1, hφ1, hext1_pk, Nat.le_refl _,
          hroom⟩ hgeo1.2.2.1 ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · first | rfl | exact hdf
      · exact hsaved
      · exact hkept
      · rw [← hsp]
        rw [hdi, hdx] at hm
        exact Satisfies.mono (close_ret T a R ra s.regs.rsp.toBitVec h72 x1 φ1 tm ftv htm hrtm hftv hrft
          s.regs.rsi.toBitVec s.regs.r8.toBitVec s.regs.r9.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec
          s.regs.rbp.toBitVec s.regs.rbx.toBitVec _ _ (entails_refl _) (entails_refl _)) (by xsep hm)
    case h.hf =>
      rename_i heq
      have hv : v = some true := by
        have h1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = ob3 v := hres1
        rw [heq] at h1
        exact ob3_eq_one.1 h1.symm
      subst hv
      obtain ⟨hhl, hshk, -, -⟩ := id hshape
      have hhl0 : 0 < a.a.hdr.length := by rw [hhl]; decide
      rw [show IbRoom a.S a.rb a.rt a.rl = IbRoom s.regs.r14.toBitVec a.rb a.rt a.rl by rw [h14]]
      simp only [IbRoom]
      have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
      have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
      xrun hk
      have h80 : a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat := by rw [hb72]; omega
      refine X86WP.Mech.wpS_callR' (x := (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)) (F := ?frame) (D := 8) (by xtgt) hia
        ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => decide
      case hD => decide
      case hmem =>
        simp only [ibAllocC, IbRoom]
        rw [F7.callEntry_r14, memRegion_split_below h80]
        xent
      case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [hb72]; omega
      case hdf => first | rfl | exact hdf
      case hargs => exact hroom
      case hacc =>
        show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec a.rt a.rl
        rw [F7.callEntry_r14, h14]; exact hra
      case hstk =>
        have e80 : (s.regs.rsp.toBitVec - 72#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
          have := s.regs.rsp.toBitVec.isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        exact harea72.guard (slack := 0) (by rw [e80]; omega)
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      case hret =>
        intro s2 hres2
        simp only [ibAllocC]
        have erdi : ∀ (X : MachineData) (r : Int64), (callEntry X r).regs.rdi = X.regs.rdi := by
          intro X r; simp [callEntry, Reg64s.get64, Reg64s.set64]
        have er14 : ∀ (X : MachineData) (r : Int64), (callEntry X r).regs.r14 = X.regs.r14 := by
          intro X r; simp [callEntry, Reg64s.get64, Reg64s.set64]
        have hk' : (a.a.hdr.getD 0 0#64).toNat % 2 ^ 32 = a.a.p.k := by
          have := hshk; unfold ShK lo32 at this; rwa [BitVec.toNat_setWidth] at this
        have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hk']; exact Nat.mod_lt _ (by decide)
        have hv4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat =
            4 * a.a.p.k := by
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, Nat.shiftLeft_eq]
          rw [hk']
          omega
        simp only [erdi, er14, hv4] at hres2 ⊢
        refine X86WP.wpS_conseq (fun m hm => SepProp.Satisfies.mono
          (alloc_open _ a.rt (4 * a.a.p.k) a.a.p.k rfl hk32 _ _ _) hm) ?_
        refine wpS_sepExists fun ws => wpS_pure fun ⟨⟨hle, hrax⟩, hwl⟩ => ?_
        xrun hk
        obtain ⟨hrt1, hroom1⟩ := room_after (n := 4 * a.a.p.k) hroom hle
        have hrax' : s2.regs.rax.toBitVec = a.rt := hrax
        obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
        have hr9' : s.regs.r9.toBitVec = BitVec.ofNat 64 a.a.eds.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, ← hr9, Nat.mod_eq_of_lt (BitVec.isLt _)]
        xcut (.holes ⟨tm, ftv, σ1⟩ ⟨0, σ1, x1, φ1, ws⟩)
        · unfold LoopRegsE LoopRegs
          refine ⟨⟨?_, hdi, hdx, rfl, Nat.zero_le _, h13, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, ?_,
            htm, hrtm, hftv, hrft, hm1, hext1, ?_, hwl, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, hrep1,
            ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1, hka.of_geom hgeo1, hφ1, hext1_pk, hle, hroom1, hra.mono (by rw [hrt1]; omega) hroom1.le2,
            by simp [AllLive], paramLevels_hit T hrep1.1.wf (hplv.ext hext1)⟩, hgeo1.2.2.1⟩
          · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64
            rw [← hsp, BitVec.sub_add_cancel]
          · first | rfl | exact hdf
          · rw [← h14']; exact h14
          · rw [← h15']; exact h15
          · rw [← hsp]; exact hal16
          · simp only [List.take_zero, List.map_nil]; rfl
        · unfold LoopMem
          rw [memRegion_split_below h80]
          rw [hdi, hdx, h14, hrax', hr9', hr8, hsi, hbx, hbp, h12, h13] at hm
          dsimp only
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := addrs72 s.regs.rsp.toBitVec
          rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
          unfold rt1
          xsep hm
        · omega

set_option maxHeartbeats 1600000 in
theorem r_holesE {k : Nat} (hk : XInfixAt code k) (nd nf np : Nat) (hnf : 80 + nf ≤ nd) (hnp : 80 + np ≤ nd)
    (hfv : (mkFVarK T.V nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (htpd : (tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (f : Fx) (g : G T) :
    (cutsE T nd a R ra t).Region ((tcmEC T nd).Outcome 0 a R ra t) (.holes f g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hi, hik, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrtm,
    hftv, hrft, hlv, hext1, hholes, hwl, hext2, hrep, hgeo, hka, hφ, hpk, hle, hroom1, hracc1, hlive, hplv⟩, henv⟩ := hpre
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hdi, hsi, hdx, hcx, hr8, hr9, hshape, hfts, -, -, -, hlft, hlpf, hlds, hleds⟩ := id hregs
  obtain ⟨-, hra, ⟨hrp, hrm⟩, harea⟩ := id hacc
  obtain ⟨hhl, hshk, -, -⟩ := id hshape
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  have hk' : (a.a.hdr.getD 0 0#64).toNat % 2 ^ 32 = a.a.p.k := by
    have := hshk; unfold ShK lo32 at this; rwa [BitVec.toNat_setWidth] at this
  have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hk']; exact Nat.mod_lt _ (by decide)
  have htl : f.tm.length = 8 := htm.len
  have hhl0 : 0 < a.a.hdr.length := by rw [hhl]; decide
  have hrp' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hrbx]; exact hrp
  have hrtm' : RdOK s.regs.rbp.toBitVec (8 * f.tm.length) := by rw [hrbp, htl]; exact hrtm
  have hftl : f.ftv.length = a.a.p.k := by rw [← hfts, ← hftv, List.length_map]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have hb8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hareab : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
      rw [← hts]; exact sub80 _] at this
  rcases Nat.lt_or_ge g.i a.a.p.k with hlt | hge
  ·
    have hj : s.regs.r12.toBitVec.toNat < f.ftv.length := by rw [hi, hftl]; exact hlt
    have hj' : s.regs.r12.toBitVec.toNat < g.ws.length := by rw [hi, hwl]; exact hlt
    have hj4 : (s.regs.r12.toBitVec * 4#64).toNat = 4 * g.i := by
      rw [BitVec.toNat_mul, hi, BitVec.toNat_ofNat]; omega
    have hwh : WrOK (a.rt + s.regs.r12.toBitVec * 4#64) 4 := by
      refine hra.2.2.2.within ?_
      rw [add_sub_left, hj4]; omega
    have hrf : RdOK (a.a.ftA + s.regs.r12.toBitVec * 4#64) 4 := by
      refine hrft.within ?_
      rw [add_sub_left, hj4]; omega
    unfold LoopMem
    rw [← hrbx, ← hrbp, words32RO_splitB a.a.ftA s.regs.r12.toBitVec f.ftv hj, ib_cellB a.rt s.regs.r12.toBitVec g.ws hj']
    xrun hk
    case ht =>
      rename_i heq
      exfalso
      have : s.regs.r12.toBitVec.toNat = a.a.p.k := by
        rw [heq, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, hk']
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have hext12 : a.σ.store.Ext g.σ.store := hext1.trans hext2
    have hpf : (BitVec.setWidth 32 (f.tm.getD 2 0#64 >>> 32)).toNat = a.a.M.pfvs.length := htm.npfvs
    have hrdi : (s.regs.r12.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (f.tm.getD 2 0#64 >>> 32))).toNat =
        a.a.M.pfvs.length + g.i := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, hpf, hi, Nat.mod_eq_of_lt (by omega : a.a.M.pfvs.length < 2 ^ 64)]
      have : a.a.M.pfvs.length < 2 ^ 32 := by rw [← hpf]; exact BitVec.isLt _
      omega
    have hgi : g.i < a.a.fts.length := by rw [hfts]; exact hlt
    have hrsi : (BitVec.setWidth 64 (f.ftv.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = a.a.fts[g.i] := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [← hftv, List.getElem_map]
    have h80 : a.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    xcallK hfv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.M.pfvs.length + g.i, a.a.fts[g.i]⟩⟩ :
        KArgs T.V NH) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact ⟨hrdi, hrsi, (hlft _ (List.getElem_mem hgi)).ext hext12⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => exact h80
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact hareab
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s1 v σ' x' φ' hm1 hres1 hrep1 hgeo1 hext1' hφ1 hext1'_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      obtain ⟨hrv, hlv'⟩ := hres1
      have hrv' : s1.regs.rax.toBitVec.toNat = v := hrv
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv'
      have hw : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hrv', Nat.mod_eq_of_lt hv32]
      have hm1' : ConLecheX86.Model.M3c.mkFVarHF2 (a.a.M.pfvs.length + g.i) a.a.fts[g.i] g.σ = .ok (v, σ') := hm1
      have hstep := holes_step T.I hgi hholes (by rw [internFVarE_eq T]; exact hm1')
      have hgw : g.i < g.ws.length := by rw [hwl]; exact hlt
      xcut (.holes f ⟨g.i + 1, σ', x', φ', g.ws.set g.i (BitVec.setWidth 32 s1.regs.rax.toBitVec)⟩)
      · unfold LoopRegsE LoopRegs
        refine ⟨⟨htsp, hrbx, hrbp, ?_, hlt, h13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, htm, hrtm,
          hftv, hrft, hlv, hext1, ?_, by rw [List.length_set]; exact hwl, hext2.trans hext1', hrep1,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, Nat.le_trans hφ1 hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext1' hpk hext1'_pk, hle, hroom1, hracc1,
          ?_, hplv⟩, Eq.trans hgeo1.2.2.1 henv⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
          rw [BitVec.toNat_add, hi]; simp only [BitVec.toNat_ofNat]; omega
        · first | rfl | exact hdf
        · rw [take_set_succ g.ws g.i hgw, List.map_append, List.map_singleton, hw]
          exact hstep
        · rw [take_set_succ g.ws g.i hgw]
          intro w hwm
          rcases List.mem_append.1 hwm with hm' | hm'
          · exact (hlive w hm').ext hext1'
          · rw [List.mem_singleton] at hm'
            subst hm'
            rw [hw]; exact hlv'
      · unfold LoopMem
        rw [← hi, ← ib_cell_setB a.rt s.regs.r12.toBitVec g.ws hj' _,
          words32RO_splitB a.a.ftA s.regs.r12.toBitVec f.ftv hj]
        rw [hrbx, hrbp] at hm
        xsep hm
      · omega
  ·
    have hik' : g.i = a.a.p.k := Nat.le_antisymm hik hge
    have hext12 : a.σ.store.Ext g.σ.store := hext1.trans hext2
    refine X86WP.wpS_conseq (fun m hm => SepProp.Satisfies.mono (loop_pack T a R ra t f g _ htm hrtm) hm) ?_
    unfold PdMem
    rw [← hrbx, ← hrbp]
    xrun hk
    case ht =>
      have hn64 : a.a.eds.length < 2 ^ 64 := by rw [← hr9]; exact BitVec.isLt _
      have h80 : a.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
      have hwsk : g.ws.take g.i = g.ws := by rw [hik', ← hwl]; exact List.take_length
      refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) htpd
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, rt1 T a, a.rl,
          ⟨a.a.mode, a.a.p, a.a.lv, a.a.pA, a.a.hdr, a.a.msw, a.rt, g.ws, a.a.mA, a.a.M, a.a.edsA, a.a.eds⟩⟩ :
          IArgs T TargetParamsDefeq.Args) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc
        ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [IAt, TargetParamsDefeq.sig, TargetParamsDefeq.cells]
        rw [hrbx, hrbp]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨hrbx, rfl, hrbp, rfl, ?_, hshape, hwl, ?_, fun h hh => (hlpf h hh).ext hext12,
          fun h hh => (hlds h hh).ext hext12, fun h hh => (hleds h hh).ext hext12⟩
        · show (BitVec.ofNat 64 a.a.eds.length).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
        · rw [← hwsk]; exact hlive
      case hxargs => trivial
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => exact h80
      case hroom => exact hroom1
      case hacc => exact hka
      case hracc => exact hracc1
      case hxacc =>
        refine ⟨hrp, hrm, ?_⟩
        refine (RdOK.of_wr hra.2.2.2).within ?_
        rw [BitVec.sub_self, hwl]; simp only [BitVec.toNat_ofNat]; omega
      case harea => exact hareab
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s1 v σ' x' φ' rt' hM hres hrep1 hgeo1 hka1 hext1' hφ1 hext1'_pk hrt' hroom' hx
        refine X86WP.wpS_conseq (fun m hm => SepProp.Satisfies.mono (iat_pure T _ _ _ _ _ _ _ _) hm)
          (wpS_pure fun hrt'' => ?_)
        obtain rfl : rt' = rt1 T a := hrt''
        simp only [IAt]
        rw [show IbRoom a.S a.rb (rt1 T a) a.rl = IbRoom s.regs.r14.toBitVec a.rb (rt1 T a) a.rl by rw [h14, hS]]
        simp only [IbRoom]
        have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14, hS]; exact hracc1.2.1
        xrun hk
        xend
        have hh' : @targetHolesF2 RState T.I a.a.fts a.a.M.pfvs.length f.σ1 = .ok (g.ws.map BitVec.toNat, g.σ) := by
          have := hholes
          rw [hwsk, hik', ← hfts, List.take_length] at this
          exact this
        have h72 : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by omega
        refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T v σ' x' φ' a.rt ?_ ?_ ?_ hkept ⟨?_, hres, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1,
          hext12.trans hext1', Nat.le_trans hφ1 hφ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext1' hpk hext1'_pk,
          Nat.le_refl _, hroom⟩ (Eq.trans hx henv) ?_
        · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
          rw [htsp]; exact add80 _
        · first | rfl | exact hdf
        · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
        · show @targetClassMatchF2 RState T.I a.a.mode a.fe a.a.p a.a.fts a.a.M.pfvs a.a.M.lvls a.a.M.ds a.a.lvls
            a.a.eds a.σ = .ok (v, σ')
          rw [tcm_true T hlv hplv hh', hfts]
          exact hM
        · rw [h14, hS] at hm
          simp only [TargetParamsDefeq.sig, TargetParamsDefeq.cells] at hm
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := addrs72 t.regs.rsp.toBitVec
          rw [← hts, e1, e2, e3, e4, e5, e6, e7, e8, e9] at hm
          exact SepProp.Satisfies.mono (close_pd T a R ra t.regs.rsp.toBitVec h72 x' φ' g.ws hwl hk32 hroom hle f.ftv
            hftv hrft t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec) (by xsep hm)
    rename_i hne
    exfalso
    have heq : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hi, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, hk', hik',
        Nat.mod_eq_of_lt (by omega)]
    simp [heq] at hne

/-- **`ib_target_class_match`'s code meets `tcmEC T nd`**, at every placement, relative to its four callees. -/
theorem tcm_meets_codeE {k : Nat} (hk : XInfixAt code k) (nd nl nf np : Nat) (hnl : 80 + nl ≤ nd)
    (hnf : 80 + nf ≤ nd) (hnp : 80 + np ≤ nd)
    (hlv : (lvlEqListK T nl).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfv : (mkFVarK T.V nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (htpd : (tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq")) :
    (tcmEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_class_match") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T nd x R ra t).runs_label
    (fun | .entry => r_entryE T hk nd nl hnl hlv hia x R ra t
         | .holes f g => r_holesE T hk nd nf np hnf hnp hfv htpd x R ra t f g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Dmatch.TcmEC

namespace ConLecheX86.F2.Prove.F11.Dmatch.TcmEC

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dmatch
open X86WP (XHost XInfixAt)
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

theorem tcm_meets_env {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_class_match k)
    (T : ConLecheX86.F2.Prove.F11.TierI) (nd nl nf np : Nat)
    (hnl : 80 + nl ≤ nd) (hnf : 80 + nf ≤ nd) (hnp : 80 + np ≤ nd)
    (hlv : (lvlEqListK T nl).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfv : (mkFVarK T.V nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (htpd : (tpdEC T np).Meets 0 (Kraken.Labels.label! "ib_target_params_defeq")) :
    (tcmEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_class_match") :=
  tcm_meets_codeE T (ConLecheX86.F2.Prove.F11.Dmatch.Tcm.code_eq_textF2 ▸ hk) nd nl nf np hnl hnf hnp hlv
    hia hfv htpd

end ConLecheX86.F2.Prove.F11.Dmatch.TcmEC
