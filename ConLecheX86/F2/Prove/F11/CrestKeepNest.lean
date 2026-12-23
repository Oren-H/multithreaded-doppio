import ConLecheX86.F2.Prove.F11.CrestNest
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.CrestNest
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Crest.NestCr
open_if_ns ConLecheX86.Prove.F11.Crest.NestCr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest ConLecheX86.Prove.F11.Crest.NestCr

open ConLecheX86.Prove.F11.Nest
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Crest

variable [XHost] (T : TierI)

def ncutsK (nd : Nat) (a : IArgs T CrA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (ConLecheX86.F2.Prove.F11.Crest.NestCr.NCut T) where
  lab
    | .entry => "ib_nest_crest"
    | .out _ => "ib_nest_crest__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.F11.Nest.ncrC T nd).args a s ∧ (ConLecheX86.F2.Prove.F11.Nest.ncrC T nd).acc a s
    | .out g => fun s => g.x.env = a.x.env ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧
        s.regs.rbp = t.regs.rbp ∧
        s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        s.df = false ∧ Kept t s ∧
        @nestCrestF2 RState T.I a.a.names a.a.us a.a.ds a.a.holes a.a.cty a.σ = .ok (g.o, g.σ) ∧
        resOH g.o g.σ s ∧ KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧
        a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧ a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧
        (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ConLecheX86.F2.Prove.F11.Nest.ncrC T nd).args a s0 ∧ (ConLecheX86.F2.Prove.F11.Nest.ncrC T nd).acc a s0)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ConLecheX86.F2.Prove.F11.Nest.ncrC T nd).pre a t.noMem ∗ R))
    | .out g => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        HsRO a.a.p a.a.names ∗ Rfv.FvOwn a.a.fm (.keyMap a.a.ds a.a.holes) ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo ((t.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 1
    | .out _ => fun _ => 0

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem n_entryK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.CrestCode.code k) (nd : Nat) {ndc ndf : Nat}
    (hnd : ndc + 16 ≤ nd ∧ ndf + 16 ≤ nd)
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T ndc).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest"))
    (hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T ndf).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (a : IArgs T CrA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ncutsK T nd a R ra t).Region ((ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hus, hls, hcx, hr8, hcty, hfv⟩, hnl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hsl : cStackSlack = 1048576 := rfl
  have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) h8
  refine wpS_conseq (fun m hm => by
    simp only [ConLecheX86.F2.Prove.F11.Nest.ncrC, crSig, crSig0] at hm
    delta ibC MachineData.noMem at hm
    dsimp only at hm
    try simp only [memRegion_zero, emp_sepConj] at hm
    exact hm) ?_
  refine ConLecheX86.Prove.F11.Crest.NestCr.wpS_open_fv hcx (fun mw hfk => ?_)
  have hfk0 := hfk
  obtain ⟨hml, hm0, hm2, hm4, hmrd⟩ := hfk0
  refine wpS_conseq (fun m hm => by rw [← hsp, Canon.split8 h8] at hm; exact hm) ?_
  simp only [ConLecheX86.Prove.F11.Crest.NestCr.FvP]
  xrun hk
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hfk' : ConLecheX86.Prove.F11.Crest.NestCr.FvK a.a.fm a.a.ds a.a.holes mw := hcx ▸ hfk
  refine ConLecheX86.F2.Prove.F11.wpS_callIE T (F := ?F) (by xtgt) hcc
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.p, a.a.names, a.a.us, a.a.ds.length, a.a.cty⟩⟩ : IArgs T CCA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
    ?hend
  case hmem =>
    simp only [IAt, ccSig, ccSig0]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨⟨hdi, hsi, hdx, hus, hls, ?_, hr8, hcty⟩, hnl⟩
    show (mw.getD 2 0#64).toNat = a.a.ds.length
    exact hm2
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ndc + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact Satisfies.mono (by jxaf) hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
    have henv1 : x1.env = a.x.env := hx1
    simp only [IAt, ccSig, ccSig0]
    cases v with
    | none =>
      have hrax1 : s1.regs.rax.toBitVec.toNat = 0 := hres1
      xrun hk
      case ht =>
        xcut (.out ⟨none, σ1, x1, φ1, rt1⟩)
        · refine ⟨henv1, by rw [hsp], hbp, h12, h13, h14', h15', rfl, hkept, ncr_none T hM1, hrax1, hrep1, hgeo1, hka1,
            hext1, hφ1, hext1_pk, hrt1, hroom1, ⟨s, hsp, hargs, hacc⟩⟩
        · rw [hbx, hcx, hsp] at hm
          refine Satisfies.mono ?_ hm
          refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F11.Crest.NestCr.fv_close hfk'))))))))
          simp only [ConLecheX86.Prove.F11.Crest.NestCr.FvP]
          xent
      next =>
        exfalso
        have c : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have e0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax1]; rfl)
        rw [e0] at c
        exact absurd c (by decide)
    | some c =>
      obtain ⟨hrax1, hlc⟩ := hres1
      have hrax1' : s1.regs.rax.toBitVec.toNat = c := hrax1
      have hc32 : c < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlc
      have hc1 : 1 ≤ c := Canon.live_pos hrep1.1.wf hlc
      xrun hk
      case ht =>
        exfalso
        have c0 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        have := congrArg BitVec.toNat c0
        rw [BitVec.toNat_setWidth, hrax1', Nat.mod_eq_of_lt hc32] at this
        simp only [BitVec.toNat_ofNat] at this
        rw [this] at hc1
        exact Nat.not_succ_le_zero 0 hc1
      next =>
        refine wpS_callK T.V (F := ?F2) (by xtgt) hrf
          (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.fm, .keyMap a.a.ds a.a.holes, c⟩⟩ :
            KArgs T.V ReplaceK.RFA)
          ?hmem2 ?h142 ?h152 ?hregs2 ?hrep2 ?hn2 ?htop2 ?hlo2 ?hneed2 ?hacc2 ?hxacc2 ?harea2 ?hal2 ?hdf2 ?hret2
          ?hend2
        case hmem2 =>
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          rw [hcx]
          refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (ConLecheX86.Prove.F11.Crest.NestCr.fv_close hfk'))))
          simp only [ConLecheX86.Prove.F11.Crest.NestCr.FvP]
          xent
        case h142 => exact h14
        case h152 => exact h15
        case hregs2 =>
          refine ⟨hcx, ?_, hlc, Replace.FvMapOK.mono hext1 hfv⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = c
          simp only [BitVec.toNat_setWidth]
          rw [hrax1', Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt (Nat.lt_trans hc32 (by decide))]
        case hrep2 => exact hrep1
        case hn2 => exact Nat.le_trans hφ1 hφ
        case htop2 => exact Nat.le_trans hφ1 hφ
        case hlo2 => exact hlim
        case hneed2 => show a.lo.toNat + ndf + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
        case hacc2 => exact hka1
        case hxacc2 => trivial
        case harea2 => exact harea'
        case hal2 => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; omega
        case hdf2 => rfl
        case hend2 =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · exact Satisfies.mono (by jxaf) hm'
        case hret2 =>
          intro s2 r σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xrun hk
          xcut (.out ⟨some r, σ2, x2, φ2, rt1⟩)
          ·
            refine ⟨hgeo2.2.2.1.trans henv1, by rw [hsp], hbp, h12, h13, h14', h15', rfl, hkept,
              ncr_some T hM1 hM2, hres2, hrep2,
              ConLecheX86.F2.Prove.F11.InstPis.igeom_trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2,
              ConLecheX86.Model.Store.Ext.trans hext1 hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hrt1, hroom1, ⟨s, hsp, hargs, hacc⟩⟩
          · rw [hbx, hsp] at hm
            xsep hm

set_option maxHeartbeats 4000000 in
theorem n_outK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.CrestCode.code k) (nd : Nat) (hnd : 16 ≤ nd)
    (a : IArgs T CrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : ConLecheX86.F2.Prove.F11.Crest.NestCr.OG T) :
    (ncutsK T nd a R ra t).Region ((ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Outcome 0 a R ra t) (.out g) := by
  xenter hk
  obtain ⟨henv, hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hncr, hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    ⟨s0, hs0, hargs, hacc⟩⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have h8 : a.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) h8
  have htr' : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := hrsp.symm
  have htr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, htr'] at hsr hsw
  refine wpS_conseq (fun m hm => by rw [htr', htr] at hm; exact hm) ?_
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.o g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
    ⟨hncr, hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
  · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
    rw [htr]; bv_omega
  · simp only [crSig, crSig0]
    rw [Canon.split8 h8, htr', htr]
    xsep hm

/-! ## The function -/

theorem ncr_meets_codeK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.CrestCode.code k) (nd : Nat) {ndc ndf : Nat}
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T ndc).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest"))
    (hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T ndf).Meets 0 (Kraken.Labels.label! "ib_replace_fvars"))
    (hnd : ndc + 16 ≤ nd ∧ ndf + 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_crest") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ncutsK T nd x R ra t).runs_label
    (fun
      | .entry => n_entryK T hk nd hnd hcc hrf x R ra t
      | .out g => n_outK T hk nd (by omega) x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Crest.NestCr

namespace ConLecheX86.F2.Prove.F11.Crest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Crest

open ConLecheX86.F2.Prove.F11.Nest (nccKC ncrKC)

open Kraken.Labels in
theorem ib_nest_crest_meets_keep [XHost] (T : TierI) (nd : Nat) {k : Nat} {ndc ndf : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_crest k)
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T ndc).Meets 0 (label! "ib_nest_canon_crest"))
    (hrf : (ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVarsK T ndf).Meets 0 (label! "ib_replace_fvars"))
    (hnd : ndc + 16 ≤ nd ∧ ndf + 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F11.Nest.ncrKC T nd).Meets 0 (label! "ib_nest_crest") :=
  NestCr.ncr_meets_codeK T (ConLecheX86.F2.Prove.F11.CrestCode.code_eq_text ▸ hk) nd hcc hrf hnd

end ConLecheX86.F2.Prove.F11.Crest
