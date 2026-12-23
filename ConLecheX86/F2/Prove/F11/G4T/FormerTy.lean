import ConLecheX86.F2.Prove.F11.G4T.Common
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFormerTy
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FormerTy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.Prove.F11.G4T.FSpec (FyA fySig)
open_if_ns ConLecheX86.Prove.F11.G4T.CtorAt
open_if_ns ConLecheX86.F2.Prove.F11.G4T.CtorAt
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc ftSig FTA IbFrom IbFromAcc EnvListAt)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig famTeleXK)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F11.G4T.FormerTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open ConLecheX86.Prove.F11.G4T.FormerTy

open ConLecheX86.F2.Prove.F11.G4T.Code

/-! ## The model's arms -/

section Model

variable (T : TierI)

theorem fy_member {mode : ConLeche.CheckMode} {fe : EnvV} {formers : List CValH} {M : TargetMajor} {t : Nat}
    {cv : CValH} (h : M.member = some t) (hc : formers[t]? = some cv) (σ : RState) :
    @classFormerTyF2 RState T.I mode fe formers M σ = .ok (cv.type, σ) := by
  unfold classFormerTyF2; rw [h]; dsimp only; rw [hc]; rfl

theorem fy_bv {mode : ConLeche.CheckMode} {fe : EnvV} {formers : List CValH} {M : TargetMajor} {t : Nat}
    (h : M.member = some t) (hc : formers[t]? = none) :
    @classFormerTyF2 RState T.I mode fe formers M = @internBVarEF2 RState T.I 0 := by
  unfold classFormerTyF2; rw [h]; dsimp only; rw [hc]; rfl

theorem find_ok (fe : EnvV) (n : Handle) (σ : RState) :
    @EnvV.find? RState T.I fe n σ = .ok (EnvV.findV σ.store fe n, σ) := by
  have e : T.I.store σ = σ.store := T.store_eq σ
  unfold EnvV.find? getStore
  show (pure (EnvV.findV (T.I.store σ) fe n) : AM RState _) σ = _
  rw [e]; rfl

theorem fy_outside {mode : ConLeche.CheckMode} {fe : EnvV} {formers : List CValH} {M : TargetMajor} {σ σ1 : RState}
    {cv : CValH} {caps : IndCapsH} {ty : Handle} {vs : List Handle} (h : M.member = none)
    (hf : EnvV.findV σ.store fe M.ind = some (.indInfo cv caps))
    (ht : @familyTelescopeF2 RState T.I mode fe cv caps σ = .ok (ty, σ1))
    (hv : σ1.store.viewLs? M.lvls = some vs) :
    @classFormerTyF2 RState T.I mode fe formers M σ =
      @runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · cv.lps vs ty) σ1 := by
  unfold classFormerTyF2; rw [h]; dsimp only
  unfold instLPFastF2
  simp only [bind, StateT.bind, find_ok T, hf, Except.bind]
  simp only [StateT.bind, ht, Except.bind, viewLs_ok T hv]
  rfl

end Model

section Env

variable [XHost]

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc ListAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

end Env

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The facts at `ib_class_former_ty__out` (24 bytes below the entry: three saved words). -/
def ORegs (mode : ConLeche.CheckMode) (nB nF nI : Nat) (a : IArgs T FyA) (t s : MachineData)
    (tm : List (BitVec 64)) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsi.toBitVec = a.a.aM ∧
    s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ a.a.M.member = none ∧
    XF a.a ∧ TmOK a.a.M tm ∧ RdOK a.a.aM 64 ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (formerTyC T mode nB nF nI).args a s0 ∧
      (formerTyC T mode nB nF nI).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def cuts (mode : ConLeche.CheckMode) (nB nF nI : Nat) (a : IArgs T FyA) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_class_former_ty" | .out _ => "ib_class_former_ty__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (formerTyC T mode nB nF nI).args a s ∧
        (formerTyC T mode nB nF nI).acc a s
    | .out tm => fun s => ORegs T mode nB nF nI a t s tm
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((formerTyC T mode nB nF nI).pre a t.noMem ∗ R))
    | .out tm => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ XO a.a tm ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 1
    | .out _ => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt IbClassFormerTy.code k) (mode : ConLeche.CheckMode) (nB nF nI : Nat)
    (hmb : (mkBVarK T nB).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (a : IArgs T FyA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nB nF nI a R ra t).Region ((formerTyC T mode nB nF nI).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hout⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  refine wpS_openF (K := KCells T.V a.S a.B a.x) (W := KnotWords a.S a.lim a.φ false)
    (I := IbRoom a.S a.rb a.rt a.rl) (mr := memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
    fun tm hf => ?_
  obtain ⟨hX, htm, haM⟩ := hf
  have hX0 := hX
  obtain ⟨hhl, hK, hMT, hap, hms⟩ := hX
  have htl : tm.length = 8 := htm.len
  have hneed' : a.lo.toNat + (32 + max nB (max nF nI)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [← hsp, frame3 h24]
  simp only [XO]
  have haM0 := haM
  rw [← hsi] at haM
  have hap' : RdOK s.regs.rdi.toBitVec 72 := by rw [hdi]; simpa [shWords] using hap
  have hhl9 : a.a.hdr.length = 9 := hhl
  have hmwl : a.a.mw.length = 5 * a.a.p.k := hMT.1
  rw [← hdi, ← hsi]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  xrun hk
  ·
    rename_i hme
    have hnone := none_of_eq htm.member hme
    xcut (.out tm)
    · refine ⟨?_, hsi, hbx, hbp, h12, h13, h14', h15', hdf, hkept, ?_, ?_, hnone, hX0, htm, haM0,
        ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [BitVec.sub_add_cancel, hsp]
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
    · rw [hdi, hsi] at hm
      rw [← hbx, ← hbp, ← h12]
      simp only [XO]
      xsep hm
  ·
    have hne : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) == 4294967295#32) = false := by assumption
    have hlt : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).ult
        (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) = true := by assumption
    obtain ⟨i, hmi⟩ := member_of_ne htm.member hne
    have hti : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).toNat = i := by
      have h := htm.member; unfold TmMember at h; rw [hmi] at h; simpa [lo32] using h.2
    have hkk : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.k := by
      simpa [ShK, lo32] using hK
    have hik : i < a.a.p.k := by
      have : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).toNat <
          (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)).toNat := by simpa [BitVec.ult] using hlt
      omega
    have hi32 : i < 2 ^ 32 := by rw [← hti]; exact BitVec.isLt _
    have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)) * 40#64).toNat = 40 * i := by
      rw [BitVec.toNat_mul, zx32_toNat, hti]; simp only [BitVec.toNat_ofNat]; omega
    have hsm : (shMembers a.a.hdr).toNat = (a.a.hdr.getD 6 0#64).toNat := rfl
    have hzi : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0))).toNat = i := by
      rw [zx32_toNat]; exact hti
    have hik' : i < a.a.p.members.length := hik
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (a.a.p.members[i]'hik').cvT.type a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
      ⟨fy_member T hmi (formers_get hik') a.σ, ⟨?_, hlive i hik'⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.mw.getD
        ((BitVec.toNat (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)) * 40#64) + 4) / 8) 0#64 >>>
          (8 * ((BitVec.toNat (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)) * 40#64) + 4) % 8))))).toNat
        = _
      rw [ms_type_val hix]; exact hMT.2 i hik'
    · rw [hdi, hsi] at hm
      dsimp only [fySig]
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, ← hsp]
      exact Satisfies.mono (Entails.trans (by simp only [XO]; xent) (fin_entF hX0 htm haM0 h24)) hm
  ·
    have hne : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0) == 4294967295#32) = false := by assumption
    have hge : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).ult
        (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) = false := by assumption
    obtain ⟨i, hmi⟩ := member_of_ne htm.member hne
    have hti : (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).toNat = i := by
      have h := htm.member; unfold TmMember at h; rw [hmi] at h; simpa [lo32] using h.2
    have hkk : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.k := by
      simpa [ShK, lo32] using hK
    have hki : a.a.p.members.length ≤ i := by
      have : ¬ (BitVec.setWidth 32 (tm.getD 2 0#64 >>> 0)).toNat <
          (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)).toNat := by simpa [BitVec.ult] using hge
      have : a.a.p.k = a.a.p.members.length := rfl
      omega
    have hsub24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
    refine wpS_callK T.V (F := ((s.regs.rsp.toBitVec - 24#64 + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64 + 16#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64 + 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ IbRoom a.S a.rb a.rt a.rl ∗
        XO a.a tm ∗ R) (by xtgt) hmb
      (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨0⟩⟩ : KArgs T.V N1)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      rw [hdi, hsi, show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from BitVec.sub_add_cancel _ _,
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega,
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      simp only [XO, emp_sepConj]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => rfl
    case hrep => exact hrep
    case hn => exact hφ
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nB + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · iterate 6 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hM hres hrep1 hg1 hext1 hφ1 hext1_pk
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ1 x1 φ1 a.rt ?_ (by first | rfl | exact hdf) hsaved hkept
        ⟨?_, hres, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hg1, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · show @classFormerTyF2 RState T.I mode a.fe a.a.p.formers a.a.M a.σ = .ok (v, σ1)
        rw [fy_bv T hmi (formers_none hki)]; exact hM
      · dsimp only [fySig]
        rw [Nat.sub_self, memRegion_zero, emp_sepConj, ← hsp]
        exact Satisfies.mono (Entails.trans (by simp only [XO]; xent) (fin_entF hX0 htm haM0 h24)) hm

/-- **The outside arm, as a region**: from `ib_class_former_ty__out` (the
facts `ORegs` and the memory of `cuts`' `.out` cut) through `env_find`, the IND CREC's checks, `ib_family_telescope`,
the reads of the CREC's `lps` list and of the arena's level list, `ib_class_former_ty__n` (`inst_lparams`) and
`ib_class_former_ty__ret` to the return, or a give-up. The cuts are only `entry` and `out`, so the region runs to an
exit of the function; its measure is 0 and it reaches no cut. -/
def OutArm : Prop :=
  ∀ {k : Nat}, XInfixAt IbClassFormerTy.code k → ∀ (mode : ConLeche.CheckMode) (nB nF nI : Nat)
    (L : EnvLink T.V), FoundLive T.V →
    envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
    (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope") →
    (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams") →
    ∀ (a : IArgs T FyA) (R : SepProp) (ra : Int64) (t : MachineData) (tm : List (BitVec 64)),
      (cuts T mode nB nF nI a R ra t).Region ((formerTyC T mode nB nF nI).Outcome 0 a R ra t) (.out tm)

/-- **`ib_class_former_ty` meets `formerTyC`, given the outside arm**: the member arms
are `r_entry`'s. -/
theorem formerTy_meets_of_out (hout : OutArm T) {k : Nat} (hk : XInfixAt IbClassFormerTy.code k)
    (mode : ConLeche.CheckMode) (nB nF nI : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hmb : (mkBVarK T nB).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode nB nF nI x R ra t).runs_label
    (fun | .entry => r_entry T hk mode nB nF nI hmb x R ra t
         | .out tm => hout hk mode nB nF nI L hfl hef hft hil x R ra t tm)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_class_former_ty_meets_of_out (hout : OutArm T) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_former_ty k)
    (mode : ConLeche.CheckMode) (nB nF nI : Nat) (L : EnvLink T.V) (hfl : FoundLive T.V)
    (hmb : (mkBVarK T nB).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hef : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hft : (famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope"))
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty") :=
  formerTy_meets_of_out T hout (IbClassFormerTy.code_eq_text ▸ hk) mode nB nF nI L hfl hmb hef hft hil

end ConLecheX86.F2.Prove.F11.G4T.FormerTy
