import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.RecOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

inductive Cut | entry | loop (n cur F : Nat)

def Done (a : IArgs T PT) (n cur F : Nat) : Prop :=
  ∀ v σ', (@piTele RState T.I F cur) a.σ = .ok (v, σ') →
    (@piTele RState T.I coreWalkFuel a.a.e) a.σ = .ok ((v.1 + n, v.2), σ')

def cuts (a : IArgs T PT) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_pi_tele" | .loop .. => "ib_pi_tele__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (piTeleC T).args a s ∧ (piTeleC T).acc a s
    | .loop n cur F => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧ KRep T.V a.fe a.x a.σ ∧
        KAcc T.V a.S a.B a.x ∧ IbRoomOK a.rb a.rt a.rl ∧
        s.regs.rax.toBitVec.toNat = n ∧ s.regs.rdx.toBitVec.toNat = cur ∧ LiveE a.σ.store cur ∧ cur < 3 * F ∧
        n + F = coreWalkFuel ∧ Done T a n cur F ∧ StackAt 0 t.regs.rsp.toBitVec
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((piTeleC T).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ cur _ => fun _ => cur

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.PiTele.code k) (a : IArgs T PT) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T a R ra t).Region ((piTeleC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hle⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have he32 : a.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.loop 0 a.a.e coreWalkFuel)
  case pre =>
    refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, ?_, ?_, hrep, hka, hroom, trivial, zx32 hdi he32, hle,
      ConLecheX86.Prove.F11.WalkPureAux.lt_fuel he32, by omega, ?_, ?_⟩
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · intro v σ' h; simpa using h
    · rw [← hsp]; exact harea.guard (by omega)
  case mem => exact hm
  case meas =>
    have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
    omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.PiTele.code k) (a : IArgs T PT) (R : SepProp) (ra : Int64)
    (t : MachineData) (n cur F : Nat) :
    (cuts T a R ra t).Region ((piTeleC T).Outcome 0 a R ra t) (.loop n cur F) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hS, hB, hrep, hka, hroom, hax, hdx, hlc, hF, hnF, hdone, hstk⟩ := hpre
  have hstk' : StackAt 0 s.regs.rsp.toBitVec := hsp ▸ hstk
  obtain ⟨hsr, hsw⟩ := hstk'
  have hsr8 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hc32 : cur < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  have h1 := ConLecheX86.Prove.F11.WalkPureAux.one_le hwf hv
  obtain ⟨F1, rfl⟩ : ∃ F1, F = F1 + 1 := ⟨F - 1, by omega⟩
  have hT8 := tag8n (us := a.x.img.us) hdx (tag_v har hv)
  have hB' : s.regs.r15.toBitVec = a.B := by rw [hsaved.2.2.2.2.2, hB]
  have hBw : WrOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hB']; exact hka.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := RdOK.of_wr hBw
  have hlen := har.len
  have hj : s.regs.rdx.toBitVec.toNat + 3 ≤ a.x.img.us.length := by
    have h3 : cur + 3 ≤ a.x.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hrep.1 hv
    omega
  rw [show (piTeleC T).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ (emp ∗ emp) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj]
  rw [← hB']
  by_cases hpi : ∃ t1 b, v = .forallE t1 b
  · obtain ⟨t1, b, rfl⟩ := hpi
    replace hT8 : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32) = 7#8 := hT8
    have hf := (fields_v har hv).2
    replace hf : a.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 b := hf
    obtain ⟨⟨hlt, ht3⟩, hlb, hb3⟩ := ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv
    have ht32 : t1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlt
    have hb32 : b < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlb
    have hn64 : n + 1 < 2 ^ 64 := by unfold coreWalkFuel at hnF; omega
    have hb3' := hb3
    simp only [Handle] at hb3'
    have hbF : @LT.lt Nat _ b (3 * F1) := by omega
    have hbc : @LT.lt Nat _ b cur := by omega
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xcut (.loop (n + 1) b F1)
    case pre =>
      refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14', h15'⟩, hdf, hkept, hS, hB, hrep, hka, hroom, ?_, ?_, hlb,
        hbF, by omega, ?_, hstk⟩
      · show (s.regs.rax.toBitVec + 1#64).toNat = n + 1
        rw [BitVec.toNat_add, hax]; simp only [BitVec.toNat_ofNat]; omega
      · exact unit32n 2 hdx hf hb32
      · intro w σ' h
        have h2 := hdone (w.1 + 1, w.2) σ' (by
          rw [piTele_pi (I := T.I) hI hv]
          rw [RM.bind_ok h]; rfl)
        rw [h2]; congr 3; omega
    case mem =>
      rw [show (piTeleC T).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ (emp ∗ emp) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj, memRegion_zero]
      rw [← hB']
      xsep hm
    case meas => exact hbc
  · have hne : Store.tagOf (.e v) ≠ 7 := by
      intro h; apply hpi; cases v <;> simp [Store.tagOf] at h ⊢
    have hT : BitVec.setWidth 8 (a.x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32) ≠ 7#8 :=
      ne8 hT8 7 ⟨hne, by cases v <;> simp only [Store.tagOf] <;> omega, by decide⟩
    xrun hk
    case ht.h =>
      xend
      have hmod : (@piTele RState T.I coreWalkFuel a.a.e) a.σ = .ok ((n, cur), a.σ) := by
        have := hdone _ _ (piTele_other (I := T.I) hI hv hne); simpa using this
      refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T (n, cur) a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
        ⟨⟨hmod, ⟨hax, hdx, hlc⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka, Store.Ext.refl _, Nat.le_refl _,
          fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩ ?_
      · rw [hsp]
      show m ⊨ _
      have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
      simp only [sigPT, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, emp_sepConj, eq_self_iff_true, pure_true_sepConj]
      rw [← hB']
      rw [hsp] at hm'
      xsep hm'

theorem code_eq_text : ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code ++ ConLecheX86.F2.Prove.F11.Iota.PiTele.code = ConLecheX86.Text.F2.fn.ib_iota_rec_of := by rfl

theorem pt_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.PiTele.code k) :
    (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun | .entry => r_entry T hk x R ra t | .loop n cur F => r_loop T hk x R ra t n cur F)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_pi_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k) :
    (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") :=
  pt_meets_code T (XInfixAt.append_right (code_eq_text ▸ hk))

end ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele
