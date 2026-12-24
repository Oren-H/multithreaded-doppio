import ConLecheX86.F2.Prove.F7.MipBase
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.MajorIsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.MajorIsProof

/-- A 32-bit literal zero-extended: its number. -/
theorem zx_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

/-! ## The kind byte of a CREC -/

/-- The kind byte D8 gives each kind of constant (`KindAt`'s first word). -/
def kindNum : CInfoH → Nat
  | .axiomInfo _ => 1
  | .defnInfo _ _ _ => 2
  | .thmInfo _ => 3
  | .indInfo _ _ => 4
  | .ctorInfo _ _ _ _ => 5
  | .recInfo _ _ _ _ _ => 6

/-- **The kind byte of the CREC at word `o` is its constant's.** -/
theorem kind_byte {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c) :
    fld (ws.getD o 0#64) 0 8 = kindNum c := by
  have hk := h.2.2.2.2
  cases c <;> first | exact hk | exact hk.1

theorem ctor_of_kind {c : CInfoH} (h : kindNum c = 5) : ∃ cvF2 np nf T, c = .ctorInfo cvF2 np nf T := by
  cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | (exfalso; simp only [kindNum] at h; lia)

theorem ind_of_kind {c : CInfoH} (h : kindNum c = 4) : ∃ cvF2 capsF2, c = .indInfo cvF2 capsF2 := by
  cases c <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [kindNum] at h; lia)

/-! ## `rulesNeverZeroH`'s answer on the paths the machine takes -/

section NZ

variable {fe : EnvV} {st : Store} {rl : RecRuleH} {rs : List RecRuleH}

/-- Rule 0's constructor is not a CTOR record. -/
theorem nz_not_ctor {c : CInfoH} (hf : fe.findV st rl.ctor = some c) (hk : kindNum c ≠ 5) :
    nzOf fe st (rl :: rs) = false := by
  simp only [nzOf, hf]
  clear hf
  cases c <;> first | rfl | exact absurd rfl hk

/-- The constructor's inductive type is not in the environment. -/
theorem nz_ind_none {cvF2 : CValH} {np nf : Nat} {T : Handle}
    (hf : fe.findV st rl.ctor = some (.ctorInfo cvF2 np nf T)) (hf2 : fe.findV st T = none) :
    nzOf fe st (rl :: rs) = false := by
  simp only [nzOf, hf, hf2]

/-- The constructor's inductive type is not an IND record. -/
theorem nz_not_ind {cvF2 : CValH} {np nf : Nat} {T : Handle} {c22 : CInfoH}
    (hf : fe.findV st rl.ctor = some (.ctorInfo cvF2 np nf T)) (hf2 : fe.findV st T = some c22)
    (hk : kindNum c22 ≠ 4) : nzOf fe st (rl :: rs) = false := by
  simp only [nzOf, hf, hf2]
  clear hf hf2
  cases c22 <;> first | rfl | exact absurd rfl hk

/-- Both records found: the answer is the type's `neverZero` cap. -/
theorem nz_ind {cvF2 : CValH} {np nf : Nat} {T : Handle} {cvT : CValH} {capsF2 : IndCapsH}
    (hf : fe.findV st rl.ctor = some (.ctorInfo cvF2 np nf T)) (hf2 : fe.findV st T = some (.indInfo cvT capsF2)) :
    nzOf fe st (rl :: rs) = capsF2.neverZero := by
  simp only [nzOf, hf, hf2]

end NZ

/-! ## The `neverZero` bit (c0 bit 17), as `testl $131072` reads it -/

/-- `testl $131072` on the low word of c0: `2 ^ 17` when bit 17 is set, 0 when it is clear. -/
theorem and_bit17 (w : BitVec 64) :
    (BitVec.ofNat 32 (fld w 0 32) &&& 131072#32).toNat = fld w 17 1 * 2 ^ 17 := by
  have hlt : fld w 0 32 < 2 ^ 32 := fld_lt w 0 32
  have h1 : (BitVec.ofNat 32 (fld w 0 32)).toNat = fld w 0 32 := by
    simp only [BitVec.toNat_ofNat]; lia
  have h2 : (131072#32 : BitVec 32).toNat = (2 ^ 1 - 1) * 2 ^ 17 := by decide
  rw [BitVec.toNat_and, h1, h2, X86WP.Heap.land_shifted_mask (fld w 0 32) 1 17 rfl]
  congr 1
  exact X86WP.Heap.fld_fld (N := w.toNat) (lo := 0) (n := 32) (lo' := 17) (n' := 1) (by lia)

theorem bit17_clear {w : BitVec 64} (h : BitVec.ofNat 32 (fld w 0 32) &&& 131072#32 = 0#32) :
    fld w 17 1 = 0 := by
  have h0 := congrArg BitVec.toNat h
  rw [and_bit17] at h0
  have h1 : (0#32 : BitVec 32).toNat = 0 := by decide
  rw [h1] at h0
  have := fld_lt w 17 1
  lia

theorem bit17_set {w : BitVec 64} (h : (BitVec.ofNat 32 (fld w 0 32) &&& 131072#32 == 0#32) = false) :
    fld w 17 1 = 1 := by
  have hne : BitVec.ofNat 32 (fld w 0 32) &&& 131072#32 ≠ 0#32 := by
    intro he; rw [he] at h; simp at h
  have h0 : (BitVec.ofNat 32 (fld w 0 32) &&& 131072#32).toNat ≠ 0 := by
    intro he
    exact hne (BitVec.eq_of_toNat_eq (by rw [he]; decide))
  rw [and_bit17] at h0
  have := fld_lt w 17 1
  lia

theorem bool_false_of_toNat {b : Bool} (h : b.toNat = 0) : b = false := by cases b <;> simp_all

theorem bool_true_of_toNat {b : Bool} (h : b.toNat = 1) : b = true := by cases b <;> simp_all

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt MajorIsProof.code k) (n : Nat)
    (hfd : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MIP) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((majorIsProofCN W K n).Outcome 0 x R ra t) .entry := by
  rw [out_eq]
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hlm, hnames⟩, hrep, hφn, hφt, hlo, -⟩,
    hxi⟩, ⟨hacc, -, harea⟩⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hm32 : x.a.m < 2 ^ 32 := hlm.lt32 hrep.1.wf
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14, ← hsp]
  xstep 3
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
    xstep 5
    obtain ⟨wsR, limR, oR, hRo, hcR, hlimR, hwR, ⟨hgR0, hgR⟩, hER⟩ := crec_split hxi hrep.2.2.1.1 hacc.2.2.1
    obtain ⟨hR6, -, -, -, hkR⟩ := hcR
    obtain ⟨-, -, -, -, hlenR, hruleR⟩ := hkR
    have hrsi : s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * oR) := hsi.trans hRo
    have hcom : Com W n x t := ⟨by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
      by rw [← hsp]; exact hal, by rw [← hsp]; lia, by rw [← hsp]; exact harea, hlo, hφn, hφt, hrep, hlm, hacc⟩
    have hbx0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.m := zext32 hdi hm32
    have hrsp24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64 := by rw [hsp]
    have ha1 : RdOK (s.regs.rsi.toBitVec + BitVec.ofNat 64 32) 4 := rdok_fld hwR hrsi (by lia) (by lia)
    refine wpS_rd (rd_fld (j := 4) (b := 0) (c := 32) (w := .W32)
      (kcells_env W (x := x.x) (S := s.regs.r14.toBitVec) (B := x.B) (by xent) (hER _)) hrsi rfl (by decide)
      (by lia)) (fun hr1 => ?_)
    have hlenR' : fld (wsR.getD (oR + 4) 0#64) 0 32 = x.a.rules.length := hlenR
    xstep 3
    case ht =>
      have hz : BitVec.ofNat 32 (fld (wsR.getD (oR + 4) 0#64) 0 32) = 0#32 := by assumption
      have hz' := ofNat_eq_lit hz (fld_lt _ _ _) (by decide)
      have hnil : x.a.rules = [] := List.eq_nil_of_length_eq_zero (by lia)
      xcut (.fast x.φ)
      · exact fast_pre W hrsp24 hdf hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hbx0 hcx hcom
          (Nat.le_refl _) (by rw [hnil]; rfl)
      · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← hsp, sub24_toNat (by lia), ← hsaved.1, ← hsaved.2.1, ← h14]
        xsep hm
    have hnz0 : (BitVec.ofNat 32 (fld (wsR.getD (oR + 4) 0#64) 0 32) == 0#32) = false := by assumption
    have hne0 := ofNat_ne_lit hnz0 (fld_lt _ _ _) (by decide)
    obtain ⟨rl, rs, hrl⟩ : ∃ rl rs, x.a.rules = rl :: rs := by
      cases h : x.a.rules with
      | nil => exact absurd (hlenR'.trans (by rw [h]; rfl)) hne0
      | cons rl rs => exact ⟨rl, rs, rfl⟩
    have ha2 : RdOK (s.regs.rsi.toBitVec + BitVec.ofNat 64 36) 4 := rdok_fld hwR hrsi (by lia) (by lia)
    refine wpS_rd (rd_fld (j := 4) (b := 4) (c := 36) (w := .W32)
      (kcells_env W (x := x.x) (S := s.regs.r14.toBitVec) (B := x.B) (by xent) (hER _)) hrsi rfl (by decide)
      (by lia)) (fun hr2 => ?_)
    xstep 2
    have hru : RuleAt wsR limR (fld (wsR.getD (oR + 4) 0#64) 32 32) rl := by
      have h0 := hruleR 0 (by rw [hrl]; exact Nat.succ_pos _)
      rw [List.getElem_of_eq hrl] at h0
      simpa using h0
    obtain ⟨hru2, hrc, -, -, -⟩ := hru
    have hoff32 := fld_lt (wsR.getD (oR + 4) 0#64) 32 32
    have haddr : s.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (wsR.getD (oR + 4) 0#64) 32 32)) *
        8#64 = x.a.base + BitVec.ofNat 64 (8 * fld (wsR.getD (oR + 4) 0#64) 32 32) := by
      rw [hdx]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      lia
    have ha3 : RdOK (s.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (wsR.getD (oR + 4) 0#64) 32 32)) *
        8#64) 4 := rdok_fld0 hwR haddr (by lia) (by lia)
    refine wpS_rd (rd_fld0 (w := .W32)
      (kcells_env W (x := x.x) (S := s.regs.r14.toBitVec) (B := x.B) (by xent) (hER _)) haddr (by lia)
      (by decide)) (fun hr3 => ?_)
    xrun hk
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) hlo32
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := sub24_toNat (by lia)
    have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
    refine wpS_callEnvFind W (F := ?F1) (by xtgt) hfd x x.x x.σ x.φ emp rl.ctor ?hmem1 ?h14a ?h15a ?hrdi1 ?hnm1
      hrep hφ64 hacc ?harea1 ?hlo1 ?hal1 ?hdf1 ?hret1 ?hend1
    case hmem1 =>
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, hr24]
      xent
    case h14a => exact h14
    case h15a => exact h15
    case hrdi1 =>
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (fld (wsR.getD (fld (wsR.getD (oR + 4) 0#64) 32 32) 0#64) 0 32))).toNat
        = rl.ctor
      exact (zx_ofNat32 (fld_lt _ _ _)).trans hrc
    case hnm1 => exact hnames rl (by rw [hrl]; exact List.mem_cons_self ..)
    case harea1 => exact harea8
    case hlo1 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; lia
    case hal1 => exact hal0
    case hdf1 => exact hdf
    case hend1 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
    case hret1 =>
      intro s1 φ1 hφ1 hans1 hdi1 h91 h101 h111
      simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      unfold FindAns at hans1
      cases hf1 : x.fe.findV x.σ.store rl.ctor with
      | none =>
        simp only [hf1] at hans1
        xstep 2
        case ht =>
          xcut (.fast φ1)
          · exact fast_pre W hrsp24 rfl hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hbx0 hcx
              hcom hφ1 (by rw [hrl]; simp only [nzOf, hf1])
          · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            rw [← hsp, ← hsaved.1, ← hsaved.2.1]
            xsep hm
        have hz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
        rw [show s1.regs.rax.toBitVec = 0#64 from hans1.1] at hz
        exact absurd hz (by decide)
      | some c12 =>
        simp only [hf1] at hans1
        have hne1 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans1
        xstep 2
        all_goals try (have hz : s1.regs.rax.toBitVec = 0#64 := by assumption
                       exact absurd hz hne1)
        obtain ⟨ws1, lim1, o1, hR1, hc1, hlim1, hw1, ⟨hg10, hg1⟩, hE1⟩ := crec_split hans1 hrep.2.2.1.1 hacc.2.2.1
        have hR1' : s1.regs.rax.toBitVec = s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * o1) := hR1
        have hw1' : WrOK s1.regs.rdx.toBitVec (8 * ws1.length) := hw1
        have hg1' : 8 * ws1.length < 2 ^ 64 := by lia
        have hb1 := hc1.1
        have ha4 : RdOK s1.regs.rax.toBitVec 1 := rdok_fld0 hw1' hR1' (by lia) (by lia)
        refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1'
          (by lia) (by decide)) (fun hr4 => ?_)
        have hNam : NamesOK x.σ.store x.fe := hrep.2.2.1.2
        have hkb1 : fld (ws1.getD o1 0#64) 0 8 = kindNum c12 := kind_byte hc1
        xstep 2
        case ht =>
          have hne5 : (BitVec.ofNat 8 (fld (ws1.getD o1 0#64) 0 8) == 5#8) = false := by assumption
          have hk5 : kindNum c12 ≠ 5 := by
            rw [← hkb1]; exact ofNat_ne_lit hne5 (fld_lt _ _ _) (by decide)
          xcut (.fast φ1)
          · exact fast_pre W hrsp24 rfl hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hbx0 hcx
              hcom hφ1 (by rw [hrl]; exact nz_not_ctor hf1 hk5)
          · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            rw [← hsp, ← hsaved.1, ← hsaved.2.1]
            xsep hm
        have hb5 : BitVec.ofNat 8 (fld (ws1.getD o1 0#64) 0 8) = 5#8 := by assumption
        have hk5 : kindNum c12 = 5 := by rw [← hkb1]; exact ofNat_eq_lit hb5 (fld_lt _ _ _) (by decide)
        obtain ⟨cv1, np1, nf1, T, rfl⟩ := ctor_of_kind hk5
        obtain ⟨-, hT, -, -⟩ := hc1.2.2.2.2
        have hnam1 : IsNameN x.σ.store T := NamesOK.find hNam hf1
        have ha5 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 20) 4 := rdok_fld hw1' hR1' (by lia) (by lia)
        refine wpS_rd (rd_fld (j := 2) (b := 4) (c := 20) (w := .W32)
          (kcells_env W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE1 _)) hR1' rfl (by decide) (by lia))
          (fun hr5 => ?_)
        xrun hk
        refine wpS_callEnvFind W (F := ?F2) (by xtgt) hfd x x.x x.σ φ1 emp T ?hmem2 h14 h15 ?hrdi2 hnam1
          hrep (by lia) hacc harea8 ?hlo2 hal0 ?hdf2 ?hret2 ?hend2
        case hmem2 =>
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          xent
        case hrdi2 =>
          show (BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws1.getD (o1 + 2) 0#64) 32 32))).toNat = T
          exact (zx_ofNat32 (fld_lt _ _ _)).trans hT
        case hlo2 => show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; lia
        case hdf2 => first | rfl | exact hdf
        case hend2 =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
            (end_any hm' (by xent))))
        case hret2 =>
          intro s2 φ2 hφ2 hans2 hdi2 h92 h102 h112
          simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          have hφ2' : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
          unfold FindAns at hans2
          cases hf2 : x.fe.findV x.σ.store T with
          | none =>
            simp only [hf2] at hans2
            xstep 2
            case ht =>
              xcut (.fast φ2)
              · exact fast_pre W hrsp24 rfl hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
                  hbx0 hcx hcom hφ2' (by rw [hrl]; exact nz_ind_none hf1 hf2)
              · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                rw [← hsp, ← hsaved.1, ← hsaved.2.1]
                xsep hm
            have hz : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
            rw [show s2.regs.rax.toBitVec = 0#64 from hans2.1] at hz
            exact absurd hz (by decide)
          | some c22 =>
            simp only [hf2] at hans2
            have hne2 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans2
            xstep 2
            all_goals try (have hz : s2.regs.rax.toBitVec = 0#64 := by assumption
                           exact absurd hz hne2)
            obtain ⟨ws2, lim2, o2, hR2, hc2, hlim2, hw2, ⟨hg20, hg2⟩, hE2⟩ := crec_split hans2 hrep.2.2.1.1 hacc.2.2.1
            have hR2' : s2.regs.rax.toBitVec = s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * o2) := hR2
            have hw2' : WrOK s2.regs.rdx.toBitVec (8 * ws2.length) := hw2
            have hg2' : 8 * ws2.length < 2 ^ 64 := by lia
            have hb2 : o2 + 6 ≤ lim2 := hc2.1
            have hkb2 : fld (ws2.getD o2 0#64) 0 8 = kindNum c22 := kind_byte hc2
            have ha6 : RdOK s2.regs.rax.toBitVec 1 := rdok_fld0 hw2' hR2' (by lia) (by lia)
            refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE2 _))
              hR2' (by lia) (by decide)) (fun hr6 => ?_)
            xstep 2
            case ht =>
              have hne4 : (BitVec.ofNat 8 (fld (ws2.getD o2 0#64) 0 8) == 4#8) = false := by assumption
              have hk4 : kindNum c22 ≠ 4 := by
                rw [← hkb2]; exact ofNat_ne_lit hne4 (fld_lt _ _ _) (by decide)
              xcut (.fast φ2)
              · exact fast_pre W hrsp24 rfl hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
                  hbx0 hcx hcom hφ2' (by rw [hrl]; exact nz_not_ind hf1 hf2 hk4)
              · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
                rw [← hsp, ← hsaved.1, ← hsaved.2.1]
                xsep hm
            have hb4 : BitVec.ofNat 8 (fld (ws2.getD o2 0#64) 0 8) = 4#8 := by assumption
            have hk4 : kindNum c22 = 4 := by rw [← hkb2]; exact ofNat_eq_lit hb4 (fld_lt _ _ _) (by decide)
            obtain ⟨cvT, capsF2, rfl⟩ := ind_of_kind hk4
            obtain ⟨-, -, hnz17, -, -, -, -, -⟩ := hc2.2.2.2.2
            have hnzans : nzOf x.fe x.σ.store x.a.rules = capsF2.neverZero := by
              rw [hrl]; exact nz_ind hf1 hf2
            have ha7 : RdOK s2.regs.rax.toBitVec 4 := rdok_fld0 hw2' hR2' (by lia) (by lia)
            refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (x := x.x) (S := x.S) (B := x.B) (by xent) (hE2 _))
              hR2' (by lia) (by decide)) (fun hr7 => ?_)
            xrun hk
            case ht =>
              have hset : fld (ws2.getD o2 0#64) 17 1 = 1 := bit17_set (by assumption)
              have hnzT : capsF2.neverZero = true := bool_true_of_toNat (hnz17.symm.trans hset)
              xend
              refine mip_ret W K false x.σ x.x φ2 (b := t.regs.rsp.toBitVec - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                hcom.2.2.2.1
                (by rw [hsp]
                    show t.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 24#64 + 32#64
                    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                (by first | rfl | exact hdf) hsaved hkept
                ⟨mip_nz (by rw [hnzans, hnzT]), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ2', fun _ _ _ => rfl⟩ hm ?_
              simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
              rw [← hsp, ← hsaved.1, ← hsaved.2.1,
                show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
                show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              xent
            have hclr : fld (ws2.getD o2 0#64) 17 1 = 0 := bit17_clear (by assumption)
            have hnzF : capsF2.neverZero = false := bool_false_of_toNat (hnz17.symm.trans hclr)
            xcut (.fast φ2)
            · exact fast_pre W hrsp24 rfl hkept hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
                hbx0 hcx hcom hφ2' (by rw [hnzans, hnzF])
            · simp only [FrameCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
              rw [← hsp, ← hsaved.1, ← hsaved.2.1]
              xsep hm

end Region

end ConLecheX86.F2.Prove.F7.MajorIsProof
