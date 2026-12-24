import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.F2.Prove.UwL.Base
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.WcR1EAux
import ConLecheX86.Prove.F7.WcR5Aux
import X86WP.Loop.Tactic

import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.Hand.Prove.F7.InlineKnotMk
import ConLecheX86.Hand.Prove.F7.InlineKnotMkN
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenRecs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KRep KGeom KCells KAcc KPadsKept KAt)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords LimitCell FuelCell TowerCell fuelTop cStackSlack)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt kindOf ckOf u32At ListAt
  listWords)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts (cuts Mem0 Mem00 Pre0 Ent FrR Stp Made HeadK)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaC (uaC)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
/-- `whnf_core_ua`'s blocks, one flat sequence. -/
def codeH : Program := u_entry ++ u_sl_loop ++ u_sl_done ++ u_fr_k ++ u_cv_k ++ u_buf ++ u_wm ++ u_peel_l ++
  u_peel_end ++ u_beta_put ++ u_peel_done ++ u_beta_open ++ u_k0 ++ u_nl ++ u_tail ++ u_none ++ u_none0 ++ u_sl_one ++ u_ef0

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
theorem codeUA_eq : codeUA = codeH := by
  simp only [codeUA, uaPre, uaPeel, uaExits, uaPost, codeH, List.append_assoc]

theorem codeH_at [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) :
    XInfixAt codeH k := codeUA_eq ▸ hk

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

/-- An existential assertion of a `wpS` goal is one of its witnesses. -/
theorem wpS_ex {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (A a))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ a, A a)) := by
  intro m hm
  obtain ⟨hh, ⟨a, ha⟩, hkm⟩ := hm
  exact h a m ⟨hh, ha, hkm⟩

omit [XHost] in
/-- The count word advanced by `j`. -/
theorem r12_add {r : BitVec 64} {a j : Nat} (h : r = BitVec.ofNat 64 a) :
    r + BitVec.ofNat 64 j = BitVec.ofNat 64 (a + j) := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- The access of 4 bytes at unit `idx + c / 4` of the arena, `c(%a,%idx,4)`, stays in the arena. -/
theorem unit_acc {a idx : BitVec 64} {n c : Nat} (h : RdOK a (4 * n)) (hi : idx.toNat < 2 ^ 32)
    (hb : idx.toNat + c / 4 < n) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) 4 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

/-- The access of the 8 bytes at units `idx + c / 4` and the next of the arena stays in the arena. -/
theorem units_acc {a idx : BitVec 64} {n c : Nat} (h : RdOK a (4 * n)) (hi : idx.toNat < 2 ^ 32)
    (hb : idx.toNat + c / 4 + 1 < n) (hc : c % 4 = 0) (hc' : c < 2 ^ 32) :
    RdOK (a + idx * 4#64 + BitVec.ofNat 64 c) 8 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + BitVec.ofNat 64 c - a = idx * 4#64 + BitVec.ofNat 64 c by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

omit [XHost] in
/-- A cell of the frame of 120 bytes, counted from the frame's base or from the stack pointer at the entry. -/
theorem fb_off (r : BitVec 64) {a c : Nat} (h : a + c = 120) :
    r - 120#64 + BitVec.ofNat 64 a = r - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
/-- **The region of the walk's loop head** `whnf_core_ua__sl_loop`: two spine nodes per round, the count in `r9`
counting up; on to the loop head again or to the walk's end `whnf_core_ua__sl_done`. -/
theorem r_sl {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (cur nn : Nat) :
    (cuts W K nua n y R ra t).Region ((uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (.sl cur nn) := by
  have hk := codeH_at hk
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hdi0, hdx0, hsaved, hdf, hkept⟩, hdx, hr12, hnum, hfn, ⟨f, a, hv⟩, hbd⟩ := hpre
  have hE := hEnt
  obtain ⟨-, ⟨h14t, h15t, -, hrep, -⟩, ⟨⟨hsA, -⟩, -, -⟩, -⟩ := hE
  have h14' : s.regs.r14.toBitVec = y.S := by rw [show s.regs.r14 = t.regs.r14 from hsaved.2.2.2.2.1]; exact h14t
  have h15' : s.regs.r15.toBitVec = y.B := by rw [show s.regs.r15 = t.regs.r15 from hsaved.2.2.2.2.2]; exact h15t
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15']; exact hsA.2.1
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hdx' : s.regs.r8.toBitVec.toNat + 1 < y.x.img.us.length := by lia
  have hu1' : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  simp only [Mem00]
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← h14', ← h15']
  have hfv : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
  have hb1 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      y.x.img.us.length := by lia
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd2, ra2⟩ := hU.tag (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)) (by lia)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.r8.toBitVec 4 1 rfl hdx'
  xstep 4
  all_goals clear rd1 ra1 rd2 ra2
  rotate_left 1
  ·
    have hb : BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : y.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
    have hb2 : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        y.x.img.us.length := by lia
    obtain ⟨rd4, ra4⟩ := hU.tag (BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)) hb2
    obtain ⟨rd3, ra3⟩ := hU.unit (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)) 4 1 rfl hb1
    xrun hk
    all_goals clear rd3 ra3 rd4 ra4 hU
    ·
      have hb' : BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.sl f' (nn + 2))
      · refine ⟨hEnt, ⟨hsp, hdi0, hdx0, hsaved, by first | rfl | exact hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_,
          ⟨f'', a'', hvf'⟩, by lia⟩
        · first | exact r12_add (j := 2) hr12 | (rw [hr12]; exact r12_add (j := 2) rfl)
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf'] <;> rfl
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      · simp only [Mem00]
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14', ← h15']
        xsep hm
      all_goals first | lia | decide | skip
    ·
      have hb' : (BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.sd (nn + 2) f')
      · refine ⟨hEnt, ⟨hsp, hdi0, hdx0, hsaved, by first | rfl | exact hdf, Kept.intro⟩, hf'v, ?_, ?_, ?_, hlf'⟩
        · first | exact r12_add (j := 2) hr12 | (rw [hr12]; exact r12_add (j := 2) rfl)
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna] <;> rfl
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
            ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      · simp only [Mem00]
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14', ← h15']
        xsep hm
      all_goals first | lia | decide | skip
  ·
    xrun hk
    have hb : (BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    xcut (.sd (nn + 1) f)
    · refine ⟨hEnt, ⟨hsp, hdi0, hdx0, hsaved, by first | rfl | exact hdf, Kept.intro⟩, hfv, ?_, ?_, ?_, hlf⟩
      · first | exact r12_add (j := 1) hr12 | (rw [hr12]; exact r12_add (j := 1) rfl)
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna] <;> rfl
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · simp only [Mem00]
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14', ← h15']
      xsep hm
    all_goals first | lia | decide | skip

set_option maxHeartbeats 8000000 in
/-- **The region of the entry** `whnf_core_ua`: the stack test (a give-up below the limit word), the frame of
`whnf_core` (four pushes, 88 bytes, `rbp` its base, `d` at 0, cheap `false` at 8), `rbx = rdx = e`, `r12 = 0`, the tag
test of `e`: on to the walk's loop head (an application) or its end (any other node). -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K nua n y R ra t).Region ((uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) .entry := by
  have hk := codeH_at hk
  xenter hk
  obtain ⟨hsp, hdi, hdx, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨e14, e15⟩ : s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 := ⟨hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩
  obtain ⟨h14, h15, ⟨hdiN, hdxN, hlive⟩, hrep, hφn, hφt, hslk, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  have h14t : t.regs.r14.toBitVec = y.S := by rw [← e14]; exact h14
  have h15t : t.regs.r15.toBitVec = y.B := by rw [← e15]; exact h15
  have hdiT : t.regs.rdi.toBitVec.toNat = y.a.i := by rw [← hdi]; exact hdiN
  have hdxT : t.regs.rdx.toBitVec.toNat = y.a.d := by rw [← hdx]; exact hdxN
  have halT : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hsp]; exact hal
  have hareaT : StackArea y.lo t.regs.rsp.toBitVec := by rw [← hsp]; exact harea
  have hargsT : (uaC (KView.withEnv W) K nua n).args y t :=
    ⟨h14t, h15t, ⟨hdiT, hdxT, hlive⟩, hrep, hφn, hφt, hslk, by rw [← hsp]; exact hneed⟩
  have haccT : (uaC (KView.withEnv W) K nua n).acc y t := ⟨hka, trivial, hareaT⟩
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, -, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hB : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15t]; exact hka.1.2.1
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [h14t]; exact hka.1.1
  have hdxv : t.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [hdxT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hdxT]; exact BitVec.isLt _)]
  have hdiz : (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = y.a.i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdiT]; lia
  have hpre_eq : (uaC (KView.withEnv W) K nua n).pre y t.noMem = KCells (KView.withEnv W) y.S y.B y.x ∗
      KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) := rfl
  rw [hpre_eq]
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [hsp, ← h14t, ← h15t]
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with
      regs := { s.regs with
        rsp := t.regs.rsp, rdi := t.regs.rdi, rdx := t.regs.rdx, rbx := t.regs.rbx, rbp := t.regs.rbp,
        r12 := t.regs.r12, r13 := t.regs.r13, r14 := t.regs.r14, r15 := t.regs.r15 } }
    (by rw [← hsp, ← hdi, ← hdx, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← e14, ← e15]) ?_
  xstep 3
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩,
      ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)⟩
  rename_i hg
  have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hEnt : Ent W K nua n y t := ⟨halT, hargsT, haccT, hlim⟩
  xrun hk
  ·
    have hb : (BitVec.setWidth 8
        (y.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat 0#32) == 5#8) =
        false := by assumption
    rw [hdiz] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    xcut (.sd 0 y.a.i)
    · exact ⟨hEnt, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by first | rfl | exact hdf, Kept.intro⟩, hdiz,
        by first | trivial | rfl,
        ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna, hlive⟩
    · simp only [Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14t, ← h15t]
      xsep hm
  ·
    have hb : BitVec.setWidth 8
        (y.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdiz] at hb
    obtain ⟨f, a, hfa⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    subst hfa
    xcut (.sl y.a.i 0)
    · exact ⟨hEnt, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by first | rfl | exact hdf, Kept.intro⟩, hdiz,
        by first | trivial | rfl,
        rfl, rfl, ⟨f, a, hv⟩, by lia⟩
    · simp only [Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14t, ← h15t]
      xsep hm
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h32 _) (by decide)

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

omit [XHost] in
/-- A live `const n us` node at the arena's units: its name a NAME node, its level list a level-list node, both
below `2^32`, the two units at `h + 2`, `h + 3` read as one 64-bit word `n | us`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.viewE_const {st : Store} {img : StoreImg2}
    (hok : StoreImgOK2 st img) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

/-- As `UnfoldDef.wpS_rax_rdx`, for `rax` and `r10`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.wpS_rax_r10 {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.r10.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, r10 := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, r10 := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

set_option maxHeartbeats 40000000 in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.r_sd {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (kk hd : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (.sd kk hd) := by
  have hk := ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.codeH_at hk
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hdi0, hdx0, hsaved, hdf, hkept⟩, hr8, hr9, hnum, hfn, hviewhd⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨h14t, h15t, ⟨hdiT, hdxT, hlive⟩, hrep, hφn, hφt, hslk, -⟩, ⟨hacc0, -, harea⟩, hlimt⟩ := hE
  have hacc := hacc0
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hWr : WrOK t.regs.r14.toBitVec 4096 := by rw [h14t]; exact hsA.state
  have hok := hrep.1
  obtain ⟨vhd, hvhd⟩ := Option.isSome_iff_exists.mp hviewhd
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hup := Node.units_pos (Node.e vhd)
  have hB : RdOK t.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15t]; exact hsA.2.1
  have hr8' : s.regs.r8.toBitVec.toNat < y.x.img.us.length := by lia
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have hslack8 : y.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 := ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by lia)
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hdxv : t.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq
    rw [hdxT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hdxT]; exact BitVec.isLt _)]
  have hdiz : (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = y.a.i :=
    zext32 hdiT (hlive.lt32 hok.wf)
  have hr8z : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = hd := zext32 hr8 hw32
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← h14t, ← h15t]
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_subst
    { s with
      regs := { s.regs with
        rsp := t.regs.rsp, rdi := t.regs.rdi, rdx := t.regs.rdx, rbx := t.regs.rbx, rbp := t.regs.rbp,
        r12 := t.regs.r12, r13 := t.regs.r13, r14 := t.regs.r14, r15 := t.regs.r15 } }
    (by rw [← hsp, ← hdi0, ← hdx0, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← hsaved.2.2.2.2.1,
      ← hsaved.2.2.2.2.2]) ?_
  rw [ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := t.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.tag s.regs.r8.toBitVec (by lia)
  xstep 3
  all_goals clear rd1 ra1 hU
  ·
    rename_i hne
    have hnc : ∀ nm us, vhd ≠ .const nm us := by
      intro nm us hc
      subst hc
      have h4 := tag32u y.x.img.us s.regs.r8.toBitVec.toNat
      rw [hr8, htag] at h4
      have h4' : BitVec.setWidth 8 (y.x.img.us.getD hd 0#32) = 4#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h4
        have hlt := (BitVec.setWidth 8 (y.x.img.us.getD hd 0#32)).isLt
        rw [BitVec.toNat_ofNat]
        simp only [tagOf] at h4
        lia
      rw [hr8, h4'] at hne
      exact absurd hne (by decide)
    have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) :=
      ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_notconst hfn hvhd hnc
    xcut (.none0)
    · exact ⟨hEnt, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by first | rfl | exact hdf, Kept.intro⟩, hnone⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
      xsep hm
  ·
    rename_i ht4
    have hte : tagOf (Node.e vhd) = 4 := by
      have h4 := tag32u y.x.img.us s.regs.r8.toBitVec.toNat
      rw [hr8, htag] at h4
      rw [hr8] at ht4
      rw [← h4, ht4]; rfl
    obtain ⟨nm, lsu, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R5Aux.const_of_tag hte
    obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.viewE_const hok hvhd
    have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
    have hd3 : hd + 3 < y.x.img.us.length := by lia
    have hnmv : y.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm := by
      have h1 := ConLecheX86.Prove.Store.u64At_low y.x.img.us (hd + 2)
      rw [hpk] at h1
      apply BitVec.eq_of_toNat_eq
      rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
      simp only [pack, BitVec.toNat_ofNat]
      lia
    have hrcx1 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hr8, hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
    obtain ⟨vN, hvN⟩ := hnd
    have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
    have hr82 : s.regs.r8.toBitVec.toNat + 2 < y.x.img.us.length := by lia
    have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrcx1]; lia
    have henv : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.rep
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := t.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hB (fun hU => ?_)
    obtain ⟨rd2, ra2⟩ := hU.unit (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 2) 0#32)) 16 4 rfl hb4
    obtain ⟨rd1, ra1⟩ := hU.unit s.regs.r8.toBitVec 8 2 rfl hr82
    xstep 4
    all_goals clear rd1 ra1 rd2 ra2 hU
    ·
      xrun hk
      refine wpS_callEnvFind W (by xtgt) hEF y y.x y.σ y.φ emp nm ?_ h14t h15t ?_ ⟨vN, hvN⟩ hrep
        (by have hft : fuelTop = 4611686018427387904 := rfl; lia) hacc0 ?_ ?_ ?_ (by first | rfl | exact hdf) ?_ ?_
        (F := (∃∗ l : ConLecheX86.Prove.F7.WhnfCore.Loc, ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l []) ∗ R)
      · have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 :=
            (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 16) (c := 104) rfl).symm
        have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 :=
            (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 8) (c := 112) rfl).symm
        rw [e104, e112, ConLecheX86.Prove.F7.WhnfCore.EntryAux.locs_eq]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Entails.sepExists_elim (fun l => ?_)
        simp only [KAt, sepExists_sepConj_left, sepExists_sepConj_right]
        refine Entails.sepExists_right l ?_
        simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved, ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, KCells, KnotWords, LimitCell, FuelCell, TowerCell,
          StoreCells2, sepConj_emp, Bool.toNat_false]
        rw [hfbt, ← h14t, ← h15t, ← hdxv]
        xent
      · first | exact hrcx1 | exact zext32 hrcx1 hn32
      · show StackArea y.lo (t.regs.rsp.toBitVec - 120#64 - 8#64)
        have h := harea.below (n := 128) hslack8
        rw [show t.regs.rsp.toBitVec - 120#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact h
      · show y.lo.toNat + 8 ≤ (t.regs.rsp.toBitVec - 120#64).toNat
        rw [← hfbt, hfbN]; lia
      · show (t.regs.rsp.toBitVec - 120#64).toNat % 16 = 0
        rw [← hfbt, hfbN]; lia
      · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112
        simp only [KAt, sepExists_sepConj_left, sepExists_sepConj_right]
        refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.wpS_ex (fun l => ?_)
        cases hfv : y.fe.findV y.σ.store nm with
        | none =>
          simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
          obtain ⟨hrax0, hrdx0⟩ := hans
          have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) :=
            ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_nodefn hfn hvhd (by intro cv a b hc; rw [hfv] at hc; cases hc)
          refine wpS_rax_rdx hrax0 hrdx0 ?_
          xrun hk
          xcut (.none y.σ y.x φ2)
          · exact ⟨hEnt, ⟨by rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt], by rw [hfbt], rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hnone,
              ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφ2⟩, hacc0⟩
          · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
            refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
            rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
            xsep hm
          all_goals first | lia | skip
        | some c =>
          have o8 : t.regs.rsp.toBitVec - 120#64 + 8#64 = t.regs.rsp.toBitVec - 112#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 8) (c := 112) rfl
          have o16 : t.regs.rsp.toBitVec - 120#64 + 16#64 = t.regs.rsp.toBitVec - 104#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 16) (c := 104) rfl
          have o24 : t.regs.rsp.toBitVec - 120#64 + 24#64 = t.regs.rsp.toBitVec - 96#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 24) (c := 96) rfl
          have o32 : t.regs.rsp.toBitVec - 120#64 + 32#64 = t.regs.rsp.toBitVec - 88#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 32) (c := 88) rfl
          have o40 : t.regs.rsp.toBitVec - 120#64 + 40#64 = t.regs.rsp.toBitVec - 80#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 40) (c := 80) rfl
          have o48 : t.regs.rsp.toBitVec - 120#64 + 48#64 = t.regs.rsp.toBitVec - 72#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 48) (c := 72) rfl
          have o56 : t.regs.rsp.toBitVec - 120#64 + 56#64 = t.regs.rsp.toBitVec - 64#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 56) (c := 64) rfl
          have o64 : t.regs.rsp.toBitVec - 120#64 + 64#64 = t.regs.rsp.toBitVec - 56#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 64) (c := 56) rfl
          have o72 : t.regs.rsp.toBitVec - 120#64 + 72#64 = t.regs.rsp.toBitVec - 48#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 72) (c := 48) rfl
          have o80 : t.regs.rsp.toBitVec - 120#64 + 80#64 = t.regs.rsp.toBitVec - 40#64 :=
            ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 80) (c := 40) rfl
          simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans
          xstep 2
          ·
            rename_i h0
            exact absurd h0 (by first | exact hne0 | simpa using hne0)
          obtain ⟨base, ws, lim, o, ob, Rest, hraxv, hob, hbasev, hcr, hlim, hb64, hrd, hcells⟩ :=
            ConLecheX86.Hand.Prove.F7.ProjLazy.UW.crec_split2 y.S henv hacc0.2.2.1 hans
          have ho6 : o + 6 ≤ lim := hcr.1
          have hows : o + 6 ≤ ws.length := by lia
          have hidx0 : (ob * 8#64).toNat / 8 = o := by
            rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
          have hidxo : (ob * 8#64).toNat / 8 < ws.length := by rw [hidx0]; lia
          refine ConLecheX86.F2.Prove.F7.UnfoldDef.wpS_rax_rdx hraxv hbasev ?_
          simp only [KAt, ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.LocCells,
            ConLecheX86.Prove.F7.WhnfCore.PendAt, sepConj_emp, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
          rw [hcells, ← h14t, ← h15t, hfbt]
          xstep 2
          ·
            rename_i hkne
            have hck : ConLecheX86.Prove.Env.ckOf c ≠ 2 := ConLecheX86.F2.Prove.F7.UnfoldDef.ck_ne hob (by lia) hcr hkne (by decide)
            have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) := by
              refine ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_nodefn hfn hvhd ?_
              intro cv a b hc
              rw [hfv] at hc
              have hcd : c = .defnInfo cv a b := by injection hc
              exact absurd (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, hcd⟩) hck
            xcut (.none y.σ y.x φ2)
            · exact ⟨hEnt, ⟨by rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt], by rw [hfbt], rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hnone,
                ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφ2⟩, hacc0⟩
            · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
              refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
              simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.LocCells,
            ConLecheX86.Prove.F7.WhnfCore.PendAt, sepConj_emp, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
              rw [hcells, ← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
              simp only [o8, o16, o24, o32, o40, o48, o56, o64, o72, o80]
              xsep hm
            all_goals first | lia | skip
          ·
            rename_i hk2
            have hck : ConLecheX86.Prove.Env.ckOf c = 2 := ConLecheX86.F2.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by lia) hcr hk2 (by decide)
            obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
            have hplist : ConLecheX86.Prove.Env.ListAt ws lim (Prove.Store.fld (ws.getD (o + 1) 0) 32 32) cv.lps := hcr.2.2.1
            have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := by
              rw [hob]; exact ConLecheX86.F2.Prove.F7.UnfoldDef.hi32_fld _
            have hple := hplist.1
            have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < ws.length := by
              rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _)]
              exact ConLecheX86.F2.Prove.F7.UnfoldDef.lt_of_listAt hple hlim
            have hidxc1 : (ob * 8#64 + 12#64).toNat / 8 = o + 1 := ConLecheX86.F2.Prove.F7.UnfoldDef.idx12 hob (by lia)
            have hidxc1b : (ob * 8#64 + 12#64).toNat / 8 < ws.length := by rw [hidxc1]; lia
            have hXlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat < 2 ^ 32 := by
              rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
            have hrdl : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) 4 := by
              refine hrd.within ?_
              rw [show base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 - base
                = BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
              lia
            have hN3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3 < y.x.img.us.length := by rw [hr8z]; exact hd3
            have hcxu : (BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3) 0#32)).toNat = lsu := by
              rw [hr8z]
              exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.zext_unit (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.unit_hi_pack hpk hn32 hus32)
            obtain ⟨hlw, hlsN, hlu4⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len2 hok hlus
            have hlsb : (BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3) 0#32)).toNat + 8 / 4 + 1 <
                y.x.img.us.length := by
              rw [hcxu]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.lsb_of hlsN hlu4
            have hlusb : lus.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.UnfoldDef.lt64_of_lt33 (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len_lt2 hok hlus)
            have hlpsb : cv.lps.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.UnfoldDef.lps_lt hple hlim hb64
            have hlpsv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (BitVec.toNat
                (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64)
                  / 8) 0#64))).toNat = cv.lps.length := by
              rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _), ConLecheX86.F2.Prove.F7.UnfoldDef.lo32_fld]
              exact hplist.2.1
            have harena : u64At y.x.img.us ((BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3) 0#32)).toNat + 2) =
                BitVec.ofNat 64 lus.length := by
              rw [hcxu]; exact hlw
            have hlsl : y.σ.store.lsLen? lsu = some lus.length := by
              simp only [Store.lsLen?, hlus, Option.map_some]
            have hI32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat < 2 ^ 32 := by rw [hr8z]; exact hw32
            have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3) 0#32)).toNat <
                2 ^ 32 := by rw [hcxu]; exact hus32
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
              (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec))
                (vs := y.x.img.us) (c := 12)
                rfl rfl rfl (by decide) (by xent) hN3)
              (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.unit_acc hB hI32 hN3 (by decide) (by decide)))) WrM.reg32 ?_
            xnorm
            refine ConLecheX86.F2.Store.Given.wpS_rec0 .W32 (base) (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))) (ws) (v := BitVec.setWidth 32 (ws.getD (BitVec.toNat (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) / 8) 0#64)) (by xent) hrd hb64 (by have h := hidxp; rwa [ConLecheX86.Prove.F5.Spine.idx0 rfl hXlt] at h) (by rw [ConLecheX86.Prove.F5.Spine.idx0 rfl hXlt]) (fun rd2 ra2 => ?_)
            refine ConLecheX86.F2.Store.Given.wpS_recHi (base) (ob) (ws) 12 1 (by xent) hrd hb64 rfl (by rw [hob]; lia) rfl (fun rd1 ra1 => ?_)
            xstep 2
            clear rd1 ra1 rd2 ra2
            refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
              (MemRd.of_words32_ix_u64U (a := t.regs.r15.toBitVec)
                (idx := BitVec.setWidth 64 (y.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat + 3) 0#32))
                (us := y.x.img.us) (c := 8) rfl rfl rfl (by decide) (by xent) hlsb)
              (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.units_acc hB hU32 hlsb (by decide) (by decide))) (OpRdM.of_rm RdM.reg64) ?_
            xstep 1
            ·
              rename_i hcmp
              have hne : lus.length ≠ cv.lps.length := ConLecheX86.F2.Prove.F7.UnfoldDef.len_ne harena hlpsv hlusb hlpsb hcmp
              have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) :=
                ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_lps hfn hvhd hfv hlsl hne
              xcut (.none y.σ y.x φ2)
              · exact ⟨hEnt, ⟨by rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt], by rw [hfbt], rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hnone,
                  ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφ2⟩, hacc0⟩
              · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
                refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
                simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.LocCells,
            ConLecheX86.Prove.F7.WhnfCore.PendAt, sepConj_emp, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
                rw [hcells, ← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
                simp only [o8, o16, o24, o32, o40, o48, o56, o64, o72, o80]
                xsep hm
              all_goals first | lia | skip
            ·
              rename_i heqc
              have hl : y.σ.store.lsLen? lsu = some cv.lps.length := by
                rw [hlsl, ConLecheX86.F2.Prove.F7.UnfoldDef.len_eq harena hlpsv hlusb hlpsb (by first | exact heqc | exact beq_iff_eq.mpr heqc)]
              xrun hk
              xcut (.fr kk hd nm lsu cv av bv φ2)
              · exact ⟨hEnt, ⟨by rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt], by rw [hfbt], rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hdiz, hr8z,
                  hr9, hnum, hfn, hvhd, hfv, hl, hφ2⟩
              · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
                refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
                simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.LocCells,
            ConLecheX86.Prove.F7.WhnfCore.PendAt, sepConj_emp, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
                rw [hcells, ← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]
                simp only [o8, o16, o24, o32, o40, o48, o56, o64, o72, o80]
                xsep hm
              all_goals first | lia | skip
      · intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg rfl rfl Kept.intro,
          ConLecheX86.Prove.F7.WhnfCore.R5Aux.end_any hm' (by xent)⟩))
    ·
      rename_i hnz
      have hrdEb : RdOK (t.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within (RdOK.of_wr hWr) ?_
        rw [X86WP.bv_add_sub_cancel_left]
        simp only [BitVec.toNat_ofNat]
        lia
      rw [hrcx1] at hnz
      obtain ⟨c, hfv, hcr0⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt henv hvN rfl hnz
      rw [h14t, h15t]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
      simp only [EnvCells]
      rw [← h14t, ← h15t]
      xstep 2
      have hans : ConLecheX86.Prove.Env.CRecAt y.x.env c (y.x.env.eb + BitVec.setWidth 64
          (y.x.img.us.getD ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32) * 8#64)
          y.x.env.eb := by rw [hrcx1]; exact hcr0
      refine wpS_conseq (M' := SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
          (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 120) 120 ∗
            memRegion y.lo ((t.regs.rsp.toBitVec - 120#64).toNat - y.lo.toNat))) ∗ R))
        (fun _ hm => SepProp.Satisfies.mono ?_ hm) ?_
      · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
        simp only [EnvCells]
        rw [← h14t, ← h15t]
        xent
      obtain ⟨base, ws, lim, o, ob, Rest, hraxv, hob, hbasev, hcr, hlim, hb64, hrd, hcells⟩ :=
        ConLecheX86.Hand.Prove.F7.ProjLazy.UW.crec_split2 y.S henv hacc0.2.2.1 hans
      have ho6 : o + 6 ≤ lim := hcr.1
      have hows : o + 6 ≤ ws.length := by lia
      have hidx0 : (ob * 8#64).toNat / 8 = o := by
        rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
      have hidxo : (ob * 8#64).toNat / 8 < ws.length := by rw [hidx0]; lia
      refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.wpS_rax_r10 hraxv hbasev ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl, hcells, ← h14t, ← h15t]
      xstep 2
      ·
        rename_i hkne
        have hck : ConLecheX86.Prove.Env.ckOf c ≠ 2 := ConLecheX86.F2.Prove.F7.UnfoldDef.ck_ne hob (by lia) hcr hkne (by decide)
        have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) := by
          refine ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_nodefn hfn hvhd ?_
          intro cv a b hc
          rw [hfv] at hc
          have hcd : c = .defnInfo cv a b := by injection hc
          exact absurd (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, hcd⟩) hck
        xcut (.none0)
        · exact ⟨hEnt, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by first | rfl | exact hdf, Kept.intro⟩, hnone⟩
        · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
          rw [hcells, ← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
          xsep hm
      ·
        rename_i hk2
        have hck : ConLecheX86.Prove.Env.ckOf c = 2 := ConLecheX86.F2.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by lia) hcr hk2 (by decide)
        obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
        have hplist : ConLecheX86.Prove.Env.ListAt ws lim (Prove.Store.fld (ws.getD (o + 1) 0) 32 32) cv.lps := hcr.2.2.1
        have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32
            (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := by
          rw [hob]; exact ConLecheX86.F2.Prove.F7.UnfoldDef.hi32_fld _
        have hple := hplist.1
        have hidxp : (BitVec.setWidth 64 (BitVec.setWidth 32
            (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64).toNat / 8 < ws.length := by
          rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _)]
          exact ConLecheX86.F2.Prove.F7.UnfoldDef.lt_of_listAt hple hlim
        have hidxc1 : (ob * 8#64 + 12#64).toNat / 8 = o + 1 := ConLecheX86.F2.Prove.F7.UnfoldDef.idx12 hob (by lia)
        have hidxc1b : (ob * 8#64 + 12#64).toNat / 8 < ws.length := by rw [hidxc1]; lia
        have hXlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat < 2 ^ 32 := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia
        have hrdl : RdOK (base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) 4 := by
          refine hrd.within ?_
          rw [show base + BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 - base
            = BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at hidxp ⊢
          lia
        have hN3 : (s.regs.r8.toBitVec).toNat + 3 < y.x.img.us.length := by rw [hr8]; exact hd3
        have hcxu : (BitVec.setWidth 64 (y.x.img.us.getD ((s.regs.r8.toBitVec).toNat + 3) 0#32)).toNat = lsu := by
          rw [hr8]
          exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.zext_unit (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.unit_hi_pack hpk hn32 hus32)
        obtain ⟨hlw, hlsN, hlu4⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len2 hok hlus
        have hlsb : (BitVec.setWidth 64 (y.x.img.us.getD ((s.regs.r8.toBitVec).toNat + 3) 0#32)).toNat + 8 / 4 + 1 <
            y.x.img.us.length := by
          rw [hcxu]; exact ConLecheX86.Hand.Prove.F7.ProjLazy.UW.lsb_of hlsN hlu4
        have hlusb : lus.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.UnfoldDef.lt64_of_lt33 (ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewLs_len_lt2 hok hlus)
        have hlpsb : cv.lps.length < 2 ^ 64 := ConLecheX86.F2.Prove.F7.UnfoldDef.lps_lt hple hlim hb64
        have hlpsv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (BitVec.toNat
            (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64)
              / 8) 0#64))).toNat = cv.lps.length := by
          rw [ConLecheX86.Prove.F5.Spine.idx0 hpv (ConLecheX86.F2.Prove.F7.UnfoldDef.fld_lt32 _ _), ConLecheX86.F2.Prove.F7.UnfoldDef.lo32_fld]
          exact hplist.2.1
        have harena : u64At y.x.img.us ((BitVec.setWidth 64 (y.x.img.us.getD ((s.regs.r8.toBitVec).toNat + 3) 0#32)).toNat + 2) =
            BitVec.ofNat 64 lus.length := by
          rw [hcxu]; exact hlw
        have hlsl : y.σ.store.lsLen? lsu = some lus.length := by
          simp only [Store.lsLen?, hlus, Option.map_some]
        have hI32 : s.regs.r8.toBitVec.toNat < 2 ^ 32 := by rw [hr8]; exact hw32
        have hU32 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 3) 0#32)).toNat <
            2 ^ 32 := by rw [hcxu]; exact hus32
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
          (MemRd.of_words32_ix (a := t.regs.r15.toBitVec) (idx := s.regs.r8.toBitVec) (vs := y.x.img.us) (c := 12)
            rfl rfl rfl (by decide) (by xent) hN3)
          (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.unit_acc hB hI32 hN3 (by decide) (by decide)))) WrM.reg32 ?_
        xnorm
        refine ConLecheX86.F2.Store.Given.wpS_rec0 .W32 (base) (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32))) (ws) (v := BitVec.setWidth 32 (ws.getD (BitVec.toNat (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 1) 0#64 >>> 32)) * 8#64) / 8) 0#64)) (by xent) hrd hb64 (by have h := hidxp; rwa [ConLecheX86.Prove.F5.Spine.idx0 rfl hXlt] at h) (by rw [ConLecheX86.Prove.F5.Spine.idx0 rfl hXlt]) (fun rd2 ra2 => ?_)
        refine ConLecheX86.F2.Store.Given.wpS_recHi (base) (ob) (ws) 12 1 (by xent) hrd hb64 rfl (by rw [hob]; lia) rfl (fun rd1 ra1 => ?_)
        xstep 2
        clear rd1 ra1 rd2 ra2
        refine wpS_cmp (RdM.mem AddrEq.base_idx_disp
          (MemRd.of_words32_ix_u64U (a := t.regs.r15.toBitVec)
            (idx := BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 3) 0#32))
            (us := y.x.img.us) (c := 8) rfl rfl rfl (by decide) (by xent) hlsb)
          (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.units_acc hB hU32 hlsb (by decide) (by decide))) (OpRdM.of_rm RdM.reg64) ?_
        xstep 1
        ·
          rename_i hcmp
          have hne : lus.length ≠ cv.lps.length := ConLecheX86.F2.Prove.F7.UnfoldDef.len_ne harena hlpsv hlusb hlpsb hcmp
          have hnone : ConLecheX86.Model.M3c.unfoldFusedHF2 y.fe y.a.i y.σ = .ok (none, y.σ) :=
            ConLecheX86.F2.Prove.F7.UnfoldWhnf.uf_lps hfn hvhd hfv hlsl hne
          xcut (.none0)
          · exact ⟨hEnt, ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by first | rfl | exact hdf, Kept.intro⟩, hnone⟩
          · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem00, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
            rw [hcells, ← h14t, ← h15t, ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
            xsep hm
        ·
          rename_i heqc
          have hl : y.σ.store.lsLen? lsu = some cv.lps.length := by
            rw [hlsl, ConLecheX86.F2.Prove.F7.UnfoldDef.len_eq harena hlpsv hlusb hlpsb (by first | exact heqc | exact beq_iff_eq.mpr heqc)]
          xrun hk
          xcut (.fr kk hd nm lsu cv av bv y.φ)
          · refine ⟨hEnt, ⟨?_, ?_, rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hdiz, hr8z, hr9, hnum, hfn, hvhd, hfv, hl,
              Nat.le_refl _⟩
            all_goals first | (rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]) | (rw [hfbt]) | rfl
          · skip
            have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 :=
              (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 16) (c := 104) rfl).symm
            have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 :=
              (ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.fb_off _ (a := 8) (c := 112) rfl).symm
            rw [e104, e112, ConLecheX86.Prove.F7.WhnfCore.EntryAux.locs_eq] at hm
            simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
            obtain ⟨l, hl'⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
            simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
            refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
            refine SepProp.Satisfies.mono ?_ hl'
            simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved, ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, KCells, KnotWords, LimitCell, FuelCell, TowerCell,
              StoreCells2, sepConj_emp, Bool.toNat_false]
            rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
            rw [hcells, hfbt, ← h14t, ← h15t, ← hdxv]
            xent
          all_goals first | lia | skip

end ConLecheX86.F2.Prove.F7.UnfoldDef
