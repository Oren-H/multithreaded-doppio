import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.UnfoldDefM
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.Hand.Prove.F7.WcFast
import ConLecheX86.F2.Prove.F7.UnfoldWhnfIface2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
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
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts (cuts Mem0 Ent FrR Stp Made HeadK)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaC (uaC)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
/-- `whnf_core_ua`'s blocks, one flat sequence. -/
def codeH : Program := u_entry ++ u_sl_loop ++ u_sl_done ++ u_ef_k ++ u_cv_k ++ u_buf ++ u_wm ++ u_mk ++
  u_kw_miss ++ u_kw_call ++ u_kw_hit ++ u_kw_t2m ++ u_kw_probe ++ u_kw_t2hit ++ u_kw_t2miss ++ u_go ++ u_k0 ++
  u_nl ++ u_tail ++ u_none ++ u_sl_one ++ u_ef0

open ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode in
theorem codeUA_eq : codeUA = codeH := by
  simp only [codeUA, uaPre, uaKw, uaHit, uaT2, uaExits, uaPost, codeH, List.append_assoc]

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
  omega

set_option maxHeartbeats 4000000 in
/-- **The region of the walk's loop head** `whnf_core_ua__sl_loop`: two spine nodes per round, the count in `r12`
counting up; on to the loop head again or to the walk's end `whnf_core_ua__sl_done`. -/
theorem r_sl {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (cur nn : Nat) :
    (cuts W K L nua n y R ra t).Region ((uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (.sl cur nn) := by
  have hk := codeH_at hk
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hbx, hdx, hr12, hnum, hfn, ⟨f, a, hv⟩, hbd⟩ := hpre
  have hE := hEnt
  obtain ⟨-, ⟨h14t, h15t, -, hrep, -⟩, ⟨⟨hsA, -⟩, -, -⟩, -⟩ := hE
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact h14t
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact h15t
  have hok := hrep.1
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15']; exact RdOK.of_wr hsA.2.1
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < y.x.img.us.length := by omega
  have hu1' : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  simp only [Mem0]
  refine wpS_ex (fun l => ?_)
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← h14', ← h15']
  xrun hk
  have hfv : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      y.x.img.us.length := by omega
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : y.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (y.x.img.us.getD
        ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        y.x.img.us.length := by omega
    xrun hk
    ·
      have hb' : BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.sl f' (nn + 2))
      · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, hbx, hf'v, ?_, ?_, ?_,
          ⟨f'', a'', hvf'⟩, by omega⟩
        · first | exact r12_add (j := 2) hr12 | (rw [hr12]; exact r12_add (j := 2) rfl)
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf'] <;> rfl
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      · simp only [Mem0]
        refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14', ← h15']
        xsep hm
      all_goals first | omega | decide | skip
    ·
      have hb' : (BitVec.setWidth 8 (y.x.img.us.getD (BitVec.setWidth 64 (y.x.img.us.getD
          ((BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.sd (nn + 2) f')
      · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, hbx, hf'v, ?_, ?_, ?_, hlf'⟩
        · first | exact r12_add (j := 2) hr12 | (rw [hr12]; exact r12_add (j := 2) rfl)
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna] <;> rfl
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
            ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      · simp only [Mem0]
        refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14', ← h15']
        xsep hm
      all_goals first | omega | decide | skip
  ·
    have hb : (BitVec.setWidth 8 (y.x.img.us.getD
        (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    xcut (.sd (nn + 1) f)
    · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, hbx, hfv, ?_, ?_, ?_, hlf⟩
      · first | exact r12_add (j := 1) hr12 | (rw [hr12]; exact r12_add (j := 1) rfl)
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna] <;> rfl
      · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · simp only [Mem0]
      refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14', ← h15']
      xsep hm
    all_goals first | omega | decide | skip

set_option maxHeartbeats 8000000 in
/-- **The region of the entry** `whnf_core_ua`: the stack test (a give-up below the limit word), the frame of
`whnf_core` (four pushes, 88 bytes, `rbp` its base, `d` at 0, cheap `false` at 8), `rbx = rdx = e`, `r12 = 0`, the tag
test of `e`: on to the walk's loop head (an application) or its end (any other node). -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K L nua n y R ra t).Region ((uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) .entry := by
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
    rw [h15t]; exact RdOK.of_wr hka.1.2.1
  have hSw : WrOK t.regs.r14.toBitVec 4096 := by rw [h14t]; exact hka.1.1
  have hdxv : t.regs.rdx.toBitVec = BitVec.ofNat 64 y.a.d := by
    apply BitVec.eq_of_toNat_eq; rw [hdxT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hdxT]; exact BitVec.isLt _)]
  have hdiz : (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat = y.a.i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdiT]; omega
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
  xstep 2
  xstep
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩,
      ConLecheX86.Prove.F7.Whnf.end_any hm (by xent)⟩
  rename_i hg
  have hlim : y.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simpa [BitVec.ult] using hg
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have hfbN : (ConLecheX86.Prove.F7.WhnfCore.fb t).toNat = t.regs.rsp.toBitVec.toNat - 120 :=
    ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by omega)
  have hfbt : ConLecheX86.Prove.F7.WhnfCore.fb t = t.regs.rsp.toBitVec - 120#64 := rfl
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := hareaT.guard hslack
  have hEnt : Ent W K nua n y t := ⟨halT, hargsT, haccT, hlim⟩
  rw [ConLecheX86.Prove.F7.WhnfCore.EntryAux.area_split120 (r := t.regs.rsp.toBitVec) hslack]
  xrun hk
  ·
    have hb : (BitVec.setWidth 8
        (y.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat 0#32) == 5#8) =
        false := by assumption
    rw [hdiz] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htag hb
    xcut (.sd 0 y.a.i)
    · refine ⟨hEnt, ⟨?_, ?_, rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hdiz, hdiz, trivial,
        ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hna 0, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna, hlive⟩
      all_goals first | (rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]) | (rw [hfbt]) | rfl
    · have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by bv_omega
      have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by bv_omega
      rw [e104, e112, ConLecheX86.Prove.F7.WhnfCore.EntryAux.locs_eq] at hm
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
      obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
      simp only [Mem0]
      refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
      refine SepProp.Satisfies.mono ?_ hl
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved,
        ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, KCells, KnotWords, LimitCell,
        FuelCell, TowerCell, StoreCells2, sepConj_emp, Bool.toNat_false]
      rw [hfbt, ← h14t, ← h15t, ← hdxv]
      xent
  ·
    have hb : BitVec.setWidth 8
        (y.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdiz] at hb
    obtain ⟨f, a, hfa⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htag hb
    subst hfa
    xcut (.sl y.a.i 0)
    · refine ⟨hEnt, ⟨?_, ?_, rfl, rfl, by first | rfl | exact hdf, Kept.intro⟩, hdiz, hdiz, trivial, rfl, rfl,
        ⟨f, a, hv⟩, by omega⟩
      all_goals first | (rw [ConLecheX86.Prove.F7.WhnfCore.pk_nil, hfbt]) | (rw [hfbt]) | rfl
    · have e104 : t.regs.rsp.toBitVec - 104#64 = (t.regs.rsp.toBitVec - 120#64) + 16#64 := by bv_omega
      have e112 : t.regs.rsp.toBitVec - 112#64 = (t.regs.rsp.toBitVec - 120#64) + 8#64 := by bv_omega
      rw [e104, e112, ConLecheX86.Prove.F7.WhnfCore.EntryAux.locs_eq] at hm
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm
      obtain ⟨l, hl⟩ := ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.1 hm
      simp only [Mem0]
      refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
      refine SepProp.Satisfies.mono ?_ hl
      simp only [ConLecheX86.Prove.F7.WhnfCore.Fr, ConLecheX86.Prove.F7.WhnfCore.Saved,
        ConLecheX86.Prove.F7.WhnfCore.PendAt, ConLecheX86.Prove.F7.WhnfCore.pk_nil, KCells, KnotWords, LimitCell,
        FuelCell, TowerCell, StoreCells2, sepConj_emp, Bool.toNat_false]
      rw [hfbt, ← h14t, ← h15t, ← hdxv]
      xent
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

set_option maxHeartbeats 40000000 in
theorem _root_.ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.r_sd {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.WhnfCoreUaCode.codeUA k) (nua n : Nat)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (y : KArgs (KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) (kk hd : Nat) :
    (ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.cuts W K L nua n y R ra t).Region
      ((ConLecheX86.Hand.Prove.F7.WhnfCoreUaC.uaC (KView.withEnv W) K nua n).Outcome 0 y R ra t) (.sd kk hd) := by
  have hk := ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.codeH_at hk
  xenter hk
  obtain ⟨hEnt, ⟨hsp, hbp, h14, h15, hdf, hkept⟩, hbx, hrdx', hr12, hnum, hfn, hviewhd⟩ := hpre
  have hE := hEnt
  obtain ⟨hal, ⟨h14t, h15t, -, hrep, hφn, hφt, hslk, -⟩, ⟨hacc0, -, harea⟩, hlimt⟩ := hE
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact h14t
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact h15t
  have hacc := hacc0
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hsA.state
  have hok := hrep.1
  obtain ⟨vhd, hvhd⟩ := Option.isSome_iff_exists.mp hviewhd
  obtain ⟨htag, hfl, h2h, hend, hw32⟩ := live_facts2 hok hvhd
  have hup := Node.units_pos (Node.e vhd)
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15']; exact RdOK.of_wr hsA.2.1
  have hdi' : s.regs.rdx.toBitVec.toNat < y.x.img.us.length := by omega
  have hslack : y.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; omega
  have hrspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 := by
    rw [hsp, ConLecheX86.Prove.F7.WhnfCore.pk_nil]
    exact ConLecheX86.Prove.F7.WhnfCore.R1Aux.fb_toNat (by omega)
  have hareaC : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 128) (by omega)
    have e : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128 := by
      rw [hsp, ConLecheX86.Prove.F7.WhnfCore.pk_nil]; unfold ConLecheX86.Prove.F7.WhnfCore.fb; bv_omega
    rw [e]; exact h
  have hlo8C : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hrspE : (ConLecheX86.Prove.F7.WhnfCore.pk t []).toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
  refine ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.wpS_ex (fun l => ?_)
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← h14', ← h15', hrspE]
  xrun hk
  ·
    have hne : (BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32) == 4#8) = false := by
      assumption
    have hnc : ∀ nm us, vhd ≠ .const nm us := by
      intro nm us hc
      subst hc
      have h4 := tag32u y.x.img.us s.regs.rdx.toBitVec.toNat
      rw [hrdx', htag] at h4
      have h4' : BitVec.setWidth 8 (y.x.img.us.getD hd 0#32) = 4#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h4
        have hlt := (BitVec.setWidth 8 (y.x.img.us.getD hd 0#32)).isLt
        rw [BitVec.toNat_ofNat]
        simp only [tagOf] at h4
        omega
      rw [hrdx', h4'] at hne
      exact absurd hne (by decide)
    xcut (.none y.σ y.x y.φ)
    · exact ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, ud_notconst hfn hvhd hnc,
        ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, Nat.le_refl _⟩, hacc0⟩
    · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
      refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14', ← h15', hrspE]
      xsep hm
    all_goals first | omega | skip

  ·
    have ht4 : BitVec.setWidth 8 (y.x.img.us.getD s.regs.rdx.toBitVec.toNat 0#32) = 4#8 := by assumption
    have hte : tagOf (Node.e vhd) = 4 := by
      have h4 := tag32u y.x.img.us s.regs.rdx.toBitVec.toNat
      rw [hrdx', htag] at h4
      rw [hrdx'] at ht4
      rw [← h4, ht4]; rfl
    obtain ⟨nm, lsu, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R5Aux.const_of_tag hte
    obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.WhnfCoreUaHead.viewE_const hok hvhd
    have hu4 : (Node.e (NodeE.const nm lsu)).units = 8 := by simp [Node.units, Node.small, Node.words]
    have hd3 : hd + 3 < y.x.img.us.length := by omega
    have hnmv : y.x.img.us.getD (hd + 2) 0#32 = BitVec.ofNat 32 nm := by
      have h1 := ConLecheX86.Prove.Store.u64At_low y.x.img.us (hd + 2)
      rw [hpk] at h1
      apply BitVec.eq_of_toNat_eq
      rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
      simp only [pack, BitVec.toNat_ofNat]
      omega
    have hrdi1 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = nm := by
      rw [hrdx', hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
    obtain ⟨vN, hvN⟩ := hnd
    have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
    have hb4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi1]; omega
    have henv : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.rep
    have hbpE : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = hd := zext32 hrdx' hw32
    rw [h14', h15']
    rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
    simp only [EnvCells]
    rw [← h14', ← h15']
    xrun hk
    ·
      rename_i hnz
      have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within (RdOK.of_wr hWr) ?_
        rw [X86WP.bv_add_sub_cancel_left]
        simp only [BitVec.toNat_ofNat]
        omega
      xrun hk
      rw [hrdi1] at hnz
      obtain ⟨c, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt henv hvN rfl hnz
      xcut (.ek kk hd nm lsu c y.φ)
      · refine ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, Kept.intro⟩, hbx, hbpE, hr12, hnum, hfn, hvhd,
          hfv, ?_, Nat.le_refl _⟩
        simp only [hrdi1]
        exact hcr
      · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
        refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
        simp only [EnvCells]
        rw [← h14', ← h15', hrspE]
        xsep hm
      all_goals first | omega | skip
    ·
      xrun hk
      rw [h14', h15']
      refine wpS_callEnvFind W (by xtgt) hEF y y.x y.σ y.φ emp nm ?_ h14' h15' hrdi1 ⟨vN, hvN⟩ hrep
        (by have hft : fuelTop = 4611686018427387904 := rfl; omega) hacc0 hareaC hlo8C halC
        (by first | rfl | exact hdf) ?_ ?_
        (F := ConLecheX86.Prove.F7.WhnfCore.Fr ra t y.a.d false l [] ∗ R)
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B y.x.env = EnvCells y.S y.x.env from rfl]
        simp only [EnvCells]
        rw [← h14', ← h15']
        xent
      · intro s2 φ2 hφ2 hans hdi2 h92 h102 h112
        cases hfv : y.fe.findV y.σ.store nm with
        | none =>
          simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
          obtain ⟨hrax0, hrdx0⟩ := hans
          refine wpS_rax_rdx hrax0 hrdx0 ?_
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14', ← h15']
          xrun hk
          xcut (.none y.σ y.x φ2)
          · exact ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, hkept⟩,
              ud_nodefn hfn hvhd (by intro cv a b hc; rw [hfv] at hc; cases hc),
              ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, fun _ _ _ => rfl, hφ2⟩, hacc0⟩
          · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
            refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
            simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← h14', ← h15', hrspE]
            xsep hm
          all_goals first | omega | skip
        | some c =>
          simp only [ConLecheX86.Prove.F7.FindAns, hfv] at hans
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero henv hans
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14', ← h15']
          xrun hk
          xcut (.ek kk hd nm lsu c φ2)
          · exact ⟨hEnt, ⟨hsp, hbp, h14, h15, by first | rfl | exact hdf, hkept⟩, hbx, hbpE, hr12, hnum, hfn, hvhd,
              hfv, hans, hφ2⟩
          · simp only [ConLecheX86.Hand.Prove.F7.WhnfCoreUaCuts.Mem0]
            refine ConLecheX86.Prove.F7.WhnfCore.R1Aux.sat_sepExists.2 ⟨l, ?_⟩
            simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← h14', ← h15', hrspE]
            xsep hm
          all_goals first | omega | skip
      · intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h14 h15 hkept,
          ConLecheX86.Prove.F7.WhnfCore.R5Aux.end_any hm' (by xent)⟩))

end ConLecheX86.F2.Prove.F7.UnfoldDef
