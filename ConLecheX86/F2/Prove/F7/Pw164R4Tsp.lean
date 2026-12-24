import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Pw164R4
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164
open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

set_option maxHeartbeats 4000000

/-- **`prop_pw__tsp`**: `rsi := rdi`, `r11 := 0`, then the tag of the type; `7` (∀) goes into the ∀ walk,
anything else to the dispatch. -/
theorem r_tsp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : Handle) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.tsp T md φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hlive, hout, hinv⟩ := hpre
  have hhot' := hhot
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot'
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have hh32 : T < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : T + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hsiT : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = T := zext32 hdi hh32
  have hgoal : Goal (KView.withEnv W) x = (typeSortPWGoLH x.fe T T 0 >>= HK md) x.σ := by
    rw [hinv, typeSortPWLH_eq]
  simp only [Handle] at hdi hh32
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hne : (BitVec.setWidth 8
        (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 7#8) = false := by assumption
    rw [hdi] at hne
    have hte := tag_ne_b hrep.1.arena hv hne
    xcut (.tspNpi T T 0 v md φc)
    · refine ⟨hhot, hdi, hsiT, by rfl, hv, ?_, hout, hgoal, hlive⟩
      rintro ty b rfl
      exact hte (by simp [tagOf])
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 8
        (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8 := by assumption
    rw [hdi] at heq
    have hte := tag_of_b hrep.1.arena hv (by decide) heq
    obtain ⟨ty, b, rfl⟩ := (p4_tag_pi_iff v).mp hte
    xcut (.tspPi T T 0 md φc)
    · exact ⟨hhot, hdi, hsiT, by rfl, by simp only [Handle] at hh32 ⊢; omega, ⟨ty, b, hv⟩, hout, hgoal,
        hlive⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

theorem r_tspPi {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (root h : Handle) (d : Nat) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.tspPi root h d md φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hsi, h11, hdh, ⟨ty, b, hv⟩, hout, hinv, hroot⟩ := hpre
  have hhot' := hhot
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot'
  obtain ⟨htw, hbw, hlty, hlb⟩ := forall_kids2 hrep.1.wf hv
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hh32 : h < 2 ^ 32 := by simp only [Handle] at hdh ⊢; omega
  have hty32 : ty < 2 ^ 32 := by simp only [Handle] at htw hh32 ⊢; omega
  have hb32 : b < 2 ^ 32 := by simp only [Handle] at hbw hh32 ⊢; omega
  have hd32 : d < 2 ^ 32 := by simp only [Handle] at hdh ⊢; omega
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hbspan : b + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvb
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
  have hpk : x.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ x.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 b :=
    hfl
  have hnew : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b :=
    ldU hdi hpk.2 hb32
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hblt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat <
      x.x.img.us.length := by
    simp only [Handle] at hnew hbspan ⊢; omega
  have hblt2 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 <
      x.x.img.us.length := by
    simp only [Handle] at hnew hbspan ⊢; omega
  have hgoal : Goal (KView.withEnv W) x = (typeSortPWGoLH x.fe root b (d + 1) >>= HK md) x.σ :=
    hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr (ConLecheX86.F2.Prove.F7.PropPw.ts_pi hv hbw))
  by_cases hbpi : ∃ ty' b', vb = .forallE ty' b'
  ·
    obtain ⟨ty', b', rfl⟩ := hbpi
    obtain ⟨htw', hbw', hlty', hlb'⟩ := forall_kids2 hrep.1.wf hvb
    obtain ⟨vb', hvb'⟩ := Option.isSome_iff_exists.mp hlb'
    have hb'32 : b' < 2 ^ 32 := by simp only [Handle] at hbw' hb32 ⊢; omega
    have hb'span : b' + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvb'
    obtain ⟨-, hflb, -, -, -⟩ := live_facts2 hrep.1 hvb
    have hpkb : x.x.img.us.getD (b + 1) 0 = BitVec.ofNat 32 ty' ∧
        x.x.img.us.getD (b + 2) 0 = BitVec.ofNat 32 b' := hflb
    have hnew2 : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) 0#32)).toNat = b' :=
      ldU hnew hpkb.2 hb'32
    have hb'lt : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) 0#32)).toNat <
        x.x.img.us.length := by
      simp only [Handle] at hnew2 hb'span ⊢; omega
    have hgoal2 : Goal (KView.withEnv W) x = (typeSortPWGoLH x.fe root b' (d + 1 + 1) >>= HK md) x.σ :=
      hgoal.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr (ConLecheX86.F2.Prove.F7.PropPw.ts_pi hvb hbw'))
    have hd2 : d + 1 + 1 + b' < 2 ^ 32 := by simp only [Handle] at hdh hbw hbw' ⊢; omega
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS', hB']
    xrun hk
    all_goals try (
      have hne : (BitVec.setWidth 8 (x.x.img.us.getD
          (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32) == 7#8)
          = false := by assumption
      rw [hnew] at hne
      exact (tag_ne_b hrep.1.arena hvb hne (by simp [tagOf])).elim)
    ·
      have heq : BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) 0#32)).toNat
          0#32) = 7#8 := by
        assumption
      rw [hnew2] at heq
      have hte := tag_of_b hrep.1.arena hvb' (by decide) heq
      obtain ⟨ty'', b'', rfl⟩ := (p4_tag_pi_iff vb').mp hte
      xcut (.tspPi root b' (d + 1 + 1) md φc)
      · refine ⟨hhot, hnew2, hsi, ?_, hd2, ⟨ty'', b'', hvb'⟩, hout, hgoal2, hroot⟩
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h11]
        omega
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
          emp_sepConj]
        simp only [hS', hB']
        xsep hm
      · simp only [ph]; simp only [Handle] at hbw hbw' ⊢; omega
    ·
      have hne : (BitVec.setWidth 8 (x.x.img.us.getD (BitVec.setWidth 64 (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2) 0#32)).toNat
          0#32) == 7#8) = false := by assumption
      rw [hnew2] at hne
      have hte := tag_ne_b hrep.1.arena hvb' hne
      xcut (.tspNpi root b' (d + 1 + 1) vb' md φc)
      · refine ⟨hhot, hnew2, hsi, ?_, hvb', ?_, hout, hgoal2, hroot⟩
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h11]
          omega
        · rintro ty3 b3 rfl
          exact hte (by simp [tagOf])
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
          emp_sepConj]
        simp only [hS', hB']
        xsep hm
      · simp only [ph]; simp only [Handle] at hbw hbw' ⊢; omega
  ·
    have hd1 : d + 1 + b < 2 ^ 32 := by simp only [Handle] at hdh hbw ⊢; omega
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS', hB']
    xrun hk
    all_goals try (
      have heq : BitVec.setWidth 8 (x.x.img.us.getD
          (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 7#8 := by
        assumption
      rw [hnew] at heq
      exact (hbpi ((p4_tag_pi_iff vb).mp (tag_of_b hrep.1.arena hvb (by decide) heq))).elim)
    have hne : (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32) == 7#8)
        = false := by assumption
    rw [hnew] at hne
    have hte := tag_ne_b hrep.1.arena hvb hne
    xcut (.tspNpi root b (d + 1) vb md φc)
    · refine ⟨hhot, hnew, hsi, ?_, hvb, ?_, hout, hgoal, hroot⟩
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h11]
        omega
      · rintro ty' b' rfl
        exact hte (by simp [tagOf])
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; simp only [Handle] at hbw ⊢; omega

/-- **`prop_pw__tsp_npi`**: the tag after the ∀ walk; `3` (a sort) answers `some never`, `5` (an application)
goes into the spine count, anything else to the type's head. -/
theorem r_tspNpi {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (root h : Handle) (d : Nat) (v : NodeE) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.tspNpi root h d v md φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hsi, h11, hv, hnpi, hout, hinv, hroot⟩ := hpre
  have hhot' := hhot
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot'
  have hh32 : h < 2 ^ 32 := (p4_live hv).lt32 hrep.1.wf
  have hroot32 : root < 2 ^ 32 := hroot.lt32 hrep.1.wf
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hrax : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e v)) := by
    rw [hdi]; exact tag_val hrep.1.arena hv
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 3#32 := by assumption
    obtain ⟨u, rfl⟩ := (p4_tag_sort_iff v).mp (tag_eq_of_al hrax (by decide) heq)
    xcut (.r1 φc)
    · refine ⟨?_, OutOK.key hout⟩
      refine ⟨hhot, hinv.trans ?_⟩
      exact (ConLecheX86.F2.Prove.F7.PropPw.bind_run (ConLecheX86.F2.Prove.F7.PropPw.ts_sort hv)).trans
        (ConLecheX86.F2.Prove.F7.PropPw.HK_never (OutOK.lsView hout))
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have hne3 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 3#32) = false := by assumption
    have hne5 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 5#32) = false := by assumption
    have hna : ∀ f a, v ≠ .app f a := by
      rintro f a rfl
      exact tag_ne_of_al hrax hne5 (by simp [tagOf])
    have hns : ∀ u, v ≠ .sort u := by
      rintro u rfl
      exact tag_ne_of_al hrax hne3 (by simp [tagOf])
    have hfn := ConLecheX86.Prove.F5.Spine.appFnS_other hv hna
    have hnum := ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna 0
    xcut (.htp root h d 0 v md φc)
    · exact ⟨hhot, hdi, hsi, h11, by rfl, by omega, hroot, hv, by first | exact hrax | (rw [p4_sw32_64]; exact hrax), hout,
        hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr
          (ConLecheX86.F2.Prove.F7.PropPw.ts_other hv hnpi hns hfn hnum))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq5 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 5#32 := by assumption
    obtain ⟨f, a, rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff v).mp (tag_eq_of_al hrax (by decide) heq5)
    xcut (.tspApp root h d 0 md φc)
    · refine ⟨hhot, hdi, hsi, h11, by rfl, by simp only [Handle] at hh32 ⊢; omega, ⟨f, a, hv⟩, hout, ?_,
        hroot⟩
      intro hd' m hf' hn'
      exact hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr
        (ConLecheX86.F2.Prove.F7.PropPw.ts_other hv hnpi (fun u => by simp) hf' hn'))
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

/-- **`prop_pw__tsp_app`**: one f-step of the spine (`rdi := appFn`, unit `h + 1`; `r10 := n + 1`); tag `5`
loops, anything else goes to the type's head with the arguments counted. -/
theorem r_tspApp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (root h : Handle) (d n : Nat) (md : Mode) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.tspApp root h d n md φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hsi, h11, h10, hnh, ⟨f, a, hv⟩, hout, hinv, hroot⟩ := hpre
  have hhot' := hhot
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot'
  obtain ⟨hfw, haw, hlf, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hrep.1.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hh32 : h < 2 ^ 32 := by simp only [Handle] at hnh ⊢; omega
  have hf32 : f < 2 ^ 32 := by simp only [Handle] at hfw hh32 ⊢; omega
  have hroot32 : root < 2 ^ 32 := hroot.lt32 hrep.1.wf
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hfspan : f + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvf
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact hacc.1.2.1
  obtain ⟨-, hfl, -, -, -⟩ := live_facts2 hrep.1 hv
  have hpk : x.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ x.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 a :=
    hfl
  have hnew : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
    ldU hdi hpk.1 hf32
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hdlt1 : s.regs.rdi.toBitVec.toNat + 1 < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hflt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
      x.x.img.us.length := by
    simp only [Handle] at hnew hfspan ⊢; omega
  have hfnS := ConLecheX86.Prove.F5.Spine.appFnS_app hv hfw
  have hnumS := ConLecheX86.Prove.F5.Spine.numArgsS_app hv hfw n
  have hr10 : (s.regs.r10.toBitVec + 1#64).toNat = n + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h10]
    have : n < 2 ^ 32 := by simp only [Handle] at hnh ⊢; omega
    omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have heq : BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hnew] at heq
    have hte := tag_of_b hrep.1.arena hvf (by decide) heq
    obtain ⟨f', a', rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff vf).mp hte
    xcut (.tspApp root f d (n + 1) md φc)
    · refine ⟨hhot, hnew, hsi, h11, hr10, by simp only [Handle] at hnh hfw ⊢; omega, ⟨f', a', hvf⟩, hout,
        ?_, hroot⟩
      intro hd' m hf' hn'
      refine hinv hd' m ?_ ?_
      · rw [hfnS]; exact hf'
      · rw [hnumS]; exact hn'
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; simp only [Handle] at hfw ⊢; omega
  ·
    have hne : (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8)
        = false := by assumption
    rw [hnew] at hne
    have hte := tag_ne_b hrep.1.arena hvf hne
    have hna : ∀ f' a', vf ≠ .app f' a' := by
      rintro f' a' rfl
      exact hte (by simp [tagOf])
    xcut (.htp root f d (n + 1) vf md φc)
    · refine ⟨hhot, hnew, hsi, h11, hr10, by simp only [Handle] at hnh ⊢; omega, hroot, hvf, ?_, hout, ?_⟩
      · rw [p4_sw32_64, hnew]
        exact tag_val hrep.1.arena hvf
      · refine hinv f (n + 1) ?_ ?_
        · rw [hfnS]; exact ConLecheX86.Prove.F5.Spine.appFnS_other hvf hna
        · rw [hnumS]; exact ConLecheX86.Prove.F5.Spine.numArgsS_other hvf hna (n + 1)
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

end ConLecheX86.F2.Prove.F7.Pw164
