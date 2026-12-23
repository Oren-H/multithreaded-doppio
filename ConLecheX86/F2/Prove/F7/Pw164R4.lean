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

/-- **ENV's words**: one word list at `e.eb`, the decoded prefix below `e.et ≤ |ews|`. -/
theorem p4_envWords {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) :
    e.et ≤ e.ews.length ∧ WrOK e.eb (8 * e.ews.length) ∧ e.eb.toNat + 8 * e.ews.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (e.eb ↦₆₄* e.ews) ∗ anyHeap :=
  ⟨hr.et_le, ha.1, hr.eb_geom.2, fun _ => by
    unfold EnvCells
    repeat (first | exact p4_anyHere | exact p4_anyLast | apply p4_anySkip)⟩

/-- **Where a record `env_find` found lies**: in ENV or in the overlay's record area, as one word list `ws`
at `base`. -/
theorem p4_crecAt {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {R base : BitVec 64} (hc : CRecAt e c R base) (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact p4_anyHere | exact p4_anyLast | apply p4_anySkip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, Nat.le_of_lt hr.rb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact p4_anyHere | exact p4_anyLast | apply p4_anySkip)

omit [XHost] in
/-- The count field of a live level-list node (`FieldsOK2`'s `.ls` arm): units `h + 2`, `h + 3`. -/
theorem p4_ls_len {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {vs : List Handle}
    (hv : st.viewLs? h = some vs) : u64At img.us (h + 2) = BitVec.ofNat 64 vs.length := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hv)
  have h2 := (hok.arena.node h ent he).2
  rw [hn] at h2
  exact h2.1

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
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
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
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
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
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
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
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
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

/-- **`prop_pw__htp`** (`headTypePWLH`): the tag dispatch of the type's head. The arm that answers `none`
(the tag is none of `4` `const`, `1` `bvar`, `2` `fvar`), the `fvar` arm (into the cut `prop_pw__peel`), both
`bvar` arms (`i ≥ d` to `prop_pw__ret0`, `i < d` into the cut `prop_pw__bd`), and the `const` arm on both of
its paths: the prefix constant read straight out of ENV, and `prop_pw__htp_slow`, which pushes three words and
calls `env_find`. The fvar, bvar and const arms read the node at unit `h + 3` or above, which lies in the node
only for those (big) kinds: each arm takes its bound from its kind and steps on. -/
theorem r_htp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (root hd : Handle) (d n : Nat) (v : NodeE) (md : Mode) (φc : Nat)
    (hefind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hnd : 256 ≤ nd) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.htp root hd d n v md φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hsi, h11, h10, hn32, hroot, hv, hrax, hout, hinv⟩ := hpre
  have hhot' := hhot
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot'
  have hroot32 : root < 2 ^ 32 := hroot.lt32 hrep.1.wf
  have hhd32 : hd < 2 ^ 32 := (p4_live hv).lt32 hrep.1.wf
  have hspan : hd + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have htypes : ∀ nm c, x.fe.findV x.σ.store nm = some c → LiveE x.σ.store c.cv.type :=
    fun _ _ hf => hrep.2.2.1.types.live hf
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hd64 := s.regs.r11.toBitVec.isLt
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have h4 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 4#32) = false := by assumption
    have h1 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 1#32) = false := by assumption
    have h2 : (BitVec.setWidth 32 s.regs.rax.toBitVec == 2#32) = false := by assumption
    xcut (.r0 φc)
    · refine ⟨?_, OutOK.key hout⟩
      exact ⟨hhot, hinv.trans ((ConLecheX86.F2.Prove.F7.PropPw.bind_run
        (ConLecheX86.F2.Prove.F7.PropPw.ht_other hv
          (fun I us he => tag_ne_of_rax hrax h4 (by simp [he, tagOf]))
          (fun i ty he => tag_ne_of_rax hrax h2 (by simp [he, tagOf]))
          (fun i he => tag_ne_of_rax hrax h1 (by simp [he, tagOf])))).trans
        (ConLecheX86.F2.Prove.F7.PropPw.HK_none md))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have h2 : BitVec.setWidth 32 s.regs.rax.toBitVec = 2#32 := by assumption
    obtain ⟨i, ty, rfl⟩ := (p4_tag_fvar_iff v).mp (tag_eq_of_rax hrax (by decide) h2)
    obtain ⟨htyw, hlty⟩ := p4_fvar_kid hrep.1.wf hv
    have hfits : i < 2 ^ 32 := by
      have hf := p4_fits hrep.1.wf hv
      simpa [Node.fits] using hf
    have hty32 : ty < 2 ^ 32 := hlty.lt32 hrep.1.wf
    obtain ⟨-, hfl, -, hsp6, -⟩ := live_facts2 hrep.1 hv
    have hpk : u64At x.x.img.us (hd + 2) = pack i ty := hfl
    have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by
      simp [Node.units, Node.small, Node.words] at hsp6
      omega
    have hsity : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = ty :=
      ldPkHiU hdi hpk hfits hty32
    have hgoal : Goal (KView.withEnv W) x = (peelPisWH x.fe n ty >>= PK md none) x.σ := by
      refine (hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr
        (ConLecheX86.F2.Prove.F7.PropPw.ht_fvar hv))).trans ?_
      simp only [bind_assoc]
      first | rfl | (unfold ConLecheX86.F2.Prove.F7.PropPw.PK; rfl)
    xrun hk
    xcut (.peel ty n none md φc)
    · exact ⟨hhot, hsity, h10, hn32, hlty, hout, by first | rfl | decide, hgoal⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
        emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, pl]; omega
  ·
    have h4 : BitVec.setWidth 32 s.regs.rax.toBitVec = 4#32 := by assumption
    obtain ⟨I, us, rfl⟩ := (p4_tag_const_iff v).mp (tag_eq_of_rax hrax (by decide) h4)
    obtain ⟨hIlt, huslt, ⟨nv, hnv⟩, husv⟩ := p4_const_kids hrep.1.wf hv
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 husv
    have hI32 : I < 2 ^ 32 := (handle_bounds hrep.1.wf hnv).2
    have hus32 : us < 2 ^ 32 :=
      (handle_bounds hrep.1.wf (ConLecheX86.Link.node?_of_viewLs hvs)).2
    obtain ⟨-, hfl, -, hsp8, -⟩ := live_facts2 hrep.1 hv
    have hpk : u64At x.x.img.us (hd + 2) = pack I us := hfl
    have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by
      simp [Node.units, Node.small, Node.words] at hsp8
      omega
    have hIspan : I + 6 ≤ x.x.img.us.length := by
      have h1 := p4_node_span hrep.1 hnv
      have h2 : 6 ≤ (Node.n nv).units := by
        cases nv <;> simp [Node.units, Node.small, Node.words]
      simp only [Handle] at h1 ⊢
      omega
    have husspan : us + 4 ≤ x.x.img.us.length := by
      have h1 := p4_node_span hrep.1 (ConLecheX86.Link.node?_of_viewLs hvs)
      have h2 : 4 ≤ (Node.ls vs).units := by
        simp [Node.units, Node.small, Node.words]; omega
      simp only [Handle] at h1 ⊢
      omega
    have hcxI : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = I :=
      ldPkLoU hdi hpk hI32 hus32
    have hsius : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = us :=
      ldPkHiU hdi hpk hI32 hus32
    have hwlt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        x.x.img.us.length := by
      rw [hcxI]; simp only [Handle] at hIspan ⊢; omega
    have hnwv : (BitVec.setWidth 64 (x.x.img.us.getD (I + 4) 0#32)).toNat =
        ConLecheX86.F2.Prove.Env.nw x.x.img.us I := by
      rw [ConLecheX86.F2.Prove.Env.TblWord.nw_eqU]
      have hlt := (x.x.img.us.getD (I + 4) 0#32).isLt
      simp only [BitVec.toNat_setWidth]
      omega
    have hnwlt : ConLecheX86.F2.Prove.Env.nw x.x.img.us I < 2 ^ 32 := ConLecheX86.F2.Prove.Env.TblWord.nw_ltU _ _
    have hvslt : vs.length < 2 ^ 32 := by
      have hf := p4_fits_node hrep.1.wf (ConLecheX86.Link.node?_of_viewLs hvs)
      simpa [Node.fits] using hf
    have hlsus : x.σ.store.lsLen? us = some vs.length := by
      show (x.σ.store.viewLs? us).map List.length = some vs.length
      rw [hvs]; rfl
    have hwus : u64At x.x.img.us (us + 2) = BitVec.ofNat 64 vs.length := p4_ls_len hrep.1 hvs
    xrun hk
    ·
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      simp only [EnvCells]
      have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [← hS']; exact RdOK.of_wr hacc.1.1
      have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
        refine RdOK.within hSt ?_
        rw [X86WP.bv_add_sub_cancel_left]
        simp only [BitVec.toNat_ofNat]
        omega
      have hnz0 : (x.x.img.us.getD
          ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32
          == 0#32) = false := by assumption
      rw [hcxI] at hnz0
      simp only [hcxI]
      have hw : ConLecheX86.F2.Prove.Env.nw x.x.img.us I ≠ 0 := by
        intro h0
        rw [ConLecheX86.F2.Prove.Env.TblWord.nw_eqU] at h0
        have h1 : x.x.img.us.getD (I + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
        rw [h1] at hnz0
        exact absurd hnz0 (by decide)
      obtain ⟨ciF2, hfv, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep.2.2.1.rep hnv hw
      obtain ⟨hetle, hwE, hgE, -⟩ := p4_envWords hrep.2.2.1.rep hacc.2.2.1
      have hwE' : WrOK x.x.env.eb (8 * x.x.env.ews.length) := hwE
      have hcrlt : ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 6 ≤ x.x.env.ews.length := by
        have h1 := hcrec.1
        omega
      have hraxp : x.x.env.eb + BitVec.setWidth 64 (x.x.img.us.getD (I + 4) 0#32) * 8#64
          = x.x.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw x.x.img.us I) := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hnwv]
        omega
      have hanf : RdOK (x.x.env.eb + BitVec.setWidth 64 (x.x.img.us.getD (I + 4) 0#32) * 8#64
          + BitVec.ofNat 64 12) 4 :=
        p4_rdokFld hwE' hraxp (by omega) (by omega)
      refine p4_wpSRd (p4_rdFld (j := 1) (b := 4) (c := 12) (w := .W32)
        (by xent) hraxp rfl (by decide) (by omega)) (fun hrc => ?_)
      have hlist : ListAt x.x.env.ews x.x.env.et
          (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32) ciF2.cv.lps :=
        hcrec.2.2.1
      have hlo32 : fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32
          < 2 ^ 32 := by
        unfold _root_.ConLecheX86.Prove.Store.fld
        exact Nat.mod_lt _ (by omega)
      have hlolt : fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32 + 1
          ≤ x.x.env.ews.length := by
        have h1 := hlist.1
        unfold listWords at h1
        omega
      have hoffL : x.x.env.eb + BitVec.setWidth 64 (BitVec.ofNat 32
          (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32)) * 8#64
          = x.x.env.eb + BitVec.ofNat 64
            (8 * fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32) := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have hanL : RdOK (x.x.env.eb + BitVec.setWidth 64 (BitVec.ofNat 32
          (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32)) * 8#64
          + BitVec.ofNat 64 0) 4 :=
        p4_rdokFld hwE' hoffL (by omega) (by omega)
      refine p4_wpSRd (p4_rdFld (j := 0) (b := 0) (c := 0) (w := .W32) (by xent) hoffL rfl
        (by decide) (by omega)) (fun hrl => ?_)
      have hrsiLt : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2 + 1
          < x.x.img.us.length := by
        rw [hsius]; simp only [Handle] at husspan ⊢; omega
      have hidxL : BitVec.toNat (BitVec.setWidth 64 (BitVec.ofNat 32
          (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32)) * 8#64) / 8
          = fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD
          (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32) 0#64))).toNat
          = ciF2.cv.lps.length := by
        have h1 : (x.x.env.ews.getD (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1)
            0#64) 32 32) 0#64).toNat / 1 % 2 ^ 32 = ciF2.cv.lps.length := hlist.2.1
        have h2 := (x.x.env.ews.getD (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1)
          0#64) 32 32) 0#64).isLt
        simp only [BitVec.toNat_setWidth]
        omega
      xrun hk
      ·
        have hne0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (BitVec.toNat
          (BitVec.setWidth 64 (BitVec.ofNat 32
            (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32)) * 8#64) / 8)
            0#64)) == u64At x.x.img.us
              ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2))
            = false := by assumption
        rw [hidxL, hsius, hwus] at hne0
        have hnelen : vs.length ≠ ciF2.cv.lps.length := by
          intro he
          rw [he] at hne0
          revert hne0
          simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not, imp_false, Bool.not_eq_false]
          apply BitVec.eq_of_toNat_eq
          rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        xcut (.r0 φc)
        · refine ⟨?_, OutOK.key hout⟩
          exact ⟨hhot, hinv.trans ((ConLecheX86.F2.Prove.F7.PropPw.bind_run
            (ConLecheX86.F2.Prove.F7.PropPw.ht_const_len hv hfv hlsus hnelen)).trans
            (ConLecheX86.F2.Prove.F7.PropPw.HK_none md))⟩
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
            StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
              = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          simp only [EnvCells]
          xsep hm
        · simp only [ph]; omega
      ·
        have heqB : BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (BitVec.toNat
            (BitVec.setWidth 64 (BitVec.ofNat 32
              (fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 1) 0#64) 32 32)) * 8#64) / 8)
              0#64))
            = u64At x.x.img.us
              ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat + 2) := by
          assumption
        rw [hidxL, hsius, hwus] at heqB
        have hlen : ciF2.cv.lps.length = vs.length := by
          have h3 := congrArg BitVec.toNat heqB
          rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3
          exact h3
        have hlsn : x.σ.store.lsLen? us = some ciF2.cv.lps.length := by rw [hlsus, hlen]
        have hconst : ConstOK x.fe x.σ ciF2.cv.lps us hd :=
          ⟨I, ciF2, by simp only [handle_eq] at hIlt ⊢; omega, hhd32, hv, ⟨nv, hnv⟩, hfv, rfl,
            vs, hvs, hlen⟩
        have htype : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD
            ((BitVec.setWidth 64 (x.x.img.us.getD (I + 4) 0#32)).toNat + 2)
            0#64 >>> 0))).toNat = ciF2.cv.type := by
          rw [hnwv]
          have h1 : fld (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 2) 0#64) 0 32
              = ciF2.cv.type := hcrec.2.2.2.1
          have h2 := (x.x.env.ews.getD (ConLecheX86.F2.Prove.Env.nw x.x.img.us I + 2) 0#64).isLt
          unfold _root_.ConLecheX86.Prove.Store.fld at h1
          simp only [Nat.pow_zero, Nat.div_one] at h1
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.pow_zero, Nat.div_one]
          omega
        have hr9 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hd := by
          simp only [BitVec.toNat_setWidth]
          simp only [handle_eq] at hdi hhd32 ⊢
          omega
        have hgoal : Goal (KView.withEnv W) x
            = (peelPisWH x.fe n ciF2.cv.type >>= PK md (some (ciF2.cv.lps, us))) x.σ := by
          refine (hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr
            (ConLecheX86.F2.Prove.F7.PropPw.ht_const hv hfv hlsn))).trans ?_
          simp only [bind_assoc]
          first | rfl | (unfold ConLecheX86.F2.Prove.F7.PropPw.PK; rfl)
        xcut (.peel ciF2.cv.type n (some (ciF2.cv.lps, us)) md φc)
        · exact ⟨hhot, htype, h10, hn32, htypes I ciF2 hfv, hout, ⟨hd, hr9, hconst⟩, hgoal⟩
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
            StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
              = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          simp only [EnvCells]
          xsep hm
        · simp only [ph, pl]; omega
    ·
      have hsprsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
      have hareas : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsprsp]; exact harea
      have halt : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsprsp]; exact hal
      have hrspN : x.lo.toNat + 256 ≤ s.regs.rsp.toBitVec.toNat := by
        rw [hsprsp]; exact Nat.le_trans (Nat.add_le_add_left hnd _) hneed
      obtain ⟨hr1, hr2, hr3, hr4, ⟨hsr1, hsw1⟩, ⟨hsr2, hsw2⟩, ⟨hsr3, hsw3⟩, hareac, hareac', h24,
        hlo8c, halc⟩ := p4_push3 hareas hrspN halt
      have hφ64 : φc < 2 ^ 64 := p4_fuel64 hφc hφt
      have hcxI2 : (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)))).toNat = I := by
        have hlt := (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32).isLt
        have e := hcxI
        simp only [BitVec.toNat_setWidth] at e ⊢
        omega
      rw [← hsp, p4_peel24 h24]
      xrun hk
      refine ConLecheX86.F2.Prove.F7.wpS_callEnvFind W (F := ?F) (by xtgt) hefind x x.x x.σ φc emp I ?hmem
        ?h14a ?h15a ?hrdia ⟨nv, hnv⟩ hrep hφ64 hacc hareac hlo8c halc ?hdfa ?hreta ?henda
      case hmem =>
        simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        simp only [hS', hB']
        xent
      case h14a => exact hS'.symm
      case h15a => exact hB'.symm
      case hrdia => first | exact hcxI | exact hcxI2 | assumption
      case hdfa => first | rfl | exact hdf
      case henda =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (KView.withEnv W) hg'
          (by rw [callEntry_r14]; exact hsaved.2.2.2.2.1)
          (by rw [callEntry_r15]; exact hsaved.2.2.2.2.2) hkept (end_any hm' (by xent))))
      case hreta =>
      intro s1 φ1 hφ1 hans hdi1 h91 h101 h111
      have hφ1' : φ1 ≤ x.φ := Nat.le_trans hφ1 hφc
      have hHot : ∀ s' : MachineData, s'.regs.rsp = t.regs.rsp → s'.df = false → Kept t s' →
          Kraken.X64.SysV.SavedRegs t s' → Hot W nd x t φ1 s' := fun s' e1 e2 e3 e4 =>
        ⟨e1, e2, e3, e4, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφ1'⟩
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      simp only [hS', hB']
      rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
          = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
      cases hfc : x.fe.findV x.σ.store I with
      | none =>
        simp only [ConLecheX86.Prove.F7.FindAns, hfc, afterCall] at hans
        xrun hk stops ["prop_pw__htp_found"]
        case ht =>
          xcut (.r0 φ1)
          · refine ⟨?_, OutOK.key hout⟩
            exact ⟨hHot _ hsp (by first | rfl | exact hdf) (by first | exact hkept | assumption)
              (by first | exact hsaved | assumption),
              hinv.trans ((ConLecheX86.F2.Prove.F7.PropPw.bind_run
                (ConLecheX86.F2.Prove.F7.PropPw.ht_const_none hv hfc)).trans
                (ConLecheX86.F2.Prove.F7.PropPw.HK_none md))⟩
          · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
              StoreCells2, emp_sepConj]
            simp only [hS', hB']
            rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
                = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
            rw [← hsp, p4_peel24 h24]
            xsep hm
          · simp only [ph]; omega
        exfalso
        have hnz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
        rw [hans.1] at hnz
        simp at hnz
      | some ciF2 =>
        simp only [ConLecheX86.Prove.F7.FindAns, hfc, afterCall] at hans
        have hraz := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.rep hans
        obtain ⟨ws1, lim1, o1, hR1, hc1, hlim1, hw1, hg1, hE1⟩ :=
          p4_crecAt hans hrep.2.2.1.rep hacc.2.2.1
        obtain ⟨hb6, -, hlist, htype, -⟩ := hc1
        have hlist' : ListAt ws1 lim1 (fld (ws1.getD (o1 + 1) 0#64) 32 32) ciF2.cv.lps := hlist
        have htype' : fld (ws1.getD (o1 + 2) 0#64) (8 * 0) 32 = ciF2.cv.type := htype
        have hT32 : ciF2.cv.type < 2 ^ 32 := htype' ▸ p4_fld_lt _ _ _
        simp only [handle_eq] at hT32
        have hpo : fld (ws1.getD (o1 + 1) 0#64) 32 32 < ws1.length := by
          have h1 := hlist'.1
          simp only [listWords] at h1
          omega
        have hlpsn : fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32 = ciF2.cv.lps.length := by
          simpa [u32At] using hlist'.2.1
        have hlpsl : ciF2.cv.lps.length < 2 ^ 32 := hlpsn ▸ p4_fld_lt _ _ _
        have haddr2 : s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
            (fld (ws1.getD (o1 + 1) 0#64) (8 * 4) 32)) * 8#64
              = s1.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws1.getD (o1 + 1) 0#64) 32 32) := by
          congr 1
          apply BitVec.eq_of_toNat_eq
          have := p4_fld_lt (ws1.getD (o1 + 1) 0#64) 32 32
          simp only [Nat.reduceMul, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        have hrd1 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 :=
          p4_rdokFld (N := 8 * ws1.length) (o := o1) (c := 12) (n := 4) hw1 hR1 (by omega) (by omega)
        have hrd2 : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
            (fld (ws1.getD (o1 + 1) 0#64) (8 * 4) 32)) * 8#64) 4 :=
          p4_rdokFld0 (N := 8 * ws1.length) (o := fld (ws1.getD (o1 + 1) 0#64) 32 32) (n := 4) hw1 haddr2 (by omega) (by omega)
        have hrd5 : RdOK (s1.regs.rax.toBitVec + BitVec.ofNat 64 16) 4 :=
          p4_rdokFld (N := 8 * ws1.length) (o := o1) (c := 16) (n := 4) hw1 hR1 (by omega) (by omega)
        xrun hk
        refine p4_wpSRd (p4_rdFld (j := 1) (b := 4) (c := 12) (w := .W32)
          (p4_envWordsE (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) hR1 rfl (by decide) (by omega))
          (fun hm1 => ?_)
        refine p4_wpSRd (p4_rdFld0 (w := .W32)
          (p4_envWordsE (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) haddr2 hpo (by decide))
          (fun hm2 => ?_)
        refine p4_wpSRd (p4_rdFld (j := 2) (b := 0) (c := 16) (w := .W32)
          (p4_envWordsE (S := s.regs.r14.toBitVec) (by xent) (hE1 _)) hR1 rfl (by decide) (by omega))
          (fun hm5 => ?_)
        have hrcx : BitVec.setWidth 64 (BitVec.ofNat 32
            (fld (ws1.getD (fld (ws1.getD (o1 + 1) 0#64) 32 32) 0#64) 0 32))
              = BitVec.ofNat 64 ciF2.cv.lps.length := by
          rw [hlpsn]; exact p4_bvOfToNat (p4_zxOfNat32 hlpsl)
        xrun hk
        rw [hrcx, p4_bvOfToNat hsius]
        have hus64 : (BitVec.ofNat 64 us).toNat = us := p4_toNatOfNat (by
          simp only [handle_eq] at hus32 ⊢; omega)
        have huslt3 : (BitVec.ofNat 64 us).toNat + 2 + 1 < x.x.img.us.length := by
          rw [hus64]; simp only [handle_eq] at husspan ⊢; omega
        have huslt3N : us % 18446744073709551616 + 2 + 1 < x.x.img.us.length := by
          simp only [handle_eq] at husspan hus32 ⊢; omega
        xrun hk
        case ht =>
          have hne0 : (BitVec.ofNat 64 ciF2.cv.lps.length
              == u64At x.x.img.us ((BitVec.ofNat 64 us).toNat + 2)) = false := by
            assumption
          rw [hus64, hwus] at hne0
          have hne : vs.length ≠ ciF2.cv.lps.length :=
            fun he => (p4_ofNatNe hne0 (by omega) (by omega)) he.symm
          xcut (.r0 φ1)
          · refine ⟨?_, OutOK.key hout⟩
            exact ⟨hHot _ hsp (by first | rfl | exact hdf) (by first | exact hkept | assumption)
              (by first | exact hsaved | assumption),
              hinv.trans ((ConLecheX86.F2.Prove.F7.PropPw.bind_run
                (ConLecheX86.F2.Prove.F7.PropPw.ht_const_len hv hfc hlsus hne)).trans
                (ConLecheX86.F2.Prove.F7.PropPw.HK_none md))⟩
          · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
              StoreCells2, emp_sepConj]
            simp only [hS', hB']
            rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
                = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
            rw [← hsp, p4_peel24 h24]
            xsep hm
          · simp only [ph]; omega
        have heq0 : BitVec.ofNat 64 ciF2.cv.lps.length
            = u64At x.x.img.us ((BitVec.ofNat 64 us).toNat + 2) := by assumption
        rw [hus64, hwus] at heq0
        have hlen : vs.length = ciF2.cv.lps.length := (p4_ofNatEq heq0 (by omega) (by omega)).symm
        have hlsn : x.σ.store.lsLen? us = some ciF2.cv.lps.length := hlen ▸ hlsus
        have hdiT : (BitVec.setWidth 64 (BitVec.ofNat 32
            (fld (ws1.getD (o1 + 2) 0#64) (8 * 0) 32))).toNat = ciF2.cv.type :=
          (p4_zxOfNat32 (p4_fld_lt _ _ _)).trans htype'
        have hconst : ConstOK x.fe x.σ ciF2.cv.lps us hd :=
          ⟨I, ciF2, by simp only [handle_eq] at hIlt ⊢; omega, hhd32, hv, ⟨nv, hnv⟩, hfc, rfl,
            vs, hvs, hlen.symm⟩
        have hr9 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hd := by
          simp only [BitVec.toNat_setWidth]
          simp only [handle_eq] at hdi hhd32 ⊢
          omega
        have hgoal : Goal (KView.withEnv W) x
            = (peelPisWH x.fe n ciF2.cv.type >>= PK md (some (ciF2.cv.lps, us))) x.σ := by
          refine (hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr
            (ConLecheX86.F2.Prove.F7.PropPw.ht_const hv hfc hlsn))).trans ?_
          simp only [bind_assoc]
          first | rfl | (unfold ConLecheX86.F2.Prove.F7.PropPw.PK; rfl)
        try xrun hk
        xcut (.peel ciF2.cv.type n (some (ciF2.cv.lps, us)) md φ1)
        · exact ⟨hHot _ hsp (by first | rfl | exact hdf) (by first | exact hkept | assumption)
            (by first | exact hsaved | assumption), hdiT, h10, hn32, htypes I ciF2 hfc, hout,
            ⟨hd, hr9, hconst⟩, hgoal⟩
        · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
            StoreCells2, emp_sepConj]
          simp only [hS', hB']
          rw [show (KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env
              = EnvCells s.regs.r14.toBitVec x.x.env from rfl]
          rw [← hsp, p4_peel24 h24]
          xsep hm
        · simp only [ph, pl]; omega
  ·
    have h1 : BitVec.setWidth 32 s.regs.rax.toBitVec = 1#32 := by assumption
    obtain ⟨i, rfl⟩ := (p4_tag_bvar_iff v).mp (tag_eq_of_rax hrax (by decide) h1)
    obtain ⟨-, hfl, -, hsp6, -⟩ := live_facts2 hrep.1 hv
    have hwi : u64At x.x.img.us (hd + 2) = BitVec.ofNat 64 i := hfl
    have hdlt3 : s.regs.rdi.toBitVec.toNat + 2 + 1 < x.x.img.us.length := by
      simp [Node.units, Node.small, Node.words] at hsp6
      omega
    have hfits : i < 2 ^ 16 := by
      have hf := p4_fits hrep.1.wf hv
      simpa [Node.fits] using hf
    have hraxN : (u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = i := by
      rw [hdi, hwi, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      have hult : ((u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.r11.toBitVec) = false := by
        assumption
      have hge : ¬ (i < d) := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult
        rw [hraxN] at hult
        omega
      xcut (.r0 φc)
      · refine ⟨?_, OutOK.key hout⟩
        exact ⟨hhot, hinv.trans ((ConLecheX86.F2.Prove.F7.PropPw.bind_run
          (ConLecheX86.F2.Prove.F7.PropPw.ht_bvar_ge hv hge)).trans (ConLecheX86.F2.Prove.F7.PropPw.HK_none md))⟩
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
          emp_sepConj]
        simp only [hS', hB']
        xsep hm
      · simp only [ph]; omega
    ·
      have hult : ((u64At x.x.img.us (s.regs.rdi.toBitVec.toNat + 2)).ult s.regs.r11.toBitVec) = true := by
        assumption
      have hlt : i < d := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult
        rw [hraxN] at hult
        omega
      xcut (.bd root (d - 1 - i) n md φc)
      · refine ⟨hhot, hsi, ?_, h10, hn32, hroot, hout,
          hinv.trans (ConLecheX86.F2.Prove.F7.PropPw.bind_congr (ConLecheX86.F2.Prove.F7.PropPw.ht_bvar hv hlt))⟩
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hraxN]
        omega
      · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2,
          emp_sepConj]
        simp only [hS', hB']
        xsep hm
      · simp only [ph]; simp only [Handle] at hroot32 ⊢; omega

end ConLecheX86.F2.Prove.F7.Pw164
