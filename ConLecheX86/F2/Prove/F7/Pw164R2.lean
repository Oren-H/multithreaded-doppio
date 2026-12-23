import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

set_option maxHeartbeats 2000000

/-- **`prop_pw`**: the empty block falls into the walk at the argument. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have he32 : x.a.e < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have h14' : t.regs.r14.toBitVec = x.S := by rw [← hsaved.2.2.2.2.1]; exact h14
  have h15' : t.regs.r15.toBitVec = x.B := by rw [← hsaved.2.2.2.2.2]; exact h15
  have hhot : Hot W nd x t x.φ s :=
    ⟨hsp, hdf, hkept, hsaved, h14', h15', by rw [← hsp]; exact hal, by rw [← hsp]; exact hneed,
      by rw [← hsp]; exact harea, hlim, hφt, hrep, hacc, Nat.le_refl _⟩
  xrun hk
  xcut (.walk x.a.e x.φ)
  · exact ⟨hhot, hdi, hlive, congrFun (proofPWLH_eq x.fe x.a.e) x.σ⟩
  · rw [hsp] at hm
    simp only [HotMem, emp_sepConj]
    xsep hm
  · simp only [ph, Handle] at he32 ⊢
    omega

theorem r_walk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (h : Handle) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.walk h φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hlive, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have hh32 : h < 2 ^ 32 := hlive.lt32 hrep.1.wf
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by
    simp only [Handle] at hdi hspan ⊢; omega
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  simp only [Handle] at hdi hh32
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have hne : (BitVec.setWidth 8
        (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    rw [hdi] at hne
    have hte := tag_ne_b hrep.1.arena hv hne
    xcut (.head h v φc)
    · refine ⟨hhot, hdi, hv, ?_, hinv⟩
      rintro f a rfl
      exact hte (by simp [tagOf])
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 8
        (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by assumption
    rw [hdi] at heq
    have hte := tag_of_b hrep.1.arena hv (by decide) heq
    obtain ⟨f, a, rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff v).mp hte
    xcut (.app h φc)
    · exact ⟨⟨hhot, hdi, hlive, hinv⟩, f, a, hv⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega

theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (h : Handle) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.app h φc) := by
  xenter hk
  obtain ⟨⟨hhot, hdi, hlive, hinv⟩, f, a, hv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨hfh, hah, hlf, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hrep.1.wf hv
  obtain ⟨-, hfl, -, -, hh32⟩ := live_facts2 hrep.1 hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hfl1 : x.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 f := hfl.1
  have hf32 : f < 2 ^ 32 := by simp only [handle_eq] at hfh hh32 ⊢; omega
  have hspanf : f + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hvf
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hdlt1 : s.regs.rdi.toBitVec.toNat + 1 < x.x.img.us.length := by
    simp only [handle_eq] at hdi hspan ⊢; omega
  have hdi2 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f :=
    ldU hdi hfl1 hf32
  have hdlt2 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat <
      x.x.img.us.length := by
    rw [hdi2]; simp only [handle_eq] at hspanf ⊢; omega
  have hinvf : Goal (ConLecheX86.F2.Prove.F7.KView.withEnv W) x = (proofPWGoLH x.fe f >>= tailP) x.σ :=
    hinv.trans (bind_congr (go_app hv hfh))
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  ·
    have heq : BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdi2] at heq
    have hte := tag_of_b hrep.1.arena hvf (by decide) heq
    obtain ⟨f1, a1, rfl⟩ := (ConLecheX86.Prove.F5.Spine.tag_app_iff vf).mp hte
    xcut (.app f φc)
    · exact ⟨⟨hhot, hdi2, hlf, hinvf⟩, f1, a1, hvf⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle] at hfh ⊢; omega
  ·
    have hne : (BitVec.setWidth 8 (x.x.img.us.getD
        (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) = false := by
      assumption
    rw [hdi2] at hne
    have hte := tag_ne_b hrep.1.arena hvf hne
    xcut (.head f vf φc)
    · refine ⟨hhot, hdi2, hvf, ?_, hinvf⟩
      rintro f1 a1 rfl
      exact hte (by simp [tagOf])
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle] at hfh ⊢; omega

set_option hygiene false in
macro "pw164_tag_absurd" : tactic => `(tactic| first
  | (have heq4 : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 4#8 := by assumption
     rw [hdi] at heq4
     have hte := tag_of_b hrep.1.arena hv (by decide) heq4
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 4 by assumption)
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 1 by assumption)
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 2 by assumption)
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 6 by assumption)
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 8 by assumption)
     simp [tagOf] at hte
     done)
  | (have hte := tag_eq_of_al hrax (by decide)
        (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 11 by assumption)
     simp [tagOf] at hte
     done)
  | exact absurd (tag_eq_of_al hrax (by decide)
      (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 2 by assumption)) h2
  | exact absurd (tag_eq_of_al hrax (by decide)
      (show BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 8 by assumption)) h8)

set_option maxHeartbeats 4000000 in
theorem r_head {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (h : Handle) (v : NodeE)
    (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.head h v φc) := by
  xenter hk
  obtain ⟨hhot, hdi, hv, hna, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hhot : Hot W nd x t φc s :=
    ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩
  obtain ⟨-, hfl, -, -, hh32⟩ := live_facts2 hrep.1 hv
  have hlive : LiveE x.σ.store h := Option.isSome_iff_exists.mpr ⟨v, hv⟩
  have hspan : h + 3 ≤ x.x.img.us.length := viewE_span hrep.1 hv
  have hB' : x.B = s.regs.r15.toBitVec := by rw [hsaved.2.2.2.2.2, h15]
  have hS' : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [← hB']; exact RdOK.of_wr hacc.1.2.1
  have hdlt2 : s.regs.rdi.toBitVec.toNat + 2 < x.x.img.us.length := by
    simp only [handle_eq] at hdi hspan ⊢; omega
  have hdlt : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by omega
  have hrax : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e v)) := by
    rw [hdi]; exact tag_val hrep.1.arena hv
  by_cases h8 : tagOf (Node.e v) = 8
  ·
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd h8 (by simp [tagOf])
    obtain ⟨hb, hlb⟩ := let_kid hrep.1.wf hv
    have hb32 : b < 2 ^ 32 := by simp only [handle_eq] at hb hh32 ⊢; omega
    have hspan8 : h + 8 ≤ x.x.img.us.length :=
      viewE_span_w hrep.1 hv (by simp [Node.units, Node.small, Node.words])
    have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by
      simp only [handle_eq] at hdi hspan8 ⊢; omega
    have hdlt6 : s.regs.rdi.toBitVec.toNat + 6 < x.x.img.us.length := by
      simp only [handle_eq] at hdi hspan8 ⊢; omega
    have hfl6 : u64At x.x.img.us (h + 6) = pack b 0 := hfl.2
    have hdib : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32)).toNat = b :=
      ldPkLoU hdi hfl6 hb32 (by decide)
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS', hB']
    xrun hk
    all_goals try pw164_tag_absurd
    xcut (.walk b φc)
    · exact ⟨hhot, hdib, hlb, hinv.trans (bind_congr (go_let hv hb))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle] at hb ⊢; omega
  by_cases h2 : tagOf (Node.e v) = 2
  ·
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd h2 (by simp [tagOf])
    have hlty : LiveE x.σ.store ty := fvar_kid hrep.1.wf hv
    have hty32 : ty < 2 ^ 32 := hlty.lt32 hrep.1.wf
    have hi32 : i < 2 ^ 32 := by
      have hfit := node_fits hrep.1.wf hv
      simpa [Node.fits] using hfit
    have hspan4 : h + 4 ≤ x.x.img.us.length :=
      viewE_span_w hrep.1 hv (by simp [Node.units, Node.small, Node.words])
    have hdlt3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by
      simp only [handle_eq] at hdi hspan4 ⊢; omega
    have hfl2 : u64At x.x.img.us (h + 2) = pack i ty := hfl
    have hdity : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = ty :=
      ldPkHiU hdi hfl2 hi32 hty32
    simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS', hB']
    xrun hk
    all_goals try pw164_tag_absurd
    xcut (.tsp ty .plain φc)
    · refine ⟨hhot, hdity, hlty, ?_, ?_⟩
      · simp only [OutOK]
      · exact hinv.trans ((bind_congr (go_head hv (by simp) (by simp) hna)).trans
          ((bind_congr (hp_fvar hv)).trans (bind_assoc_run _ _ _)))
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle] at hty32 ⊢; omega
  simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  simp only [hS', hB']
  xrun hk
  all_goals try pw164_tag_absurd
  ·
    have heq : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 4#8 := by assumption
    rw [hdi] at heq
    have hte := tag_of_b hrep.1.arena hv (by decide) heq
    obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd hte (by simp [tagOf])
    xcut (.constE h c us φc)
    · exact ⟨hhot, hdi, hh32, hv, hinv.trans (bind_congr (go_head hv (by simp) (by simp) hna))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 1 := by assumption
    have hte := tag_eq_of_al hrax (by decide) heq
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by
      cases v <;> first | exact ⟨_, rfl⟩ | exact absurd hte (by simp [tagOf])
    xcut (.ret0 φc)
    · exact ⟨hhot, hinv.trans ((bind_congr (go_head hv (by simp) (by simp) hna)).trans
        ((bind_run (hp_bvar hv)).trans tailP_none))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 11 := by assumption
    have hte := tag_eq_of_al hrax (by decide) heq
    obtain ⟨S, i, y, rfl⟩ : ∃ S i y, v = .proj S i y := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd hte (by simp [tagOf])
    xcut (.projE h S y i φc)
    · exact ⟨hhot, hdi, hh32, hv, hinv.trans (bind_congr (go_head hv (by simp) (by simp) hna))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have hne4 : (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 4#8) = false := by
      assumption
    rw [hdi] at hne4
    have hn4 := tag_ne_b hrep.1.arena hv hne4
    have hn6 := tag_ne_of_al hrax
      (show (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == BitVec.ofNat 32 6) = false by assumption)
    have hn1 := tag_ne_of_al hrax
      (show (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == BitVec.ofNat 32 1) = false by assumption)
    have hn11 := tag_ne_of_al hrax
      (show (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == BitVec.ofNat 32 11) = false by assumption)
    have hc : (∃ u, v = .sort u) ∨ (∃ a b, v = .forallE a b) ∨ (∃ n, v = .natLit n) ∨
        (∃ sx, v = .strLit sx) := by
      cases v with
      | bvar i => exact absurd (show tagOf (Node.e (NodeE.bvar i)) = 1 from rfl) hn1
      | fvar i ty => exact absurd (show tagOf (Node.e (NodeE.fvar i ty)) = 2 from rfl) h2
      | sort u => exact Or.inl ⟨_, rfl⟩
      | const c us => exact absurd (show tagOf (Node.e (NodeE.const c us)) = 4 from rfl) hn4
      | app f a => exact absurd rfl (hna _ _)
      | lam ty b => exact absurd (show tagOf (Node.e (NodeE.lam ty b)) = 6 from rfl) hn6
      | forallE ty b => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      | letE ty w b => exact absurd (show tagOf (Node.e (NodeE.letE ty w b)) = 8 from rfl) h8
      | natLit n => exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      | strLit sx => exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      | proj S i y => exact absurd (show tagOf (Node.e (NodeE.proj S i y)) = 11 from rfl) hn11
    have hl : ∀ a b, v ≠ NodeE.lam a b := by
      rcases hc with ⟨u, rfl⟩ | ⟨a, b, rfl⟩ | ⟨n, rfl⟩ | ⟨sx, rfl⟩ <;> simp
    have hlt : ∀ a c b, v ≠ NodeE.letE a c b := by
      rcases hc with ⟨u, rfl⟩ | ⟨a, b, rfl⟩ | ⟨n, rfl⟩ | ⟨sx, rfl⟩ <;> simp
    xcut (.ret1 φc)
    · exact ⟨hhot, hinv.trans ((bind_congr (go_head hv hl hlt hna)).trans
        ((bind_run (hp_never hv hc)).trans (tailP_never false)))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph]; omega
  ·
    have heq : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 6 := by assumption
    have hte := tag_eq_of_al hrax (by decide) heq
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd hte (by simp [tagOf])
    obtain ⟨hty, hb, hlb⟩ := lam_kid hrep.1.wf hv
    have hb32 : b < 2 ^ 32 := by simp only [handle_eq] at hb hh32 ⊢; omega
    have hfl2 : x.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 b := hfl.2
    have hdib : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b :=
      ldU hdi hfl2 hb32
    xcut (.walk b φc)
    · exact ⟨hhot, hdib, hlb, hinv.trans (bind_congr (go_lam hv hb))⟩
    · simp only [HotMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, emp_sepConj]
      simp only [hS', hB']
      xsep hm
    · simp only [ph, Handle] at hb ⊢; omega

end ConLecheX86.F2.Prove.F7.Pw164
