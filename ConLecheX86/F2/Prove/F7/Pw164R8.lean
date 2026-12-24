import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164R1
import ConLecheX86.F2.Prove.Kept.PwmGet
import ConLecheX86.Hand.Kept.FrPwmPut
import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.F7.EnvKView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells PwmOK)

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## PWM at the view -/

/-- **What `prop_pw` reads of a view's kept tables**: PWM's image `pwm k` inside the kept image `k` and the kept
image `set k t` with PWM's image `t`; PWM's cells and the rest of the kept cells; PWM's clause and access facts out
of the kept ones; the kept clause and place of `set k t`; the store's R bits out of the kept clause. -/
structure PwmIn [XHost] (W : KView) where
  pwm : W.Kept → SideImg
  set : W.Kept → SideImg → W.Kept
  rest : BitVec 64 → BitVec 64 → W.Kept → SepProp
  cells : ∀ S B k, W.keptCells S B k = (PwmCells S (pwm k) ∗ rest S B k)
  rest_set : ∀ S B k t, rest S B (set k t) = rest S B k
  pwm_set : ∀ k t, pwm (set k t) = t
  ok : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.Hand.Kept.FrPwm.OK fe σ (pwm k)
  ok_set : ∀ {fe img k σ t}, W.keptOK fe img k σ → ConLecheX86.Hand.Kept.FrPwm.OK fe σ t →
    W.keptOK fe img (set k t) σ
  acc : ∀ {S B k}, W.keptAcc S B k → ConLecheX86.Hand.Kept.FrPwm.Acc S (pwm k)
  geom_set : ∀ {k t}, ConLecheX86.Hand.Kept.FrPwm.Same (pwm k) t → W.keptGeom k (set k t)
  res : ∀ {fe img k σ}, W.keptOK fe img k σ → ConLecheX86.Prove.View.RBase σ.store fe

/-- A hit of PWM's probe is an occupied slot of the key. -/
theorem side_findAux_spec (t : SideImg) {h i : Nat} :
    ∀ f d, t.findAux h f d = some i → i < t.n ∧ t.slot i ≠ 0 ∧ t.key i = h
  | 0, d, hf => by simp [SideImg.findAux] at hf
  | f + 1, d, hf => by
    simp only [SideImg.findAux] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
        refine ⟨ConLecheX86.Prove.Kept.Path.place_lt _ _ _ _, by assumption, by assumption⟩
      · exact side_findAux_spec t f (d + 1) hf

theorem side_find_spec {t : SideImg} {h i : Nat} (hf : t.find h = some i) :
    i < t.n ∧ t.slot i ≠ 0 ∧ t.key i = h :=
  side_findAux_spec t _ _ hf

/-- The environment's representation names no base constant in the overlay. -/
theorem ovlFresh_of_rep {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : EnvRep st V img e) : ConLecheX86.Hand.Kept.PwRun.OvlFresh V st := by
  intro c hc
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (List.mem_reverse.mpr hc)
  have hj' : V.ovl.reverse[j]? = some c := by rw [List.getElem?_eq_getElem hj, hjc]
  have hjn := ovl_idx_lt hr hj'
  have hname := ovl_name hr hj'
  obtain ⟨-, hnw, v, hv⟩ := hr.fresh j hjn
  rw [hname]
  exact ((hr.word _ v hv).1).mpr hnw

section Get

variable [XHost] (W : KView)

/-- The hot path's memory but the return cell and PWM's cells. -/
def GetRest (P : PwmIn (KView.withEnv W)) (x : KArgs (KView.withEnv W) HE) (R : SepProp) (t : MachineData) (φc : Nat) :
    SepProp :=
  ((StoreCells2 x.B x.S x.x.img ∗ (KView.withEnv W).T.cells x.S x.x.tv ∗
      (KView.withEnv W).envCells x.S x.B x.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗
      P.rest x.S x.B x.x.kept) ∗
    KnotWords x.S x.lim φc x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R

/-- **The hot path's memory is the return cell, PWM's cells and the rest.** -/
theorem hotMem_pwm (P : PwmIn (KView.withEnv W)) (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64)
    (t : MachineData) (φc : Nat) :
    HotMem W x R ra t φc =
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells x.S (P.pwm x.x.kept) ∗ GetRest W P x R t φc)) := by
  simp only [HotMem, GetRest, KCells]
  rw [P.cells]
  ac_rfl

omit [XHost] in
/-- The get's blocks inside `prop_pw`'s code. -/
theorem code_get : ConLecheX86.F2.Prove.F7.PropPw.code =
    (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10) ++
      ConLecheX86.F2.Prove.Kept.PwmGet.gcode ++
      (b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++
        b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++
        b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++
        b59) := by
  simp only [ConLecheX86.F2.Prove.F7.PropPw.code, ConLecheX86.F2.Prove.Kept.PwmGet.gcode, List.append_assoc]
  rfl

theorem infix_get {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.Kept.PwmGet.gcode k' := by
  rw [code_get] at hk
  exact ⟨_, hk.append_left.append_right⟩

set_option maxHeartbeats 2000000 in
/-- **`prop_pw__const`**: PWM's inline get of the head `h`. A hit is the model's answer at the call's state
(the slot's clause), returned; a miss goes on to `prop_pw__pwm_miss`. -/
theorem r_constE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat) (P : PwmIn (KView.withEnv W))
    (x : KArgs (KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData)
    (h c us : Handle) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.constE h c us φc) := by
  intro s hpre m hm
  obtain ⟨kg, hkg⟩ := infix_get hk
  obtain ⟨hhot, hdi, hh32, hv, hinv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩ := hhot
  have hm' : m ⊨ HotMem W x R ra t φc := hm
  have hok := P.ok hrep.2.2.2.2
  have hac := P.acc hacc.2.2.2.2
  have e1 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have e2 : x.S = s.regs.r14.toBitVec := by rw [hsaved.2.2.2.2.1, h14]
  obtain ⟨hsr, -⟩ := ret_cell (r' := s.regs.rsp.toBitVec) harea (by rw [hsp])
  have hSr : RdOK s.regs.r14.toBitVec 4096 := by rw [← e2]; exact RdOK.of_wr hacc.1.1
  have hMr : RdOK (P.pwm x.x.kept).base (8 * (P.pwm x.x.kept).slots.length) := RdOK.of_wr hac.1
  rw [hotMem_pwm W P, e1, e2] at hm'
  show Runs (Kraken.Labels.label! "prop_pw__const") _ _
  refine runs_trans (ConLecheX86.F2.Prove.Kept.PwmGet.get_runs hkg hok.1 hdi hh32 hSr hMr hsr hm')
    (fun st hst => ?_)
  obtain ⟨hhit | hmiss, hmst⟩ := hst
  ·
    obtain ⟨hpc, hrsp, hsv, hdf', i, hfind, hrax⟩ := hhit
    obtain ⟨hilt, hsl, hky⟩ := side_find_spec hfind
    have hpr := hok.2 i hilt hsl
    rw [hky] at hpr
    obtain ⟨pw, hpw, hcode⟩ := hpr.now hrep.1.wf (ovlFresh_of_rep hrep.2.2.1.rep)
    have hres : M3c.proofPWLHF2 x.fe x.a.e x.σ = .ok (pw, x.σ) :=
      hinv.trans ((run_const hv).symm.trans hpw)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
    rw [hpc]
    refine Runs.done (Or.inl (pw_ret W pw φc (by rw [hrsp, ← e1]) (hdf'.trans hdf)
      ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩ Kept.intro hres
      (hrax.trans hcode.symm) hrep hφc hmst ?_))
    rw [← e1, ← e2, ← hotMem_pwm W P]
    exact SepProp.entails_refl _
  ·
    obtain ⟨hpc, hkp, -⟩ := hmiss
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := hkp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
    rw [hpc]
    refine Runs.done (Or.inr ⟨.pwmMiss h c us φc, rfl, ⟨?_, ?_⟩, ?_⟩)
    · exact ⟨⟨k2.trans hsp, k14.trans hdf, Kept.intro,
        ⟨k1.trans h1, k3.trans h2, k10.trans h3, k11.trans h4, k12.trans h5, k13.trans h6⟩,
        h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, by rw [k5]; exact hdi, hh32, hv, hinv⟩
    · show st.data.dmem ⊨ HotMem W x R ra t φc
      rw [hotMem_pwm W P, e1, e2]
      exact hmst
    · show 9 * ph + 8 * h < 9 * ph + 8 * h + 1
      omega

end Get

end ConLecheX86.F2.Prove.F7.Pw164
