import ConLecheX86.F2.Prove.Head.WmHeadEntry
import ConLecheX86.F2.Prove.Head.WmHeadBind
import ConLecheX86.F2.Prove.Head.WmHeadBody
import ConLecheX86.F2.Prove.Head.WmHeadLoop
import ConLecheX86.F2.Prove.Head.WmHeadArg
import ConLecheX86.F2.Prove.Head.WmHeadCalls
import ConLecheX86.F2.Prove.Head.WmHeadTests
import ConLecheX86.F2.Prove.Head.WmHeadTake
import ConLecheX86.F2.Prove.Head.WmHeadPut
import ConLecheX86.F2.Prove.Head.WmHeadClose
import ConLecheX86.F2.Prove.Head.WmHeadLams
import ConLecheX86.F2.Prove.Head.WmHeadRet
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH resOH)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

namespace ConLecheX86.F2.Prove.Head.WmHead

section

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {num : EnvV → Handle → Nat}
variable {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData}

/-- The outcome of the call with the word set is the call's. -/
theorem outcome_on (hs : W.Stk) {st : MachineState} (h : (wmHeadC W K num n).Outcome 0 (onY hs y) R ra t st) : (wmHeadC W K num n).Outcome 0 y R ra t st := by
  refine ConLecheX86.Prove.Kept.Tail.outcome_tail (x := onY hs y) (g := y) (F := SepProp.emp) (s := t) (by rw [emp_sepConj]; exact h) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Kept.intro (fun s' => ?_) (fun _ h => h) fun _ _ h => h
  rw [sepConj_emp]
  refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun φ' => Entails.pure_left fun hp => ?_
  refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (SepProp.pure_intro ?_))))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  exact ⟨h1, h2, h3, KGeom.trans (hs.kgeom_setSws _ (KGeom.refl _)) h4, h5, h6, h7⟩

/-- The bytes from the area's lowest to the return cell, with the frame's places apart. -/
theorem start_mem {m : DataMem} (hn : y.lo.toNat + hNeed ≤ t.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((wmHeadC W K num n).pre y t.noMem ∗ R)) :
    ∃ w0 w8 w80 w88 L16 L32 L48, List.length L16 = 4 ∧ List.length L32 = 4 ∧ List.length L48 = 8 ∧ m ⊨ SMem y R ra t w0 w8 w80 w88 L16 L32 L48 := by
  have hn' : y.lo.toNat + 131072 ≤ t.regs.rsp.toBitVec.toNat := hn
  have htl := t.regs.rsp.toBitVec.isLt
  have hb : (t.regs.rsp.toBitVec - BitVec.ofNat 64 136).toNat = t.regs.rsp.toBitVec.toNat - 136 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs := memRegion_split_below (lo := y.lo) (r := t.regs.rsp.toBitVec) (n := 136) (by lia)
  have h1 : m ⊨ memRegion (t.regs.rsp.toBitVec - 136#64) 136 ∗ ((KCells (KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 136#64).toNat - y.lo.toNat)) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) := by
    simp only [wmHeadC, rmC, MachineData.noMem] at hm
    rw [memRegion_zero, hs, ← hb] at hm
    xsep hm
  obtain ⟨w0, h1⟩ := peel64 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 128#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨w8, h1⟩ := peel64 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 120#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨L16, e16, h1⟩ := peelW 4 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 104#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨L32, e32, h1⟩ := peelW 4 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 88#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨L48, e48, h1⟩ := peelW 8 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨w80, h1⟩ := peel64 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 48#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨w88, h1⟩ := peel64 h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 40#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h1 := peelR (i := 8) h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h1 := peelR (i := 8) h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 24#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h1 := peelR (i := 8) h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 16#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h1 := peelR (i := 8) h1 (by decide) (by decide) (a' := t.regs.rsp.toBitVec - 8#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  refine ⟨w0, w8, w80, w88, L16, L32, L48, e16, e32, e48, ?_⟩
  rw [show 136 - 8 - 8 - 4 * 4 - 4 * 4 - 4 * 8 - 8 - 8 - 8 - 8 - 8 - 8 = 8 from rfl] at h1
  unfold SMem
  xsep h1

/-- **`wm_head` meets its contract**, from the region of the spine's end. -/
theorem wmHead_meets_of {k : Nat} (hk : XInfixAt code k) (hs : W.Stk) (hKM : KnotMeets (KView.withEnv W) K n) (hcf : CtxFree (KView.withEnv W))
    {nir nfv nab nlm nma : Nat} (hnir : nir + 144 ≤ hNeed) (hnfv : nfv + 144 ≤ hNeed) (hnab : nab + 144 ≤ hNeed) (hnlm : nlm + 144 ≤ hNeed) (hnma : nma + 144 ≤ hNeed)
    (hrc : (instRevRangeCK (KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hfv : (ctxOpenC (KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcl : (ctxCloseC (KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hlm : (mkLamK (KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (han : (WhnfCore.mkAppNK W nma).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hHead : ∀ (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : HG W) (Q E : Handle) (ts vs : List Handle) (j : Nat) (h : Handle) (as : List Handle) (mv : Nat),
      (cuts K num n y R ra t b).Region ((wmHeadC W K num n).Outcome 0 y R ra t) (.head g Q E ts vs j h as mv)) :
    (wmHeadC W K num n).Meets 0 (Kraken.Labels.label! "wm_head") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  obtain ⟨w0, w8, w80, w88, L16, L32, L48, e16, e32, e48, hm⟩ := start_mem hargs.2.2.2.2.2.2.2 hmem
  refine runs_trans ((scuts K num n y R ra t).runs_label (fun | .start w0 w8 w80 w88 L16 L32 L48 => r_start hk hs hKM w0 w8 w80 w88 L16 L32 L48) (.start w0 w8 w80 w88 L16 L32 L48) rfl
    ⟨rfl, hdf, hargs, hacc, hal, e16, e32, e48⟩ hm) fun st hst => ?_
  rcases hst with h | ⟨i, hpc, hpre, hmm⟩
  · exact Runs.done h
  · rw [hpc]
    refine Runs.mono ((cuts K num n (onY hs y) R ra t (t.regs.rsp.toBitVec - 136#64)).runs_at (fun
      | .bind g Q e ts vs => r_bind hk hnir hrc hnfv hfv hcf g Q e ts vs
      | .body g Q e ts vs => r_body hk hnir hrc hcf g Q e ts vs
      | .loop g Q E ts vs j => r_loop K num hk hcf n _ R ra t _ g Q E ts vs j
      | .arg g Q E ts vs j e as mv => r_arg K num hk n _ R ra t _ g Q E ts vs j e as mv
      | .head g Q E ts vs j h as mv => hHead _ R ra t _ g Q E ts vs j h as mv
      | .take g Q ts vs j w₀ bs i w => r_take K num hk n _ R ra t _ g Q ts vs j w₀ bs i w
      | .put g Q ts vs j w₀ bs i w => r_put hk hnir hnma hrc han hcf g Q ts vs j w₀ bs i w
      | .close g Q E ts vs => r_close hk n hnab hcl hcf _ R ra t _ g Q E ts vs
      | .lams g Q ts vs i c => r_lams hk n hnlm hlm hcf _ R ra t _ g Q ts vs i c
      | .whole g Q => r_whole hk n _ R ra t _ g Q
      | .none g => r_none hk n _ R ra t _ g
      | .ret g v => r_ret hk hs (onY_twice hs y) g v) i hpre hmm) fun st h => outcome_on hs h

/-- **`wm_head` meets its contract.** -/
theorem wmHead_meets {k : Nat} (hk : XInfixAt code k) (hs : W.Stk) (hKM : KnotMeets (KView.withEnv W) K n) (hcf : CtxFree (KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e)) (hNm : NumOK W num)
    {nir nfv nab nlm nma : Nat} (hnir : nir + 144 ≤ hNeed) (hnfv : nfv + 144 ≤ hNeed) (hnab : nab + 144 ≤ hNeed) (hnlm : nlm + 144 ≤ hNeed) (hnma : nma + 144 ≤ hNeed)
    (hrc : (instRevRangeCK (KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (hfv : (ctxOpenC (KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hcl : (ctxCloseC (KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hlm : (mkLamK (KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (han : (WhnfCore.mkAppNK W nma).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hcv : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at")) :
    (wmHeadC W K num n).Meets 0 (Kraken.Labels.label! "wm_head") :=
  wmHead_meets_of hk hs hKM hcf hnir hnfv hnab hnlm hnma hrc hfv hcl hlm han fun y R ra t b g Q E ts vs j h as mv =>
    r_head_of K num hk (r_tests num hNm n y R ra t b) (r_calls hk hcf hSt hcv hnma han hKM.whnfCore) g Q E ts vs j h as mv

end

end ConLecheX86.F2.Prove.Head.WmHead
