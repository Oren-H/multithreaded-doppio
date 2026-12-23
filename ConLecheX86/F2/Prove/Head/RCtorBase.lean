import ConLecheX86.F2.Prove.Head.FrBase
import ConLecheX86.F2.Prove.F7.ReduceProjHead
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Env (EnvRep nw findTableV_of_nw EnvRep.off_inj EnvRep.table_mem)

namespace ConLecheX86.F2.Prove.Head

section Model

/-- The tests of `ctorField` at a constructor's record. -/
def ctorFieldV (st : Store) (fe : EnvV) (S : Handle) (i : Nat) (c : Handle) (l : Nat) (cvC : CValH) (n : Nat) : Option Nat :=
  match fe.base.findH st S, fe.base.findTableH st S with
  | some (.indInfo cvS _), some T =>
    if l = cvS.lps.length ∧ T.ctor = c ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧ (Red.peelPisS st n cvC.type).isSome then
      some (T.numParams + i) else none
  | _, _ => none

theorem ctorField_run {fe : EnvV} {σ : RState} {S : Handle} {i : Nat} {c us : Handle} {n l : Nat} {cvC : CValH} {nP nF : Nat} {ind : Handle}
    (hc : fe.base.findH σ.store c = some (.ctorInfo cvC nP nF ind)) (hl : σ.store.lsLen? us = some l) :
    ctorField fe S i c us n σ = .ok (ctorFieldV σ.store fe S i c l cvC n, σ) := by
  unfold ctorField ctorFieldV
  show (match fe.base.findH σ.store c, fe.base.findH σ.store S, fe.base.findTableH σ.store S with
    | some (.ctorInfo cvC _ _ _), some (.indInfo cvS _), some T => (do
      if (← Red.lsLen us) = cvS.lps.length ∧ T.ctor = c ∧ n = T.numParams + T.numFields ∧ i < T.numFields ∧
          (Red.peelPisS (← get).store n cvC.type).isSome then pure (some (T.numParams + i)) else pure none : RM (Option Nat))
    | _, _, _ => pure none) σ = _
  rw [hc]
  split
  · rename_i cvS caps T h2 h3
    rw [h2, h3]
    dsimp only
    rw [runBind (ConLecheX86.Link.Red.lsLen_ok.2 ⟨hl, rfl⟩)]
    show (if _ then pure (some _) else pure none : RM (Option Nat)) σ = _
    split <;> rfl
  · rename_i h
    cases h2 : fe.base.findH σ.store S with
    | none => rfl
    | some c' =>
      cases c' <;> try rfl
      rename_i cvS caps
      cases h3 : fe.base.findTableH σ.store S with
      | none => rfl
      | some T => exact (h _ _ _ h2 h3).elim

end Model

section Env

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}

theorem base_of_nw (hr : EnvRep st V img e) {T : Handle} {v : NodeN} (hT : st.node? T = some (.n v)) (ho : nw img.us T ≠ 0) :
    ∃ c, V.base.findH st T = some c ∧ V.findV st T = some c ∧ CRecOK e.ews e.et (nw img.us T) c ∧
      V.base.findTableH st T = if kindOf e.ews (nw img.us T) = 4 ∧ c5Of e.ews (nw img.us T) ≠ 0 then
        some (tableAt e.ews (c5Of e.ews (nw img.us T)) c) else none := by
  obtain ⟨k, c, hc, hok, hfv, hname, htab⟩ := findTableV_of_nw hr hT rfl ho
  obtain ⟨hw0, hwk⟩ := hr.word T v hT
  have hd : st.declOf T ≠ 0 := fun h => ho (hw0.mp h)
  obtain ⟨k', hk'⟩ : ∃ k', st.declOf T = k' + 1 := Nat.exists_eq_succ_of_ne_zero hd
  have hkk : k' = k := EnvRep.off_inj hr (hwk k' hk') hok
  subst hkk
  have hb : V.base.findH st T = some c := by unfold EnvT.findH; rw [hk']; exact hc
  refine ⟨c, hb, hfv, hr.crec k' c _ hc hok, ?_⟩
  rw [← htab]
  unfold EnvT.findTableH EnvV.findTableV
  rw [hb, hfv]

/-- A name whose word is 0 is no constant of the table. -/
theorem base_none_of_nw (hr : EnvRep st V img e) {T : Handle} {v : NodeN} (hT : st.node? T = some (.n v)) (ho : nw img.us T = 0) :
    V.base.findH st T = none := by
  have h := (hr.word T v hT).1.mpr ho
  unfold EnvT.findH; rw [h]

/-- A record of kind 4 is a structure's. -/
theorem ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c) (hk : kindOf ws o = 4) : ∃ cv caps, c = .indInfo cv caps := by
  have h5 := h.2.2.2.2
  unfold kindOf at hk
  cases c <;> simp only [KindAt] at h5
  case indInfo cv caps => exact ⟨cv, caps, rfl⟩
  all_goals (have := h5; simp_all)

end Env

section Loop

variable [XHost]

/-- The registers that the tests of a constructor leave alone. -/
structure SameT (q₀ q : MachineData) : Prop where
  rbx : q.regs.rbx = q₀.regs.rbx
  rbp : q.regs.rbp = q₀.regs.rbp
  rsp : q.regs.rsp = q₀.regs.rsp
  r12 : q.regs.r12 = q₀.regs.r12
  r13 : q.regs.r13 = q₀.regs.r13
  r14 : q.regs.r14 = q₀.regs.r14
  r15 : q.regs.r15 = q₀.regs.r15
  rsi : q.regs.rsi = q₀.regs.rsi
  df : q.df = q₀.df

omit [XHost] in
theorem SameT.refl (q : MachineData) : SameT q q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [XHost] in
theorem SameT.trans {a b c : MachineData} (h1 : SameT a b) (h2 : SameT b c) : SameT a c :=
  ⟨h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp, h2.rsp.trans h1.rsp, h2.r12.trans h1.r12, h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15,
    h2.rsi.trans h1.rsi, h2.df.trans h1.df⟩

set_option maxHeartbeats 1600000 in
/-- **The loop `wm_run__ctor_ty`**: `k + 1` arrows are to come from the type `cur`. -/
theorem ty_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {T : MachineState → Prop} {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    {F : SepProp} {q₀ : MachineData} (hRd : RdOK q₀.regs.r15.toBitVec (4 * img.us.length)) (k : Nat) :
    ∀ (cur : Nat) (q : MachineData), SameT q₀ q → q.regs.rdx.toBitVec.toNat = cur → q.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (k + 1)) → k < 2 ^ 32 →
      LiveE st cur →
      (Red.peelPisS st (k + 1) cur = none → ∀ q', SameT q₀ q' → ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__stop") q'
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q₀.regs.r15.toBitVec img.us ∗ F))) →
      ((Red.peelPisS st (k + 1) cur).isSome → ∀ q', SameT q₀ q' → ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__ctor_ok") q'
        (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q₀.regs.r15.toBitVec img.us ∗ F))) →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__ctor_ty") q (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q₀.regs.r15.toBitVec img.us ∗ F)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro cur q hs hdx hcx hk32 hl hstop hgo
    refine exit_runs (fun m0 hm0 => ?_)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
    obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts hok hl
    have hRd' : RdOK q.regs.r15.toBitVec (4 * img.us.length) := by rw [hs.r15]; exact hRd
    rw [← hs.r15] at hm0
    have hdx' : q.regs.rdx.toBitVec.toNat + 3 ≤ img.us.length := by omega
    xgoto hk hm0
    xrun hk stops ["wm_run__stop", "wm_run__ctor_ok", "wm_run__ctor_ty"]
    case ht =>
      rename_i h7
      rw [hdx] at h7
      have ht7 := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_not hok.arena hv (by decide) h7
      have hnf : ∀ a b, v ≠ .forallE a b := by rintro a b rfl; exact ht7 rfl
      refine ExitS_congr rfl rfl (by rw [hs.r15]) (hstop (ConLecheX86.F2.Prove.F7.ReduceProj.peel_other hv hnf k) _ (hs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
    case ht =>
      rename_i h7 hz
      rw [hdx] at h7
      have ht7 := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hv (by decide) h7
      obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, v = .forallE ty bd := by
        cases v <;> simp [tagOf] at ht7 <;> exact ⟨_, _, rfl⟩
      obtain ⟨-, hbd, -, hlbd⟩ := ConLecheX86.F2.Prove.F7.ReduceProj.forall_kids2 hok.wf hv
      obtain ⟨-, hfl, -, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
      have hpk : img.us.getD (cur + 2) 0 = BitVec.ofNat 32 bd := hfl.2
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [hcx] at hz; exact absurd hz (by decide)
      have hpe : Red.peelPisS st (k + 1) cur = Red.peelPisS st (k - 1 + 1) bd := by
        rw [ConLecheX86.F2.Prove.F7.ReduceProj.peel_forall hv]; congr 1; omega
      refine ExitS_congr rfl rfl (by rw [hs.r15]) (ih (k - 1) (by omega) bd _ (hs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ?_ ?_ (by omega) hlbd
        (fun h => hstop (hpe.trans h)) (fun h => hgo (by rw [hpe]; exact h)))
      · show (BitVec.setWidth 64 (img.us.getD (q.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = bd
        rw [hdx, show img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 bd from hpk, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · show q.regs.rcx.toBitVec - 4#64 = _
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case ind.h.hf.h.h.hf =>
      rename_i h7 hz
      rw [hdx] at h7
      have ht7 := ConLecheX86.F2.Prove.F7.ReduceProj.tag8_is hok.arena hv (by decide) h7
      obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, v = .forallE ty bd := by
        cases v <;> simp [tagOf] at ht7 <;> exact ⟨_, _, rfl⟩
      have hk0 : k = 0 := by
        rw [hcx] at hz; have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_ofNat] at this; omega
      subst hk0
      refine ExitS_congr rfl rfl (by rw [hs.r15]) (hgo ?_ _ (hs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      rw [ConLecheX86.F2.Prove.F7.ReduceProj.peel_forall hv]; rfl

end Loop

end ConLecheX86.F2.Prove.Head
