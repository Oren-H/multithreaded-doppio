import ConLecheX86.F2.Prove.F9.UcTopCuts
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Kit.Atoms
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
/-! # `unres_class`: the entry region -/

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.Uc.CrForm
open ConLecheX86.F2.Prove.F9.UcCode
open ConLecheX86.F2.Prove.F9.UcCodeR (code)
open ConLecheX86.Prove.Kit

open Lean Meta Elab Tactic in
/-- `xatomE v as y with h`: the one computed value of a stepped record in the goal that is `v` (up to
reducible unfolding) becomes the atom `y`, with `h : v = y` (`atomize`, one value, named). -/
elab "xatomE " e:term " as " y:ident " with " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let vals ← collectVals t #[]
  let v ← instantiateMVars (← Term.elabTerm e none)
  let mut found : Option Expr := none
  for c in vals do
    if found.isNone && c == v then found := some c
  for c in vals do
    if found.isNone && c.getAppFn == v.getAppFn then
      if ← withReducibleAndInstances (isDefEq c v) then found := some c
  for c in vals do
    if found.isNone && c.getAppFn == v.getAppFn then
      if ← isDefEq c v then found := some c
  match found with
  | some c => replaceMainGoal [← atomize g c y.getId h.getId]
  | none => throwError "xatomE: no computed value {v} in the goal"

namespace ConLecheX86.F2.Prove.F9.Uc.R2.Top.UcTopEntry
open ConLecheX86.F2.Prove.F9.Uc.Top ConLecheX86.F2.Prove.F9.Uc.R2.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

variable [XHost]

theorem wpS_weak {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (hP : P ⊢ P') (h : X86WP.wpS p Q E s (Satisfies P')) :
    X86WP.wpS p Q E s (Satisfies P) :=
  fun m hm => h m (SepProp.Satisfies.mono hP hm)

omit [XHost] in
theorem cells4 (a1 a2 a3 a4 v1 v2 v3 v4 : BitVec 64) (P : SepProp) :
    (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ P ⊢
      memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ P :=
  SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.entails_refl _))))

omit [XHost] in
theorem fr_mk {x : CArgs} {t u : MachineData} (h1 : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64)
    (h2 : u.regs.rbp.toBitVec.toNat = x.h) (h3 : u.regs.r12.toBitVec = baseW x.e)
    (h4 : u.regs.rbx.toBitVec = x.A + 5242880#64) (h5 : u.regs.r14 = t.regs.r14) (h6 : u.regs.r15 = t.regs.r15)
    (h7 : u.df = false) (h8 : Kept t u) : Fr x t u :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- An end of `unres_class` at `cl_exhausted` (a callee's give-up): the contract's outcome, as the region's
target. -/
theorem uc_end {x : CArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {a : Int64} {n : Nat}
    (hg : GiveUpAt t a s.noMem) (ha : a = Kraken.Labels.label! "cl_exhausted")
    (hm : s.dmem ⊨ anyHeap ∗ R) :
    Runs a s ((cuts x R ra t).Tgt (ucTopC.Outcome 0 x R ra t) n) :=
  Runs.done (Or.inl (Or.inr ⟨⟨hg, Or.inl ha⟩, hm⟩))

omit [XHost] in
theorem kept_mk {t u : MachineData} (h1 : X86WP.Mech.keptC 0 = 0) (h2 : X86WP.Mech.keptC 1 = 0)
    (h3 : X86WP.Mech.keptC 2 = 0) (h4 : X86WP.Mech.keptC 3 = 0) : Kept t u := ⟨h1, h2, h3, h4⟩

/-- `sete` after `cmpq $0, S_OVL_N(%r14)` leaves `r12` at the view flag `baseW`. -/
theorem base_flag {e : EnvImg} (h : e.n ≤ COVL) :
    (0#64).replaceLow (BitVec.ofNat 8 (BitVec.ofNat 64 e.n == 0#64).toNat) = baseW e := by
  have hz : (BitVec.ofNat 64 e.n == 0#64) = decide (e.n = 0) := by
    rcases Nat.eq_zero_or_pos e.n with h0 | h0
    · simp only [h0]; rfl
    · have hne : BitVec.ofNat 64 e.n ≠ 0#64 := by
        intro he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
        simp only [COVL] at h
        lia
      simp only [beq_eq_false_iff_ne.mpr hne, Nat.ne_of_gt h0, decide_false]
  rw [hz]
  by_cases h0 : e.n = 0
  · simp only [h0, decide_true, baseW, F2.Prove.F9.Cr.baseW, if_pos rfl]; rfl
  · simp only [h0, decide_false, baseW, F2.Prove.F9.Cr.baseW, if_neg h0]; rfl

/-- The ghost values of `lit_ok` at the call. -/
def litArgsT (x : CArgs) : ConLecheX86.F2.Prove.F7.LitC.Args := ⟨x.st, x.V, x.img, x.e, x.f, x.lr, x.hs⟩

omit [XHost] in
/-- The stack area up to `r`: the call's return slot, the callee's 16 bytes, the area below them. -/
theorem split24 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 16) 16 ∗
        memRegion lo ((r - 24#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split1 (by lia), memRegion_split_below (lo := lo) (r := r - 8#64) (n := 16) (by lia), e8, e24]
  rfl

set_option maxHeartbeats 4000000 in
/-- **`unres_class`' entry region**: the prologue, the call `lit_ok(2)` (are string literals readable at the view), and
the two ways on. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k)
    (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (ucTopC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hent⟩ := hpre
  obtain ⟨hargsT, haccT, hal16, hretT⟩ := id hent
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hargs0 := hargsT
  have hacc0 := haccT
  simp only [ucTopC, TopArgs] at hargs0
  simp only [ucTopC, TopAcc] at hacc0
  obtain ⟨h14, h15, hdi, himg, henv, hnode, hhn, hhw, hhs, hsl, halen, hstm, hlim, hrsp96, hA, hfu⟩ := hargs0
  obtain ⟨hsB, hsE, hsH, hs56, hs532, hs928, hsA, hsa⟩ := hacc0
  have h32 : @LT.lt Nat _ x.h (2 ^ 32) := by
    obtain ⟨v, hv⟩ := hnode
    obtain ⟨ent, hent', -⟩ := node?_eq_some hv
    exact Nat.lt_of_lt_of_le (lt_top_of_nodes himg.wf hent') (Nat.le_trans himg.wf.top_le himg.wf.cap_le)
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    rw [hregs, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt h32,
      Nat.mod_eq_of_lt (by lia)]
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hsa' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hspb]; exact hsa
  have hrsp96' : x.lo.toNat + 96 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspb]; exact hrsp96
  have hwr : ∀ n : Nat, n ≤ 96 → WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 n) 8 := by
    intro n hn
    refine hsa'.2.2.within ?_
    have h1 := s.regs.rsp.toBitVec.isLt
    have h2 := x.lo.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr 8 (by lia)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr 16 (by lia)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr 24 (by lia)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr 32 (by lia)
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr 40 (by lia)
  have hS4096 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact hsB.state
  have h14r : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15r : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hlo40 : x.lo.toNat + 24 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [show ucTopC.pre x t.noMem = TopCells x x.gen x.aws x.f t.regs.rsp.toBitVec from rfl]
  simp only [TopCells, F2.Prove.F9.Cr.TopCells, EnvCells]
  rw [areaTop5 x.lo t.regs.rsp.toBitVec (by lia)]
  rw [← h14s, ← h15s, ← hsp]
  xrun hk
  xatomE x.A + 5242880#64 as vbx with hvbx
  xatomE @Flags.add .W64 (5242880#64) x.A as vst with hvst
  xcallHe hL with (litArgsT x) (frame := F1)
  case hd => lia
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    have h1 := s.regs.rsp.toBitVec.isLt
    have h2 : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspb]; exact hal16
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  case hdf => exact hdf
  case hacc =>
    refine ⟨?_, hsE, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h14s, h15s]; exact hsB
    · show RdOK (s.regs.r14.toBitVec + 8192#64) 16384
      rw [h14s]; have h := hsH; rw [hhn.1] at h; exact h
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hsa'.below (n := 48) (by lia)).guard (slack := 16) (by
      have h1 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 48).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
        have := s.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      lia)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.LitC.litOkX, ConLecheX86.F2.Prove.F7.LitC.Cells, litArgsT, EnvCells, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [ConLecheX86.F2.Prove.F7.LitC.words32_eq, split24 (lo := x.lo) (r := s.regs.rsp.toBitVec - 40#64) hlo40]
    xent
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, ha⟩ := hends
    have hg' : GiveUpAt t a' s'.noMem := by
      refine GiveUpAt.trans hg (by xn h14r) (by xn h15r) (kept_mk ?_ ?_ ?_ ?_)
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    repeat (first | exact uc_end hg' ha hm' | replace hm' := anyAbs hm')
  case hargs =>
    refine ⟨⟨himg, henv, hfu, hhn.1, hhn.2.2⟩, Or.inr (Or.inl rfl), ?_, hhn.2.1⟩
    xnormt
  case hret =>
    intro s2 hres
    have hr : s2.regs.rax.toBitVec = if strLitH x.st x.V x.V.wk then 1#64 else 0#64 := by
      rw [← litOk_eq hhw]; exact hres
    simp only [ConLecheX86.F2.Prove.F7.LitC.litOkX]
    refine wpS_open1 (fun f1 hf1 => ?_)
    have hf1' : f1 ≤ x.f := hf1
    refine wpS_weak (P' := UMem x R ra t x.gen x.aws f1) ?_ ?_
    ·
      refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _)
        (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
          (cells4 _ _ _ _ _ _ _ _ _)))) ?_
      simp only [UMem, TopCells, UFrame, ConLecheX86.F2.Prove.F7.LitC.Cells, litArgsT, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, h14s, h15s]
      rw [← hspb, ConLecheX86.F2.Prove.F7.LitC.words32_eq,
        split24 (lo := x.lo) (r := s.regs.rsp.toBitVec - 40#64) hlo40]
      xent
    cases hb : strLitH x.st x.V x.V.wk
    ·
      rw [hb] at hr
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr] at h; exact absurd h (by decide))
      xcut (.str f1)
      · refine ⟨fr_mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ (kept_mk ?_ ?_ ?_ ?_), hent, hb, hf1'⟩
        · xnormt; rw [hspb]
        · xnormt; exact hdi32
        · xnormt; exact base_flag henv.n_le
        · xnormt; exact hvbx.symm
        · xn h14r
        · xn h15r
        · first | rfl | (xnormt <;> rfl)
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xsep hm
      all_goals first | decide | lia
    ·
      rw [hb] at hr
      xrun hk
      all_goals try (exfalso; rename_i h; rw [hr] at h; first | exact absurd h (by decide) | exact h rfl)
      xcut (.men x.gen x.aws f1)
      · refine ⟨fr_mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ (kept_mk ?_ ?_ ?_ ?_), hent, ucExit_strOk hb, halen, hstm, hf1'⟩
        · xnormt; rw [hspb]
        · xnormt; exact hdi32
        · xnormt; exact base_flag henv.n_le
        · xnormt; exact hvbx.symm
        · xn h14r
        · xn h15r
        · first | rfl | (xnormt <;> rfl)
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
      · xsep hm
      all_goals first | decide | lia

end ConLecheX86.F2.Prove.F9.Uc.R2.Top.UcTopEntry
