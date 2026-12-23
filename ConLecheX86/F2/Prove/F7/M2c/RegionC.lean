import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.Forms
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.M3a.Iota
import ConLecheX86.M3a.RedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.M2c
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.M2c
open ConLecheX86.Model.M3c (mkConstHF2 mkProjHF2)

namespace ConLecheX86.F2.Prove.F7.M2c.RegionC
open_if_ns ConLecheX86.Prove

/-! ## L5: `mkAppRange` over a buffer is `mkAppN` over its prefix -/

/-! ## The loop's model: one projection per pass -/

/-- `andq $-16`: the round-down to a multiple of 16. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-- The buffer's size for `n` u32 cells: `4 n` rounded up to 16 (what `leaq 15(,%rcx,4)`, `andq $-16` compute). -/
def need (n : Nat) : Nat := (4 * n + 15) / 16 * 16

theorem need_eq (n : Nat) : 16 * ((4 * n + 15) / 16) = need n := by unfold need; omega

/-- **The size the text computes** (`movq 120(%rbp), %rcx; addq %rbx, %rcx; leaq 15(,%rcx,4), %rcx;
andq $-16, %rcx`), for `k, extra < 2^32`. -/
theorem room_rcx {r : BitVec 64} {n : Nat} (hr : r.toNat = 4 * n + 15) :
    (r &&& 18446744073709551600#64).toNat = need n := by
  rw [and_m16_toNat, hr, need_eq]

/-! ## The buffer's cells -/

theorem bytesW32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

/-- Four owned bytes are one u32 cell of some value. -/
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- **An owned region of `4 k` bytes is `k` u32 cells** of some values (what `spine_fill`'s contract asks of the
buffer: `old` with `old.length = k`). -/
theorem region_words32 : ∀ (k : Nat) (a : BitVec 64), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a old
  | 0, a, _ => by
    rw [Nat.mul_zero, memRegion_zero]
    refine SepProp.entails_trans ?_ (sepExists_intro ([] : List (BitVec 32)))
    rw [pure_sepConj_of_true (show ([] : List (BitVec 32)).length = 0 from rfl), Store.pointsToWords32_nil]
    exact SepProp.entails_refl _
  | k + 1, a, hb => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), memRegion_four,
      sepExists_sepConj_left]
    refine sepExists_elim fun v => ?_
    refine SepProp.entails_trans (sepConj_mono_right (region_words32 k (a + BitVec.ofNat 64 4) (by omega))) ?_
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun old => ?_
    refine SepProp.entails_trans ?_ (sepExists_intro (v :: old))
    rw [sepConj_pure_left_comm, Store.pointsToWords32_cons]
    intro h hh
    rw [pure_sepConj] at hh ⊢
    exact ⟨by rw [List.length_cons, hh.1], hh.2⟩

/-! ## Small rules of the regions -/

/-- Any assertion beside the frame weakens to `anyHeap` (a give-up's memory). -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A ghost value bound by `∃∗` in the memory. -/
theorem wpS_sepEx [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {α : Type} {P : α → SepProp} (h : ∀ a, wpS p Q E s (SepProp.Satisfies (P a))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ a, P a)) :=
  fun m ⟨hh, ⟨a, ha⟩, hk⟩ => h a m ⟨hh, ha, hk⟩

/-- A pure fact in the memory. -/
theorem wpS_pureL [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨hh, h1, hk⟩ := hm
  rw [pure_sepConj] at h1
  exact h h1.1 m ⟨hh, h1.2, hk⟩

/-- An owned region of `4 k` bytes in front of the memory: `k` u32 cells of some values. -/
theorem wpS_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {B : SepProp} {a : BitVec 64} {k : Nat} (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 a old ∗ B))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a (4 * k) ∗ B)) := by
  refine wpS_ent (sepConj_mono_left (region_words32 k a hk)) ?_
  rw [sepExists_sepConj_left]
  refine wpS_sepEx fun old => ?_
  rw [sepConj_assoc]
  exact wpS_pureL fun hl => h old hl

theorem fb16 {r : Nat} (h : r % 16 = 8) (h2 : 168 ≤ r) : (r - 168) % 16 = 0 := by omega

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

/-- A stack area keeps below a lower stack pointer. -/
theorem area_le [XHost] {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat)
    (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' :=
  ⟨h1, by have := h.2.1; omega, fun j hj => h.2.2 j (by omega)⟩

theorem ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

theorem bufRest_eq (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (major : Handle) (mode extra : Nat)
    (rlc T ust : Handle) (margs : List Handle) (cnP : Nat) (tmaj : Handle) :
    bufRest fe eager k d major mode extra rlc T ust margs cnP tmaj =
      projRest fe eager k d major mode extra 0 [] rlc T ust margs cnP tmaj := by
  simp only [bufRest, projRest, List.range_eq_range', Nat.sub_zero, List.nil_append]

theorem projRest_step {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {major : Handle} {mode extra i : Nat}
    {ps : List Handle} {rlc T ust : Handle} {margs : List Handle} {cnP : Nat} {tmaj : Handle} {p : Handle}
    {σ σ1 : RState} (hi : i < extra) (h : Red.mkEF2 (.proj T i major) σ = .ok (p, σ1)) :
    projRest fe eager k d major mode extra i ps rlc T ust margs cnP tmaj σ =
      projRest fe eager k d major mode extra (i + 1) (ps ++ [p]) rlc T ust margs cnP tmaj σ1 := by
  unfold projRest
  rw [show extra - i = (extra - (i + 1)) + 1 by omega, List.range'_succ]
  simp only [projNodesHF2, bind, StateT.bind, Except.bind, h, Pure.pure, StateT.pure, Except.pure]
  cases projNodesHF2 T major (List.range' (i + 1) (extra - (i + 1))) σ1 with
  | error e => rfl
  | ok q => simp only [List.append_assoc, List.singleton_append]

theorem projRest_done {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {major : Handle} {mode extra : Nat}
    {ps : List Handle} {rlc T ust : Handle} {margs : List Handle} {cnP : Nat} {tmaj : Handle} {h : Handle}
    {σ σ1 : RState} (hc : Red.mkEF2 (.const rlc ust) σ = .ok (h, σ1)) :
    projRest fe eager k d major mode extra extra ps rlc T ust margs cnP tmaj σ =
      appRest fe eager k d major mode h margs cnP tmaj ps σ1 := by
  unfold projRest afterProjs
  rw [Nat.sub_self, List.range'_zero]
  simp only [projNodesHF2, bind, StateT.bind, Except.bind, hc, Pure.pure, StateT.pure, Except.pure,
    List.append_nil]

/-- The children of a live const node: a name and a level list, below it. -/
theorem const_kids {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    (st.decodeN c).isSome ∧ (st.decodeLs us).isSome ∧ c < h ∧ us < h := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  unfold below at hN hL
  split at hN
  · split at hL
    · exact ⟨by rw [hN]; rfl, by rw [hL]; rfl, ‹_›, ‹_›⟩
    · cases hL
  · cases hN

theorem name_decodes {st : Store} (hwf : st.WF) {h : Handle} (hn : IsNameN st h) : (st.decodeN h).isSome := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hv
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  exact hd

/-! ## The spine's and the mode's facts carry over a grown store -/

theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') (h n : Nat) {r : Nat}
    (hr : Red.numArgsS st h n = some r) : Red.numArgsS st' h n = some r := by
  rw [Red.numArgsS.eq_def] at hr ⊢
  cases hv : st.viewE? h with
  | none => rw [hv] at hr; cases hr
  | some v =>
    rw [hv] at hr; rw [hx.viewE? hv]
    cases v with
    | app f a =>
      dsimp only at hr ⊢
      by_cases hf : f < h
      · rw [if_pos hf] at hr ⊢; exact numArgsS_ext hx f (n + 1) hr
      · rw [if_neg hf] at hr; cases hr
    | _ => exact hr
termination_by h

theorem appArgsAccS_ext {st st' : Store} (hx : st.Ext st') (h : Nat) (acc : List Handle) {r : List Handle}
    (hr : Red.appArgsAccS st h acc = some r) : Red.appArgsAccS st' h acc = some r := by
  rw [Red.appArgsAccS.eq_def] at hr ⊢
  cases hv : st.viewE? h with
  | none => rw [hv] at hr; cases hr
  | some v =>
    rw [hv] at hr; rw [hx.viewE? hv]
    cases v with
    | app f a =>
      dsimp only at hr ⊢
      by_cases hf : f < h
      · rw [if_pos hf] at hr ⊢; exact appArgsAccS_ext hx f (a :: acc) hr
      · rw [if_neg hf] at hr; cases hr
    | _ => exact hr
termination_by h

theorem appFnS_ext {st st' : Store} (hx : st.Ext st') (h : Nat) {r : Handle}
    (hr : Red.appFnS st h = some r) : Red.appFnS st' h = some r := by
  rw [Red.appFnS.eq_def] at hr ⊢
  cases hv : st.viewE? h with
  | none => rw [hv] at hr; cases hr
  | some v =>
    rw [hv] at hr; rw [hx.viewE? hv]
    cases v with
    | app f a =>
      dsimp only at hr ⊢
      by_cases hf : f < h
      · rw [if_pos hf] at hr ⊢; exact appFnS_ext hx f hr
      · rw [if_neg hf] at hr; cases hr
    | _ => exact hr
termination_by h

theorem G2ok_step [XHost] {σ σ1 : RState} {g : G1} {mode : Nat} {tb? : Option ProjTableH} {g2 : G2}
    (hx : σ.store.Ext σ1.store) (h : ConLecheX86.F2.Prove.F7.M2c.G2.ok σ g mode tb? g2) : ConLecheX86.F2.Prove.F7.M2c.G2.ok σ1 g mode tb? g2 := by
  obtain ⟨h1, h2, h3, ⟨hd, h4, h5⟩, h6⟩ := h
  exact ⟨LiveE.ext hx h1, numArgsS_ext hx _ _ h2, appArgsAccS_ext hx _ _ h3, ⟨hd, appFnS_ext hx _ h4,
    hx.viewE? h5⟩, h6⟩

/-- The buffer with one more cell written at the end of its written part. -/
theorem buf_snoc (a : BitVec 64) (ws : List (BitVec 32)) (w : BitVec 32) (sz : Nat) :
    ((ConLecheX86.Prove.Store.pointsToWords32 a ws) ∗ ((a + BitVec.ofNat 64 (4 * ws.length)) ↦₃₂ w ∗
      memRegion (a + BitVec.ofNat 64 (4 * ws.length) + BitVec.ofNat 64 4) (sz - 4 * ws.length - 4))) =
    Buf a (ws ++ [w]) sz := by
  unfold Buf
  rw [Store.pointsToWords32_append, Store.pointsToWords32_cons, Store.pointsToWords32_nil, sepConj_emp,
    sepConj_assoc, List.length_append, List.length_singleton]
  have e1 : a + BitVec.ofNat 64 (4 * (ws.length + 1)) = a + BitVec.ofNat 64 (4 * ws.length) + BitVec.ofNat 64 4 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * (ws.length + 1) = 4 * ws.length + 4 by omega]
  rw [e1, show sz - 4 * (ws.length + 1) = sz - 4 * ws.length - 4 by omega]

section Outs

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- A callee's give-up is `major_to_ctor`'s. -/
theorem outM_end_of {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) MTA} {R : SepProp} {ra : Int64} {t t' st : MachineData}
    {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ R) :
    (majorToCtorC W K n).Outcome 0 y R ra t ⟨st, pc⟩ := by
  rw [majorToCtorC, ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ h h14 h15 hk hm

end Outs

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
elab "xenter_at " hk:term:max lab:str hm:ident : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let l ← normLabel (mkStrLit lab.getString)
  let some j := bs.byLabel[l]? |
    throwError "xenter_at: no block of the function starts with the label {lab.getString}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let he ← Term.exprToSyntax bl.hend
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? hm.getId | throwError "xenter_at: no hypothesis {hm.getId}"
    let ctx ← X86WP.Tac.mkNormCtx
    let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars d.type)
    match ← applySimpResultToLocalDecl g d.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
    | some (_, g') => return g'
    | none => return g
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| show X86WP.Runs (Kraken.Labels.label! $lab) _ _))
    evalTactic (← `(tactic|
      refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hm ?_))

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

set_option maxHeartbeats 8000000 in
theorem r_buf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg VW) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t) (.buf σ x φ g mode tb? g2) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hls, hm⟩ := hmem
  obtain ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, hg1, hsp, hmode, hg2, hbx⟩ := hpre
  have hacc : KAcc VW y.S y.B x := hacc0.of_geom hgeo
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; omega
  have hfb : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by
    simp only [fb, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by omega)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  simp only [MemF, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell] at hm
  rw [← hbp, hS, hB] at hm
  xenter_at hk "major_to_ctor__buf" hm
  xrun hk
  ·
    xend
    rw [majorToCtorC, ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ ?_
    · exact h14
    · exact h15
    · exact hdf
    · exact hkept
    · exact end_any hm (by xent)
  ·
    xend
    rw [majorToCtorC, ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
    refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ ?_
    · exact h14
    · exact h15
    · exact hdf
    · exact hkept
    · exact end_any hm (by xent)
  rename_i hG2 hG3
  obtain ⟨hlt, hnum, happ, -, hk32, hx32, -⟩ := id hg2
  have hl120 : l.w120 = BitVec.ofNat 64 g2.margs.length := hls.2.2
  have hcn : ((s.regs.rbx.toBitVec + l.w120) * 4#64 + 15#64).toNat = 4 * (g2.margs.length + g2.extra) + 15 := by
    rw [hl120]; bv_omega
  have hc := room_rcx hcn
  rw [show need (g2.margs.length + g2.extra) = bsz (g2.margs.length + g2.extra) from rfl] at hc
  have hlim := ult_false hG2
  have hroom := ult_false hG3
  have hkx : g2.margs.length + g2.extra < 2 ^ 33 := by omega
  have hb1 : 4 * (g2.margs.length + g2.extra) ≤ bsz (g2.margs.length + g2.extra) := by unfold bsz; omega
  have hb16 : bsz (g2.margs.length + g2.extra) % 16 = 0 := by unfold bsz; omega
  have hb2 : bsz (g2.margs.length + g2.extra) < 2 ^ 36 := by unfold bsz; omega
  have hcE : (s.regs.rbx.toBitVec + l.w120) * 4#64 + 15#64 &&& 18446744073709551600#64 =
      BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) :=
    BitVec.eq_of_toNat_eq (by rw [hc, BitVec.toNat_ofNat]; omega)
  rw [hcE] at hroom
  have hsl : (s.regs.rsp.toBitVec - y.lim).toNat = s.regs.rsp.toBitVec.toNat - y.lim.toNat := by
    rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hlim)]
  rw [hsl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hroom
  rw [hsp] at hroom hlim
  have hfb16 : (fb t).toNat % 16 = 0 := by rw [hfb]; exact fb16 halt (by omega)
  have hlo_b : y.lo.toNat + bsz (g2.margs.length + g2.extra) ≤ (fb t).toNat := by
    unfold cStackSlack at hlolim; omega
  have hbufN : (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))).toNat =
      (fb t).toNat - bsz (g2.margs.length + g2.extra) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsplit2 := memRegion_split (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)))
    (4 * g2.margs.length) (bsz (g2.margs.length + g2.extra) - 4 * g2.margs.length) (by omega)
  rw [show 4 * g2.margs.length + (bsz (g2.margs.length + g2.extra) - 4 * g2.margs.length) =
    bsz (g2.margs.length + g2.extra) by omega] at hsplit2
  rw [hcE, hsp, hbp]
  rw [hbp] at hm
  refine wpS_ent (P' := memRegion (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)))
      (4 * g2.margs.length) ∗
    KAt VW y x φ emp (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)))
      (Fr ra t l ∗ memRegion (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra)) +
        BitVec.ofNat 64 (4 * g2.margs.length)) (bsz (g2.margs.length + g2.extra) - 4 * g2.margs.length) ∗ R))
    ?_ ?_
  · simp only [KAt, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hS, hB, memRegion_split_below (n := bsz (g2.margs.length + g2.extra)) hlo_b, hsplit2, hbufN]
    xent
  refine wpS_words (by omega) fun old hold => ?_
  have ht32 : g2.tmaj < 2 ^ 32 := hlt.lt32 hrep.1.wf
  have hal16 : (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))).toNat % 16 = 0 := by rw [hbufN]; omega
  have hwr : WrOK (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))) (4 * g2.margs.length) := by
    refine WrOK.within hareat.2.2 ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbufN]; omega), hbufN]; omega
  have harea8 : StackArea y.lo ((fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))) - 8#64) := by
    have e : ((fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))) - 8#64).toNat = (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))).toNat - 8 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbufN]; unfold cStackSlack at hlolim; simp; omega)]; rfl
    exact area_le hareat (by rw [e, hbufN]; unfold cStackSlack at hlolim; omega) (by rw [e, hbufN]; omega)
  refine wpS_callSpineFill VW (F := Fr ra t l ∗ memRegion ((fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))) + BitVec.ofNat 64 (4 * g2.margs.length))
      (bsz (g2.margs.length + g2.extra) - 4 * g2.margs.length) ∗ R) (by xtgt) hsf y x σ φ emp g2.tmaj (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))) g2.margs.length old ?hmem ?h14 ?h15 ?hrdi
    ?hrsi ?hrdx ?he ?hk ?hold ?hbuf ?hwr ?hrep ?hacc ?harea ?hlo8 ?hal ?hdf ?hret
  case hmem => simp only [KAt]; xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hrdi =>
    have e : l.w64.toNat = g2.tmaj := by
      rw [hls.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ht32 (by decide))]
    exact zext32 e ht32
  case hrsi => rfl
  case hrdx =>
    show l.w120.toNat = _
    rw [hl120, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk32 (by decide))]
  case he => exact hlt
  case hk => exact hnum
  case hold => exact hold
  case hbuf => rw [hbufN]; omega
  case hwr => exact hwr
  case hrep => exact hrep
  case hacc => exact hacc
  case harea => exact harea8
  case hlo8 => show y.lo.toNat + 8 ≤ (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))).toNat; rw [hbufN]; unfold cStackSlack at hlolim; omega
  case hal => exact hal16
  case hdf => exact hdf
  case hret =>
    intro s1 args hargs
    rw [happ] at hargs
    cases hargs
    xrun hk
    xcut (.proj σ x φ g mode tb? g2 0 [])
    case pre =>
      refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, rfl,
        hkept, ?_, hrep, hgeo, hext, hφ, hext_pk⟩, hg1, hmode, hg2, rfl, rfl, ?_, hbx, trivial, Nat.zero_le _, rfl,
        fun p hp => absurd hp (List.not_mem_nil), ?_⟩
      · rw [hmod, bufRest_eq]
      · rw [hbufN]; omega
      · omega
    case mem =>
      refine ⟨l, hla, hlr, hl104, hls, ?_⟩
      refine SepProp.Satisfies.mono ?_ hm
      simp only [KAt, MemB, Buf, cells32, List.append_nil, List.length_map]
      xent
    case meas =>
      show 4 + (g2.extra - 0) < 2 ^ 33
      omega

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n np nk : Nat) (hnp : np ≤ 65536)
    (hnk : nk ≤ 65536)
    (hmp : (mkProjK VW np).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hmc : (mkConstK VW nk).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg VW) (φ : Nat) (g : G1) (mode : Nat) (tb? : Option ProjTableH) (g2 : G2) (i : Nat)
    (ps : List Handle) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t)
      (.proj σ x φ g mode tb? g2 i ps) := by
  intro s hpre m hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hls, hm⟩ := hmem
  obtain ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, hg1, hmode, hg2, hsp, h12, hlimr, hbx, h13, hie, hpsl, hpsv, hnw⟩ := hpre
  have hacc : KAcc VW y.S y.B x := hacc0.of_geom hgeo
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; omega
  have hfb : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by
    simp only [fb, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by omega)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  simp only [MemB, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell] at hm
  rw [← hsp, ← h12, ← hbp, hS, hB] at hm
  obtain ⟨hlt, hnum, happ, ⟨hd, hhd, hvd⟩, hk32, hx32, hm2, -⟩ := id hg2
  obtain ⟨-, -, -, -, -, hc32, hT32, hP32, hnc, hnT⟩ := id hg1
  have hwf := hrep.1.wf
  have hTd : (σ.store.decodeN g.T).isSome := name_decodes hwf (hnT.ext hext)
  have hcd : (σ.store.decodeN g.rl.ctor).isSome := name_decodes hwf (hnc.ext hext)
  have hmaj : LiveE σ.store y.a.m := hregs0.2.2.2.2.1.ext hext
  have hm32 : y.a.m < 2 ^ 32 := hmaj.lt32 hwf
  obtain ⟨-, hust, -, hud⟩ := const_kids hwf hvd
  have hd32 : hd < 2 ^ 32 := (show LiveE σ.store hd by rw [LiveE, hvd]; rfl).lt32 hwf
  have hb2 : bsz (g2.margs.length + g2.extra) < 2 ^ 36 := by unfold bsz; omega
  have hb1 : 4 * (g2.margs.length + g2.extra) ≤ bsz (g2.margs.length + g2.extra) := by unfold bsz; omega
  have hb16 : bsz (g2.margs.length + g2.extra) % 16 = 0 := by unfold bsz; omega
  have hbN : (fb t - BitVec.ofNat 64 (bsz (g2.margs.length + g2.extra))).toNat = (fb t).toNat - bsz (g2.margs.length + g2.extra) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hspN : s.regs.rsp.toBitVec.toNat = (fb t).toNat - bsz (g2.margs.length + g2.extra) := by rw [hsp, hbN]
  have hrsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hspN]; unfold cStackSlack at hlolim; simp; omega)]; rfl
  have hfb16 : (fb t).toNat % 16 = 0 := by rw [hfb]; exact fb16 halt (by omega)
  xenter_at hk "major_to_ctor__proj" hm
  xrun hk
  ·
    rename_i hne
    have hi : i < g2.extra := by
      have : s.regs.r13.toBitVec ≠ s.regs.rbx.toBitVec := by simpa using hne
      have h' : i ≠ g2.extra := fun he => this (BitVec.eq_of_toNat_eq (by rw [h13, hbx, he]))
      omega
    xcallK hmp with (ConLecheX86.F2.Prove.F7.KArgs.next VW y x σ φ (⟨g.T, i, y.a.m⟩ : HNH)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      rw [show s.regs.r12.toBitVec.toNat = s.regs.rsp.toBitVec.toNat by rw [h12]]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs =>
      have e88 : l.w88.toNat = g.T := by
        rw [hlr.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hT32 (by decide))]
      have e16 : l.w16.toNat = y.a.m := by rw [hla.2.2.1]; exact hregs0.2.2.1
      exact ⟨zext32 e88 hT32, h13, zext32 e16 hm32, hTd, hmaj⟩
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hlolim
    case hneed =>
      show y.lo.toNat + np + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hspN]; unfold cStackSlack at hlolim; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea =>
      refine area_le hareat ?_ (by rw [hrsp8, hspN]; omega)
      show y.lo.toNat ≤ _
      rw [hrsp8, hspN]; unfold cStackSlack at hlolim
      omega
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspN]; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (outM_end_of W K hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hm1' : Red.mkEF2 (.proj g.T i y.a.m) σ = .ok (v, σ1) := hm1
      have hv1 : LiveE σ1.store v := hres1.2
      have hv32 : v < 2 ^ 32 := hv1.lt32 hrep1.1.wf
      have hax : s1.regs.rax.toBitVec.toNat = v := hres1.1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, Buf]
      simp only [hS, hB]
      have hL : (cells32 (g2.margs ++ ps)).length = g2.margs.length + i := by
        simp [cells32, hpsl]
      rw [hL, show bsz (g2.margs.length + g2.extra) - 4 * (g2.margs.length + i) =
        4 + (bsz (g2.margs.length + g2.extra) - 4 * (g2.margs.length + i) - 4) by omega,
        memRegion_split _ 4 _ (by omega)]
      xstep 2
      have haddr : s.regs.r12.toBitVec + (s.regs.r13.toBitVec + l.w120) * 4#64 =
          s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * (g2.margs.length + i)) := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_add, h13, hls.2.2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
      have hfbl := (fb t).isLt
      have hea : (s.regs.r12.toBitVec + BitVec.ofNat 64 (4 * (g2.margs.length + i))).toNat =
          (fb t).toNat - bsz (g2.margs.length + g2.extra) + 4 * (g2.margs.length + i) := by
        rw [BitVec.toNat_add, h12, hspN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * (g2.margs.length + i) < 2 ^ 64)]
        omega
      have hwc : WrOK (s.regs.r12.toBitVec + (s.regs.r13.toBitVec + l.w120) * 4#64) 4 := by
        rw [haddr]
        refine WrOK.within hareat.2.2 ?_
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hea]; unfold cStackSlack at hlolim; omega), hea]
        omega
      rw [← haddr]
      xstep 1
      xrun hk
      have hw32 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hax, BitVec.toNat_ofNat]
      xcut (.proj σ1 x1 φ1 g mode tb? g2 (i + 1) (ps ++ [v]))
      case pre =>
        refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, rfl,
            hkept, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hg1,
            hmode, G2ok_step hext1 hg2, hsp, h12, hlimr, hbx, ?_, hi, ?_, ?_, hnw⟩
        · rw [hmod, projRest_step hi hm1']
        · show (s.regs.r13.toBitVec + 1#64).toNat = i + 1
          rw [BitVec.toNat_add, h13, BitVec.toNat_ofNat]
          omega
        · rw [List.length_append, hpsl]
          rfl
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact (hpsv p hp).ext hext1
          · rw [List.mem_singleton] at hp
            rw [hp]
            exact hv1
      case mem =>
        refine ⟨l, hla, hlr, hl104, hls, ?_⟩
        refine SepProp.Satisfies.mono ?_ hm
        have hcells : cells32 (g2.margs ++ (ps ++ [v])) = cells32 (g2.margs ++ ps) ++ [BitVec.ofNat 32 v] := by
          simp only [cells32, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        simp only [MemB, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hcells, ← buf_snoc, hL, ← hsp, ← hbp, h12]
        rw [h12] at haddr
        rw [← haddr, ← hw32]
        simp only [hS, hB]
        xent
      case meas =>
        show 4 + (g2.extra - (i + 1)) < 4 + (g2.extra - i)
        omega
  ·
    rename_i heq
    have hi : i = g2.extra := by
      have e : s.regs.r13.toBitVec = s.regs.rbx.toBitVec := by simpa using heq
      have e' := congrArg BitVec.toNat e
      rw [h13, hbx] at e'
      exact e'
    have e80 : l.w80.toNat = g.rl.ctor := by
      rw [hlr.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hc32 (by decide))]
    have hu32 : g2.ust < 2 ^ 32 := Nat.lt_trans hud hd32
    have e112 : l.w112.toNat = g2.ust := by
      rw [hls.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (by decide))]
    xcallK hmc with (ConLecheX86.F2.Prove.F7.KArgs.next VW y x σ φ (⟨g.rl.ctor, g2.ust⟩ : NU)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      simp only [hS, hB]
      rw [show s.regs.r12.toBitVec.toNat = s.regs.rsp.toBitVec.toNat by rw [h12]]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zext32 e80 hc32, zext32 e112 hu32, hcd, hust⟩
    case hrep => exact hrep
    case hn => show φ ≤ fuelTop; omega
    case htop => show φ ≤ fuelTop; omega
    case hlo => exact hlolim
    case hneed =>
      show y.lo.toNat + nk + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hspN]; unfold cStackSlack at hlolim; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea =>
      refine area_le hareat ?_ (by rw [hrsp8, hspN]; omega)
      show y.lo.toNat ≤ _
      rw [hrsp8, hspN]; unfold cStackSlack at hlolim
      omega
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hspN]; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (outM_end_of W K hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 h σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hm1' : Red.mkEF2 (.const g.rl.ctor g2.ust) σ = .ok (h, σ1) := hm1
      have hh1 : LiveE σ1.store h := hres1.2
      have hh32 : h < 2 ^ 32 := hh1.lt32 hrep1.1.wf
      have hax : s1.regs.rax.toBitVec.toNat = h := hres1.1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, Buf]
      simp only [hS, hB]
      xrun hk
      ·
        rename_i hne0
        have hm0 : mode ≠ 0 := by
          intro h0
          rw [hl104, h0] at hne0
          exact absurd hne0 (by decide)
        xcut (.app σ1 x1 φ1 g mode tb? g2 ps h)
        case pre =>
          refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, rfl,
            hkept, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hg1,
            hmode, G2ok_step hext1 hg2, hsp, h12, hlimr, hbx, by rw [hpsl, hi], fun p hp => (hpsv p hp).ext hext1, hh1, zext32 hax hh32, h12, trivial, ?_, hnw⟩
          · rw [hmod, hi, projRest_done hm1']
          · rw [if_neg hm0]
            show (s.regs.rbx.toBitVec + l.w120).toNat = g2.margs.length + g2.extra
            rw [BitVec.toNat_add, hbx, hls.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g2.margs.length < 2 ^ 64)]
            omega
        case mem =>
          refine ⟨l, hla, hlr, hl104, hls, ?_⟩
          refine SepProp.Satisfies.mono ?_ hm
          simp only [MemB, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell, Buf]
          rw [← hsp, ← hbp, h12]
          simp only [hS, hB]
          xent
        case meas =>
          show 3 < 4 + (g2.extra - i)
          omega
      ·
        rename_i hz
        have hm0 : mode = 0 := by
          rw [hl104] at hz
          have e := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_ofNat] at e
          omega
        xcut (.app σ1 x1 φ1 g mode tb? g2 ps h)
        case pre =>
          refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, rfl,
            hkept, ?_, hrep1, hgeo.trans hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)⟩, hg1,
            hmode, G2ok_step hext1 hg2, hsp, h12, hlimr, hbx, by rw [hpsl, hi], fun p hp => (hpsv p hp).ext hext1, hh1, zext32 hax hh32, h12, trivial, ?_, hnw⟩
          · rw [hmod, hi, projRest_done hm1']
          · rw [if_pos hm0]
            show l.w96.toNat = g.cnP
            rw [hlr.2.2.2.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hP32 (by decide))]
        case mem =>
          refine ⟨l, hla, hlr, hl104, hls, ?_⟩
          refine SepProp.Satisfies.mono ?_ hm
          simp only [MemB, Fr, Saved, LocCells, KnotWords, LimitCell, FuelCell, TowerCell, Buf]
          rw [← hsp, ← hbp, h12]
          simp only [hS, hB]
          xent
        case meas =>
          show 3 < 4 + (g2.extra - i)
          omega

end Regions

end ConLecheX86.F2.Prove.F7.M2c.RegionC
