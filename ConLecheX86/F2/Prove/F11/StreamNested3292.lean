import ConLecheX86.F2.Prove.F11.StreamNestedLem
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.Prove.F11.Blk.RbLoopsLib
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested32
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested32

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.StreamNested
open_if_ns ConLecheX86.F2.Prove.F11.StreamNested
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code)

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

section EntHelp

/-- **The spine of `getAppArgs`**: a run that keeps the state gives the arguments of the application spine. -/
private theorem ent_spine {σ : Type} [IndCtx σ] (F : Nat) : ∀ {h : Handle} {s : σ} {as : List Handle},
    (getAppArgs F h : AM σ (List Handle)) s = .ok (as, s) → SpineAt (IndCtx.store s) h as := by
  induction F with
  | zero =>
    intro h s as hr
    cases as with
    | nil => exact SpineAt.nil h
    | cons x xs =>
      obtain ⟨F', _, _, hF, -⟩ := getAppArgs_step hr (List.cons_ne_nil _ _)
      omega
  | succ F ih =>
    intro h s as hr
    by_cases hne : as = []
    · subst hne; exact SpineAt.nil h
    · obtain ⟨F', f, a, hF, hv, hr', hl⟩ := getAppArgs_step hr hne
      obtain rfl : F' = F := by omega
      have e : as = as.dropLast ++ [a] := by rw [← hl]; exact (List.dropLast_concat_getLast hne).symm
      rw [e]
      exact SpineAt.snoc hv (ih hr')

/-- The name of a live constant node lies below `2^32`. -/
private theorem ent_const_n {st : Store} (hwf : st.WF2) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    n < 2 ^ 32 := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv
  rw [ConLecheX86.Link.decodeE_of_view hwf.toWF hv] at hs
  have hd := ((opt2_isSome_iff _ _ _).1 hs).1
  have hne : st.viewN? n ≠ none := by
    intro h0; rw [Store.decodeN, h0] at hd; simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf.toWF ‹_›).2
  · exact absurd rfl hne

variable {T}

/-- The state facts of a cut after the entry. -/
private theorem ent_bs {nd : Nat} {a : IArgs T NestedArgs} {t s' : MachineData} {g : G T}
    (hdf : s'.df = false) (hkept : Kept t s') (h14 : s'.regs.r14 = t.regs.r14) (h15 : s'.regs.r15 = t.regs.r15)
    (hEF : EF T nd a t g.e g.tw) (hrep : KRep T.V a.fe g.x g.σ) (hgeo : IGeom T a.x g.x)
    (hka : KAcc T.V a.S a.B g.x) (hext : a.σ.store.Ext g.σ.store) (hφ : g.φ ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img)
    (hf1 : a.rt.toNat ≤ g.fire.toNat) (hf2 : g.fire.toNat + 8 * g.fw.length ≤ g.rt.toNat)
    (hroom : IbRoomOK a.rb g.rt a.rl) (hfa : FireAt (.nested g.lvls g.pins) g.fw) : Bs T nd a t s' g := by
  unfold Bs; exact ⟨hdf, hkept, h14, h15, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hf1, hf2, hroom, hfa⟩

private theorem ent_fls {nd : Nat} {a : IArgs T NestedArgs} {R : SepProp} {ra : Int64} {t : MachineData}
    {post : MachineState → Prop} {n : Nat} {s' : MachineData} {P : SepProp} (g : G T)
    (hpre : PFls T nd a t s' g) (hmem : P ⊢ MF T a t R ra g) (hn : 3 * 2 ^ 64 < n) :
    ExitS (fun a' s'' => Runs a' s'' ((cuts T FR nd a R ra t).Tgt post n))
      (Kraken.Labels.label! "ib_stream_nested_ok__false") s' (SepProp.Satisfies P) :=
  exit_cut (C := cuts T FR nd a R ra t) (.fls g) rfl (fun _ hm => ⟨hpre, Satisfies.mono hmem hm, hn⟩)

private theorem ent_lev {nd : Nat} {a : IArgs T NestedArgs} {R : SepProp} {ra : Int64} {t : MachineData}
    {post : MachineState → Prop} {n : Nat} {s' : MachineData} {P : SepProp} (g : G T)
    (hpre : PLev T nd a t s' g) (hmem : P ⊢ MF T a t R ra g) (hn : 10 * 2 ^ 64 + (g.l.length - g.i) < n) :
    ExitS (fun a' s'' => Runs a' s'' ((cuts T FR nd a R ra t).Tgt post n))
      (Kraken.Labels.label! "ib_stream_nested_ok__lev") s' (SepProp.Satisfies P) :=
  exit_cut (C := cuts T FR nd a R ra t) (.lev g) rfl (fun _ hm => ⟨hpre, Satisfies.mono hmem hm, hn⟩)

private theorem ent_levok {nd : Nat} {a : IArgs T NestedArgs} {R : SepProp} {ra : Int64} {t : MachineData}
    {post : MachineState → Prop} {n : Nat} {s' : MachineData} {P : SepProp} (g : G T)
    (hpre : PLevok T nd a t s' g) (hmem : P ⊢ MF T a t R ra g) (hn : 9 * 2 ^ 64 < n) :
    ExitS (fun a' s'' => Runs a' s'' ((cuts T FR nd a R ra t).Tgt post n))
      (Kraken.Labels.label! "ib_stream_nested_ok__levok") s' (SepProp.Satisfies P) :=
  exit_cut (C := cuts T FR nd a R ra t) (.levok g) rfl (fun _ hm => ⟨hpre, Satisfies.mono hmem hm, hn⟩)

end EntHelp

omit [XHost] in
/-- The u32 chunks are read-only plain cells. -/
theorem roPlain_cells32 : ∀ R32 : Dgen.RO32, ROPlain (Dgen.ROCells32 R32)
  | [] => ROPlain.emp
  | c :: R32 => (Blk.RbLoops.roPlain_words32RO c.1 c.2).sepConj (roPlain_cells32 R32)

omit [XHost] in
/-- The u32 chunks hold of one heap at most. -/
theorem exact_cells32 : ∀ R32 : Dgen.RO32, Exact (Dgen.ROCells32 R32)
  | [] => Exact.emp
  | c :: R32 => (Blk.RbLoops.exact_words32RO c.1 c.2).sepConj (exact_cells32 R32)

omit [XHost] in
/-- **A second copy of the u32 chunks.** -/
theorem dup32 {R32 : Dgen.RO32} {P F : SepProp} (hP : P ⊢ Dgen.ROCells32 R32 ∗ F) :
    P ⊢ Dgen.ROCells32 R32 ∗ Dgen.ROCells32 R32 ∗ F := by
  refine SepProp.entails_trans hP ?_
  refine SepProp.entails_trans (sepConj_mono_left (Lend.dup (roPlain_cells32 R32))) ?_
  xent

omit [XHost] in
/-- **Two copies of the u32 chunks are one.** -/
theorem merge32 {R32 : Dgen.RO32} {P F : SepProp} (hP : P ⊢ Dgen.ROCells32 R32 ∗ Dgen.ROCells32 R32 ∗ F) :
    P ⊢ Dgen.ROCells32 R32 ∗ F := by
  refine SepProp.entails_trans hP ?_
  refine SepProp.entails_trans ?_ (sepConj_mono_left (exact_cells32 R32).merge)
  xent

variable (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

set_option maxHeartbeats 8000000 in
/-- **The entry region of `ib_stream_nested_ok` at the u32 chunks.** `StreamNested.r_entry`'s statement at the
predicate `fun st R m M rP => FR32 st R R32 m M rP` and the frame `R ∗ Dgen.ROCells32 R32`, from the callee
`ib_aux_rule_fire` at `auxFireIC32 T FR32 na` and the chunks' readability `hro32`. -/
theorem r_entry32 {k : Nat} (hk : XInfixAt code k) (nd na ns nl : Nat)
    (haux : (auxFireIC32 T FR32 na).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire"))
    (hstrip : (stripPisBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hspine : (spineLenK T nl).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hFR : ∀ st R R32 m M rP, FR32 st R R32 m M rP → ∀ d ∈ M.ds, LiveE st d)
    (hnd : 48 + na ≤ nd ∧ 48 + ns ≤ nd ∧ 48 + nl ≤ nd)
    (R32 : Dgen.RO32) (hro32 : Dgen.ROAcc32 R32)
    (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T (fun st R m M rP => FR32 st R R32 m M rP) nd a (R ∗ Dgen.ROCells32 R32) ra t).Region
      ((C T (fun st R m M rP => FR32 st R R32 m M rP) nd).Outcome 0 a (R ∗ Dgen.ROCells32 R32) ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hrs, htm, hfr, hlive⟩, hrep, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hro, harea⟩ := id hacc
  obtain ⟨e, rwl, hine, hel, hty, hmi, hrp, -, -, -, -⟩ := hrs
  obtain ⟨tw, cw, hint, htl, htmm, -, -, -⟩ := htm
  have htl8 : tw.length = 8 := htl
  have hel6 : e.length = 6 := hel
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hsp]; omega
  have hpre : (C T (fun st R m M rP => FR32 st R R32 m M rP) nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := rfl
  have hrdm : RdOK s.regs.rsi.toBitVec (8 * tw.length) := by rw [hsi]; exact ro_acc hint hro
  have hrde : RdOK s.regs.rdi.toBitVec (8 * e.length) := by rw [hdi]; exact ro_acc hine hro
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hpre, frame5 h40]
  refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono (take2 hine hint (by xent)) hm) ?_
  rw [← hsp, ← hsi, ← hdi]
  xrunH hk
  rotate_left
  ·
    xend
    have hne : (BitVec.setWidth 32 (tw.getD 2 0#64 >>> 0) == 4294967295#32) = false := by assumption
    obtain ⟨i, hmi⟩ : ∃ i, a.a.M.member = some i := by
      cases hmm : a.a.M.member with
      | none =>
        unfold TmMemberS at htmm; rw [hmm] at htmm
        rw [BitVec.ushiftRight_zero] at hne
        exact absurd htmm (by simpa using hne)
      | some i => exact ⟨i, rfl⟩
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T true a.σ a.x a.φ a.rt ?_ hdf hsaved hkept ⟨@model_member RState T.I _ _ hmi _ _ _ _, rfl,
      hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
    · show _ ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ (R ∗ Dgen.ROCells32 R32))
      rw [Nat.sub_self, memRegion_zero, frame5 h40, ← hsp]
      rw [hdi, hsi] at hm
      have hm' := Satisfies.mono (give2 hine hint _) hm
      have hm'' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm'
      xsep hm''
  have hsub40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
  have hal1 : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by omega
  have hmem0 : a.a.M.member = none := by
    cases hmm : a.a.M.member with
    | none => rfl
    | some i =>
      exfalso
      have hz : BitVec.setWidth 32 (tw.getD 2 0#64 >>> 0) = 4294967295#32 := by assumption
      unfold TmMemberS at htmm; rw [hmm] at htmm
      rw [BitVec.ushiftRight_zero] at hz
      have h1 : (BitVec.setWidth 32 (tw.getD 2 0#64)).toNat = i := htmm.1
      rw [hz] at h1; have := htmm.2; simp at h1; omega
  obtain ⟨hbx, hbp, h12s, h13s, h14s, h15s⟩ := id hsaved
  have hEF : EF T nd a t e tw :=
    ⟨by rw [← h14s]; exact h14, by rw [← h15s]; exact h15, hine, hel, hty, hmi, hrp, hint, hmem0, hlim,
      by rw [← hsp]; exact hneed', by rw [← hsp]; exact harea, by rw [← hsp]; exact hal, hra, ro_acc hine hro,
      hφt, hroom, hro⟩
  xcallI haux with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨⟨a.a.R, a.a.M, a.a.m, a.a.rc.rP⟩, R32⟩⟩ : IArgs T FireArgs32) (frame := F1)
  case hmem =>
    delta IAt auxFireIC32
    dsimp only
    exact SepProp.entails_trans (dup32 (R32 := R32) (by xent)) (by xent)
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨hsi, ?_, hfr⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32))).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hrp
  case hrep => exact hrep
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + na + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact ⟨hro, hro32⟩
  case harea => exact harea1
  case hal => exact hal1
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_drop hm' (by xent))))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
  case hret =>
    intro s2 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt auxFireIC32
    dsimp only
    dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    unfold RoomWith
    refine wpS_open_fire (fun fw hrw hfire => ?_)
    rcases v with _ | ⟨lvls, pins⟩ | _
    · exact hfire.elim
    rotate_left
    · exact hfire.elim
    obtain ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩ := hfire
    have hwf0 : (T.I.store a.σ).WF := by rw [T.store_eq]; exact hrep.1.wf
    have hd0 : ∀ d ∈ a.a.M.ds, LiveE (T.I.store a.σ) d := by rw [T.store_eq]; exact hFR _ _ _ _ _ _ hfr
    have hpl1 : ∀ p ∈ pins, LiveE σ1.store p := by
      have := @auxRuleFire_pins_live RState T.I (T_sets T) _ _ _ _ _ _ hwf0 hd0 hM1
      rwa [T.store_eq σ1] at this
    have hM := @model_outside RState T.I _ hmem0 a.a.rc.cvR.type a.a.rc.mI a.a.rc.rP _ _ _ hM1
    have hfb : fireBytes (.nested lvls pins) = 8 * fw.length := by rw [hfw]; rfl
    rw [hfb]
    xrunH hk
    xcallI hstrip with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨a.a.rc.mI, a.a.rc.cvR.type⟩⟩ : IArgs T NE) (frame := F2)
    case hmem =>
      delta IAt stripPisBodyIC
      dsimp only
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, ?_, hlive.1.ext hext1⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0))).toNat = _
        rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hmi
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hty
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + ns + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; omega
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono hrt1 hroom1.le2
    case hxacc => trivial
    case harea => exact harea1
    case hal => exact hal1
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_drop hm' (by xent))))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    case hret =>
      intro s3 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      delta IAt stripPisBodyIC
      dsimp only
      dsimp only at hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      have hf1 : a.rt.toNat ≤ s2.regs.rax.toBitVec.toNat := hrw.1
      have hfire2 : s2.regs.rax.toBitVec.toNat + 8 * fw.length ≤ rt1.toNat := by
        have := hrw.2; rw [hfb] at this; exact this
      have hfa : FireAt (.nested lvls pins) fw := ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩
      have hgeo12 : IGeom T a.x x2 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2
      have hext12 : a.σ.store.Ext σ2.store := hext1.trans hext2
      have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      have hφ12 : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1
      have hfire2' : s2.regs.rax.toBitVec.toNat + 8 * fw.length ≤ rt2.toNat := Nat.le_trans hfire2 hrt2
      rcases v2 with _ | h
      ·
        have hz0 : s3.regs.rax.toBitVec.toNat = 0 := hres2
        have hmdl : mdl T a.a a.σ = .ok (false, σ2) := by
          obtain ⟨r2, hr2, hrm⟩ := @strip_body_inv RState T.I _ _ _ _ _ hM2
          cases r2 with
          | some p => simp at hrm
          | none => exact hM.trans (@nested_strip_none RState T.I _ _ _ lvls pins _ _ hr2)
        bv_hiddenK (xstep 2)
        all_goals bv_pruneK
        · refine ent_fls _ (gB T e tw σ2 x2 φ2 rt2 s2.regs.rax.toBitVec fw lvls pins) ?_ ?_ (by omega)
          · unfold PFls
            refine ⟨ent_bs (by first | rfl | exact hdf) hkept h14s h15s hEF hrep2 hgeo12 hka2 hext12 hφ12 hext12_pk hf1
              hfire2' hroom2 hfa, ?_, hmdl⟩
            show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
          · unfold MF FrM gB
            dsimp only
            rw [← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
            exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)
        · exfalso
          have hz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
          have h0 : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz0]; rfl)
          rw [h0] at hz
          exact absurd hz (by decide)
      obtain ⟨hax2, hl2⟩ := hres2
      obtain ⟨w2, hv2⟩ := Option.isSome_iff_exists.mp hl2
      have hok2 := hrep2.1
      obtain ⟨hh1, hhw⟩ := viewE_span hok2.wf2 hok2.arena hv2
      have hh32 := hl2.lt32 hok2.wf
      have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact hka2.1.2.1
      have hax : s3.regs.rax.toBitVec.toNat = h := hax2
      have hw3 : (h : Nat) + 3 ≤ x2.img.us.length := Nat.le_trans (Nat.add_le_add_left (units_e_ge w2) h) hhw
      dsimp only [Handle] at hw3 hh1 hh32
      have hidx : s3.regs.rax.toBitVec.toNat < x2.img.us.length := by rw [hax]; omega
      have hidx1 : s3.regs.rax.toBitVec.toNat + 1 < x2.img.us.length := by rw [hax]; omega
      have htag2 := viewE_tag hok2.arena hv2
      have hfl2 := viewE_fields hok2.arena hv2
      have hstrip2 := @strip_body_inv RState T.I _ _ _ _ _ hM2
      rw [kcells_at h15]
      xrunH hk
      ·
        exfalso
        have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
        exact live_ne0 hax hh1 hh32 hz
      ·
        rename_i h7
        rw [hax] at h7
        have hne7 := tag_ne_of htag2 (by decide) h7
        have hmdl : mdl T a.a a.σ = .ok (false, σ2) := by
          obtain ⟨r2, hr2, hrm⟩ := hstrip2
          cases r2 with
          | none => simp at hrm
          | some p =>
            obtain ⟨tys, rest⟩ := p
            have e : rest = h := by simpa using hrm
            rw [e] at hr2
            exact hM.trans (@nested_not_pi RState T.I _ _ _ lvls pins _ _ _ _ _ hr2
              (by rw [T.store_eq]; exact hv2) (fun he => hne7 (etag_forall.1 he)))
        refine ent_fls _ (gB T e tw σ2 x2 φ2 rt2 s2.regs.rax.toBitVec fw lvls pins) ?_ ?_ (by omega)
        · unfold PFls
          refine ⟨ent_bs (by first | rfl | exact hdf) hkept h14s h15s hEF hrep2 hgeo12 hka2 hext12 hφ12 hext12_pk hf1
            hfire2' hroom2 hfa, ?_, hmdl⟩
          show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
        · unfold MF FrM gB
          dsimp only
          rw [kcells_at h15, ← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
          exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)
      rename_i h7
      rw [hax] at h7
      have h7' := tag_eq_of htag2 (by decide) h7
      obtain ⟨dom, bd, rfl⟩ : ∃ d b, w2 = .forallE d b := by
        cases w2 <;> simp [ConLecheX86.Prove.Store.tagOf] at h7' <;> exact ⟨_, _, rfl⟩
      have hpk2 : x2.img.us.getD (h + 1) 0 = BitVec.ofNat 32 dom := hfl2.1
      obtain ⟨hdl, hbl, hdh, hbh⟩ := echild2 hok2.wf hv2 (Or.inr (Or.inr rfl))
      dsimp only [Handle] at hdh hbh
      have hdom : (BitVec.setWidth 64 (x2.img.us.getD (s3.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = dom := by
        rw [hax, show (0#32 : BitVec 32) = 0 from rfl, hpk2]; exact zx64 (by rw [BitVec.toNat_ofNat]; omega)
      have hφ2' : φ2 ≤ fuelTop := Nat.le_trans hφ2 (Nat.le_trans hφ1 hφt)
      have hpi : mdl T a.a a.σ = (@streamNestedDomF2 RState T.I dom (a.a.rc.mI - a.a.rc.rP) lvls pins) σ2 := by
        obtain ⟨r2, hr2, hrm⟩ := hstrip2
        cases r2 with
        | none => simp at hrm
        | some p =>
          obtain ⟨tys, rest⟩ := p
          have e : rest = h := by simpa using hrm
          rw [e] at hr2
          exact hM.trans (@nested_pi RState T.I _ _ _ lvls pins _ _ dom bd _ _ hr2 (by rw [T.store_eq]; exact hv2))
      xcallK hspine with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨dom⟩⟩ : KArgs T.V E1) (frame := F3)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt spineLenK
        dsimp only
        rw [kcells_at h15]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdom, hdl⟩
      case hrep => exact hrep2
      case hn => exact hφ2'
      case htop => exact hφ2'
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nl + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; omega
      case hacc => exact hka2
      case hxacc => trivial
      case harea => exact harea1
      case hal => exact hal1
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_drop hm' (by xent))))
        · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
        · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      case hret =>
        intro s4 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        delta ConLecheX86.F2.Prove.F7.KAt spineLenK
        dsimp only
        dsimp only at hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        rcases v3 with ⟨kk, hd⟩
        obtain ⟨hax3, hdx3, hlhd⟩ := hres3
        have hax3' : s4.regs.rax.toBitVec.toNat = kk := hax3
        have hdx3' : s4.regs.rdx.toBitVec.toNat = hd := hdx3
        obtain ⟨rfl, hfn3, args, hargs3, hlen3⟩ := @spine_inv RState T.I _ _ _ _ _ _ hM3
        obtain ⟨w3, hv3⟩ := Option.isSome_iff_exists.mp hlhd
        have hok3 := hrep3.1
        obtain ⟨hd1, hdw⟩ := viewE_span hok3.wf2 hok3.arena hv3
        have hd32 := hlhd.lt32 hok3.wf
        have hdw3 : (hd : Nat) + 3 ≤ x3.img.us.length := Nat.le_trans (Nat.add_le_add_left (units_e_ge w3) hd) hdw
        dsimp only [Handle] at hd1 hd32 hdw3
        have hB3 : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by
          rw [h15]; exact (hka2.of_geom hgeo3).1.2.1
        have hidx3 : s4.regs.rdx.toBitVec.toNat < x3.img.us.length := by rw [hdx3']; omega
        have hidx31 : s4.regs.rdx.toBitVec.toNat + 1 < x3.img.us.length := by rw [hdx3']; omega
        have htag3 := viewE_tag hok3.arena hv3
        have hfl3 := viewE_fields hok3.arena hv3
        have hgeo13 : IGeom T a.x x3 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo12 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)
        have hka3 : KAcc T.V a.S a.B x3 := hka2.of_geom hgeo3
        have hφ13 : φ3 ≤ a.φ := Nat.le_trans hφ3 hφ12
        have hext13_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk
        have hws32 : x3.img.us.length ≤ 2 ^ 32 := hok3.arena.len ▸ hok3.wf2.cap_le
        rw [kcells_at h15]
        bv_hiddenK (xstep 3)
        all_goals bv_pruneK
        ·
          rename_i h4
          rw [hdx3'] at h4
          have hne4 := tag_ne_of htag3 (by decide) h4
          have hmdl : mdl T a.a a.σ = .ok (false, σ3) := hpi.trans
            (@dom_not_const RState T.I dom hd (a.a.rc.mI - a.a.rc.rP) lvls pins σ3 coreWalkFuel w3 rfl hfn3
              (by rw [T.store_eq]; exact hv3) (fun he => hne4 (etag_const.1 he)))
          refine ent_fls _ (gB T e tw σ3 x3 φ3 rt2 s2.regs.rax.toBitVec fw lvls pins) ?_ ?_ (by omega)
          · unfold PFls
            refine ⟨ent_bs (by first | rfl | exact hdf) hkept h14s h15s hEF hrep3 hgeo13 hka3 hext12 hφ13 hext13_pk hf1
              hfire2' hroom2 hfa, ?_, hmdl⟩
            show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
          · unfold MF FrM gB
            dsimp only
            rw [kcells_at h15, ← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
            exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)
        rename_i h4
        rw [hdx3'] at h4
        have h4' := tag_eq_of htag3 (by decide) h4
        obtain ⟨cn, us, rfl⟩ : ∃ n u, w3 = .const n u := by
          cases w3 <;> simp [ConLecheX86.Prove.Store.tagOf] at h4' <;> exact ⟨_, _, rfl⟩
        have hidx33 : s4.regs.rdx.toBitVec.toNat + 3 < x3.img.us.length := by
          have := units_const_ge cn us; rw [hdx3']; dsimp only [Handle] at hdw ⊢; omega
        have hcn := ent_const_n hok3.wf2 hv3
        obtain ⟨l, hls⟩ := const_ls hok3.wf2 hv3
        obtain ⟨hus1, husw⟩ := viewLs_span hok3.wf2 hok3.arena hls
        obtain ⟨hlen1, hlvs⟩ := viewLs_fields hok3.arena hls
        dsimp only [Handle] at hus1 husw hcn
        have hus32 : us < 2 ^ 32 := by dsimp only [Handle]; omega
        have hpk3 : x3.img.us.getD (hd + 3) 0#32 = BitVec.ofNat 32 us := const_lvls_unit hfl3 hcn
        have hrax : BitVec.setWidth 64 (x3.img.us.getD (s4.regs.rdx.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 us := by
          apply BitVec.eq_of_toNat_eq
          rw [hdx3', hpk3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x3.img.us) (by xent) hB3 (fun hU => ?_)
        obtain ⟨rc3, ac3⟩ := hU.unit s4.regs.rdx.toBitVec 12 3 rfl hidx33
        xstep 1
        rw [hrax]
        have hfw1 : 1 ≤ fw.length := by rw [hfw]; omega
        have hrdf : RdOK s2.regs.rax.toBitVec (8 * fw.length) := by
          refine RdOK.within_wr hra.2.2.2 ?_
          have h3 := hroom1.le2
          have h4 := a.rt.isLt
          have h5 := s2.regs.rax.toBitVec.isLt
          rw [BitVec.toNat_sub]; omega
        have hus8 : us + 3 < x3.img.us.length := by dsimp only [Handle]; omega
        have hu64 : (BitVec.ofNat 64 us).toNat = us := by rw [BitVec.toNat_ofNat]; omega
        have hW : ConLecheX86.Prove.Store.u64At x3.img.us ((BitVec.ofNat 64 us).toNat + 2) = BitVec.ofNat 64 l.length := by
          rw [hu64]; exact hlen1
        have hR : (BitVec.setWidth 64 (BitVec.setWidth 32 (fw.getD 0 0#64 >>> 32))).toNat = lvls.length := zx64 hfl
        have hll : l.length ≤ x3.img.us.length := by omega
        have hl64 : l.length < 2 ^ 64 := by omega
        have hv3' : (T.I.store σ3).viewE? hd = some (.const cn us) := by rw [T.store_eq]; exact hv3
        have hls' : (T.I.store σ3).viewLs? us = some l := by rw [T.store_eq]; exact hls
        have hK1 : l = lvls → K1 T a ⟨e, tw, σ3, x3, φ3, rt2, s2.regs.rax.toBitVec, fw, lvls, pins, σ3, dom, args,
            us, l, 0, [], σ3, [], 0, false⟩ := by
          intro he b σ' hb
          subst he
          show mdl T a.a a.σ = _
          rw [hpi, @dom_lvls_eq RState T.I dom hd cn us (a.a.rc.mI - a.a.rc.rP) l pins args σ3 coreWalkFuel rfl hfn3
            hv3' hls' hargs3]
          exact hb
        have hF0 : l ≠ lvls → mdl T a.a a.σ = .ok (false, σ3) := fun hne => hpi.trans
          (@dom_lvls_ne RState T.I dom hd cn us (a.a.rc.mI - a.a.rc.rP) lvls pins l σ3 coreWalkFuel rfl hfn3
            hv3' hls' hne)
        have hsp3 : SpineAt σ3.store dom args := by
          have := @ent_spine _ RState T.I coreWalkFuel _ _ _ hargs3
          rwa [T.store_eq] at this
        have hpl3 : ∀ p ∈ pins, LiveE σ3.store p := fun p hp => (hpl1 p hp).ext hext2
        have hbs3 : ∀ s' : MachineData, s'.df = false → Kept t s' → s'.regs.r14 = t.regs.r14 →
            s'.regs.r15 = t.regs.r15 → Bs T nd a t s' ⟨e, tw, σ3, x3, φ3, rt2, s2.regs.rax.toBitVec, fw, lvls, pins,
            σ3, dom, args, us, l, 0, [], σ3, [], 0, false⟩ := fun _ q1 q2 q3 q4 =>
          ent_bs q1 q2 q3 q4 hEF hrep3 hgeo13 hka3 hext12 hφ13 hext13_pk hf1 hfire2' hroom2 hfa
        obtain ⟨rl2, al2⟩ := hU.pair (BitVec.ofNat 64 us) 8 2 rfl (by rw [hu64]; exact hus8)
        xstep 2
        rw [hW]
        xrunH hk
        ·
          have hneq : (BitVec.ofNat 64 l.length ==
              BitVec.setWidth 64 (BitVec.setWidth 32 (fw.getD 0 0#64 >>> 32))) = false := by assumption
          have hlne : l.length ≠ lvls.length := by
            intro he
            rw [beq_eq_false_iff_ne] at hneq
            exact hneq (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hR]; omega))
          refine ent_fls _ (gB T e tw σ3 x3 φ3 rt2 s2.regs.rax.toBitVec fw lvls pins) ?_ ?_ (by omega)
          · unfold PFls
            refine ⟨ent_bs (by first | rfl | exact hdf) hkept h14s h15s hEF hrep3 hgeo13 hka3 hext12 hφ13 hext13_pk hf1
              hfire2' hroom2 hfa, ?_, hF0 (fun he => hlne (he ▸ rfl))⟩
            show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
          · unfold MF FrM gB
            dsimp only
            rw [kcells_at h15, ← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
            exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)
        ·
          have hz : BitVec.ofNat 64 l.length = 0#64 := by assumption
          have hl0 : l.length = 0 := by
            have := congrArg BitVec.toNat hz; rw [BitVec.toNat_ofNat] at this; simp at this; omega
          have heq : l = lvls := by
            have hR0 : lvls.length = 0 := by
              have hq : BitVec.ofNat 64 l.length =
                  BitVec.setWidth 64 (BitVec.setWidth 32 (fw.getD 0 0#64 >>> 32)) := by assumption
              have := congrArg BitVec.toNat hq; rw [BitVec.toNat_ofNat, hR] at this; omega
            rw [List.length_eq_zero_iff.1 hl0, List.length_eq_zero_iff.1 hR0]
          refine ent_levok _ ⟨e, tw, σ3, x3, φ3, rt2, s2.regs.rax.toBitVec, fw, lvls, pins, σ3, dom, args, us, l, 0,
            [], σ3, [], 0, false⟩ ?_ ?_ (by omega)
          · unfold PLevok RegsF
            refine ⟨hbs3 _ (by first | rfl | exact hdf) hkept h14s h15s, ⟨?_, hdi, rfl, hdom, ?_, by dsimp only [Handle]; omega⟩, rfl, hsp3, hpl3, hK1 heq⟩
            · show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
            · show s4.regs.rax.toBitVec.toNat = args.length; rw [hax3', hlen3]
          · unfold MF FrM
            dsimp only
            rw [kcells_at h15, ← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
            exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)
        ·
          have hq : BitVec.ofNat 64 l.length =
              BitVec.setWidth 64 (BitVec.setWidth 32 (fw.getD 0 0#64 >>> 32)) := by assumption
          have hnz : (BitVec.ofNat 64 l.length == 0#64) = false := by
            assumption
          have hleq : l.length = lvls.length := by
            have := congrArg BitVec.toNat hq; rw [BitVec.toNat_ofNat, hR] at this; omega
          have hlpos : 0 < l.length := by
            rcases Nat.eq_zero_or_pos l.length with h0 | h0
            · rw [h0] at hnz; exact absurd hnz (by decide)
            · exact h0
          refine ent_lev _ ⟨e, tw, σ3, x3, φ3, rt2, s2.regs.rax.toBitVec, fw, lvls, pins, σ3, dom, args, us, l, 0,
            [], σ3, [], 0, false⟩ ?_ ?_ (by show 10 * 2 ^ 64 + (l.length - 0) < 11 * 2 ^ 64; omega)
          · unfold PLev RegsF
            refine ⟨hbs3 _ (by first | rfl | exact hdf) hkept h14s h15s, ⟨?_, hdi, rfl, hdom, ?_, by dsimp only [Handle]; omega⟩, ?_, ?_, ?_, hlpos, hleq, fun j _ _ hj => absurd hj (Nat.not_lt_zero _),
              hls, rfl, hsp3, hpl3, hK1, hF0⟩
            · show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp]
            · show s4.regs.rax.toBitVec.toNat = args.length; rw [hax3', hlen3]
            · show s.regs.r15.toBitVec + BitVec.ofNat 64 us * 4#64 + 16#64 = _
              rw [h15, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
            · show s2.regs.rax.toBitVec + 8#64 = _; rfl
            · show (BitVec.ofNat 64 l.length).toNat = l.length - 0
              rw [BitVec.toNat_ofNat]; omega
          · unfold MF FrM
            dsimp only
            rw [kcells_at h15, ← hsp, ← hdi, ← hsi, ← hbx, ← hbp, ← h12s, ← h13s, ← junk_join' hfire2 hrt2]
            exact SepProp.entails_trans (merge32 (R32 := R32) (by xent)) (by xent)

end ConLecheX86.F2.Prove.F11.StreamNested32
