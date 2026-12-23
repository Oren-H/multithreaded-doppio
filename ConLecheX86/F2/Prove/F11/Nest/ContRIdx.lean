import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Narrow
import X86WP.Heap.Window
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## Two more hand read lemmas (read-only words, 32-bit cells of the arguments' array) -/

/-! ## Opening the precondition: an existential and a pure fact -/

/-- The precondition of a `wpS` may be weakened (it stands left of an implication). -/
theorem wpSI_mono [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s P'.Satisfies) :
    wpS p Q E s P.Satisfies :=
  fun m hm => h m (SepProp.Satisfies.mono he hm)

/-- A `∃∗` in the precondition is introduced. -/
theorem wpSI_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (P x).Satisfies) : wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact at the left of the precondition is introduced. -/
theorem wpSI_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp}
    (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-! ## Reading a pure fact out of the memory -/

/-! ## Small lemmas of the exits -/

/-- **A give-up's memory**: anything at all, plus the caller's frame picked out of what the block holds.  A
local copy of `end_any`, which this file's import closure does not reach. -/
theorem end_anyI {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem res_eq_false {b : Bool} {σ' : RState} {st : MachineData} {r : BitVec 64} (h1 : resB b σ' st)
    (hre : st.regs.rax.toBitVec = r) (h0 : BitVec.setWidth 32 r = 0#32) : b = false := by
  cases b with
  | false => rfl
  | true =>
    exfalso
    have hr : st.regs.rax.toBitVec.toNat = 1 := h1
    rw [hre] at hr
    have h' := congrArg BitVec.toNat h0
    rw [BitVec.toNat_setWidth, hr] at h'
    simp only [BitVec.toNat_ofNat] at h'
    omega

/-! ## Two list facts of the loop -/

/-- `l.take (n+1) = l.take n ++ [l.getD n d]`: the last element named by `getD`, so that no `getElem` proof
rides in the term.  With `getElem` the `rw` below has no type-correct motive (the proof's type mentions the
index), which is why this form and not `take_succ_snoc` is the one the fold uses. -/
theorem take_succ_snocD {α : Type} (l : List α) (n : Nat) (d : α) (hn : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n d] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
    Option.toList_some, Option.getD_some]

/-- One element answered `false` from the state the fold reached. -/
theorem anyM_single_false {α σ ε : Type} (f : α → StateT σ (Except ε) Bool) (y : α) {s s' : σ}
    (h : f y s = .ok (false, s')) : [y].anyM f s = .ok (false, s') := by
  simp only [List.anyM, bind, StateT.bind, Except.bind, h]
  rfl

/-! ## The region -/

variable (T : TierI)

variable [XHost]

/-- `NctxFix`'s pure part, named. -/
def NctxP (x : IArgs T NCA) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = x.a.ctx.names.length ∧ (hi32 cw 0).toNat = x.a.ctx.nP ∧
    x.a.ctx.params.length = x.a.ctx.nP ∧ x.a.ctx.nIdxs.length = x.a.ctx.names.length ∧
    x.a.ctx.formers.length = x.a.ctx.names.length ∧ x.a.nh.length = x.a.ctx.names.length ∧
    (cw.getD 3 0#64).toNat = x.a.ctx.lps.length ∧ (lo32 cw 7).toNat = x.a.ctx.sort ∧
    (hi32 cw 7).toNat = x.a.ctx.lvls ∧ cw.getD 8 0#64 = (if x.a.ctx.bound then 1#64 else 0#64) ∧
    cw.getD 10 0#64 = 0#64 ∧ RdOK x.a.C 88

/-- **The memory of `.idx`, with `Lent` unfolded and `NctxFix` opened at `cw`.**  `KCells`, the chains and the
read-only lists stay folded; the state base `S`, the frame base `F` and the NCTX base `C` are free so that they
can be written as the registers hold them. -/
def IMem (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (S F C : BitVec 64) (cw : List (BitVec 64)) (extra : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V S x.B g.xi ∗ KnotWords S x.lim g.φi false ∗ IbRoom S x.rb g.rti x.rl ∗
      ((C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) x.a.ctx.names ∗ LpsRO (cw.getD 2 0#64) x.a.ctx.lps ∗
        HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs ∗
        HsRO (cw.getD 6 0#64) (x.a.ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) x.a.nh) ∗
      ProgRO x.a.P x.a.prog ∗
      ((x.a.D ↦₆₄* [g.A, BitVec.ofNat 64 x.a.args.length]) ∗
        X86WP.Heap.pointsToWords32 g.A (x.a.args.map (BitVec.ofNat 32))) ∗
      NsCells x.a.C x.a.ns ∗
      ((F ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗ ((F + 8#64) ↦₆₄ x.a.P) ∗ ((F + 16#64) ↦₆₄ BitVec.ofNat 64 x.a.kb) ∗
        ((F + 24#64) ↦₆₄ BitVec.ofNat 64 x.a.hd) ∗ ((F + 32#64) ↦₆₄ g.A) ∗
        ((F + 40#64) ↦₆₄ BitVec.ofNat 64 x.a.args.length) ∗ ((F + 48#64) ↦₆₄ BitVec.ofNat 64 g.nPc) ∗
        ((F + 56#64) ↦₆₄ BitVec.ofNat 64 (hpOf T x))) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ extra ∗ Saved t ∗
        memRegion x.lo (F.toNat - x.lo.toNat)) ∗ R)

theorem bodyMem_open (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (extra : SepProp) :
    BodyMem T nd x t ra R g extra ⊢
      ∃∗ cw : List (BitVec 64), ⌜NctxP T x cw⌝ ∗
        IMem T nd x t ra R g x.S (t.regs.rsp.toBitVec - 104#64) x.a.C cw extra := by
  simp only [BodyMem, Lent, NctxFix, Slots, ArgsOpen, memRegion_zero, emp_sepConj,
    sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine Entails.sepExists_elim fun cw => ?_
  refine Entails.sepExists_right cw ?_
  try simp only [sepConj_pure_left_comm]
  refine Entails.pure_left fun hcw => entails_trans ?_ (pure_intro (φ := NctxP T x cw) hcw)
  simp only [IMem]
  xent

theorem imem_pack (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (cw : List (BitVec 64)) (hcw : NctxP T x cw) (extra : SepProp) :
    IMem T nd x t ra R g x.S (t.regs.rsp.toBitVec - 104#64) x.a.C cw extra ⊢
      BodyMem T nd x t ra R g extra := by
  simp only [IMem, BodyMem, Lent, NctxFix, Slots, ArgsOpen, memRegion_zero, emp_sepConj,
    sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine Entails.sepExists_right cw ?_
  try simp only [sepConj_pure_left_comm]
  refine entails_trans ?_ (pure_intro (φ := _) hcw)
  xent

set_option maxHeartbeats 8000000 in
/-- `ib_nest_cont__idx`: one index argument per turn through `ib_nest_occ`; a `true` answer rejects. -/
theorem r_idx {k : Nat} (hk : XInfixAt contCode k) (nd ndo : Nat) (hnd : 112 + ndo ≤ nd)
    (hno : (nestOccKn T ndo).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (i : Nat) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.idx g i) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, h12, hok, hidx, hfix⟩ := hpre
  have hrl := t.regs.rsp.toBitVec.isLt
  have hstk : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hfix.need
  have h104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 112) (by omega)
  have hFr : RdOK s.regs.rbp.toBitVec 112 := by rw [hbp]; exact hsr.within (by bv_omega)
  have hrd40 : RdOK (s.regs.rbp.toBitVec + 40#64) 8 := hFr.within (by bv_omega)
  have hrd56 : RdOK (s.regs.rbp.toBitVec + 56#64) 8 := hFr.within (by bv_omega)
  have hrd32 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := hFr.within (by bv_omega)
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; bv_omega] at hb
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp, h104]; have := hfix.al; omega
  have hneed' : x.lo.toNat + ndo + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, h104]; omega
  have hArd : RdOK g.A (4 * x.a.args.length) := by
    first | exact hok.args.2.2.2.1 | exact hok.args.2.2.2
  have hA32 : ∀ y ∈ x.a.args, y < 2 ^ 32 := hok.args.2.1
  have hvsl : (x.a.args.map (BitVec.ofNat 32)).length = x.a.args.length := List.length_map _
  have hwf : g.σi.store.WF := hok.rep.1.wf
  refine wpSI_mono (bodyMem_open T nd x t ra R g (Spent T x x.rt g.rti)) ?_
  refine wpSI_sepExists fun cw => wpSI_pureL fun hcw => ?_
  have hrdC : RdOK s.regs.rbx.toBitVec 88 := by
    rw [hbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
  have hcwl : cw.length = 11 := hcw.1
  have hhp : hpOf T x < 2 ^ 64 := by
    simp only [hpOf, NestCtx.hiAt]
    exact hfix.regs.2.2.2.2.2.2.2.2.1
  have hhpv : (BitVec.ofNat 64 (hpOf T x)).toNat = hpOf T x := by
    simp only [BitVec.toNat_ofNat]; omega
  have hnames : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat
      = x.a.ctx.names.length := by
    have h : (BitVec.setWidth 32 (cw.getD 0 0#64)).toNat = x.a.ctx.names.length := hcw.2.1
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_zero] at h ⊢
    omega
  have hnP : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = x.a.ctx.nP := by
    have h : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).toNat = x.a.ctx.nP := hcw.2.2.1
    simp only [BitVec.toNat_setWidth] at h ⊢
    omega
  simp only [IMem]
  rw [← hbp, ← hbx]
  xrun hk
  ·
    have hult : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.args.length) = false := by assumption
    have hge : x.a.args.length ≤ i := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat, h12] at hult
      have := hok.args.1
      omega
    have hieq : i = x.a.args.length := Nat.le_antisymm hidx.2.1 hge
    have hall : (x.a.args.drop g.nPc).anyM (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) g.σi
        = .ok (false, g.σi) := by
      have h := hidx.2.2
      rw [hieq, show x.a.args.length - g.nPc = (x.a.args.drop g.nPc).length from by simp,
        List.take_length] at h
      exact h
    xcut (.quot g)
    · exact ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, hok, hall, hfix⟩
    · rw [hbp, hbx] at hm
      exact SepProp.Satisfies.mono (imem_pack T nd x t ra R g cw hcw (Spent T x x.rt g.rti)) hm
    · omega
  ·
    have hult : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.args.length) = true := by assumption
    have hi' : i < x.a.args.length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, h12] at hult
      have := hok.args.1
      omega
    have hbnd' : s.regs.r12.toBitVec.toNat < (x.a.args.map (BitVec.ofNat 32)).length := by
      rw [hvsl, h12]; exact hi'
    have hyel : x.a.args[i]'hi' = x.a.args.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    have hymem : x.a.args.getD i 0 ∈ x.a.args := by
      have h0 : x.a.args[i]'hi' ∈ x.a.args := List.getElem_mem hi'
      rwa [hyel] at h0
    have hlive : LiveE g.σi.store (x.a.args.getD i 0) := hok.live _ hymem
    have hy32 : x.a.args.getD i 0 < 2 ^ 32 := hA32 _ hymem
    have hmapi : (x.a.args.map (BitVec.ofNat 32)).getD i 0#32
        = BitVec.ofNat 32 (x.a.args.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi']
      rfl
    have h64 : x.a.args.getD i 0 < 2 ^ 64 := Nat.lt_trans hy32 (by omega)
    have hr8 : (BitVec.setWidth 64
        ((x.a.args.map (BitVec.ofNat 32)).getD s.regs.r12.toBitVec.toNat 0#32)).toNat
        = x.a.args.getD i 0 := by
      rw [h12, hmapi, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy32,
        Nat.mod_eq_of_lt h64]
    xrun hk
    xcallK hno with (⟨x.S, x.B, x.fe, g.xi, g.σi, g.φi, false, x.lo, x.lim,
        (⟨cw.getD 1 0#64, x.a.ctx.names, x.a.ctx.nP, hpOf T x, x.a.args.getD i 0⟩ : NoccA)⟩ :
          KArgs T.V NoccA) (frame := FI)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
      xent
    case h14 => rw [h14]; exact hfix.S
    case h15 => rw [h15]; exact hfix.B
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, hlive, ?_⟩
      · first | rfl | simp [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      · exact hnames
      · exact hnP
      · exact hhpv
      · exact hr8
      ·
        have h32 := (BitVec.setWidth 32 (cw.getD 0 0#64)).isLt
        rw [← hcw.2.1]
        omega
    case hrep => exact hok.rep
    case hn => exact Nat.le_trans hok.φle hfix.top
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => exact hneed'
    case hacc => exact hok.acc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_anyI hm' (by xent)
    case hret =>
      intro s1 b σ' x' φ' hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hmv : @nestOcc RState T.I x.a.ctx.names x.a.ctx.nP (hpOf T x) (x.a.args.getD i 0) g.σi
          = .ok (b, σ') := hm1
      have hrun := @ConLecheX86.Prove.F11.nestOcc_run RState T.I g.σi (by rw [T.store_eq]; exact hwf)
        x.a.ctx.names x.a.ctx.nP (hpOf T x) (x.a.args.getD i 0)
        (by rw [T.store_eq]; exact hlive) hy32
      have hst : σ' = g.σi := congrArg Prod.snd (Except.ok.inj (hmv.symm.trans hrun))
      subst hst
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      ·
        xend
        refine Or.inr ⟨⟨GiveUp.reject, h14, h15, ?_, hkept⟩, end_anyI hm (by xent)⟩
        first | rfl | exact hdf
      ·
        have hb : b = false := res_eq_false (σ' := g.σi) hres1 rfl (by assumption)
        subst hb
        have hstep : occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x) (x.a.args.getD i 0) g.σi
            = .ok (false, g.σi) := hmv
        have hil : i - g.nPc < (x.a.args.drop g.nPc).length := by
          simp only [List.length_drop]
          have := hidx.1
          omega
        have hdropD : (x.a.args.drop g.nPc).getD (i - g.nPc) 0 = x.a.args.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show g.nPc + (i - g.nPc) = i from by have := hidx.1; omega]
        have hfold : ((x.a.args.drop g.nPc).take (i + 1 - g.nPc)).anyM
            (occStep T x.a.ctx.names x.a.ctx.nP (hpOf T x)) g.σi = .ok (false, g.σi) := by
          rw [show i + 1 - g.nPc = (i - g.nPc) + 1 from by have := hidx.1; omega,
            take_succ_snocD _ _ 0 hil, anyM_append_false _ _ _ hidx.2.2, hdropD]
          exact anyM_single_false _ _ hstep
        have hidx' : IdxOK T x ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ (i + 1) g.σi := by
          refine ⟨?_, ?_, hfold⟩
          · show g.nPc ≤ i + 1
            have := hidx.1; omega
          · show i + 1 ≤ x.a.args.length
            omega
        have h12a : (afterCall s s1).regs.r12.toBitVec.toNat = i := h12
        have h12' : ((afterCall s s1).regs.r12.toBitVec + 1#64).toNat = i + 1 := by
          have := hok.args.1
          rw [BitVec.toNat_add]
          simp only [BitVec.toNat_ofNat, h12a]
          omega
        xcut (.idx ⟨g.nPc, g.cs, g.σi, x', φ', g.rti, g.A⟩ (i + 1))
        · refine ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, h12', ?_, hidx',
            hfix⟩
          exact ⟨hok.cont, hok.len, hok.nPc32, hrep1,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hok.geom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hok.acc.of_geom hgeo1, hok.ext,
            Nat.le_trans hφ1 hok.φle, ConLecheX86.F2.Prove.F7.KPadsKept.trans hok.ext hext1 hok.ext_pk hext1_pk,
            hok.rtle, hok.room, hok.live, hok.args, hok.n32, hok.us32,
            hgeo1.2.2.1.trans hok.env, hok.A⟩
        ·
          rw [hsp, hbp, hbx] at hm
          refine SepProp.Satisfies.mono ?_ hm
          simp only [BodyMem, Lent, NctxFix, Slots, ArgsOpen, memRegion_zero, emp_sepConj,
            sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
          refine Entails.sepExists_right cw ?_
          try simp only [sepConj_pure_left_comm]
          refine entails_trans ?_ (pure_intro (φ := NctxP T x cw) hcw)
          xent
        · omega

end ConLecheX86.F2.Prove.F11.Nest.Cont
