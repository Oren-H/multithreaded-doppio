import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.StreamClosed
import X86WP.Loop.Tactic
import ConLecheX86.M3b.ProjGuardLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Prove.F11.G4.P7RulesOkCuts
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code)

/-- A give-up's memory: the frame `R` beside anything. -/
theorem pend_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## Small facts -/

/-- `testl $0xFFFF0000` / `andl $0xFFFF0000` of a header word: the range field, in place. -/
theorem lbr_mask (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 4294901760#32).toNat = ConLecheX86.Prove.Store.fld w 16 16 * 2 ^ 16 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (4294901760 : Nat) % 2 ^ 32 = (2 ^ 16 - 1) * 2 ^ 16 by decide,
    land_shifted_mask _ 16 16 rfl, fld_mod_low (by decide)]
  rfl

/-- A handle scaled by 4 (the unit index of `0(%r15,%rbx,4)`), divided back. -/
theorem idx4 {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (r * 4#64).toNat / 4 = r.toNat := by
  rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; lia

/-- A unit zero-extended to 64 bits and cut back to 32 (`movl` into `%eax`, then `testl`/`andl` on `%eax`). -/
theorem sw32_64 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq
  have := u.isLt
  simp only [BitVec.toNat_setWidth]
  lia

/-- The range field is `0` when the mask finds nothing. -/
theorem lbr_zero_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : img.us.getD h 0#32 &&& 4294901760#32 = 0#32) :
    st.lbr h = 0 := by
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h :=
    ConLecheX86.F2.Prove.F11.StreamClosed.hdr_lbr hok hv
  rw [← ConLecheX86.F2.Prove.F11.StreamClosed.hdr_unit] at hz
  have := congrArg BitVec.toNat hz
  rw [lbr_mask] at this
  simp only [BitVec.toNat_ofNat] at this
  lia

/-- The range field is `0xFFFF` (saturated) when the masked word is the mask. -/
theorem lbr_sat_of {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : img.us.getD h 0#32 &&& 4294901760#32 = 4294901760#32) :
    st.lbr h = satLbr := by
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us h) 16 16 = st.lbr h :=
    ConLecheX86.F2.Prove.F11.StreamClosed.hdr_lbr hok hv
  rw [← ConLecheX86.F2.Prove.F11.StreamClosed.hdr_unit] at hz
  have := congrArg BitVec.toNat hz
  rw [lbr_mask] at this
  simp only [BitVec.toNat_ofNat] at this
  have h1 : st.lbr h = 65535 := by lia
  obtain ⟨E, hE⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.dec_of_view hok.wf (by rw [hv]; rfl)
  have h2 := (ConLecheX86.Link.lbr_spec hok.wf hE).1
  have h3 : satLbr ≤ 65535 := by decide
  lia

/-- `has_loose_bvar_in(0, 2^32 - 1, e)` answering `false` at a saturated range: the model's bound is closed and the
state is the same. -/
theorem hlb_closed {s s' : RState} {e : Handle} (hwf : s.store.WF) (hv : (s.store.viewE? e).isSome = true)
    (hsat : s.store.lbr e = satLbr)
    (h : hasLooseBVarInH 0 (2 ^ 32 - 1) e s = .ok (false, s')) :
    s' = s ∧ ConLecheX86.F2.Prove.F11.StreamClosed.bvAns s.store e = 0 := by
  unfold hasLooseBVarInH at h
  rw [ite_eq_right (by decide)] at h
  obtain ⟨h1, h2⟩ := ConLecheX86.Link.pg_readS_ok.mp h
  rw [ConLecheX86.F2.Prove.F11.StreamClosed.lbi_zero hwf hv] at h1
  have h3 : ¬ (0 < ConLecheX86.F2.Prove.F11.StreamClosed.bvP s.store e) := by simpa using h1
  refine ⟨h2, ?_⟩
  rw [ConLecheX86.F2.Prove.F11.StreamClosed.bvAns_sat hsat]; lia

/-- The model's closedness test at a closed range. -/
theorem lbf_true (T : TierI) {σ : RState} {e : Handle} (hwf : σ.store.WF) (hv : (σ.store.viewE? e).isSome = true)
    (h32 : e < 2 ^ 32) (hb : ConLecheX86.F2.Prove.F11.StreamClosed.bvAns σ.store e = 0) :
    @looseBVarsBoundedFast RState T.I coreWalkFuel 0 e σ = .ok (true, σ) := by
  letI := T.I
  have := ConLecheX86.F2.Prove.F11.StreamClosed.looseBVarsBoundedFast_run (σ := RState) (s := σ) (e := e)
    (by rw [T.store_eq]; exact hwf) (by rw [T.store_eq]; exact hv) h32
  rw [T.store_eq, hb] at this
  exact this

/-- **The stack area at the frame of four pushed words and three local words** (`[r - 56, r)`). -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-! ## The cuts -/

variable [XHost] (T : TierI)

structure G where
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  c : BitVec 64
  O : SepProp

structure GL where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  σ4 : RState
  rbs : List Handle
  L : BitVec 64

inductive Cut (T : TierI) | entry | fv (g : G T) | dloop (g : GL T) | unres (g : G T)

/-- The frame's facts after the prologue (`rsp` = the entry's `- 56`). -/
def Fr (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RcA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec.toNat = a.a.gen ∧
    s.regs.r12.toBitVec = a.a.pL ∧ s.regs.r13.toBitVec.toNat = a.a.pushed.length ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (rcC T mode nd).args a s0 ∧ (rcC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory after the prologue at `rsp = r`. -/
def CM (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) (r c : BitVec 64) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (O : SepProp) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 16#64) 8 ∗
    memRegion (r + 8#64) 8 ∗ (r ↦₆₄ c) ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    ((a.a.cvA ↦₆₄ᵣ* a.a.cvw) ∗ ROCells a.a.R ∗ HsRO a.a.pL a.a.pushed) ∗ O ∗
    memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- The image facts every cut keeps. -/
def Img (a : IArgs T RcA) (σ : RState) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : Prop :=
  KRep T.V a.fe x σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ a.σ.store.Ext σ.store ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ.store a.x.img x.img ∧
    a.rt.toNat ≤ rt.toNat ∧ IbRoomOK a.rb rt a.rl

def cuts (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab
    | .entry => "ib_class_rule_check"
    | .fv _ => "ib_class_rule_check__fv"
    | .dloop _ => "ib_class_rule_check__dloop"
    | .unres _ => "ib_class_rule_check__unres"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (rcC T mode nd).args a s ∧ (rcC T mode nd).acc a s
    | .fv g => fun s => Fr T mode nd a t s ∧ s.regs.rbp.toBitVec = a.a.cvA ∧ g.c.toNat = a.a.n ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (g.x.img.us.getD a.a.gen 0#32) ∧ g.σ = a.σ ∧ g.rt = a.rt ∧ g.O = emp ∧
        @looseBVarsBoundedFast RState T.I coreWalkFuel 0 a.a.gen a.σ = .ok (true, a.σ) ∧ Img T a g.σ g.x g.φ g.rt
    | .dloop g => fun s => Fr T mode nd a t s ∧ s.regs.rbp.toBitVec = g.L + BitVec.ofNat 64 (4 * g.i) ∧
        g.i ≤ a.a.n ∧ g.rbs.length = a.a.n ∧ a.rt.toNat ≤ g.L.toNat ∧ g.L.toNat + 4 * a.a.n ≤ g.rt.toNat ∧
        (∀ s5, g.rbs.allM (domOk T.I a.fe a.a.pushed) g.σ4 = .ok (true, s5) →
          @classRuleCheckF2 RState T.I mode a.fe a.a.pushed a.a.cvR a.a.n a.a.gen a.σ = .ok ((), s5)) ∧
        AllDone T.I a.fe a.a.pushed g.rbs g.σ4 g.i g.σ ∧ (∀ d ∈ g.rbs, LiveE g.σ.store d) ∧
        Img T a g.σ g.x g.φ g.rt
    | .unres g => fun s => Fr T mode nd a t s ∧ LiveE g.σ.store a.a.gen ∧ Img T a g.σ g.x g.φ g.rt
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((rcC T mode nd).pre a t.noMem ∗ R))
    | .fv g => fun s => SepProp.Satisfies (CM T a R ra t s.regs.rsp.toBitVec g.c g.x g.φ g.rt g.O)
    | .dloop g => fun s => SepProp.Satisfies (CM T a R ra t s.regs.rsp.toBitVec
        (BitVec.ofNat 64 (a.a.n - g.i)) g.x g.φ g.rt
        (memRegion a.rt (g.L.toNat - a.rt.toNat) ∗ IbList g.L (g.rbs.map (BitVec.ofNat 32)) ∗
          memRegion (g.L + BitVec.ofNat 64 (4 * a.a.n)) (g.rt.toNat - (g.L.toNat + 4 * a.a.n))))
    | .unres g => fun s => SepProp.Satisfies (CM T a R ra t s.regs.rsp.toBitVec g.c g.x g.φ g.rt g.O)
  meas
    | .entry => fun _ => 2 ^ 66
    | .fv _ => fun _ => 2 ^ 65
    | .dloop g => fun _ => a.a.n - g.i + 1
    | .unres _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_unres {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hMH : (mentionsAnyHIC T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T mode nd a R ra t).Region ((rcC T mode nd).Outcome 0 a R ra t) (.unres g) := by
  xenter hk
  obtain ⟨⟨htsp, hbx, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hlive,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  unfold CM at hmem ⊢
  xrun hk
  refine F2.Prove.F11.wpS_callIW _ (F := ?F1) (by xtgt) hMH
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨(g.x.hs.getD 24 0#32).toNat, a.a.gen⟩⟩ : IArgs T NE)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt]
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    refine ⟨?_, ?_, ?_, hlive⟩
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
      have hg32 : a.a.gen < 2 ^ 32 := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlive
        exact (ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hrep.1 hw).2.2
      show s.regs.rbx.toBitVec.toNat % 4294967296 % 18446744073709551616 = a.a.gen
      rw [hbx, Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (by lia)]
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hw => rfl
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact pend_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 _ _ _ _ _ _ _ _ _
    simp only [IAt]
    xrun hk
    · xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
    · xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))

/-! ## The entry -/

/-- The prologue's cells, from the new `rsp` `s - 56`. -/
theorem pro_addr (r : BitVec 64) :
    r - 56#64 + 56#64 = r ∧ r - 56#64 + 48#64 = r - 8#64 ∧ r - 56#64 + 40#64 = r - 16#64 ∧
      r - 56#64 + 32#64 = r - 24#64 ∧ r - 56#64 + 24#64 = r - 32#64 ∧ r - 56#64 + 16#64 = r - 40#64 ∧
      r - 56#64 + 8#64 = r - 48#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hH : (hasLooseBVarInK T nd).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (a : IArgs T RcA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode nd a R ra t).Region ((rcC T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hcl, hlps, hlive, hp32, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hcr, hRa⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 64) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlive
  have hok := hrep.1
  obtain ⟨-, hgl, hg32⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hok hw
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨e56, e48, e40, e32, e24, e16, e8⟩ := pro_addr s.regs.rsp.toBitVec
  rw [show (rcC T mode nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ ((a.a.cvA ↦₆₄ᵣ* a.a.cvw) ∗ ROCells a.a.R ∗ HsRO a.a.pL a.a.pushed) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) from rfl]
  rw [← hsp, frame7 h56]
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [show X86WP.Heap.pointsToWords32 a.B a.x.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec a.x.img.us by rw [h15]]
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = a.a.gen := zx32 hdx hg32
  have hbl : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2 ≤ a.x.img.us.length := by
    rw [hbx]; exact hgl
  have hb32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat < 2 ^ 32 := by rw [hbx]; exact hg32
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) * 4#64).toNat / 4 = a.a.gen := by
    rw [idx4 hb32, hbx]
  have hr15 : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [h15]; exact hka.1.2.1
  xrun hk
  ·
    rename_i hz
    first | rw [hix] at hz | rw [hbx] at hz
    try rw [sw32_64] at hz
    have hb0 := ConLecheX86.F2.Prove.F11.StreamClosed.bvAns_zero (lbr_zero_of hok hw hz)
    xcut (.fv ⟨a.σ, a.x, a.φ, a.rt, s.regs.rsi.toBitVec, emp⟩)
    · refine ⟨⟨?_, hbx, hcx, hr8, h140, h150, hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩,
        hdi, hsi, ?_, rfl, rfl, rfl, lbf_true T hok.wf (by rw [hw]; rfl) hg32 hb0,
        hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [e56, hsp]
      · rw [← h140]; exact h14
      · rw [← h150]; exact h15
      · first | rw [hix] | rw [hbx] | (show BitVec.setWidth 64 (a.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32) = _; rw [hbx])
    · show m ⊨ CM T a R ra t (s.regs.rsp.toBitVec - 56#64) _ _ _ _ _
      unfold CM
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [e56, e48, e40, e32, e24, e16, e8, ← hbx0, ← hbp0, ← h120, ← h130]
      rw [h15] at hm
      xsep hm
  ·
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h140 h150 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
  ·
    have hsat : a.x.img.us.getD a.a.gen 0#32 &&& 4294901760#32 = 4294901760#32 := by
      first
        | (have h := ‹a.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
              s.regs.rdx.toBitVec) * 4#64).toNat / 4) 0#32 &&& 4294901760#32 = 4294901760#32›; rwa [hix] at h)
        | (have h := ‹a.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
              s.regs.rdx.toBitVec)).toNat 0#32 &&& 4294901760#32 = 4294901760#32›; rwa [hbx] at h)
        | (have h := ‹BitVec.setWidth 32 (BitVec.setWidth 64 (a.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
              s.regs.rdx.toBitVec) * 4#64).toNat / 4) 0#32)) &&& 4294901760#32 = 4294901760#32›
           rwa [hix, ← ConLecheX86.Prove.Store.hdrAt, ConLecheX86.F2.Prove.F11.StreamClosed.hdr_unit] at h)
        | (have h := ‹BitVec.setWidth 32 (BitVec.setWidth 64 (a.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
              s.regs.rdx.toBitVec)).toNat 0#32)) &&& 4294901760#32 = 4294901760#32›
           rwa [hbx, ← ConLecheX86.Prove.Store.hdrAt, ConLecheX86.F2.Prove.F11.StreamClosed.hdr_unit] at h)
    have hls := lbr_sat_of hok hw hsat
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    xcallK hH with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨0, 2 ^ 32 - 1, a.a.gen⟩⟩ :
        KArgs T.V HlbArgs) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, ?_, ?_, hlive⟩
      · simp [callEntry, Reg64s.get64, Reg64s.set64]
      · simp [callEntry, Reg64s.get64, Reg64s.set64]
      · simp [callEntry, Reg64s.get64, Reg64s.set64]
        first
          | (show s.regs.rdx.toBitVec.toNat % 4294967296 = a.a.gen; rw [hdx, Nat.mod_eq_of_lt hg32])
          | (show s.regs.rdx.toBitVec.toNat % 4294967296 % 18446744073709551616 = a.a.gen
             rw [hdx, Nat.mod_eq_of_lt hg32, Nat.mod_eq_of_lt (by lia)])
    case hrep => exact hrep
    case hn => exact hφ
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h140
      · rw [F7.callEntry_r15]; exact h150
      · exact pend_any hm' (by xent)
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hM1 : hasLooseBVarInH 0 (2 ^ 32 - 1) a.a.gen a.σ = .ok (v1, σ1) := hm1
      have hok1 := hrep1.1
      have hlive1 : LiveE σ1.store a.a.gen := hlive.ext hext1
      obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp hlive1
      obtain ⟨-, hgl1, -⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hok1 hw1
      have hka1 := hka.of_geom hgeo1
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show X86WP.Heap.pointsToWords32 a.B x1.img.us = X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us by rw [h15]]
      have hbl1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 2 ≤ x1.img.us.length := by
        rw [hbx]; exact hgl1
      have hr151 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15]; exact hka1.1.2.1
      xrun hk
      · xend
        exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h140 h150 (by first | rfl | exact hdf) hkept (pend_any hm (by xent))
      rename_i hb1
      have hv := resB_false hres1 hb1
      subst hv
      obtain ⟨hσ1, hb0⟩ := hlb_closed hok.wf (by rw [hw]; rfl) hls hM1
      subst hσ1
      xcut (.fv ⟨a.σ, x1, φ1, a.rt, s.regs.rsi.toBitVec, emp⟩)
      · refine ⟨⟨?_, hbx, hcx, hr8, h140, h150, by first | rfl | exact hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
          by rw [← hsp]; exact hal⟩, hdi, hsi, ?_, rfl, rfl, rfl, lbf_true T hok.wf (by rw [hw]; rfl) hg32 hb0,
          hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1, hka1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
          rw [e56, hsp]
        · rw [← h140]; exact h14
        · rw [← h150]; exact h15
        · first | rw [hix] | rw [hbx] | (show BitVec.setWidth 64 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat 0#32) = _; rw [hbx])
      · show m ⊨ CM T a R ra t (s.regs.rsp.toBitVec - 56#64) _ _ _ _ _
        unfold CM
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [e56, e48, e40, e32, e24, e16, e8, ← hbx0, ← hbp0, ← h120, ← h130]
        rw [h15] at hm
        xsep hm

end ConLecheX86.F2.Prove.F11.G4.P7.RuleCheck
