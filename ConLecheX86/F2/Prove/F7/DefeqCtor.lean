import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.WordsAt2

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.DefeqCtor
open_if_ns ConLecheX86.Prove

theorem appFn_run {σ : RState} {w h : Handle} (hh : Red.appFnS σ.store w = some h) :
    Red.appFn w σ = .ok (h, σ) := ConLecheX86.Link.Red.appFn_ok.mpr ⟨hh, rfl⟩

theorem numArgs_run {σ : RState} {w : Handle} {k : Nat} (hh : Red.numArgsS σ.store w 0 = some k) :
    Red.numArgs w σ = .ok (k, σ) := ConLecheX86.Link.Red.numArgs_ok.mpr ⟨hh, rfl⟩

theorem viewE_run {σ : RState} {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    viewE h σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩

theorem findC_run {fe : EnvV} {σ : RState} {n : Handle} :
    findC fe n σ = .ok (fe.findV σ.store n, σ) := ConLecheX86.Link.findC_ok.mpr ⟨rfl, rfl⟩

theorem hasFvar_run {σ : RState} {e : Handle} : hasFvarH e σ = .ok (σ.store.hasFV e, σ) := rfl

theorem headView_run {σ : RState} {w h : Handle} {v : NodeE} (hh : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some v) : headViewH w σ = .ok (v, σ) := by
  unfold headViewH
  rw [RM.bind_ok (appFn_run hh)]
  exact viewE_run hv

section Against
variable {fe : EnvV} {σ : RState} {c w h : Handle} {v : NodeE}

theorem ca_notconst (hh : Red.appFnS σ.store w = some h) (hv : σ.store.viewE? h = some v)
    (hnc : ∀ d us, v ≠ .const d us) : ctorHeadAgainstH fe c w σ = .ok (none, σ) := by
  unfold ctorHeadAgainstH
  rw [RM.bind_ok (headView_run hh hv)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

theorem ca_eq {us : Handle} (hh : Red.appFnS σ.store w = some h) (hv : σ.store.viewE? h = some (.const c us)) :
    ctorHeadAgainstH fe c w σ = .ok (some true, σ) := by
  unfold ctorHeadAgainstH
  rw [RM.bind_ok (headView_run hh hv)]
  simp only [beq_self_eq_true, ite_true]
  rfl

theorem ca_ctor {d us : Handle} (hh : Red.appFnS σ.store w = some h) (hv : σ.store.viewE? h = some (.const d us))
    (hne : d ≠ c) {cv : CValH} {np nf T : Nat} (hf : fe.findV σ.store d = some (.ctorInfo cv np nf T)) :
    ctorHeadAgainstH fe c w σ = .ok (some false, σ) := by
  unfold ctorHeadAgainstH
  rw [RM.bind_ok (headView_run hh hv)]
  simp only [beq_iff_eq, hne, ite_false]
  rw [RM.bind_ok findC_run, hf]
  rfl

theorem ca_notctor {d us : Handle} (hh : Red.appFnS σ.store w = some h) (hv : σ.store.viewE? h = some (.const d us))
    (hne : d ≠ c) (hf : ∀ cv np nf T, fe.findV σ.store d ≠ some (.ctorInfo cv np nf T)) :
    ctorHeadAgainstH fe c w σ = .ok (none, σ) := by
  unfold ctorHeadAgainstH
  rw [RM.bind_ok (headView_run hh hv)]
  simp only [beq_iff_eq, hne, ite_false]
  rw [RM.bind_ok findC_run]
  cases hfv : fe.findV σ.store d with
  | none => rfl
  | some ciF2 =>
    cases ciF2 with
    | ctorInfo cv np nf T => exact absurd hfv (hf cv np nf T)
    | _ => rfl

end Against

section Target
variable {fe : EnvV} {σ : RState} {e h : Handle} {v : NodeE}

theorem ct_fv (hfv : σ.store.hasFV e = true) : ctorTargetH fe e σ = .ok (none, σ) := by
  unfold ctorTargetH
  rw [RM.bind_ok hasFvar_run, hfv]
  rfl

theorem ct_notconst (hfv : σ.store.hasFV e = false) (hh : Red.appFnS σ.store e = some h)
    (hv : σ.store.viewE? h = some v) (hnc : ∀ d us, v ≠ .const d us) : ctorTargetH fe e σ = .ok (none, σ) := by
  unfold ctorTargetH
  rw [RM.bind_ok hasFvar_run, hfv]
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok (headView_run hh hv)]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

theorem ct_notctor {c us : Handle} (hfv : σ.store.hasFV e = false) (hh : Red.appFnS σ.store e = some h)
    (hv : σ.store.viewE? h = some (.const c us))
    (hf : ∀ cv np nf T, fe.findV σ.store c ≠ some (.ctorInfo cv np nf T)) : ctorTargetH fe e σ = .ok (none, σ) := by
  unfold ctorTargetH
  rw [RM.bind_ok hasFvar_run, hfv]
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok (headView_run hh hv)]
  dsimp only
  rw [RM.bind_ok findC_run]
  cases hfc : fe.findV σ.store c with
  | none => rfl
  | some ciF2 =>
    cases ciF2 with
    | ctorInfo cv np nf T => exact absurd hfc (hf cv np nf T)
    | _ => rfl

theorem ct_ctor {c us : Handle} {k : Nat} {cv : CValH} {np nf T : Nat} (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k) :
    ctorTargetH fe e σ = .ok ((if !(wkIs fe T .natName) && k == np + nf then
      (match fe.findV σ.store T with
        | some (.indInfo _ capsF2) => if capsF2.neverZero && !capsF2.eta then some c else none
        | _ => none) else none), σ) := by
  unfold ctorTargetH
  rw [RM.bind_ok hasFvar_run, hfv]
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok (headView_run hh hv)]
  dsimp only
  rw [RM.bind_ok findC_run, hf]
  dsimp only
  rw [RM.bind_ok (numArgs_run hk)]
  split
  · rw [RM.bind_ok findC_run]
    cases hfT : fe.findV σ.store T with
    | none => rfl
    | some ciF2 =>
      cases ciF2 with
      | indInfo cv' capsF2 =>
        dsimp only
        split <;> rfl
      | _ => rfl
  · rfl

end Target

/-! ## Facts of the store and of the CREC -/

/-- A constant node's name is a NAME node. -/
theorem const_name {st : Store} (hwf : st.WF) {h c us : Nat} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hs
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨N, Us, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN.eq_def] at hN
  split at hN
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · rename_i hvn; exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · cases hN

/-- The kind byte 5 is a constructor's. -/
theorem kind5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 5) : ∃ cv np nf T, c = .ctorInfo cv np nf T := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | ctorInfo cv np nf T => exact ⟨cv, np, nf, T, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | indInfo _ _ => simp only [KindAt] at hK; omega
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; omega

/-- A kind byte other than 5 is not a constructor's. -/
theorem kind_ne5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 ≠ 5) : ∀ cv np nf T, c ≠ .ctorInfo cv np nf T := by
  rintro cv np nf T rfl
  exact hk hc.2.2.2.2.1

/-- A found record, either area: the CREC at `rax` is word `o` of an area `base ↦₆₄* ws` of ENV's cells. -/
theorem crec_gen [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hc : CRecAt e c rax rdx) (hR : EnvRep st V img e) (hA : EnvAcc e) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Oth : SepProp),
      rax.toNat = base.toNat + 8 * o ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ 0 < base.toNat ∧ WrOK base (8 * ws.length) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Oth := by
  obtain ⟨o, ⟨hax, -, hcr⟩ | ⟨hax, -, hcr⟩⟩ := hc
  · have hg := hR.eb_geom
    have hl := hR.et_le
    have h6 := hcr.1
    refine ⟨e.eb, e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, hcr, hl, hg.2, hg.1, hA.1, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [EnvCells]; ac_rfl
  · have hg := hR.rb_geom
    have hl := hR.rt_le
    have h6 := hcr.1
    refine ⟨e.rb, e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, hcr, hl, (Nat.le_of_lt hg.2), hg.1, hA.2.2.2, ?_⟩
    · rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [EnvCells]; ac_rfl

theorem tag_val8 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht : (us.getD h 0#32).toNat % 256 = tagOf ent.node := har.tag_byte hn
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem const_unit {us : List (BitVec 32)} {h d l : Nat} (hf : u64At us (h + 2) = pack d l) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 d := by
  have h2 := congrArg (fun w => w.extractLsb' 0 32) hf
  simp only [WordsU.u64At_lo, pack_loU] at h2
  exact h2

/-! ## The frame of one pushed word -/

/-- One stack word peeled off the top of a region below `r`. -/
theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e4]

/-- The give-up memory: everything but the frame goes into `anyHeap`. -/
syntax "xanyDC " term : tactic
macro_rules
  | `(tactic| xanyDC $h) => `(tactic| (have h' := any_frame $h; (repeat replace h' := any_absorb h'); exact h'))

section Machine
variable [XHost] (W : KView)

/-- **`CW.regs` with the bound the text needs**: `c < 2^32` (`movl %edi, %ebx; ...; cmpl %ebx, %edi` compares the
low halves only; see the module doc). -/
def CW.regs32 (σ : RState) (x : CW) (t : MachineData) : Prop :=
  (t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.w ∧ LiveE σ.store x.w) ∧ x.c < 2 ^ 32

/-- `defeq_ctor_against(rdi c, rsi w)` (`ctorHeadAgainstH fe c w`) at any argument predicate `regs`: DefeqC's
`ctorAgainstK V nd` is `ctorAgainstKR V CW.regs nd` (`ctorAgainstK_eq`, by `rfl`). -/
abbrev ctorAgainstKR (V : KView) (regs : RState → CW → MachineData → Prop) (nd : Nat) : Contract (KArgs V CW) :=
  rmC V { regs := regs, res := resOB, need := nd } (fun x fe _ => ctorHeadAgainstH fe x.c x.w) fuelTop

/-- **The return** of `defeq_ctor_against` (the one pushed word given back to the stack area). -/
theorem ca_ret {regs : RState → CW → MachineData → Prop} {nd : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CW} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Bool) (φ' : Nat) {w1 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : ctorHeadAgainstH x.fe x.a.c x.a.w x.σ = .ok (v, x.σ))
    (hrax : st.regs.rax.toBitVec.toNat = obCode v) (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ) (hφ : φ' ≤ x.φ)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v x.σ x.x φ' (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hrax, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl⟩ ?_
  rw [← hsp, peel8 h8]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

inductive CutA | entry

def cutsA (regs : RState → CW → MachineData → Prop) (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CW) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutA where
  lab | .entry => "defeq_ctor_against"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).args x s.noMem ∧
        (ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem rA_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqCtorAgainst.code k) {regs : RState → CW → MachineData → Prop}
    (hreg : ∀ σ a t, regs σ a t → CW.regs32 σ a t)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CW) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsA W regs nd x R ra t).Region ((ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14', h15', hregs, hrep, hφn, hφt, hlim, hneed'⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := h14'
  have h15 : s.regs.r15.toBitVec = x.B := h15'
  have hneed : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed'
  have hr32 : CW.regs32 x.σ x.a s := hreg x.σ x.a s.noMem hregs
  obtain ⟨⟨hdi, hsi, hlw⟩, hc32⟩ := hr32
  clear h14' h15' hneed' hregs
  have hw32 : x.a.w < 2 ^ 32 := hlw.lt32 hrep.1.wf
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [memRegion_split_below (n := 8) (by omega)]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) (by omega)
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by omega
  rw [← h14]
  xrun hk
  refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr1) (by xtgt) hsl x x.x x.σ x.φ emp x.a.w ?mem1 h14 h15
    (zx32 hsi hw32) hlw hrep hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega) hal'
    hdf ?ret1
  case mem1 =>
    simp only [KAt, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14, hr8]
    xent
  case ret1 =>
  intro s1 ⟨na, h1, hna, hfn, hax1, hdx1, hl1⟩
  simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← h14, ← h15]
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hl1
  obtain ⟨htag1, hfl1, hh1, hw2, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv1
  have hax1' : s1.regs.rax.toBitVec.toNat = na := hax1
  have hdx1' : s1.regs.rdx.toBitVec.toNat = h1 := hdx1
  have hhl : h1 < x.x.img.us.length := by omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have htv := tag_val8 hrep.1.arena hv1
  have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
  have hc' : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = x.a.c := by
    rw [BitVec.toNat_setWidth, hdi]; simp only [handle_eq] at hc32 ⊢; omega
  xrun hk
  ·
    rename_i hb hne
    rw [hdx1', htv] at hb
    obtain ⟨d, us, rfl⟩ : ∃ d us, v1 = .const d us := by
      cases v1 <;> simp [tagOf] at hb ⊢
    obtain ⟨vd, hvd⟩ := const_name hrep.1.wf hv1
    have hd32 := (handle_bounds hrep.1.wf hvd).2
    have hlo : x.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 d := const_unit hfl1
    have hrd : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = d := by
      rw [hdx1', hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [handle_eq] at hd32 ⊢; omega
    have hdc : d ≠ x.a.c := by
      intro hdc
      rw [hdx1', hlo] at hne
      have e : BitVec.ofNat 32 d = BitVec.setWidth 32 s.regs.rdi.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [hc', ← hdc, BitVec.toNat_ofNat]
        simp only [handle_eq] at hd32 ⊢; omega
      rw [e] at hne
      simp at hne
    refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hef x x.x x.σ x.φ emp d ?mem2 h14 h15 hrd ⟨vd, hvd⟩ hrep hφ64
      hacc harea' (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega) hal'
      (by first | rfl | exact hdf) ?ret2 ?end2
    case mem2 =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent
    case end2 =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyDC hm')))
    case ret2 =>
    intro s2 φ2 hφ2 hfa2 _ _ _ _
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    unfold FindAns at hfa2
    have hEA : EnvAcc x.x.env := hacc.2.2.1
    have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
    cases hfv : x.fe.findV x.σ.store d with
    | none =>
      simp only [hfv] at hfa2
      have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
      xrun hk
      xend
      refine ca_ret W none φ2 (w1 := s.regs.rbx.toBitVec) hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
        (ca_notctor hfn hv1 hdc (fun cv np nf T h => by rw [hfv] at h; cases h)) rfl hrep hφ2 ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
    | some ciF2 =>
      simp only [hfv] at hfa2
      obtain ⟨base, ws, lim, o, Oth, hraxN, hcr, hlim', hbg, hb0, hwb, hEC⟩ :=
        crec_gen (S := s.regs.r14.toBitVec) hfa2 hER hEA
      have hraxN' : s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o := hraxN
      have hrb : RdOK base (8 * ws.length) := RdOK.of_wr hwb
      have ho6 := hcr.1
      have hEnv : W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = (base ↦₆₄* ws) ∗ Oth := hEC
      rw [hEnv]
      have i0 : (s2.regs.rax.toBitVec - base).toNat / 8 = o := by
        rw [BitVec.toNat_sub, hraxN']; omega
      xrun hk
      ·
        have hb5 : BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - base).toNat / 8) 0#64) = 5#8 := by
          assumption
        rw [i0] at hb5
        have hk5 : fld (ws.getD o 0) 0 8 = 5 := by
          have := congrArg BitVec.toNat hb5
          rw [ConLecheX86.Prove.F5.Spine.tag_byte] at this
          exact this
        obtain ⟨cv, np, nf, T, rfl⟩ := kind5 hcr hk5
        xend
        refine ca_ret W (some false) φ2 (w1 := s.regs.rbx.toBitVec) hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf)
          hsaved hkept (ca_ctor hfn hv1 hdc hfv) rfl hrep hφ2 ?_
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15, hEnv]
        xsep hm
      ·
        have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
        exfalso
        have := congrArg BitVec.toNat h0
        rw [hraxN', BitVec.toNat_ofNat] at this
        omega
      ·
        have hb : (BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - base).toNat / 8) 0#64) == 5#8) = false := by
          assumption
        rw [i0] at hb
        have hk5 : fld (ws.getD o 0) 0 8 ≠ 5 := by
          intro h5
          have e : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 :=
            BitVec.eq_of_toNat_eq (by rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact h5)
          rw [e] at hb; exact absurd hb (by decide)
        xend
        refine ca_ret W none φ2 (w1 := s.regs.rbx.toBitVec) hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf)
          hsaved hkept (ca_notctor hfn hv1 hdc (fun cv np nf T h => kind_ne5 hcr hk5 cv np nf T
            (Option.some.inj (hfv.symm.trans h)))) rfl hrep hφ2 ?_
        simp only [KCells, StoreCells2]
        rw [← h14, ← h15, hEnv]
        xsep hm
  ·
    rename_i hb
    rw [hdx1', htv] at hb
    have hnc : ∀ d us, v1 ≠ .const d us := by
      rintro d us rfl; simp [tagOf] at hb
    xend
    refine ca_ret W none x.φ (w1 := s.regs.rbx.toBitVec) hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
      (ca_notconst hfn hv1 hnc) rfl hrep (Nat.le_refl _) ?_
    rw [h14, h15] at hm
    simp only [KCells, StoreCells2]
    xsep hm
  ·
    rename_i hb heq
    rw [hdx1', htv] at hb
    obtain ⟨d, us, rfl⟩ : ∃ d us, v1 = .const d us := by
      cases v1 <;> simp [tagOf] at hb ⊢
    obtain ⟨vd, hvd⟩ := const_name hrep.1.wf hv1
    have hd32 := (handle_bounds hrep.1.wf hvd).2
    have hlo : x.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 d := const_unit hfl1
    rw [hdx1', hlo] at heq
    have hdc : d = x.a.c := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, hc'] at this
      simp only [handle_eq] at hd32 this ⊢; omega
    subst hdc
    xend
    refine ca_ret W (some true) x.φ (w1 := s.regs.rbx.toBitVec) hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
      (ca_eq hfn hv1) rfl hrep (Nat.le_refl _) ?_
    rw [h14, h15] at hm
    simp only [KCells, StoreCells2]
    xsep hm

theorem ctorAgainst_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqCtorAgainst.code k)
    {regs : RState → CW → MachineData → Prop} (hreg : ∀ σ a t, regs σ a t → CW.regs32 σ a t)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_against") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ctorAgainstKR, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cutsA W regs nd x R ra t).runs_label
    (fun | .entry => rA_entry W hk hreg hef hsl nd hnd x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Machine

section Final
variable [XHost]

/-- **`defeq_ctor_against` meets its contract, at any argument predicate that gives DefeqC's `CW.regs` and
`c < 2^32`** (`hreg`). The code the reader reads from the pinned text G7E-2 (`defeq.s`), placed anywhere, meets
`ctorAgainstKR (KView.withEnv W) regs nd` for every `need` of at least 24 bytes, from `env_find` and `spine_len`: `spine_len w`, a constant head `d`, `d = c` → 1, `env_find d` a CTOR → 0,
else 2 (`ctorHeadAgainstH fe c w`, the state unchanged), or a give-up of `env_find`. -/
theorem defeq_ctor_against_meetsR {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (W : KView)
    {regs : RState → CW → MachineData → Prop} (hreg : ∀ σ a t, regs σ a t → CW.regs32 σ a t)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstKR (ConLecheX86.F2.Prove.F7.KView.withEnv W) regs nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_against") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_ctorAgainst hk
  exact ctorAgainst_meets_code W hk' hreg hef hsl nd hnd

/-- **`defeq_ctor_against` meets `ctorAgainstK`**: DefeqStated's `defeq_ctor_against_meets`, the same statement,
at DefeqC's `CW.regs` (which carries `c < 2^32`). -/
theorem defeq_ctor_against_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (W : KView)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_against") :=
  defeq_ctor_against_meetsR hk W (fun _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩) hef hsl nd hnd

end Final

end ConLecheX86.F2.Prove.F7.DefeqCtor
