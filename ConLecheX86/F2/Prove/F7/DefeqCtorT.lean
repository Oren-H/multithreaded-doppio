import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.DefeqCtor
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.DefeqCtor

namespace ConLecheX86.F2.Prove.F7.DefeqCtorT
open_if_ns ConLecheX86.Prove

/-- The header unit's F_FVAR bit (bit 8) is the store's `hasFV`. -/
theorem hasFV_bit {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st.hasFV h = (us.getD h 0#32).toNat.testBit 8 := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have h1 : (fld (hdrAt us h) 8 1 = 1) = (ent.hdr.fv = true) := (har.node h ent he).1.fv
  have h2 : st.hasFV h = ent.hdr.fv := by
    show ((st.nodes[h]?.map Entry.hdr).getD {}).fv = _
    rw [he]; rfl
  have e : fld (hdrAt us h) 8 1 = (us.getD h 0#32).toNat / 2 ^ 8 % 2 := by
    have hl := (us.getD h 0#32).isLt
    show (BitVec.setWidth 64 (us.getD h 0#32)).toNat / 2 ^ 8 % 2 ^ 1 = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (us.getD h 0#32).toNat < 2 ^ 64)]
  rw [e] at h1
  rw [h2, Nat.testBit_eq_decide_div_mod_eq]
  cases hb : ent.hdr.fv
  · rw [hb] at h1
    have : ¬ ((us.getD h 0#32).toNat / 2 ^ 8 % 2 = 1) := by rw [h1]; simp
    exact (decide_eq_false this).symm
  · rw [hb] at h1
    have : (us.getD h 0#32).toNat / 2 ^ 8 % 2 = 1 := by rw [h1]
    exact (decide_eq_true this).symm

/-- `testl $256` on a header unit: the F_FVAR bit. -/
theorem fv_test1 (w : BitVec 32) : (w &&& 256#32 == 0#32) = !w.toNat.testBit 8 := by
  have h256 : (256#32 : BitVec 32) = BitVec.twoPow 32 8 := by decide
  rw [h256, BitVec.and_twoPow, ← BitVec.testBit_toNat]
  cases w.toNat.testBit 8 <;> decide

/-! ## The CREC's words and the H slot 3 -/

theorem hi_val {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k))).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem lo_val {w : BitVec 64} {v : Nat} (h : fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth]; omega

theorem fld32_lt (w : BitVec 64) (lo : Nat) : fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem sum_val {w : BitVec 64} {k np nf : Nat} (hk : k = 32) (hnp : fld w 0 32 = np) (hnf : fld w 32 32 = nf) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k)) + BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat =
      nf + np := by
  have h1 := fld32_lt w 0
  have h2 := fld32_lt w 32
  rw [BitVec.toNat_add, hi_val hk hnf, lo_val hnp]
  omega

theorem ne_of_beq {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro h'
  have := BitVec.eq_of_toNat_eq h'
  subst this
  simp at h

/-- The kind byte 4 is an inductive's. -/
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; omega
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; omega

/-- A kind byte other than 4 is not an inductive's. -/
theorem kind_ne4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 ≠ 4) : ∀ cv caps, c ≠ .indInfo cv caps := by
  rintro cv caps rfl
  exact hk hc.2.2.2.2.1

/-- The kind byte 5 read by the text: a constructor's record, with its three fields. -/
theorem ctor_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8) :
    ∃ cv np nf T, c = .ctorInfo cv np nf T ∧ fld (ws.getD (o + 3) 0) 0 32 = np ∧
      fld (ws.getD (o + 3) 0) 32 32 = nf ∧ fld (ws.getD (o + 2) 0) 32 32 = T := by
  have hk : fld (ws.getD o 0) 0 8 = 5 := by
    have := congrArg BitVec.toNat hb
    rw [ConLecheX86.Prove.F5.Spine.tag_byte] at this
    exact this
  obtain ⟨cv, np, nf, T, rfl⟩ := kind5 hc hk
  obtain ⟨-, -, -, -, -, hT, hnp, hnf⟩ := hc
  exact ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩

/-- The kind byte 4 read by the text: an inductive's record, with its two capability bits. -/
theorem ind_of {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hb : BitVec.setWidth 8 (ws.getD o 0#64) = 4#8) :
    ∃ cv caps, c = .indInfo cv caps ∧ BitIs (ws.getD o 0) 16 caps.eta ∧ BitIs (ws.getD o 0) 17 caps.neverZero := by
  have hk : fld (ws.getD o 0) 0 8 = 4 := by
    have := congrArg BitVec.toNat hb
    rw [ConLecheX86.Prove.F5.Spine.tag_byte] at this
    exact this
  obtain ⟨cv, caps, rfl⟩ := kind4 hc hk
  obtain ⟨-, -, -, -, -, he, hz, -⟩ := hc
  exact ⟨cv, caps, rfl, he, hz⟩

theorem bit16 {w : BitVec 64} {b : Bool} (h : BitIs w 16 b) :
    (BitVec.setWidth 32 w &&& 65536#32 == 0#32) = !b := by
  have h2 : (65536#32 : BitVec 32) = BitVec.twoPow 32 16 := by decide
  rw [h2, BitVec.and_twoPow, BitVec.getLsbD_setWidth, ← BitVec.testBit_toNat]
  have hb : w.toNat.testBit 16 = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h' : w.toNat / 2 ^ 16 % 2 = b.toNat := h
    cases b <;> simp [h']
  rw [hb]
  cases b <;> decide

theorem bit17 {w : BitVec 64} {b : Bool} (h : BitIs w 17 b) :
    (BitVec.setWidth 32 w &&& 131072#32 == 0#32) = !b := by
  have h2 : (131072#32 : BitVec 32) = BitVec.twoPow 32 17 := by decide
  rw [h2, BitVec.and_twoPow, BitVec.getLsbD_setWidth, ← BitVec.testBit_toNat]
  have hb : w.toNat.testBit 17 = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h' : w.toNat / 2 ^ 17 % 2 = b.toNat := h
    cases b <;> simp [h']
  rw [hb]
  cases b <;> decide

section Target
variable {fe : EnvV} {σ : RState} {e h : Handle} {c us : Handle} {k : Nat} {cv : CValH} {np nf T : Nat}

/-- The type is `Nat`: `none`. -/
theorem ct_nat (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hT : T = fe.wk.get .natName) : ctorTargetH fe e σ = .ok (none, σ) := by
  rw [ct_ctor hfv hh hv hf hk]
  have hw : wkIs fe T .natName = true := by
    show (T == fe.wk.get .natName) = true
    rw [hT]; exact beq_self_eq_true _
  rw [hw]
  rfl

/-- The count differs: `none`. -/
theorem ct_count (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hkk : k ≠ np + nf) : ctorTargetH fe e σ = .ok (none, σ) := by
  rw [ct_ctor hfv hh hv hf hk]
  have hb : (k == np + nf) = false := beq_eq_false_iff_ne.mpr hkk
  rw [hb, Bool.and_false]
  rfl

theorem ct_ind (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hT : T ≠ fe.wk.get .natName) (hkk : k = np + nf) :
    ctorTargetH fe e σ = .ok ((match fe.findV σ.store T with
        | some (.indInfo _ caps) => if caps.neverZero && !caps.eta then some c else none
        | _ => none), σ) := by
  rw [ct_ctor hfv hh hv hf hk]
  have hw : wkIs fe T .natName = false := by
    show (T == fe.wk.get .natName) = false
    exact beq_eq_false_iff_ne.mpr hT
  have hb : (k == np + nf) = true := beq_iff_eq.mpr hkk
  rw [hw, hb]
  rfl

/-- Not `Nat`, the count matches, no constant `T`: `none`. -/
theorem ct_indnone (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hT : T ≠ fe.wk.get .natName) (hkk : k = np + nf) (hfT : fe.findV σ.store T = none) :
    ctorTargetH fe e σ = .ok (none, σ) := by
  rw [ct_ind hfv hh hv hf hk hT hkk, hfT]

/-- Not `Nat`, the count matches, `T` not an inductive: `none`. -/
theorem ct_notind {ci : CInfoH} (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hT : T ≠ fe.wk.get .natName) (hkk : k = np + nf) (hfT : fe.findV σ.store T = some ci)
    (hn : ∀ cv' caps, ci ≠ .indInfo cv' caps) :
    ctorTargetH fe e σ = .ok (none, σ) := by
  rw [ct_ind hfv hh hv hf hk hT hkk, hfT]
  cases ci with
  | indInfo cv' caps => exact absurd rfl (hn cv' caps)
  | _ => rfl

/-- Not `Nat`, the count matches, `T` an inductive: the answer of its two capability bits. -/
theorem ct_caps {cv' : CValH} {caps : IndCapsH} (hfv : σ.store.hasFV e = false)
    (hh : Red.appFnS σ.store e = some h) (hv : σ.store.viewE? h = some (.const c us))
    (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T)) (hk : Red.numArgsS σ.store e 0 = some k)
    (hT : T ≠ fe.wk.get .natName) (hkk : k = np + nf) (hfT : fe.findV σ.store T = some (.indInfo cv' caps)) :
    ctorTargetH fe e σ = .ok ((if caps.neverZero && !caps.eta then some c else none), σ) := by
  rw [ct_ind hfv hh hv hf hk hT hkk, hfT]

end Target

/-- The high half of a word, zero-extended to 32 bits only. -/
theorem hi32 {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : fld w 32 32 = v) :
    (BitVec.setWidth 32 (w >>> k)).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- A pick `P ⊢ X ∗ ?F` with an open frame. -/
syntax "xpickDC" : tactic
macro_rules
  | `(tactic| xpickDC) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickDC)
      | (apply X86WP.Heap.hpick_right; xpickDC))

section Machine
variable [XHost] (W : KView)

/-- **The return without a frame** (`defeq_ctor_target__none0`: F_FVAR set). -/
theorem ct_ret0 {nd : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle)
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : ctorTargetH x.fe x.a x.σ = .ok (v, x.σ)) (hres : resON v x.σ st.noMem)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v x.σ x.x x.φ (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hres, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-- **The return through the frame** (`defeq_ctor_target__ret`: the slot, the two pushed words given back). -/
theorem ct_ret {nd : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Option Handle) (φ' : Nat) {w1 w2 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : ctorTargetH x.fe x.a x.σ = .ok (v, x.σ)) (hres : resON v x.σ st.noMem)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ) (hφ : φ' ≤ x.φ)
    (hm : st.dmem ⊨ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w1) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v x.σ x.x φ' (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hres, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl⟩ ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, emp_sepConj]
  xsep hm'

inductive Cut | entry

def cuts (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "defeq_ctor_target"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).args x s ∧
        (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

/-- `ctorTargetK` with its fields in sight (`ctorTargetK_eq`). -/
abbrev ctorTargetKR (V : KView) (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := E1.regs, res := resON, need := nd } (fun x fe _ => ctorTargetH fe x) fuelTop

omit [XHost] in
theorem ctorTargetK_eq [XHost] (V : KView) (nd : Nat) : ctorTargetK V nd = ctorTargetKR V nd := rfl

end Machine

section Final
variable [XHost]

end Final
end ConLecheX86.F2.Prove.F7.DefeqCtorT
