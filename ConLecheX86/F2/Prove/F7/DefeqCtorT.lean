import ConLecheX86Text.Version9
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

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqCtorTarget.code k) (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W nd x R ra t).Region ((ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hle⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have he32 : x.a < 2 ^ 32 := hle.lt32 hrep.1.wf
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by simp only at hneed; omega
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (show (x.σ.store.viewE? x.a).isSome = true from hle)
  obtain ⟨htag0, hfl0, hh0, hw0, hh032⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv0
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hel : x.a < x.x.img.us.length := by simp only [handle_eq] at hw0 ⊢; omega
  simp only [KCells, StoreCells2]
  rw [← h15, frame3 (by omega : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
  have hfvb := hasFV_bit hrep.1.arena hv0
  xrun hk
  ·
    rename_i hz
    have hfv0 : x.σ.store.hasFV x.a = false := by
      rw [hdi] at hz
      have h1 := fv_test1 (x.x.img.us.getD x.a 0#32)
      rw [hz] at h1
      rw [hfvb]
      simpa using h1
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
    have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by omega
    rw [← h14]
    refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr1) (by xtgt) hsl x x.x x.σ x.φ emp x.a ?mem1 h14 h15
      hdi hle hrep hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret1
    case mem1 =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15]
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
    have htv := tag_val8 hrep.1.arena hv1
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
    xrun hk
    ·
      rename_i hb
      rw [hdx1', htv] at hb
      obtain ⟨c, us, rfl⟩ : ∃ c us, v1 = .const c us := by
        cases v1 <;> simp [tagOf] at hb ⊢
      obtain ⟨vc, hvc⟩ := const_name hrep.1.wf hv1
      have hc32 := (handle_bounds hrep.1.wf hvc).2
      have hc1 := (handle_bounds hrep.1.wf hvc).1
      have hlo : x.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 c := const_unit hfl1
      have hrc : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c := by
        rw [hdx1', hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [handle_eq] at hc32 ⊢; omega
      refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hef x x.x x.σ x.φ emp c ?mem2 h14 h15 hrc ⟨vc, hvc⟩ hrep hφ64
        hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret2 ?end2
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
      cases hfv : x.fe.findV x.σ.store c with
      | none =>
        simp only [hfv] at hfa2
        have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
        xrun hk
        xend
        refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
          (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
          (ct_notctor hfv0 hfn hv1 (fun cv np nf T h => by rw [hfv] at h; cases h)) rfl hrep hφ2 ?_
        rw [h14, h15] at hm
        simp only [KCells, StoreCells2]
        xsep hm
      | some ci =>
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
        have i20 : (s2.regs.rax.toBitVec + 20#64 - base).toNat / 8 = o + 2 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; omega
        have m20 : (s2.regs.rax.toBitVec + 20#64 - base).toNat % 8 = 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; omega
        have i24 : (s2.regs.rax.toBitVec + 24#64 - base).toNat / 8 = o + 3 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; omega
        have i28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat / 8 = o + 3 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; omega
        have m28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat % 8 = 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; omega
        have hhs : x.x.hs.length = 4096 := (hW _ _ _ hrep.2.2.2.1).1
        have hnat : (x.x.hs.getD 3 0#32).toNat = x.fe.wk.get .natName := (hW _ _ _ hrep.2.2.2.1).2
        have hH3 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := by
          have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
          rw [hhs] at hH
          refine RdOK.within hH ?_
          rw [show s.regs.r14.toBitVec + 8204#64 - (s.regs.r14.toBitVec + 8192#64) = 12#64 by bv_omega]; decide
        xrun hk
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - base).toNat / 8) 0#64) = 5#8 := by
            assumption
          have hTn : (BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 20#64 - base).toNat / 8) 0#64 >>>
              (8 * ((s2.regs.rax.toBitVec + 20#64 - base).toNat % 8))) == x.x.hs.getD 3 0#32) = false := by
            assumption
          have hkeq : s1.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD ((s2.regs.rax.toBitVec + 28#64 - base).toNat / 8) 0#64 >>>
                (8 * ((s2.regs.rax.toBitVec + 28#64 - base).toNat % 8)))) +
              BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 24#64 - base).toNat / 8) 0#64)) := by
            assumption
          rw [i0] at hb5
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hrdiT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD ((s2.regs.rax.toBitVec + 20#64 - base).toNat / 8) 0#64 >>>
                (8 * ((s2.regs.rax.toBitVec + 20#64 - base).toNat % 8))))).toNat = T := by
            rw [i20, m20]; exact hi_val rfl hT
          have hTne : T ≠ x.fe.wk.get .natName := by
            rw [i20, m20] at hTn
            intro hTe
            have h1 := hi32 (w := ws.getD (o + 2) 0#64) (k := 8 * 4) rfl hT
            have h2 : BitVec.setWidth 32 (ws.getD (o + 2) 0#64 >>> (8 * 4)) = x.x.hs.getD 3 0#32 :=
              BitVec.eq_of_toNat_eq (by rw [h1, hnat, hTe])
            rw [h2] at hTn
            simp at hTn
          have hkk : na = np + nf := by
            rw [i28, m28, i24] at hkeq
            have h1 := sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf
            rw [← hkeq, hax1'] at h1
            omega
          have hnmT : ∃ v, x.σ.store.node? T = some (.n v) := hrep.2.2.1.2 c _ hfv
          refine wpS_callEnvFind W (F := ?fr3) (by xtgt) hef x x.x x.σ φ2 emp T ?mem3 h14 h15 hrdiT hnmT hrep
            (by omega) hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret3 ?end3
          case mem3 =>
            simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            rw [← h14, ← h15, hEnv]
            xent
          case end3 =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyDC hm')))
          case ret3 =>
          intro s3 φ3 hφ3 hfa3 _ _ _ _
          simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          unfold FindAns at hfa3
          cases hfT : x.fe.findV x.σ.store T with
          | none =>
            simp only [hfT] at hfa3
            have hax3 : s3.regs.rax.toBitVec = 0#64 := hfa3.1
            xrun hk
            xend
            refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
              (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
              (ct_indnone hfv0 hfn hv1 hfv hna hTne hkk hfT) rfl hrep (by omega) ?_
            rw [h14, h15] at hm
            simp only [KCells, StoreCells2]
            xsep hm
          | some ci2 =>
            simp only [hfT] at hfa3
            obtain ⟨base2, ws2, lim2, o2, Oth2, hraxN2, hcr2, hlim2, hbg2, hb02, hwb2, hEC2⟩ :=
              crec_gen (S := s.regs.r14.toBitVec) hfa3 hER hEA
            have hraxN2' : s3.regs.rax.toBitVec.toNat = base2.toNat + 8 * o2 := hraxN2
            have hrb2 : RdOK base2 (8 * ws2.length) := RdOK.of_wr hwb2
            have ho62 := hcr2.1
            have hEnv2 : W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                (base2 ↦₆₄* ws2) ∗ Oth2 := hEC2
            rw [hEnv2]
            have j0 : (s3.regs.rax.toBitVec - base2).toNat / 8 = o2 := by
              rw [BitVec.toNat_sub, hraxN2']; omega
            have jm0 : (s3.regs.rax.toBitVec - base2).toNat % 8 = 0 := by
              rw [BitVec.toNat_sub, hraxN2']; omega
            xrun hk
            ·
              have h0 : s3.regs.rax.toBitVec = 0#64 := by assumption
              exfalso
              have := congrArg BitVec.toNat h0
              rw [hraxN2', BitVec.toNat_ofNat] at this
              omega
            ·
              have hb : (BitVec.setWidth 8 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) == 4#8)
                  = false := by
                assumption
              rw [j0] at hb
              have hk4 : fld (ws2.getD o2 0) 0 8 ≠ 4 := by
                intro h4
                have e : BitVec.setWidth 8 (ws2.getD o2 0#64) = 4#8 :=
                  BitVec.eq_of_toNat_eq (by rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact h4)
                rw [e] at hb; exact absurd hb (by decide)
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
                (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
                (ct_notind hfv0 hfn hv1 hfv hna hTne hkk hfT (kind_ne4 hcr2 hk4)) rfl hrep (by omega) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) = 4#8 := by
                assumption
              have hz : BitVec.setWidth 32 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) &&&
                  131072#32 = 0#32 := by
                assumption
              rw [j0] at hb4 hz
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hnzf : caps.neverZero = false := by
                have h1 := bit17 (w := ws2.getD o2 0#64) hnz
                rw [hz] at h1
                revert h1; cases caps.neverZero <;> decide
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
                (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hnzf] <;> rfl) rfl hrep (by omega) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) = 4#8 := by
                assumption
              have hz : (BitVec.setWidth 32 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) &&&
                  131072#32 == 0#32) = false := by
                assumption
              have he : (BitVec.setWidth 32 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) &&&
                  65536#32 == 0#32) = false := by
                assumption
              rw [j0] at hb4 hz he
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hetat : caps.eta = true := by
                have h1 := bit16 (w := ws2.getD o2 0#64) heta
                rw [he] at h1
                revert h1; cases caps.eta <;> decide
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
                (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hetat, Bool.not_true, Bool.and_false] <;> rfl)
                rfl hrep (by omega) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) = 4#8 := by
                assumption
              have hz : (BitVec.setWidth 32 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) &&&
                  131072#32 == 0#32) = false := by
                assumption
              have he : BitVec.setWidth 32 (ws2.getD ((s3.regs.rax.toBitVec - base2).toNat / 8) 0#64) &&&
                  65536#32 = 0#32 := by
                assumption
              rw [j0] at hb4 hz he
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hnzt : caps.neverZero = true := by
                have h1 := bit17 (w := ws2.getD o2 0#64) hnz
                rw [hz] at h1
                revert h1; cases caps.neverZero <;> decide
              have hetaf : caps.eta = false := by
                have h1 := bit16 (w := ws2.getD o2 0#64) heta
                rw [he] at h1
                revert h1; cases caps.eta <;> decide
              xend
              refine ct_ret W (some c) φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
                (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hnzt, hetaf] <;> rfl)
                (show _ ∧ 0 < c ∧ c < 2 ^ 32 from ⟨hrc, hc1, hc32⟩) hrep (by omega) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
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
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
            (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
            (ct_notctor hfv0 hfn hv1 (fun cv np nf T h => kind_ne5 hcr hk5 cv np nf T
              (Option.some.inj (hfv.symm.trans h)))) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - base).toNat / 8) 0#64) = 5#8 := by
            assumption
          have hTe : BitVec.setWidth 32 (ws.getD ((s2.regs.rax.toBitVec + 20#64 - base).toNat / 8) 0#64 >>>
              (8 * ((s2.regs.rax.toBitVec + 20#64 - base).toNat % 8))) = x.x.hs.getD 3 0#32 := by
            assumption
          rw [i0] at hb5
          rw [i20, m20] at hTe
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hTnat : T = x.fe.wk.get .natName := by
            have h1 := hi32 (w := ws.getD (o + 2) 0#64) (k := 8 * 4) rfl hT
            rw [hTe, hnat] at h1
            exact h1.symm
          xend
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
            (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
            (ct_nat hfv0 hfn hv1 hfv hna hTnat) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD ((s2.regs.rax.toBitVec - base).toNat / 8) 0#64) = 5#8 := by
            assumption
          have hkne : (s1.regs.rax.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD ((s2.regs.rax.toBitVec + 28#64 - base).toNat / 8) 0#64 >>>
                (8 * ((s2.regs.rax.toBitVec + 28#64 - base).toNat % 8)))) +
              BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD ((s2.regs.rax.toBitVec + 24#64 - base).toNat / 8) 0#64))) = false := by
            assumption
          rw [i0] at hb5
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hkk : na ≠ np + nf := by
            rw [i28, m28, i24] at hkne
            have h1 := ne_of_beq hkne
            rw [sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf, hax1'] at h1
            omega
          xend
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
            (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
            (ct_count hfv0 hfn hv1 hfv hna hkk) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
    ·
      have hb : (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32) == 4#8)
          = false := by assumption
      rw [hdx1', htv] at hb
      have hnc : ∀ d us, v1 ≠ .const d us := by
        rintro d us rfl; simp [tagOf] at hb
      xend
      refine ct_ret W none x.φ (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by omega)
        (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
        (ct_notconst hfv0 hfn hv1 hnc) rfl hrep (Nat.le_refl _) ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm
  ·
    rename_i hz _
    have hfv0 : x.σ.store.hasFV x.a = true := by
      rw [hdi, fv_test1] at hz
      rw [hfvb]
      simpa using hz
    xend
    refine ct_ret0 W none hsp (by omega) (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
      (ct_fv hfv0) rfl hrep ?_
    simp only [KCells, StoreCells2]
    rw [← h15]
    xsep hm

/-- `ctorTargetK` with its fields in sight (`ctorTargetK_eq`). -/
abbrev ctorTargetKR (V : KView) (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := E1.regs, res := resON, need := nd } (fun x fe _ => ctorTargetH fe x) fuelTop

omit [XHost] in
theorem ctorTargetK_eq [XHost] (V : KView) (nd : Nat) : ctorTargetK V nd = ctorTargetKR V nd := rfl

/-- **The code of `defeq_ctor_target` meets `ctorTargetK`** wherever it sits (`hk`), for every `need` of at least
40 bytes (its frame of 24, a callee's return address and its frame). -/
theorem ctorTarget_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqCtorTarget.code k) (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_target") := by
  rw [ctorTargetK_eq]
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ctorTargetKR, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts W nd x R ra t).runs_label
    (fun | .entry => r_entry W hk hW hef hsl nd hnd x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Machine

section Final
variable [XHost]

/-- **`defeq_ctor_target` meets `ctorTargetK`**: DefeqStated's `defeq_ctor_target_meets`, the same statement. The
code the reader reads from the pinned text G7E-2 (`defeq.s`), placed anywhere, meets `ctorTargetK (KView.withEnv W)
nd` for every `need` of at least 40 bytes, from `env_find` and `spine_len` meeting their contracts and H slot 3
holding `Nat`'s name (`hW`). -/
theorem defeq_ctor_target_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.defeq k) (W : KView)
    (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_target") := by
  obtain ⟨k', hk'⟩ := ConLecheX86.F2.Prove.F7.DefeqTie.at_ctorTarget hk
  exact ctorTarget_meets_code W hk' hW hef hsl nd hnd

end Final
end ConLecheX86.F2.Prove.F7.DefeqCtorT
