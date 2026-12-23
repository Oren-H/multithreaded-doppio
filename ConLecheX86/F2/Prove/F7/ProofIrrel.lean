import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.G7eIrrelText
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86Text.F2
import ConLecheX86.M3a.Shared
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ProofIrrel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ProofIrrel

/-! ## The model's runs -/

theorem view_run {σ : RState} {w : Handle} {v : NodeE} (hv : σ.store.viewE? w = some v) :
    Red.view w σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, hv,
    StateT.pure]

/-- Interning `Level.zero` in a store that holds it: that handle, the state unchanged. -/
theorem zeroL_run {s : RState} {z : Handle} (hz : s.store.index[Node.l .zero]? = some z) :
    Red.zeroLF2 s = .ok (z, s) := by
  unfold Red.zeroLF2 Red.runW
  simp only [Store.mkLZero2, Store.internL2, Store.intern2, hz,
    bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, Except.bind, set,
    StateT.set, MonadStateOf.set]
  rfl

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {a b : Handle}
variable {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 σ8 : RState} {ta tta w tb ttb w' z uT vT : Handle}

theorem pi_a_false (h1 : k.inferIO d a σ = .ok (ta, σ1)) (h2 : k.inferIO d ta σ1 = .ok (tta, σ2))
    (h3 : k.whnf d tta σ2 = .ok (w, σ3)) {nv : NodeE} (hv : σ3.store.viewE? w = some nv)
    (hns : ∀ u, nv ≠ .sort u) : proofIrrelHF2 fe e k d a b σ = .ok (false, σ3) := by
  unfold proofIrrelHF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok (view_run hv)]
  cases nv <;> first | rfl | exact absurd rfl (hns _)

theorem pi_b_false (h1 : k.inferIO d a σ = .ok (ta, σ1)) (h2 : k.inferIO d ta σ1 = .ok (tta, σ2))
    (h3 : k.whnf d tta σ2 = .ok (w, σ3)) (hv : σ3.store.viewE? w = some (.sort uT))
    (hz3 : σ3.store.index[Node.l .zero]? = some z) {bA : Bool} (h4 : isEquivLHF2 uT z σ3 = .ok (some bA, σ4))
    (h5 : k.inferIO d b σ4 = .ok (tb, σ5)) (h6 : k.inferIO d tb σ5 = .ok (ttb, σ6))
    (h7 : k.whnf d ttb σ6 = .ok (w', σ7)) {nv : NodeE} (hv' : σ7.store.viewE? w' = some nv)
    (hns : ∀ u, nv ≠ .sort u) : proofIrrelHF2 fe e k d a b σ = .ok (false, σ7) := by
  unfold proofIrrelHF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok (view_run hv)]
  dsimp only
  rw [RM.bind_ok (zeroL_run hz3), RM.bind_ok h4]
  show (do let okA ← (Pure.pure bA : RM Bool); _) σ4 = _
  rw [RM.bind_ok (rfl : (Pure.pure bA : RM Bool) σ4 = .ok (bA, σ4)), RM.bind_ok h5, RM.bind_ok h6, RM.bind_ok h7,
    RM.bind_ok (view_run hv')]
  cases nv <;> first | rfl | exact absurd rfl (hns _)

theorem pi_full (h1 : k.inferIO d a σ = .ok (ta, σ1)) (h2 : k.inferIO d ta σ1 = .ok (tta, σ2))
    (h3 : k.whnf d tta σ2 = .ok (w, σ3)) (hv : σ3.store.viewE? w = some (.sort uT))
    (hz3 : σ3.store.index[Node.l .zero]? = some z) {bA bB : Bool} (h4 : isEquivLHF2 uT z σ3 = .ok (some bA, σ4))
    (h5 : k.inferIO d b σ4 = .ok (tb, σ5)) (h6 : k.inferIO d tb σ5 = .ok (ttb, σ6))
    (h7 : k.whnf d ttb σ6 = .ok (w', σ7)) (hv' : σ7.store.viewE? w' = some (.sort vT))
    (hz7 : σ7.store.index[Node.l .zero]? = some z) (h8 : isEquivLHF2 vT z σ7 = .ok (some bB, σ8)) :
    proofIrrelHF2 fe e k d a b σ = .ok (bA && bB, σ8) := by
  unfold proofIrrelHF2
  rw [RM.bind_ok h1, RM.bind_ok h2, RM.bind_ok h3, RM.bind_ok (view_run hv)]
  dsimp only
  rw [RM.bind_ok (zeroL_run hz3), RM.bind_ok h4]
  show (do let okA ← (Pure.pure bA : RM Bool); _) σ4 = _
  rw [RM.bind_ok (rfl : (Pure.pure bA : RM Bool) σ4 = .ok (bA, σ4)), RM.bind_ok h5, RM.bind_ok h6, RM.bind_ok h7,
    RM.bind_ok (view_run hv')]
  dsimp only
  rw [RM.bind_ok (zeroL_run hz7), RM.bind_ok h8]
  rfl

end

/-- A pick `P ⊢ X ∗ ?F` with an open frame, by the heap layer's pick lemmas. -/
syntax "xpickF" : tactic
macro_rules
  | `(tactic| xpickF) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickF)
      | (apply X86WP.Heap.hpick_right; xpickF))

theorem off264 (r : BitVec 64) : r + 8456#64 - (r + 8192#64) = 264#64 := by bv_omega

/-- `lvl_equiv`'s answer is not 2: it is `some b`, and `rax` holds `b`. -/
theorem rax_ob {r : BitVec 64} {ob : Option Bool} (h : r.toNat = obCode ob)
    (hb : (BitVec.setWidth 32 r == 2#32) = false) : ∃ b, ob = some b ∧ r.toNat = b.toNat := by
  cases ob with
  | none =>
    have h2 : BitVec.setWidth 32 r = 2#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; rfl)
    rw [h2] at hb; exact absurd hb (by decide)
  | some b => exact ⟨b, rfl, h⟩

/-- `andl %r13d, %eax` on two answers `0 / 1`. -/
theorem and_bool {r1 r2 : BitVec 64} {b1 b2 : Bool} (h1 : r1.toNat = b1.toNat) (h2 : r2.toNat = b2.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r2 &&& BitVec.setWidth 32 r1)).toNat = (b1 && b2).toNat := by
  have e1 : r1 = BitVec.ofNat 64 b1.toNat := BitVec.eq_of_toNat_eq (by rw [h1, BitVec.toNat_ofNat]; cases b1 <;> rfl)
  have e2 : r2 = BitVec.ofNat 64 b2.toNat := BitVec.eq_of_toNat_eq (by rw [h2, BitVec.toNat_ofNat]; cases b2 <;> rfl)
  subst e1 e2
  cases b1 <;> cases b2 <;> rfl

/-- The give-up memory: everything but the frame goes into `anyHeap`. -/
syntax "xanyR " term : tactic
macro_rules
  | `(tactic| xanyR $h) => `(tactic| (have h' := any_frame $h; (repeat replace h' := any_absorb h'); exact h'))

/-- The read of H slot 66 (the handle of level zero) at `S + 8456`, inside the H cells at `S + 8192`. Stated
apart so that the offset is a lemma of its own (the search of `xstep` leaves a term the kernel rejects for
depth). -/
theorem slot66_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)}
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs) ∗ F) (hl : hs.length = 4096) :
    X86WP.MemRd (Satisfies P) (S + 8456#64) .W32 (hs.getD 66 0#32) := by
  have hk : (S + 8456#64 - (S + 8192#64)).toNat = 264 := by
    have : S + 8456#64 - (S + 8192#64) = 264#64 := by bv_omega
    rw [this]; rfl
  exact ConLecheX86.Prove.Store.MemRd.of_words32_in h hk (by decide) (by omega)

/-- One stack word peeled off the top of a region below `r`. -/
theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e4]

theorem sub8_lits (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 ∧ r - 16#64 - 8#64 = r - 24#64 ∧
    r - 24#64 - 8#64 = r - 32#64 ∧ r - 32#64 - 8#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The 40-byte frame of `proof_irrel` (four pushed words and the pad of `subq $8`) cut from the stack area. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  obtain ⟨e16, e24, e32, e40⟩ := sub8_lits r
  have t8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t16 : (r - 16#64).toNat = r.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t24 : (r - 24#64).toNat = r.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t32 : (r - 32#64).toNat = r.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have p1 := peel8 (lo := lo) (r := r) (by omega)
  have p2 := peel8 (lo := lo) (r := r - 8#64) (by omega)
  have p3 := peel8 (lo := lo) (r := r - 16#64) (by omega)
  have p4 := peel8 (lo := lo) (r := r - 24#64) (by omega)
  have p5 := peel8 (lo := lo) (r := r - 32#64) (by omega)
  rw [e16] at p2; rw [e24] at p3; rw [e32] at p4; rw [e40] at p5
  rw [p1, p2, p3, p4, p5]

theorem zx32h (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  have := v.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `proof_irrel`'s model in the arm order. -/
noncomputable abbrev proofIrrelA : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe d a b => ConLecheX86.Model.proofIrrelHF2 fe e k d a b

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "proof_irrel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armC V K proofIrrelA n).args x s ∧
        (armC V K proofIrrelA n).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

/-- **The return** of `proof_irrel` (the frame of four pushed words and the pad given back to the stack area). -/
theorem pi_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 w2 w3 w4 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : proofIrrelA x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w3) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w4) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (armC V K proofIrrelA n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame5 h40]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, emp_sepConj]
  xsep hm'

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ProofIrrel.code k) (n : Nat) (hK : KnotMeets V K n)
    (hlv : (lvlEquivC V n).Meets 0 (Kraken.Labels.label! "lvl_equiv")) (hLZ : LZeroSlot V)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((armC V K proofIrrelA n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by have hl' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim; omega
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by have hl' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim; omega
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) h48
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by bv_omega] at this
    have hal' : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by omega
    have hneed' : x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    have hneed48 : x.lo.toNat + 48 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      have hl' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlim; omega
    xrun hk
    xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V x x.x x.σ x.φ (⟨x.a.a, true, x.a.d⟩ : HFD)) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, hr40]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, rfl, hdx, hla⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    case hret =>
    intro s1 ta σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG1 : KGeom V x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ x.φ := hφ1
    have hta32 : ta < 2 ^ 32 := hres1.2.lt32 hrep1.1.wf
    xrun hk
    xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨ta, true, x.a.d⟩ : HFD)) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hres1.1 hta32, rfl, hdx, hres1.2⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφn
    case htop => exact Nat.le_trans hΦ1 hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc.of_geom hG1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (hm')))))))))
    case hret =>
    intro s2 tta σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
    have htta32 : tta < 2 ^ 32 := hres2.2.lt32 hrep2.1.wf
    xrun hk
    xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x2 σ2 φ2 (⟨tta, x.a.d⟩ : HD)) (frame := F3)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 hres2.1 htta32, hdx, hres2.2⟩
    case hrep => exact hrep2
    case hn => exact Nat.le_trans hΦ2 hφn
    case htop => exact Nat.le_trans hΦ2 hφt
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact hacc.of_geom hG2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (hm')))))))))
    case hret =>
    intro s3 w σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
    have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
    have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
    have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
    obtain ⟨nv, hnv⟩ := Option.isSome_iff_exists.mp hres3.2
    have hw3 := viewE_span hrep3.1 hnv
    have hB : WrOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by rw [h15]; exact (hacc.of_geom hG3).1.2.1
    have hrax3 : s3.regs.rax.toBitVec.toNat = w := hres3.1
    have hw32 : w < 2 ^ 32 := hres3.2.lt32 hrep3.1.wf
    rw [← h15]
    have hlz3 : x3.hs.length = 4096 ∧ σ3.store.index[Node.l .zero]? = some (x3.hs.getD 66 0#32).toNat := by first | exact hLZ _ _ _ hrep3.2.2.2.1 | exact hLZ _ _ _ _ hrep3.1 hrep3.2.2.2.1
    have hhs3 : x3.hs.length = 4096 := hlz3.1
    have hH : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
      have := (hacc.of_geom hG3).2.2.2.1; rw [hhs3] at this; rw [h14]; exact this
    have hix : s3.regs.rax.toBitVec.toNat = w := hrax3
    simp only [handle_eq] at hw3 hw32 hrax3
    have hBr : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := RdOK.of_wr hB
    have hdi3 : s3.regs.rax.toBitVec.toNat < x3.img.us.length := by omega
    have hdi3' : s3.regs.rax.toBitVec.toNat + 2 < x3.img.us.length := by omega
    xrun hk
    · rename_i htag
      rw [hix] at htag
      have hsort : ∃ u, nv = .sort u := by
        have htn : (BitVec.setWidth 8 (x3.img.us.getD w 0#32)).toNat = tagOf (.e nv) := viewE_tag8 hrep3.1 hnv
        rw [htag] at htn
        cases nv
        all_goals first
          | exact ⟨_, rfl⟩
          | exact absurd htn (Nat.ne_of_beq_eq_false rfl)
      obtain ⟨uT, rfl⟩ := hsort
      obtain ⟨hdu, hu32, hu⟩ := viewE_sort hrep3.1 hnv
      have hz3 := hlz3.2
      have hzd := zero_decodes hrep3.1.wf2 hz3
      have hu2 : (BitVec.setWidth 64 (x3.img.us.getD (w + 2) 0#32)).toNat = uT :=
        unit_val (u64At_pack (live_facts2 hrep3.1 hnv).2.1 hu32 (by decide)).1 hu32
      rw [← h14]
      have hH66 : RdOK (s.regs.r14.toBitVec + 8456#64) 4 := by
        refine RdOK.within hH ?_
        rw [off264]; decide
      refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (slot66_rd (S := s.regs.r14.toBitVec) (by xpickF) hhs3) hH66)) WrM.reg32 ?_
      xnorm
      xcallK hlv with (ConLecheX86.F2.Prove.F7.KArgs.next V x x3 σ3 φ3 (⟨uT, (x3.hs.getD 66 0#32).toNat⟩ : UV)) (frame := F4)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← h14, ← h15]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        refine ⟨?_, zx32h _, hdu, hzd, hu32, BitVec.isLt _⟩
        first | (rw [hix]; exact hu2) | exact hu2
      case hrep => exact hrep3
      case hn => exact Nat.le_trans hΦ3 hφn
      case htop => exact Nat.le_trans hΦ3 hφt
      case hlo => exact hlim
      case hneed => exact hneed48
      case hacc => exact hacc.of_geom hG3
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
      case hret =>
      intro s4 ob σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG4 : KGeom V x.x x4 := hG3.trans hgeo4
      have hX4 : x.σ.store.Ext σ4.store := hX3.trans hext4
      have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
      have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
      xrun hk
      · xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept
          (by xanyR hm)
      rename_i hob
      obtain ⟨bA, rfl, hrax4⟩ := rax_ob hres4 hob
      have hlb4 : LiveE σ4.store x.a.b := hlb.ext hX4
      xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V x x4 σ4 φ4 (⟨x.a.b, true, x.a.d⟩ : HFD)) (frame := F5)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 hsi hb32, rfl, hdx, hlb4⟩
      case hrep => exact hrep4
      case hn => exact Nat.le_trans hΦ4 hφn
      case htop => exact Nat.le_trans hΦ4 hφt
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact hacc.of_geom hG4
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
      case hret =>
      intro s5 tb σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG5 : KGeom V x.x x5 := hG4.trans hgeo5
      have hX5 : x.σ.store.Ext σ5.store := hX4.trans hext5
      have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)
      have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
      have htb32 : tb < 2 ^ 32 := hres5.2.lt32 hrep5.1.wf
      xrun hk
      xcallK hK.infer with (ConLecheX86.F2.Prove.F7.KArgs.next V x x5 σ5 φ5 (⟨tb, true, x.a.d⟩ : HFD)) (frame := F6)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 hres5.1 htb32, rfl, hdx, hres5.2⟩
      case hrep => exact hrep5
      case hn => exact Nat.le_trans hΦ5 hφn
      case htop => exact Nat.le_trans hΦ5 hφt
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact hacc.of_geom hG5
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
      case hret =>
      intro s6 ttb σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG6 : KGeom V x.x x6 := hG5.trans hgeo6
      have hX6 : x.σ.store.Ext σ6.store := hX5.trans hext6
      have hX6_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX5 hext6 hX5_pk hext6_pk)
      have hΦ6 : φ6 ≤ x.φ := Nat.le_trans hφ6 hΦ5
      have httb32 : ttb < 2 ^ 32 := hres6.2.lt32 hrep6.1.wf
      xrun hk
      xcallK hK.whnf with (ConLecheX86.F2.Prove.F7.KArgs.next V x x6 σ6 φ6 (⟨ttb, x.a.d⟩ : HD)) (frame := F7)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 hres6.1 httb32, hdx, hres6.2⟩
      case hrep => exact hrep6
      case hn => exact Nat.le_trans hΦ6 hφn
      case htop => exact Nat.le_trans hΦ6 hφt
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact hacc.of_geom hG6
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
      case hret =>
      intro s7 w' σ7 x7 φ7 hm7 hres7 hrep7 hgeo7 hext7 hφ7 hext7_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
      have hG7 : KGeom V x.x x7 := hG6.trans hgeo7
      have hX7 : x.σ.store.Ext σ7.store := hX6.trans hext7
      have hX7_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX6 hext7 hX6_pk hext7_pk)
      have hΦ7 : φ7 ≤ x.φ := Nat.le_trans hφ7 hΦ6
      obtain ⟨nv', hnv'⟩ := Option.isSome_iff_exists.mp hres7.2
      have hw7 := viewE_span hrep7.1 hnv'
      have hB7 : WrOK s.regs.r15.toBitVec (4 * x7.img.us.length) := by rw [h15]; exact (hacc.of_geom hG7).1.2.1
      have hrax7 : s7.regs.rax.toBitVec.toNat = w' := hres7.1
      have hw'32 : w' < 2 ^ 32 := hres7.2.lt32 hrep7.1.wf
      rw [← h15]
      have hs73 : x7.hs = x3.hs := hG7.2.2.2.1.trans hG3.2.2.2.1.symm
      have hlz7 : x7.hs.length = 4096 ∧ σ7.store.index[Node.l .zero]? = some (x7.hs.getD 66 0#32).toNat := by first | exact hLZ _ _ _ hrep7.2.2.2.1 | exact hLZ _ _ _ _ hrep7.1 hrep7.2.2.2.1
      have hhs7 : x7.hs.length = 4096 := hlz7.1
      have hH7 : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
        have := (hacc.of_geom hG7).2.2.2.1; rw [hhs7] at this; rw [h14]; exact this
      have hix7 : s7.regs.rax.toBitVec.toNat = w' := hrax7
      simp only [handle_eq] at hw7 hw'32 hrax7
      have hBr7 : RdOK s.regs.r15.toBitVec (4 * x7.img.us.length) := RdOK.of_wr hB7
      have hdi7 : s7.regs.rax.toBitVec.toNat < x7.img.us.length := by omega
      have hdi7' : s7.regs.rax.toBitVec.toNat + 2 < x7.img.us.length := by omega
      xrun hk
      · rename_i htag'
        rw [hix7] at htag'
        have hsort' : ∃ u, nv' = .sort u := by
          have htn : (BitVec.setWidth 8 (x7.img.us.getD w' 0#32)).toNat = tagOf (.e nv') := viewE_tag8 hrep7.1 hnv'
          rw [htag'] at htn
          cases nv'
          all_goals first
            | exact ⟨_, rfl⟩
            | exact absurd htn (Nat.ne_of_beq_eq_false rfl)
        obtain ⟨vT, rfl⟩ := hsort'
        obtain ⟨hdv, hv32, hv⟩ := viewE_sort hrep7.1 hnv'
        have hz7 : σ7.store.index[Node.l .zero]? = some (x3.hs.getD 66 0#32).toNat := by
          rw [← hs73]; exact hlz7.2
        have hzd7 := zero_decodes hrep7.1.wf2 hz7
        have hv2 : (BitVec.setWidth 64 (x7.img.us.getD (w' + 2) 0#32)).toNat = vT :=
          unit_val (u64At_pack (live_facts2 hrep7.1 hnv').2.1 hv32 (by decide)).1 hv32
        rw [← h14]
        have hH76 : RdOK (s.regs.r14.toBitVec + 8456#64) 4 := by
          refine RdOK.within hH7 ?_
          rw [off264]; decide
        refine wpS_mov (OpRdM.rm (RdM.mem AddrEq.base_disp (slot66_rd (S := s.regs.r14.toBitVec) (by xpickF) hhs7) hH76)) WrM.reg32 ?_
        xnorm
        xcallK hlv with (ConLecheX86.F2.Prove.F7.KArgs.next V x x7 σ7 φ7 (⟨vT, (x3.hs.getD 66 0#32).toNat⟩ : UV)) (frame := F8)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
          rw [← h14, ← h15]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          refine ⟨?_, ?_, hdv, hzd7, hv32, BitVec.isLt _⟩
          · first | (rw [hix7]; exact hv2) | exact hv2
          · show (BitVec.setWidth 64 (x7.hs.getD 66 0#32)).toNat = (x3.hs.getD 66 0#32).toNat
            rw [zx32h, hs73]
        case hrep => exact hrep7
        case hn => exact Nat.le_trans hΦ7 hφn
        case htop => exact Nat.le_trans hΦ7 hφt
        case hlo => exact hlim
        case hneed => exact hneed48
        case hacc => exact hacc.of_geom hG7
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyR hm')))
        case hret =>
        intro s8 ob' σ8 x8 φ8 hm8 hres8 hrep8 hgeo8 hext8 hφ8 hext8_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hG8 : KGeom V x.x x8 := hG7.trans hgeo8
        have hX8 : x.σ.store.Ext σ8.store := hX7.trans hext8
        have hX8_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX7 hext8 hX7_pk hext8_pk)
        have hΦ8 : φ8 ≤ x.φ := Nat.le_trans hφ8 hΦ7
        xrun hk
        · xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.decline hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept
            (by xanyR hm)
        rename_i hob' _
        obtain ⟨bB, rfl, hrax8⟩ := rax_ob hres8 hob'
        xend
        refine pi_ret V K (bA && bB) σ8 x8 φ8 (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec)
          (w3 := s.regs.rbp.toBitVec) (w4 := s.regs.rbx.toBitVec) hsp h40 (by first | rfl | bv_omega)
          (by first | rfl | exact hdf) hsaved hkept
          (pi_full hm1 hm2 hm3 hnv hz3 hm4 hm5 hm6 hm7 hnv' hz7 hm8) (and_bool hrax4 hrax8) hrep8 hG8 hX8 hΦ8 hX8_pk hm
      · rename_i htag' _
        rw [hix7] at htag'
        have hns' : ∀ u, nv' ≠ .sort u := by
          rintro u rfl
          have htn : (BitVec.setWidth 8 (x7.img.us.getD w' 0#32)).toNat = 3 := viewE_tag8 hrep7.1 hnv'
          have h3 : BitVec.setWidth 8 (x7.img.us.getD w' 0#32) = 3#8 := BitVec.eq_of_toNat_eq (by rw [htn]; rfl)
          rw [h3] at htag'; exact absurd htag' (by decide)
        xend
        rw [h15] at hm
        exact pi_ret V K false σ7 x7 φ7 (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec)
          (w3 := s.regs.rbp.toBitVec) (w4 := s.regs.rbx.toBitVec) hsp h40 (by first | rfl | bv_omega)
          (by first | rfl | exact hdf) hsaved hkept
          (pi_b_false hm1 hm2 hm3 hnv hz3 hm4 hm5 hm6 hm7 hnv' hns') rfl hrep7 hG7 hX7 hΦ7 hX7_pk hm
    · rename_i htag _
      rw [hix] at htag
      have hns : ∀ u, nv ≠ .sort u := by
        rintro u rfl
        have htn : (BitVec.setWidth 8 (x3.img.us.getD w 0#32)).toNat = 3 := viewE_tag8 hrep3.1 hnv
        have h3 : BitVec.setWidth 8 (x3.img.us.getD w 0#32) = 3#8 := BitVec.eq_of_toNat_eq (by rw [htn]; rfl)
        rw [h3] at htag; exact absurd htag (by decide)
      xend
      rw [h15] at hm
      refine pi_ret V K false σ3 x3 φ3 (w1 := s.regs.r13.toBitVec) (w2 := s.regs.r12.toBitVec)
        (w3 := s.regs.rbp.toBitVec) (w4 := s.regs.rbx.toBitVec) hsp h40 (by first | rfl | bv_omega) (by first | rfl | exact hdf) hsaved hkept
        (pi_a_false hm1 hm2 hm3 hnv hns) rfl hrep3 hG3 hX3 hΦ3 hX3_pk hm

theorem proofIrrel_meets_code {k : Nat} (hk : XInfixAt ProofIrrel.code k) (n : Nat) (hK : KnotMeets V K n)
    (hlv : (lvlEquivC V n).Meets 0 (Kraken.Labels.label! "lvl_equiv")) (hLZ : LZeroSlot V) :
    (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, BitVec.ofNat_eq_ofNat, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk n hK hlv hLZ x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem proof_irrel_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.proof_irrel k) (n : Nat)
    (hK : KnotMeets V K n) (hlv : (lvlEquivC V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLZ : LZeroSlot V) :
    (armC V K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel") :=
  proofIrrel_meets_code V K (code_eq_text ▸ hk) n hK hlv hLZ

end ConLecheX86.F2.Prove.F7.ProofIrrel
