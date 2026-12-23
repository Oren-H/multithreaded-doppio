import ConLecheX86.F2.Prove.F7.ProjFieldDef
import ConLecheX86.F2.Prove.F7.ProjFieldCode
import ConLecheX86.F2.Prove.F7.PairMeets2
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.Hand.Prove.F7.DefeqLazyCuts
import ConLecheX86.Hand.Prove.F7.ProjLazyLemmas
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.Prove.F7.WcR3Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjFieldOf
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split peel8)

/-! ## The model's four ends -/

section Model

variable {k : KnotH} {fe : EnvV} {d f sn i h c us : Nat} {σ : RState}

theorem run_appFn (hh : Red.appFnS σ.store f = some h) : Red.appFn f σ = .ok (h, σ) := by
  simp [Red.appFn, Red.readS, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_view {v : NodeE} (hv : σ.store.viewE? h = some v) : viewE h σ = .ok (v, σ) := by
  simp [viewE, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem run_findC : findC fe c σ = .ok (fe.findV σ.store c, σ) := by
  simp [findC, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- The head is no constant. -/
theorem of_other {v : NodeE} (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some v) (hne : tagOf (.e v) ≠ 4) :
    projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  cases v with
  | const c us => exact absurd rfl hne
  | _ => rfl

/-- The head's name has no declaration number. -/
theorem of_w0 (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c = 0) :
    projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_left h0]
  rfl

/-- The head's constant is no definition. -/
theorem of_nodef (hh : Red.appFnS σ.store f = some h) (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0)
    (hf : ∀ cv a b, fe.findV σ.store c ≠ some (.defnInfo cv a b)) : projFieldOfHF2 k fe d f sn i σ = .ok (none, σ) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC]
  cases hc : fe.findV σ.store c with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv a b => exact absurd hc (hf cv a b)
    | _ => rfl

/-- The projection's node is made and asked. -/
theorem of_field {cv : CValH} {a p w : Handle} {b : ConLeche.ReducibilityHint} {σ1 σ2 : RState} (hh : Red.appFnS σ.store f = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (h0 : σ.store.declOf c ≠ 0) (hf : fe.findV σ.store c = some (.defnInfo cv a b))
    (hm : mkProjHF2 sn i f σ = .ok (p, σ1)) (hw : k.whnfCore false d p σ1 = .ok (w, σ2)) :
    projFieldOfHF2 k fe d f sn i σ = .ok (some (if w = p then none else some w), σ2) := by
  unfold projFieldOfHF2
  rw [RM.bind_ok (run_appFn hh), RM.bind_ok (run_view hv)]
  dsimp only
  rw [RM.bind_ok (m := get) (v := σ) (σ₁ := σ) rfl, ite_eq_right h0, RM.bind_ok run_findC, hf]
  dsimp only
  rw [RM.bind_ok hm, RM.bind_ok hw]
  rfl

end Model

/-! ## The cut table -/

/-- The cuts: before the frame (`entry`, `walk`, `head`, `old`) the state is the call's; `h` is the node reached on the way to the head. -/
inductive Cut (V : KView) where
  | entry
  | walk (h : Nat)
  | head (h : Nat)
  | old
  | ret (σ : RState) (xi : KImg V) (φ : Nat) (v : Option (Option Handle)) (dw : BitVec 64)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The model of the call. -/
noncomputable abbrev Mdl (n : Nat) (x : KArgs V PF) : RM (Option (Option Handle)) :=
  projFieldOfHF2 (K x.fe n x.e) x.fe x.a.d x.a.f x.a.sn x.a.i

/-- What stands before the frame: the call's state but for `rax` and the flags. -/
def Pre0 (nf n : Nat) (x : KArgs V PF) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ PF.regs x.σ x.a s ∧ KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lo.toNat + nf ≤ s.regs.rsp.toBitVec.toNat ∧ KAcc V x.S x.B x.x ∧
  StackArea x.lo s.regs.rsp.toBitVec

/-- The memory before the frame. -/
def Mem0 (x : KArgs V PF) (R : SepProp) (ra : Int64) (b : BitVec 64) : SepProp :=
  (b ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The memory with the frame at `b`, 24 bytes below the entry's stack pointer: the return cell, the caller's `rbx`, 8 bytes not used, the depth. -/
def Mem1 (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) (xi : KImg V) (φ : Nat) (dw b : BitVec 64) : SepProp :=
  (((b + 24#64) ↦₆₄ ra.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (b + 8#64) 8 ∗ (b ↦₆₄ dw)) ∗
    ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- The cut table of `proj_field_of`. -/
noncomputable def cuts (nf n : Nat) (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "proj_field_of"
    | .walk .. => "proj_field_of__walk"
    | .head .. => "proj_field_of__head"
    | .old => "proj_field_of__old"
    | .ret .. => "proj_field_of__ret"
  pre
    | .entry => fun s => Pre0 V nf n x t s
    | .walk h => fun s => Pre0 V nf n x t s ∧ s.regs.rax.toBitVec.toNat = h ∧ Red.appFnS x.σ.store x.a.f = Red.appFnS x.σ.store h ∧
        ∃ f1 a1, x.σ.store.viewE? h = some (.app f1 a1)
    | .head h => fun s => Pre0 V nf n x t s ∧ s.regs.rax.toBitVec.toNat = h ∧ Red.appFnS x.σ.store x.a.f = some h ∧ LiveE x.σ.store h
    | .old => fun s => Pre0 V nf n x t s ∧ Mdl V K n x x.σ = .ok (none, x.σ)
    | .ret σ xi φ v _ => fun s => s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat ∧ s.df = false ∧ Kept t s ∧
        (s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15) ∧
        x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ RdOK s.regs.rsp.toBitVec 32 ∧ KRep V x.fe xi σ ∧ KGeom V x.x xi ∧ x.σ.store.Ext σ.store ∧
        φ ≤ x.φ ∧ KPadsKept x.σ.store σ.store x.x.img xi.img ∧ Mdl V K n x x.σ = .ok (v, σ) ∧ resPF v σ s
  mem
    | .ret _ xi φ _ dw => fun s => Satisfies (Mem1 V x R ra t xi φ dw s.regs.rsp.toBitVec)
    | _ => fun s => Satisfies (Mem0 V x R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => x.a.f + 4
    | .walk h => fun _ => h + 3
    | .head _ => fun _ => 2
    | .old => fun _ => 1
    | .ret .. => fun _ => 1

/-! ## The frame -/

omit [XHost] in
/-- The frame's three words cut from the stack area below `r`. -/
theorem frame24 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
      memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have hlt := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [peel8 (by omega), peel8 (lo := lo) (r := r - 8#64) (by omega), show r - 8#64 - 8#64 = r - 16#64 by bv_omega,
    peel8 (lo := lo) (r := r - 16#64) (by omega), show r - 16#64 - 8#64 = r - 24#64 by bv_omega]

/-- The return before the frame. -/
theorem ret0 {nf n : Nat} {x : KArgs V PF} {R : SepProp} {ra : Int64} {t s st : MachineData} (hp : Pre0 V nf n x t s)
    (hM : Mdl V K n x x.σ = .ok (none, x.σ)) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec.toNat = 1)
    (hm : st.dmem ⊨ Mem0 V x R ra s.regs.rsp.toBitVec) : (fieldOfC V K nf n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp, -, -, -, -, -, -, -, hrep, -⟩ := hp
  refine rmC.out_ret V none x.σ x.x x.φ (by rw [hrsp, hsp]) hdf hsaved hkept
    ⟨hM, hrax, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩ ?_
  rw [← hsp]
  have h2 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec)) hm
  simp only [emp_sepConj]
  exact h2

omit [XHost] in
/-- The stack area below `b + 24` from the frame at `b`. -/
theorem frame_back {x : KArgs V PF} {R : SepProp} {ra : Int64} {t : MachineData} {xi : KImg V} {φ : Nat} {dw b : BitVec 64} {mm : DataMem}
    (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 24 < 2 ^ 64) (hm : mm ⊨ Mem1 V x R ra t xi φ dw b) :
    mm ⊨ memRegion (b + 24#64) 8 ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗
      memRegion x.lo ((b + 24#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (b + 24#64).toNat = b.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [frame24 (lo := x.lo) (r := b + 24#64) (by omega), show b + 24#64 - 8#64 = b + 16#64 by bv_omega,
    show b + 24#64 - 16#64 = b + 8#64 by bv_omega, show b + 24#64 - 24#64 = b by bv_omega]
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (pointsTo64_memRegion _ _))))) ?_
  xent

/-! ## The regions -/

section Regions

set_option maxHeartbeats 4000000 in
/-- The tag test of the structure: an application is walked, another node is its own head. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nf n : Nat) (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K nf n x R ra t).Region ((fieldOfC V K nf n).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hp := hpre
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlf, hvp⟩, hrep, hφn, hφt, hlim, hneed, hacc, harea⟩ := hpre
  have hok := hrep.1
  have hf32 : x.a.f < 2 ^ 32 := hlf.lt32 hok.wf
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlf
  have hsf := viewE_span hok hv
  simp only [Handle] at hf32 hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.f := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by omega
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i hb
    rw [hzx] at hb
    have hna := ReduceNat.tag8_ne hok.arena hv hb
    xcut (.head x.a.f)
    · refine ⟨hp, hzx, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv ?_, hlf⟩
      rintro f1 a1 rfl
      exact hna rfl
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 4) (Nat.le_add_left 4 _)
  ·
    rename_i hb
    rw [hzx] at hb
    have h5 := ReduceNat.tag8_eq hok.arena hv hb
    obtain ⟨f1, a1, rfl⟩ : ∃ f1 a1, v = .app f1 a1 := by cases v <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩
    xcut (.walk x.a.f)
    · exact ⟨hp, hzx, rfl, f1, a1, hv⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_succ_self _

set_option maxHeartbeats 4000000 in
/-- One step of the walk. -/
theorem r_walk {k : Nat} (hk : XInfixAt code k) (nf n : Nat) (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) (h : Nat) :
    (cuts V K nf n x R ra t).Region ((fieldOfC V K nf n).Outcome 0 x R ra t) (.walk h) := by
  xenter hk
  obtain ⟨hp, hax, hfn, f1, a1, hv⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hneed, hacc, harea⟩ := hp0
  have hok := hrep.1
  obtain ⟨-, ⟨hu1, -⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hsf := viewE_span hok hvf
  simp only [Handle] at hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hax' : s.regs.rax.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hu1' : x.x.img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f1 := hu1
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [hax, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat < x.x.img.us.length := by omega
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i hb
    rw [hfv] at hb
    have h5 := ReduceNat.tag8_eq hok.arena hvf hb
    obtain ⟨f2, a2, rfl⟩ : ∃ f2 a2, vf = .app f2 a2 := by cases vf <;> simp [tagOf] at h5 <;> exact ⟨_, _, rfl⟩
    xcut (.walk f1)
    · exact ⟨hp, hfv, by rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf], f2, a2, hvf⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.add_lt_add_right hf 3
  ·
    rename_i hb
    rw [hfv] at hb
    have hna := ReduceNat.tag8_ne hok.arena hvf hb
    xcut (.head f1)
    · refine ⟨hp, hfv, ?_, hlf⟩
      rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf ?_]
      rintro f2 a2 rfl
      exact hna rfl
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 _)

set_option maxHeartbeats 4000000 in
/-- No answer: 1. -/
theorem r_old {k : Nat} (hk : XInfixAt code k) (nf n : Nat) (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K nf n x R ra t).Region ((fieldOfC V K nf n).Outcome 0 x R ra t) .old := by
  xenter hk
  obtain ⟨hp, hM⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hneed, hacc, harea⟩ := hp0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
    simpa using this
  simp only [Mem0]
  xrun hk
  xend
  exact ret0 V K hp hM rfl hdf hsv hkept rfl hm

set_option maxHeartbeats 4000000 in
/-- The frame given back. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (nf n : Nat) (x : KArgs V PF) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (xi : KImg V) (φ : Nat) (v : Option (Option Handle)) (dw : BitVec 64) :
    (cuts V K nf n x R ra t).Region ((fieldOfC V K nf n).Outcome 0 x R ra t) (.ret σ xi φ v dw) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, ⟨hbp, h12, h13, h14, h15⟩, hlo, hrr, hrep, hG, hX, hφ, hpk, hM, hres⟩ := hpre
  have htl := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hmem' : ∀ m, m ⊨ Mem1 V x R ra t xi φ dw s.regs.rsp.toBitVec →
      m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m h
    rw [ht]; exact frame_back V hlo (by omega) h
  simp only [Mem1]
  xrun hk
  xend
  exact rmC.out_ret V v σ xi φ (by rw [ht]; show s.regs.rsp.toBitVec + 32#64 = _; bv_omega) hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
    ⟨hM, hres, hrep, hG, hX, hφ, hpk⟩ (hmem' _ hm)

set_option maxHeartbeats 8000000 in
theorem r_head {k : Nat} (hk : XInfixAt code k) (W : KView) {nm nf : Nat} (hnm : nm + 32 ≤ nf) (n : Nat)
    (hmp : (mkProjK (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "st_mk_proj"))
    (hwc : (whnfCoreC (KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "whnf_core"))
    (x : KArgs (KView.withEnv W) PF) (R : SepProp) (ra : Int64) (t : MachineData) (h : Nat) :
    (cuts (KView.withEnv W) K nf n x R ra t).Region ((fieldOfC (KView.withEnv W) K nf n).Outcome 0 x R ra t) (.head h) := by
  xenter hk
  obtain ⟨hp, hax, hfn, hlh⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx, hlf, ⟨ve, hvp⟩⟩, hrep, hφn, hφt, hlim, hneed, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hwf := hok.wf
  obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.mp hlh
  obtain ⟨-, -, hh2, hh3, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvh
  have hf32 : x.a.f < 2 ^ 32 := hlf.lt32 hwf
  simp only [Handle] at hf32
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hS1 : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  have hE1 : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hb0 : s.regs.rax.toBitVec.toNat < x.x.img.us.length := by omega
  have hb2 : s.regs.rax.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hP2 := hP
  simp only [Mem0] at hP2
  rw [kc_split, show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl] at hP2
  simp only [ConLecheX86.Prove.Env.EnvCells] at hP2
  rw [← h15, ← h14] at hP2
  rw [← hP, hP2]
  xrun hk
  ·
    rename_i hb
    rw [hax] at hb
    have hn4 := ReduceNat.tag8_ne hok.arena hvh hb
    xcut .old
    · exact ⟨hp, of_other hfn hvh hn4⟩
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hb4
  rw [hax] at hb4
  have h4 := ReduceNat.tag8_eq hok.arena hvh hb4
  obtain ⟨cn, us, rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_const_tag h4
  obtain ⟨⟨vn, hvn⟩, -, hcn32, hus32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  simp only [Handle] at hcn32 hus32
  have hcnu : x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 cn := (u64At_pack hpk hcn32 hus32).1
  have hcnv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = cn := by
    rw [hax, hcnu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hcn32
  have hnwl := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  have hbn : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 < x.x.img.us.length := by omega
  have hER := hrep.2.2.1.1
  have hnwv := ConLecheX86.F2.Prove.Env.nw_toNat x.x.img.us cn
  xrun hk
  ·
    rename_i hz
    rw [hcnv] at hz
    have hw : ConLecheX86.F2.Prove.Env.nw x.x.img.us cn = 0 := by rw [hnwv, hz]; rfl
    xcut .old
    · exact ⟨hp, of_w0 hfn hvh (((hER.word cn vn hvn).1).mpr hw)⟩
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hnz
  rw [hcnv] at hnz ⊢
  have hw : ConLecheX86.F2.Prove.Env.nw x.x.img.us cn ≠ 0 := by rw [hnwv]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hnz
  have hd0 : x.σ.store.declOf cn ≠ 0 := fun h => hw (((hER.word cn vn hvn).1).mp h)
  obtain ⟨c, hfind, hcrec⟩ := ConLecheX86.F2.Prove.Env.findV_P hER hvn hw
  have hol := hcrec.1
  have het := hER.et_le
  have hgeo := hER.eb_geom
  have hu32 := (x.x.img.us.getD (cn + 4) 0#32).isLt
  have hob : (BitVec.setWidth 64 (x.x.img.us.getD (cn + 4) 0#32)).toNat = ConLecheX86.F2.Prove.Env.nw x.x.img.us cn := by
    rw [hnwv, BitVec.toNat_setWidth]; omega
  have hix : (BitVec.setWidth 64 (x.x.img.us.getD (cn + 4) 0#32) * 8#64).toNat / 8 = ConLecheX86.F2.Prove.Env.nw x.x.img.us cn := by
    rw [ConLecheX86.F2.Prove.Env.sw64_u32_mul8, BitVec.toNat_ofNat, hnwv]; omega
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  rw [frame24 h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  obtain ⟨hp2, -, hp6, hp8⟩ := ProjPair.Pair.proj_units hok hvp
  obtain ⟨hsn, -, -, hi64, -, hdn⟩ := ProjPair.proj_facts hok hvp
  obtain ⟨-, -, -, -, hvp32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvp
  have hv2 : s.regs.rsi.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hv6 : s.regs.rsi.toBitVec.toNat + 6 < x.x.img.us.length := by omega
  have hv7 : s.regs.rsi.toBitVec.toNat + 7 < x.x.img.us.length := by omega
  xrun hk
  ·
    rename_i hkd
    have hck := ConLecheX86.Prove.F7.UnfoldDef.ck_ne hob (by omega) hcrec hkd (by decide)
    xcut .old
    · refine ⟨hp, of_nodef hfn hvh hd0 ?_⟩
      intro cv a b hc
      rw [hfind] at hc
      exact hck (ConLecheX86.Prove.Env.ckOf_eq_defn.mpr ⟨cv, a, b, Option.some.inj hc⟩)
    · show m ⊨ Mem0 (KView.withEnv W) x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2, frame24 h24]; exact hm
  rename_i hkd
  have hck := ConLecheX86.Prove.F7.UnfoldDef.ck_eq (k := 2) hob (by omega) hcrec hkd (by decide)
  obtain ⟨cv, av, bv, rfl⟩ := ConLecheX86.Prove.Env.ckOf_eq_defn.mp hck
  clear hP hP2
  xcallK hmp with (ConLecheX86.F2.Prove.F7.KArgs.next (KView.withEnv W) x x.x x.σ x.φ (⟨x.a.sn, x.a.i, x.a.f⟩ : HNH)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, show (KView.withEnv W).envCells x.S x.B x.x.env = ConLecheX86.Prove.Env.EnvCells x.S x.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15, ← h14]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, ?_, ?_, hdn, hlf⟩
    · show (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat = x.a.sn
      rw [hsi, hp2]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    · show (u64At x.x.img.us (s.regs.rsi.toBitVec.toNat + 6)).toNat = x.a.i
      rw [hsi, hp6, BitVec.toNat_ofNat]; omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.f
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsv.2.2.2.2.1 hsv.2.2.2.2.2 hkept (by xanyL hm')))
  case hret =>
  intro s1 p σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hp1, hlp⟩ := hres1
  have hp1' : s1.regs.rax.toBitVec.toNat = p := hp1
  have hp32 : p < 2 ^ 32 := hlp.lt32 hrep1.1.wf
  simp only [Handle] at hp32
  have hG1 : KGeom (KView.withEnv W) x.x x1 := hgeo1
  have hX1 : x.σ.store.Ext σ1.store := hext1
  have hΦ1 : φ1 ≤ x.φ := hφ1
  simp only [KAt]
  xrun hk
  xcallK hwc with (ConLecheX86.F2.Prove.F7.KArgs.next (KView.withEnv W) x x1 σ1 φ1 (⟨p, false, x.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, hdx, hlp⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = p
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp1']; omega
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hΦ1 hφn
  case htop => exact Nat.le_trans hΦ1 hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hsv.2.2.2.2.1 hsv.2.2.2.2.2 hkept (by xanyL hm')))
  case hret =>
  intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  obtain ⟨hw1, hlw⟩ := hres2
  have hw1' : s2.regs.rax.toBitVec.toNat = w := hw1
  have hw32 : w < 2 ^ 32 := hlw.lt32 hrep2.1.wf
  simp only [Handle] at hw32
  have hG2 : KGeom (KView.withEnv W) x.x x2 := hG1.trans hgeo2
  have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
  have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
  have hPK2 := KPadsKept.trans hX1 hext2 hpk1 hpk2
  have hMd := of_field (k := K x.fe n x.e) (d := x.a.d) (sn := x.a.sn) (i := x.a.i) hfn hvh hd0 hfind hm1 hm2
  simp only [KAt]
  have hrs : RdOK (s.regs.rsp.toBitVec - 24#64) 32 := by simpa using hsr
  have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by bv_omega
  have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
  have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
  have hsp24 : (s.regs.rsp.toBitVec - 24#64).toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [← hsp]; omega
  have hlo24 : x.lo.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by omega
  xrun hk
  ·
    rename_i hne
    have hwp : w ≠ p := by
      intro e
      have : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.setWidth 32 s2.regs.rax.toBitVec :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp1', hw1', e])
      rw [this, beq_self_eq_true] at hne
      exact absurd hne (by decide)
    rw [ite_eq_right hwp] at hMd
    xcut (.ret σ2 x2 φ2 (some (some w)) s.regs.rdx.toBitVec)
    · exact ⟨hsp24, by first | rfl | exact hdf, hkept, ⟨hsv.2.1, hsv.2.2.1, hsv.2.2.2.1, hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, hlo24, hrs, hrep2, hG2, hX2,
        hΦ2, hPK2, hMd, hw1', hlw⟩
    · show m ⊨ Mem1 (KView.withEnv W) x R ra t x2 φ2 s.regs.rdx.toBitVec (s.regs.rsp.toBitVec - 24#64)
      simp only [Mem1, e24, e16, e8]
      rw [← hsv.1]
      xsep hm
  ·
    rename_i heq _
    have hwp : w = p := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp1', hw1', Nat.mod_eq_of_lt hp32, Nat.mod_eq_of_lt hw32] at this
      exact this.symm
    rw [ite_eq_left hwp] at hMd
    xcut (.ret σ2 x2 φ2 (some none) s.regs.rdx.toBitVec)
    · exact ⟨hsp24, by first | rfl | exact hdf, hkept, ⟨hsv.2.1, hsv.2.2.1, hsv.2.2.2.1, hsv.2.2.2.2.1, hsv.2.2.2.2.2⟩, hlo24, hrs, hrep2, hG2, hX2,
        hΦ2, hPK2, hMd, rfl⟩
    · show m ⊨ Mem1 (KView.withEnv W) x R ra t x2 φ2 s.regs.rdx.toBitVec (s.regs.rsp.toBitVec - 24#64)
      simp only [Mem1, e24, e16, e8]
      rw [← hsv.1]
      xsep hm

/-- **`proj_field_of` meets its contract** at every rank at which `whnf_core` meets its own, whatever code calls it. -/
theorem fieldOf_meets (W : KView) (nm nf : Nat) : FieldOfMeets K code W nm nf := by
  intro k hk n hnf hmp hwc x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hka, -, harea⟩ := hacc
  refine (cuts (KView.withEnv W) K nf n x R ra t).runs_label (fun
    | .entry => r_entry _ K hk nf n x R ra t
    | .walk h => r_walk _ K hk nf n x R ra t h
    | .head h => r_head K hk W hnf n hmp hwc x R ra t h
    | .old => r_old _ K hk nf n x R ra t
    | .ret σ xi φ v dw => r_ret _ K hk nf n x R ra t σ xi φ v dw) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, h14, h15, hregs, hrep, hφn, hφt, hlim, hneed, hka, harea⟩ ?_
  simp only [fieldOfC, rmC, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact hmem

end Regions

end ConLecheX86.F2.Prove.F7.ProjFieldOf
