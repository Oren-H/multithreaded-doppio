import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.CtxU
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.WcallK2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.StructEtaExpand
open_if_ns ConLecheX86.Prove

/-! ## The model's runs -/

section Model

variable {e : Bool} {kn : KnotH} {fe : EnvV}

theorem m_zero (d a b t : Nat) :
    M3c.structEtaExpandHF2 e kn fe 0 d a b t = M3c.structEtaFullHF2 e kn fe d a b := by
  rw [M3c.structEtaExpandHF2]

theorem m_succ_other {n d a b t : Nat} {v : NodeE} {σ : RState} (hv : σ.store.viewE? t = some v)
    (hne : ∀ x y, v ≠ .forallE x y) :
    M3c.structEtaExpandHF2 e kn fe (n + 1) d a b t σ = .ok (false, σ) := by
  rw [M3c.structEtaExpandHF2]
  cases v with
  | forallE x y => exact absurd rfl (hne x y)
  | _ => rm_simp [viewE, hv]

/-- One binder's work behind its opening. -/
noncomputable def step (e : Bool) (kn : KnotH) (fe : EnvV) (n d a b body fv : Nat) : RM Bool := do
  let body' ← Red.inst1F2 body fv
  let a' ← mkAppHF2 a fv
  let b' ← mkAppHF2 b fv
  M3c.structEtaExpandHF2 e kn fe n (d + 1) a' b' body'

theorem m_succ_open {n d a b t dom body : Nat} {σ : RState} (hv : σ.store.viewE? t = some (.forallE dom body)) :
    M3c.structEtaExpandHF2 e kn fe (n + 1) d a b t σ = withOpenG opF2 d dom (step e kn fe n d a b body) true σ := by
  rw [M3c.structEtaExpandHF2]
  show (viewE t >>= _) σ = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run (ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩)]
  rfl

theorem m_step {n d a b body fv t' a' b' : Nat} {σ2 σ3 σ4 σ5 : RState}
    (h3 : Red.inst1F2 body fv 0 σ2 = .ok (t', σ3)) (h4 : mkAppHF2 a fv σ3 = .ok (a', σ4))
    (h5 : mkAppHF2 b fv σ4 = .ok (b', σ5)) :
    step e kn fe n d a b body fv σ2 = M3c.structEtaExpandHF2 e kn fe n (d + 1) a' b' t' σ5 := by
  show (Red.inst1F2 body fv 0 >>= _) σ2 = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run h3]
  show (mkAppHF2 a fv >>= _) σ3 = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run h4]
  show (mkAppHF2 b fv >>= _) σ4 = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run h5]

end Model

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-- The children of a live `forallE` node are below it and live (`WF.decodes`). -/
theorem forall_kids2 {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, ht, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  exact ⟨hty, hbb, live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

/-- The header unit's tag byte as `movzbl 0(%r15,%r12,4)` and `cmpl $7` see it: a `forallE`. -/
theorem tag_eq7_32u {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : fld (hdrAt us w) 0 8 = tagOf (.e v))
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD w 0#32)) = 7#32) :
    ∃ a b, v = .forallE a b := by
  have h2 := congrArg BitVec.toNat h
  rw [tag32u, htag] at h2
  cases v <;> simp [tagOf] at h2 <;> exact ⟨_, _, rfl⟩

theorem tag_ne7_32u {us : List (BitVec 32)} {w : Nat} {v : NodeE}
    (htag : fld (hdrAt us w) 0 8 = tagOf (.e v))
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD w 0#32)) == 7#32) = false) :
    ∀ a b, v ≠ .forallE a b := by
  intro a b hab
  subst hab
  have e : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD w 0#32)) = 7#32 :=
    BitVec.eq_of_toNat_eq (by rw [tag32u, htag]; rfl)
  rw [e] at h
  exact absurd h (by decide)

/-! ## Stack arithmetic -/

theorem sub56_nat (r : BitVec 64) (h : 56 ≤ r.toNat) : (r - 56#64).toNat = r.toNat - 56 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia

/-- The 56 bytes of the frame below `r`, as seven 8-byte regions, and the rest of the stack area. -/
theorem frame_split {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
        memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗
          memRegion lo ((r - 56#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e56 : (r - 56#64).toNat = r.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e56]
  rw [memRegion_split_below (n := 56) h]
  have s1 := memRegion_split (r - BitVec.ofNat 64 56) 8 48 (by lia)
  have s2 := memRegion_split (r - BitVec.ofNat 64 48) 8 40 (by lia)
  have s3 := memRegion_split (r - BitVec.ofNat 64 40) 8 32 (by lia)
  have s4 := memRegion_split (r - BitVec.ofNat 64 32) 8 24 (by lia)
  have s5 := memRegion_split (r - BitVec.ofNat 64 24) 8 16 (by lia)
  have s6 := memRegion_split (r - BitVec.ofNat 64 16) 8 8 (by lia)
  have f1 : r - BitVec.ofNat 64 56 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 48 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f2 : r - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 40 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f3 : r - BitVec.ofNat 64 40 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f4 : r - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 24 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f5 : r - BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 16 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have f6 : r - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 8 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [f1] at s1; rw [f2] at s2; rw [f3] at s3; rw [f4] at s4; rw [f5] at s5; rw [f6] at s6
  rw [show (56 : Nat) = 8 + 48 by rfl, s1, show (48 : Nat) = 8 + 40 by rfl, s2,
    show (40 : Nat) = 8 + 32 by rfl, s3, show (32 : Nat) = 8 + 24 by rfl, s4, show (24 : Nat) = 8 + 16 by rfl, s5,
    show (16 : Nat) = 8 + 8 by rfl, s6]
  simp only [sepConj_assoc]
  ac_rfl

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

theorem to_any2 {A B F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ (B ∗ F)) : m ⊨ anyHeap ∗ F := by
  rw [← sepConj_assoc] at h; exact any_frame h

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- the loop head: the model state, the image, `S_FUEL`, `a` (`rbx`), `b` (`rbp`), `t` (`r12`), the binders
  still to open (`r13`), the depth word at `0(%rsp)` -/
  | loop (σc : RState) (xc : KImg V) (φc a b tt kk : Nat) (dv : BitVec 64)

/-- The frame at the loop head (`t` the entry): the return cell, the four saved registers, the pad, the `fv` slot,
the depth slot. -/
def FrameL (ra : Int64) (t : MachineData) (dv : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ dv)

/-- What holds at the loop head besides the memory. -/
def LoopPre (n : Nat) (x : KArgs V ExpArgs) (t : MachineData) (σc : RState) (xc : KImg V) (φc a b tt kk : Nat)
    (dv : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ s.regs.r12.toBitVec.toNat = tt ∧
  s.regs.r13.toBitVec.toNat = kk ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  RunsTo x.σ.store.ctx (M3c.structEtaExpandHF2 x.e (K x.fe n x.e) x.fe x.a.k x.a.d x.a.a x.a.b x.a.t x.σ)
    (M3c.structEtaExpandHF2 x.e (K x.fe n x.e) x.fe kk dv.toNat a b tt) σc ∧
  KRep V x.fe xc σc ∧ KGeom V x.x xc ∧ ExtC x.σ.store σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧
  LiveE σc.store a ∧ LiveE σc.store b ∧ LiveE σc.store tt ∧ KAcc V x.S x.B x.x

/-- The frame at the loop head in the loop's `rsp` `b` (the entry's `rsp` is `b + 56`). -/
def FrameS (ra : Int64) (t : MachineData) (dv b : BitVec 64) : SepProp :=
  ((b + 56#64) ↦₆₄ ra.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 16#64) 8 ∗
    memRegion (b + 8#64) 8 ∗ (b ↦₆₄ dv)

omit [XHost] in
theorem frame_rel {ra : Int64} {t : MachineData} {dv b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 56#64) :
    FrameL ra t dv = FrameS ra t dv b := by
  have e1 : b + 56#64 - 8#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 56#64 - 16#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 56#64 - 24#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 56#64 - 32#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 56#64 - 40#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 56#64 - 48#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 56#64 - 56#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameL, FrameS, hb, e1, e2, e3, e4, e5, e6, e7]

def cuts (n : Nat) (x : KArgs V ExpArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab | .entry => "struct_eta_expand" | .loop .. => "struct_eta_expand__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (structEtaExpandC V K n).args x s ∧ (structEtaExpandC V K n).acc x s
    | .loop σc xc φc a b tt kk dv => LoopPre V K n x t σc xc φc a b tt kk dv
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ xc φc _ _ _ _ dv => fun _ => SepProp.Satisfies (FrameL ra t dv ∗
        ((KCells V x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 56#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ _ _ _ kk _ => fun _ => kk

/-- A return of the function from the loop's frame (`b` the loop's `rsp`, the entry's `b + 56`): the frame's cells
back into the stack area, the return cell into a region. -/
theorem ret_out {n : Nat} {x : KArgs V ExpArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 56#64) (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 64#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : M3c.structEtaExpandHF2 x.e (K x.fe n x.e) x.fe x.a.k x.a.d x.a.a x.a.b x.a.t x.σ = .ok (v, σ') ∧
      resB v σ' st.noMem ∧ KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion (b + 56#64) 8 ∗ ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
        memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion b 8 ∗
          memRegion x.lo (b.toNat - x.lo.toNat))) ∗ R)) :
    (structEtaExpandC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  have e1 : b + 56#64 - 8#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 56#64 - 16#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 56#64 - 24#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 56#64 - 32#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 56#64 - 40#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 56#64 - 48#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 56#64 - 56#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [frame_split h56, hb, e1, e2, e3, e4, e5, e6, e7]
  exact Satisfies.mono hP hm

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V ExpArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K n x R ra t).Region ((structEtaExpandC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8, hla, hlb, hlt⟩, hrep, hφn, hφt, hlo,
    -⟩, ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (to_any2 hm)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h56 : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 331776 := rfl; lia
    have hfr : StackAt 56 s.regs.rsp.toBitVec := harea.guard h56
    obtain ⟨hfrR, hfrW⟩ := hfr
    rw [frame_split h56]
    have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
    have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
    have ht32 : x.a.t < 2 ^ 32 := hlt.lt32 hrep.1.wf
    xrun hk
    xcut (.loop x.σ x.x x.φ x.a.a x.a.b x.a.t x.a.k s.regs.r8.toBitVec)
    · refine ⟨by rw [hsp], hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, zx32 hdi ha32, zx32 hsi hb32,
        zx32 hdx ht32, hcx, ?_, ?_, by rw [← hsp]; exact hal, by rw [← hsp]; exact hlim, hsp ▸ harea, hlo, hφn,
        hφt, by rw [hr8]; exact .here _ _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, ExtC.refl _, Nat.le_refl _, fun _ _ _ => rfl, hla, hlb, hlt,
        ⟨hsA, htA, heA, hhA, hkA⟩⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
    · simp only [FrameL, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14, ← h15]
      xsep hm
    · show x.a.k < 2 ^ 64
      rw [← hcx]; exact BitVec.isLt _

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (nd : Nat) (hnd : nd ≤ 65536) (hV : CtxFree V)
    (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hfull : (structEtaFullC V K n).Meets 0 (Kraken.Labels.label! "struct_eta_full"))
    (x : KArgs V ExpArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc a b tt kk : Nat) (dv : BitVec 64) :
    (cuts V K n x R ra t).Region ((structEtaExpandC V K n).Outcome 0 x R ra t) (.loop σc xc φc a b tt kk dv) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt, hmod, hrep,
    hgeo, hext, hφ, hext_pk, hla, hlb, hlt, hacc0⟩ := hpre
  have hcs : cStackSlack = 331776 := rfl
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ht56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; exact sub56_nat _ (by lia)
  obtain ⟨hfrR, hfrW⟩ : StackAt 56 t.regs.rsp.toBitVec := harea.guard ht56
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [hsp]] at hfrR hfrW
  have hS : x.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : x.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have haccc : KAcc V x.S x.B xc := hacc0.of_geom hgeo
  have hBr : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := by rw [← hB]; exact haccc.1.2.1
  have ha32 : a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have ht32 : tt < 2 ^ 32 := hlt.lt32 hrep.1.wf
  rw [frame_rel hb, ← hsp]
  simp only [FrameS, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [hS, hB]
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  xrun hk
  case ht.h.h.h =>
    rename_i _ hz
    have hk0 : kk = 0 := by rw [← h13, hz]; rfl
    xcallK2 hfull with (re V x xc σc φc (⟨a, b, dv.toNat⟩ : HHD)) (frame := G1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
      rw [← hS, ← hB]
      xent
    case h14 => exact hS.symm
    case h15 => exact hB.symm
    case hregs => exact ⟨zx32 hbx ha32, zx32 hbp hb32, rfl, hla, hlb⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact haccc
    case hxacc => trivial
    case harea => exact hareaC
    case hal => exact halC
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
      simp only [re] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
      xrun hk
      xend
      refine ret_out V K v1 (putCtx σ1 x.σ.store.ctx) x1 φ1 hb ht56 rfl (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hmod.done (by rw [hk0, m_zero]; exact hm1) hext1, hres1, hV.rep _ hrep1, hgeo.trans hgeom1, (hext.snoc hext1).back,
          Nat.le_trans hφ1 hφ, (show KPadsKept x.σ.store σ1.store x.x.img x1.img from KPadsKept.transC hext (.of_ext hext1) hext_pk hext1_pk)⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      xent
  case h.hf =>
    rename_i _ hnz
    obtain ⟨k', hk'⟩ : ∃ k', kk = k' + 1 := ⟨kk - 1, by
      have : kk ≠ 0 := by
        intro h0
        have e : s.regs.r13.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h13, h0]; rfl)
        rw [e] at hnz; exact absurd hnz (by decide)
      lia⟩
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hlt
    obtain ⟨htag, hfl, hw1, hw2, hw32⟩ := live_facts2 hrep.1 hvt
    have hup : 3 ≤ (Node.e vt).units := by
      unfold Node.units; split
      · lia
      · have := two_le_words (Node.e vt); lia
    have h12' : s.regs.r12.toBitVec.toNat < xc.img.us.length := by lia
    have h12d : s.regs.r12.toBitVec.toNat + 2 < xc.img.us.length := by lia
    xrun hk
    case ht.h.h.h.h.h.h.h =>
      rename_i h7 _
      rw [h12] at h7
      have hne := tag_ne7_32u htag h7
      xend
      refine ret_out V K false (putCtx σc x.σ.store.ctx) xc φc hb ht56 rfl (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hmod.done (by rw [hk']; exact m_succ_other hvt hne) (Store.Ext.refl _), rfl, hV.rep _ hrep, hgeo, hext.back, hφ, hext_pk⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [hS, hB]
      xent
    case h.h.hf.h =>
      rename_i h7 _
      rw [h12] at h7
      obtain ⟨dom, body, rfl⟩ := tag_eq7_32u htag h7
      have hpk : xc.img.us.getD (tt + 1) 0 = BitVec.ofNat 32 dom ∧ xc.img.us.getD (tt + 2) 0 = BitVec.ofNat 32 body :=
        hfl
      have hu3 : (Node.e (NodeE.forallE dom body)).units = 3 := rfl
      obtain ⟨hdw, hbw, hld, hlbd⟩ := forall_kids2 hrep.1.wf hvt
      have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
      xcallKF2 (show (ctxOpenK V opF2 nd).Meets 0 (Kraken.Labels.label! "ctx_open") from hF) with (re V x xc σc φc (⟨dv.toNat, dom, true⟩ : OA)) (frame := F1)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [hS, hB]
        xent
      case h14 => exact hS.symm
      case h15 => exact hB.symm
      case hregs => exact ⟨rfl, by rw [h12]; exact unit_val hpk.1 (Nat.lt_trans hdw hw32), ⟨fun _ => rfl, fun _ => rfl⟩, hld⟩
      case hxi => trivial
      case hxf => exact AfterOne.first _ _
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => exact hneedM
      case hacc => exact haccc
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
      case hret =>
        intro s2 fv σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        have hfv2 : s2.regs.rax.toBitVec.toNat = fv := hres2.1
        have hlfv : LiveE σ2.store fv := hres2.2
        have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep2.1.wf
        have hd29 : dv.toNat < 2 ^ 29 := (openOK_opF2.openC hrep.1.wf2 hld hm2).1
        have hrun := RunsTo.opened openOK_opF2 (hmod.go (by rw [hk']; exact m_succ_open hvt) (Store.Ext.refl _))
          (hV.strict hrep) hrep.1.wf2 hld hm2
        have hrepo := hV.rep (ctxAt dv.toNat fv σc.store.ctx) hrep2
        have hv2 : σ2.store.viewE? tt = some (.forallE dom body) := hext2.viewE? hvt
        obtain ⟨-, hfl2, -, hw2', -⟩ := live_facts2 hrep2.1 hv2
        have hpk2 : x2.img.us.getD (tt + 2) 0 = BitVec.ofNat 32 body := hfl2.2
        have hG2 : KGeom V x.x x2 := hgeo.trans hgeom2
        have hX2 : ExtC x.σ.store (putCtx σ2 (ctxAt dv.toNat fv σc.store.ctx)).store := (hext.snoc hext2).withCtx _
        have hX2_pk : KPadsKept x.σ.store (putCtx σ2 (ctxAt dv.toNat fv σc.store.ctx)).store x.x.img x2.img :=
          (show KPadsKept x.σ.store σ2.store x.x.img x2.img from KPadsKept.transC hext (.of_ext hext2) hext_pk hext2_pk)
        have hc2 : ExtC σc.store (putCtx σ2 (ctxAt dv.toNat fv σc.store.ctx)).store := (ExtC.of_ext hext2).withCtx _
        have hlfo : LiveE (putCtx σ2 (ctxAt dv.toNat fv σc.store.ctx)).store fv := hlfv
        have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
          rw [← hB]; exact (hacc0.of_geom hG2).1.2.1
        have h12b : s.regs.r12.toBitVec.toNat < x2.img.us.length := by lia
        have h12c : s.regs.r12.toBitVec.toNat + 2 < x2.img.us.length := by lia
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [hS, hB]
        xrun hk
        xcallK2 hIn with (re V x x2 (putCtx σ2 (ctxAt dv.toNat fv σc.store.ctx)) φ2 (⟨body, fv, 0⟩ : HHN)) (frame := F2)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
          rw [hS, hB]
          xent
        case h14 => exact hS.symm
        case h15 => exact hB.symm
        case hregs =>
          exact ⟨by rw [h12]; exact unit_val hpk2 (Nat.lt_trans hbw hw32), zx32 hfv2 hfv32, rfl,
            ConLecheX86.F2.Prove.F7.LiveE.extC hlbd hc2, hlfo⟩
        case hrep => exact hrepo
        case hn => exact Nat.le_trans (Nat.le_trans hφ2 hφ) hφt
        case htop => exact Nat.le_trans (Nat.le_trans hφ2 hφ) hφt
        case hlo => exact hlo
        case hneed => exact hneedM
        case hacc => exact hacc0.of_geom hG2
        case hxacc => trivial
        case harea => exact hareaC
        case hal => exact halC
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
        case hret =>
          intro s3 t' σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
          simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
          have ht3 : s3.regs.rax.toBitVec.toNat = t' := hres3.1
          have hlt3 : LiveE σ3.store t' := hres3.2
          have ht'32 : t' < 2 ^ 32 := hlt3.lt32 hrep3.1.wf
          have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
          have hX3 : ExtC x.σ.store σ3.store := hX2.snoc hext3
          have hX3_pk := KPadsKept.transC hX2 (.of_ext hext3) hX2_pk hext3_pk
          have hc3 : ExtC σc.store σ3.store := hc2.snoc hext3
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
          rw [hS, hB]
          xrun hk
          xcallK2 hA with (re V x x3 σ3 φ3 (⟨a, fv⟩ : HH)) (frame := F3)
          case hmem =>
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [hS, hB]
            xent
          case h14 => exact hS.symm
          case h15 => exact hB.symm
          case hregs => exact ⟨zx32 hbx ha32, hfv2, ConLecheX86.F2.Prove.F7.LiveE.extC hla hc3, hlfo.ext hext3⟩
          case hrep => exact hrep3
          case hn => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ)) hφt
          case htop => exact Nat.le_trans (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ)) hφt
          case hlo => exact hlo
          case hneed => exact hneedM
          case hacc => exact hacc0.of_geom hG3
          case hxacc => trivial
          case harea => exact hareaC
          case hal => exact halC
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
          case hret =>
            intro s4 a' σ4 x4 φ4 hm4 hres4 hrep4 hgeom4 hext4 hφ4 hext4_pk
            simp only [re] at hm4 hrep4 hgeom4 hext4 hφ4 hext4_pk
            have ha4 : s4.regs.rax.toBitVec.toNat = a' := hres4.1
            have hla4 : LiveE σ4.store a' := hres4.2
            have ha'32 : a' < 2 ^ 32 := hla4.lt32 hrep4.1.wf
            have hG4 : KGeom V x.x x4 := hG3.trans hgeom4
            have hX4 : ExtC x.σ.store σ4.store := hX3.snoc hext4
            have hX4_pk := KPadsKept.transC hX3 (.of_ext hext4) hX3_pk hext4_pk
            have hc4 : ExtC σc.store σ4.store := hc3.snoc hext4
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [hS, hB]
            xrun hk
            xcallK2 hA with (re V x x4 σ4 φ4 (⟨b, fv⟩ : HH)) (frame := F4)
            case hmem =>
              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
              rw [hS, hB]
              xent
            case h14 => exact hS.symm
            case h15 => exact hB.symm
            case hregs => exact ⟨zx32 hbp hb32, hfv2, ConLecheX86.F2.Prove.F7.LiveE.extC hlb hc4, hlfo.ext (hext3.trans hext4)⟩
            case hrep => exact hrep4
            case hn => exact Nat.le_trans (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ))) hφt
            case htop => exact Nat.le_trans (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ))) hφt
            case hlo => exact hlo
            case hneed => exact hneedM
            case hacc => exact hacc0.of_geom hG4
            case hxacc => trivial
            case harea => exact hareaC
            case hal => exact halC
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept (any_drop hm' (by xent))))
            case hret =>
              intro s5 b' σ5 x5 φ5 hm5 hres5 hrep5 hgeom5 hext5 hφ5 hext5_pk
              simp only [re] at hm5 hrep5 hgeom5 hext5 hφ5 hext5_pk
              have hb5 : s5.regs.rax.toBitVec.toNat = b' := hres5.1
              have hlb5 : LiveE σ5.store b' := hres5.2
              have hb'32 : b' < 2 ^ 32 := hlb5.lt32 hrep5.1.wf
              have hG5 : KGeom V x.x x5 := hG4.trans hgeom5
              have hX5 : ExtC x.σ.store σ5.store := hX4.snoc hext5
              have hX5_pk := KPadsKept.transC hX4 (.of_ext hext5) hX4_pk hext5_pk
              have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ)))
              have hdv1 : (dv + 1#64).toNat = dv.toNat + 1 := by
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              have hr13 : (s.regs.r13.toBitVec - 1#64).toNat = k' := by
                have := s.regs.r13.toBitVec.isLt
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
              rw [hS, hB]
              xrun hk
              xcut (.loop σ5 x5 φ5 a' b' t' k' (dv + 1#64))
              · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, zx32 ha4 ha'32, zx32 hb5 hb'32,
                  zx32 ht3 ht'32, hr13, hS14, hB15, hal, hlim, harea, hlo, hφn, hφt,
                  hrun.go (by rw [hdv1]; exact m_step hm3 hm4 hm5) (hext3.trans (hext4.trans hext5)), hrep5, hG5, hX5, hΦ5, hX5_pk,
                  hla4.ext hext5, hlb5, hlt3.ext (hext4.trans hext5), hacc0⟩
              · rw [frame_rel hb, ← hsp]
                simp only [FrameS, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [hS, hB]
                xsep hm
              · show k' < kk
                lia

/-- **`struct_eta_expand` meets its contract** at rank `n`, at every placement `k` of its code, whenever
`struct_eta_full` meets its arm contract at the same rank and `ctx_open`, the maker `st_mk_app` and the walk
`inst1_m` meet their knot forms at `fuelTop` with a stack need of at most 64 KiB. -/
theorem struct_eta_expand_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.StructEtaExpand.code k) (n : Nat) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hV : CtxFree V) (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hfull : (structEtaFullC V K n).Meets 0 (Kraken.Labels.label! "struct_eta_full")) :
    (structEtaExpandC V K n).Meets 0 (Kraken.Labels.label! "struct_eta_expand") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label
    (fun
      | .entry => r_entry V K hk n x R ra t
      | .loop σc xc φc a b tt kk dv => r_loop V K hk n nd hnd hV hF hIn hA hfull x R ra t σc xc φc a b tt kk dv)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.StructEtaExpand
