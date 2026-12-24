import ConLecheX86.F2.Prove.F7.CtxCall1
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7aEtaCode
import ConLecheX86.F2.Prove.F7.EtaCert
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.RecEtaTeleM
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.WcallK2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.EtaCert
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.EtaCert

/-! ## The model's runs -/

/-- `Expr.ioNeutral`'s answer on the head's view. -/
def neut : NodeE → Bool
  | .lam .. | .letE .. | .bvar _ => false
  | _ => true

theorem ioNeutral_run {b h : Nat} {v : NodeE} {σ : RState} (hf : Red.appFnS σ.store b = some h)
    (hv : σ.store.viewE? h = some v) : ioNeutralH b σ = .ok (neut v, σ) := by
  unfold ioNeutralH headViewH Red.appFn Red.readS viewE
  cases v <;> rm_simp [hf, hv, neut]

theorem neut6 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 6#32) : neut e = false := by
  cases e <;> simp [tagOf, neut] at h ⊢

theorem neut8 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 8#32) : neut e = false := by
  cases e <;> simp [tagOf, neut] at h ⊢

theorem neut1 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 1#32) : neut e = false := by
  cases e <;> simp [tagOf, neut] at h ⊢

theorem neut_true {e : NodeE} (h6 : (BitVec.ofNat 32 (tagOf (.e e)) == 6#32) = false)
    (h8 : (BitVec.ofNat 32 (tagOf (.e e)) == 8#32) = false) (h1 : (BitVec.ofNat 32 (tagOf (.e e)) == 1#32) = false) :
    neut e = true := by
  cases e <;> simp [tagOf, neut] at h6 h8 h1 ⊢

section ModelRuns

variable {k : KnotH}

theorem m_notneutral {d ty body b : Nat} {σ : RState} (h0 : ioNeutralH b σ = .ok (false, σ)) :
    etaCertHF2 k d ty body b σ = .ok (false, σ) := by
  rw [etaCertHF2]
  rm_simp [h0]

theorem m_notpi {d ty body b tb w : Nat} {v : NodeE} {σ σ1 σ2 : RState}
    (h0 : ioNeutralH b σ = .ok (true, σ)) (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (w, σ2))
    (hv : σ2.store.viewE? w = some v) (hne : ∀ a c, v ≠ .forallE a c) :
    etaCertHF2 k d ty body b σ = .ok (false, σ2) := by
  rw [etaCertHF2]
  cases v with
  | forallE a c => exact absurd rfl (hne a c)
  | _ => rm_simp [h0, h1, h2, viewE, hv]

theorem m_d1 {d ty body b tb w ty2 cod2 : Nat} {σ σ1 σ2 σ3 : RState}
    (h0 : ioNeutralH b σ = .ok (true, σ)) (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (w, σ2))
    (hv : σ2.store.viewE? w = some (.forallE ty2 cod2)) (h3 : k.defeq d ty2 ty σ2 = .ok (false, σ3)) :
    etaCertHF2 k d ty body b σ = .ok (false, σ3) := by
  rw [etaCertHF2]
  rm_simp [h0, h1, h2, viewE, hv, h3]

theorem m_d2 {d ty body b tb w ty2 cod2 fv b1 ba : Nat} {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 : RState}
    (h0 : ioNeutralH b σ = .ok (true, σ)) (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (w, σ2))
    (hv : σ2.store.viewE? w = some (.forallE ty2 cod2)) (h3 : k.defeq d ty2 ty σ2 = .ok (true, σ3))
    (h4 : ∀ {α : Type} (g : Handle → RM α), withOpenF2 d ty g true σ3 = under σ3.store.ctx (g fv) σ4) (h5 : Red.inst1F2 body fv 0 σ4 = .ok (b1, σ5))
    (h6 : mkAppHF2 b fv σ5 = .ok (ba, σ6)) (h7 : k.defeq (d + 1) b1 ba σ6 = .ok (false, σ7)) :
    etaCertHF2 k d ty body b σ = .ok (false, putCtx σ7 σ3.store.ctx) := by
  rw [etaCertHF2]
  rm_simp [h0, h1, h2, viewE, hv, h3]
  refine (h4 _).trans (under_ok ?_)
  rm_simp [h5, h6, h7]

theorem m_last {d ty body b tb w ty2 cod2 fv b1 ba t1 t2 : Nat} {r : Bool}
    {σ σ1 σ2 σ3 σ4 σ5 σ6 σ7 σ8 σ9 σ10 : RState}
    (h0 : ioNeutralH b σ = .ok (true, σ)) (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (w, σ2))
    (hv : σ2.store.viewE? w = some (.forallE ty2 cod2)) (h3 : k.defeq d ty2 ty σ2 = .ok (true, σ3))
    (h4 : ∀ {α : Type} (g : Handle → RM α), withOpenF2 d ty g true σ3 = under σ3.store.ctx (g fv) σ4) (h5 : Red.inst1F2 body fv 0 σ4 = .ok (b1, σ5))
    (h6 : mkAppHF2 b fv σ5 = .ok (ba, σ6)) (h7 : k.defeq (d + 1) b1 ba σ6 = .ok (true, σ7))
    (h8 : k.infer (d + 1) b1 σ7 = .ok (t1, σ8)) (h9 : Red.inst1F2 cod2 fv 0 σ8 = .ok (t2, σ9))
    (h10 : k.defeq (d + 1) t1 t2 σ9 = .ok (r, σ10)) :
    etaCertHF2 k d ty body b σ = .ok (r, putCtx σ10 σ3.store.ctx) := by
  rw [etaCertHF2]
  rm_simp [h0, h1, h2, viewE, hv, h3]
  refine (h4 _).trans (under_ok ?_)
  cases r <;> rm_simp [h5, h6, h7, h8, h9, h10]

end ModelRuns

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem to_any {A F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ F) : m ⊨ anyHeap ∗ F :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h

theorem to_any2 {A B F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ (B ∗ F)) : m ⊨ anyHeap ∗ F := by
  rw [← sepConj_assoc] at h; exact to_any h

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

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

/-- The frame below the entry's `rsp` (`b + 56`), relative to the body's `rsp` `b`: the return cell, the four saved
registers, the pad and the two slots. -/
def FrameB (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 56#64) ↦₆₄ ra.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 16#64) 8 ∗
    memRegion (b + 8#64) 8 ∗ memRegion b 8

/-- The stack area above `lo` up to the entry's `rsp` (`b + 56`), split at the body's `rsp` `b`. -/
theorem area_splitB {lo b : BitVec 64} (h : lo.toNat ≤ b.toNat) (hb : b.toNat + 56 < 2 ^ 64) :
    memRegion lo ((b + 56#64).toNat - lo.toNat) =
      memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
        memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) := by
  have e : (b + 56#64).toNat = b.toNat + 56 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame_split (r := b + 56#64) (by lia)]
  have e1 : b + 56#64 - 8#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 56#64 - 16#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 56#64 - 24#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 56#64 - 32#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 56#64 - 40#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 56#64 - 48#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 56#64 - 56#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re (V : KView) {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-- The children of a live `forallE` node are below it and live. -/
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

/-- `movl 4(%r15,%rax,4)` of a `forallE` node: its domain, unit `w + 1`. -/
theorem ld_lo {us : List (BitVec 32)} {r : BitVec 64} {w dom : Nat} (hr : r.toNat = w)
    (hu : us.getD (w + 1) 0 = BitVec.ofNat 32 dom) (hd : dom < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32)).toNat = dom := by
  rw [hr]; exact ConLecheX86.Prove.Store.unit_val hu hd

/-- `movl 8(%r15,%rax,4)` of a `forallE` node: its body, unit `w + 2`. -/
theorem ld_hi {us : List (BitVec 32)} {r : BitVec 64} {w body : Nat} (hr : r.toNat = w)
    (hu : us.getD (w + 2) 0 = BitVec.ofNat 32 body) (hb : body < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = body := by
  rw [hr]; exact ConLecheX86.Prove.Store.unit_val hu hb

theorem tag_lt (e : NodeE) : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]

/-- `leaq 1(%r13)` of a depth below `2^32`. -/
theorem add1_toNat {r : BitVec 64} {d : Nat} (h : r.toNat = d) (hd : d < 2 ^ 32) : (r + 1#64).toNat = d + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h]; lia

/-- `ecx` read from a register that holds a tag. -/
theorem ecx_tag {r : BitVec 64} {e : NodeE} (h : r.toNat = tagOf (.e e)) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.e e)) := by
  apply BitVec.eq_of_toNat_eq
  have := tag_lt e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
  all_goals lia

/-! ## The cut table -/

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

inductive Cut | entry | loop (cur : Nat) | hdEnd (h : Nat) (v : NodeE)

/-- What holds in the body (after the frame is built, before the first call) besides the memory and the cut's
own facts: `rsp` = the entry's `rsp` minus 56; the four saved registers hold the arguments; the entry's facts. -/
def BodyPre (n : Nat) (x : KArgs V EtaArgs) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec + 56#64 = t.regs.rsp.toBitVec ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rbx.toBitVec.toNat = x.a.ty ∧ s.regs.rbp.toBitVec.toNat = x.a.body ∧ s.regs.r12.toBitVec.toNat = x.a.b ∧
  s.regs.r13.toBitVec.toNat = x.a.d ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  KRep V x.fe x.x x.σ ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
  KAcc V x.S x.B x.x ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  LiveE x.σ.store x.a.ty ∧ LiveE x.σ.store x.a.body ∧ LiveE x.σ.store x.a.b

/-- The memory in the body: the frame relative to `rsp`, the reduction state's cells at the call's image, the
stack area below `rsp`, the caller's frame. -/
def BodyMem (x : KArgs V EtaArgs) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineData) : SepProp :=
  FrameB ra t s.regs.rsp.toBitVec ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def cuts (n : Nat) (x : KArgs V EtaArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "eta_cert" | .loop _ => "eta_cert__hd" | .hdEnd _ _ => "eta_cert__hd_end"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (etaCertC V K n).args x s ∧ (etaCertC V K n).acc x s
    | .loop cur => fun s => BodyPre V n x t s ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        Red.appFnS x.σ.store x.a.b = Red.appFnS x.σ.store cur ∧ LiveE x.σ.store cur
    | .hdEnd h v => fun s => BodyPre V n x t s ∧ s.regs.rcx.toBitVec.toNat = tagOf (.e v) ∧
        Red.appFnS x.σ.store x.a.b = some h ∧ x.σ.store.viewE? h = some v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells V x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ => fun s => SepProp.Satisfies (BodyMem V x R ra t s)
    | .hdEnd _ _ => fun s => SepProp.Satisfies (BodyMem V x R ra t s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur => fun _ => cur
    | .hdEnd _ _ => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V EtaArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V K n x R ra t).Region ((etaCertC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc.1
  have harea := hacc.2.2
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
    obtain ⟨hdi, hsi, hdx, hcx, hlT, hlB, hlb⟩ := hregs
    have hwf := hrep.1.wf
    have hT32 := hlT.lt32 hwf
    have hB32 := hlB.lt32 hwf
    have hb32 := hlb.lt32 hwf
    xrun hk
    xcut (.loop x.a.b)
    · refine ⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, h14, h15, zx32 hdi hT32, zx32 hsi hB32,
        zx32 hdx hb32, hcx, by rw [← hsp]; exact hal, by rw [← hsp]; exact hlim, hrep, hφn, hφt, hlo,
        ⟨hsA, htA, heA, hhA, hkA⟩, by rw [← hsp]; exact harea, hlT, hlB, hlb⟩, zx32 hdx hb32, rfl, hlb⟩
      show s.regs.rsp.toBitVec - 56#64 + 56#64 = t.regs.rsp.toBitVec
      rw [BitVec.sub_add_cancel, hsp]
    · simp only [BodyMem, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      xnormt
      rw [← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm
    · lia

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V EtaArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (cur : Nat) :
    (cuts V K n x R ra t).Region ((etaCertC V K n).Outcome 0 x R ra t) (.loop cur) := by
  xenter hk
  obtain ⟨hb, hdx, hfn, hlive⟩ := hpre
  have hb0 := hb
  obtain ⟨hsp, hdf, hkept, h14', h15', h14, h15, hbx, hbp, h12, h13, hal, hlim, hrep, hφn, hφt, hlo, hacc, harea,
    hlT, hlB, hlb⟩ := hb
  have hok := hrep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hRd : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hdx' : s.regs.rdx.toBitVec.toNat < x.x.img.us.length := by lia
  have hdx'1 : s.regs.rdx.toBitVec.toNat + 1 < x.x.img.us.length := by lia
  simp only [BodyMem, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    rename_i h5
    rw [hdx] at h5
    have hna := notapp_of_tag hok.arena hv h5
    xcut (.hdEnd cur v)
    · refine ⟨hb0, ?_, hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hna), hv⟩
      rw [hdx]
      exact rcx_tag hok.arena hv
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia
  ·
    rename_i h5
    rw [hdx] at h5
    obtain ⟨f, a, rfl⟩ := app_of_tag5 hok.arena hv h5
    have hw1 : x.x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 f ∧ x.x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 a := hfl
    obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    xcut (.loop f)
    · refine ⟨hb0, ?_, hfn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf), hlf⟩
      rw [hdx]
      exact ConLecheX86.Prove.Store.unit_val hw1.1 (by lia)
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia

/-- **A return of `eta_cert`**: the frame's eight cells back into the stack area, the return cell into a region. -/
theorem ret_outB {n : Nat} {x : KArgs V EtaArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : b + 56#64 = t.regs.rsp.toBitVec) (hlo : x.lo.toNat ≤ b.toNat) (hb64 : b.toNat + 56 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = b + 64#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : etaCertHF2 (K x.fe n x.e) x.a.d x.a.ty x.a.body x.a.b x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧
      KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion (b + 56#64) 8 ∗ ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (b + 48#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗
        memRegion (b + 16#64) 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion b 8 ∗
          memRegion x.lo (b.toNat - x.lo.toNat))) ∗ R)) :
    (etaCertC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' ?_ hdf hsaved hkept hres ?_
  · rw [hrsp, ← hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [← hb, area_splitB hlo hb64]
    exact Satisfies.mono hP hm

set_option maxHeartbeats 16000000 in
theorem r_hdEnd {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : ConLecheX86.F2.Prove.F7.KnotMeets V K n) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hfree : CtxFree V) (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (ConLecheX86.F2.Prove.F7.inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (ConLecheX86.F2.Prove.F7.mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (x : KArgs V EtaArgs) (R : SepProp) (ra : Int64) (t : MachineData) (h : Nat) (v : NodeE) :
    (cuts V K n x R ra t).Region ((etaCertC V K n).Outcome 0 x R ra t) (.hdEnd h v) := by
  xenter hk
  obtain ⟨hb, hcx, hfn, hv⟩ := hpre
  obtain ⟨hsp, hdf, hkept, h14', h15', h14, h15, hbx, hbp, h12, h13, hal, hlim, hrep, hφn, hφt, hlo, hacc, harea,
    hlT, hlB, hlb⟩ := hb
  have hecx := ecx_tag hcx
  have hio := ioNeutral_run hfn hv
  have hwf := hrep.1.wf
  have hT32 := hlT.lt32 hwf
  have hB32 := hlB.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hloB : x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hb64 : s.regs.rsp.toBitVec.toNat + 56 < 2 ^ 64 := by have := harea.2.1; lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have e56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e56] at hfrR hfrW
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hneedM : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  simp only [BodyMem, FrameB, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15]
  xrun hk
  ·
    have h6 : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 6#32) = false := by assumption
    have h8 : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 8#32) = false := by assumption
    have h1 : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 1#32) = false := by assumption
    rw [hecx] at h6 h8 h1
    have hio1 : ioNeutralH x.a.b x.σ = .ok (true, x.σ) := hio.trans (by rw [neut_true h6 h8 h1])
    wcallK2 hK.infer with (re V x x.x x.σ x.φ (⟨x.a.b, true, x.a.d⟩ : HFD)) (frame := F1)
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, re]
      rw [← h14, ← h15]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨zx32 h12 hb32, rfl, h13, hlb⟩
    case hrep => exact hrep
    case hn => exact hφn
    case htop => exact hφt
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact hareaC
    case hal => exact halC
    case hdf => exact hdf
    case hend =>
      intro ra' a' s'' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
    case hret =>
      intro s1 tb σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
      simp only [re, ↓reduceIte] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
      have htb : s1.regs.rax.toBitVec.toNat = tb := hres1.1
      have hltb : LiveE σ1.store tb := hres1.2
      have htb32 : tb < 2 ^ 32 := hltb.lt32 hrep1.1.wf
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, re]
      rw [← h14, ← h15]
      xrun hk
      wcallK2 hK.whnf with (re V x x1 σ1 φ1 (⟨tb, x.a.d⟩ : HD)) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, re]
        rw [← h14, ← h15]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zx32 htb htb32, h13, hltb⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 hφn
      case htop => exact Nat.le_trans hφ1 hφt
      case hlo => exact hlo
      case hneed => exact hneed0
      case hacc => exact hacc.of_geom hgeom1
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => rfl
      case hend =>
        intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
      case hret =>
        intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
        obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp hres2.2
        obtain ⟨-, hfl2, -, hw2, hw32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep2.1 hv2
        have hG2 : KGeom V x.x x2 := hgeom1.trans hgeom2
        have hX2 : x.σ.store.Ext σ2.store := hext1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
        have hsA2 : StoreAcc2 x.B x.S x2.img := hacc.1.of_geom hG2.1.1 hG2.1.2.2.1 hG2.1.2.2.2
        have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact hsA2.2.1
        have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by lia
        have hax2'1 : s2.regs.rax.toBitVec.toNat + 1 < x2.img.us.length := by lia
        have hax2'2 : s2.regs.rax.toBitVec.toNat + 2 < x2.img.us.length := by lia
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [← h14, ← h15]
        xrun hk
        ·
          have h7 := ‹BitVec.setWidth 32 (BitVec.setWidth 8 _) = 7#32›
          rw [hax2] at h7
          obtain ⟨ty2, cod2, rfl⟩ := forall_of_tag7 hrep2.1.arena hv2 h7
          have hpk : x2.img.us.getD (w + 1) 0 = BitVec.ofNat 32 ty2 ∧ x2.img.us.getD (w + 2) 0 = BitVec.ofNat 32 cod2 := hfl2
          obtain ⟨hty2w, hcodw, hlty2, hlcod⟩ := forall_kids2 hrep2.1.wf hv2
          have hty232 : ty2 < 2 ^ 32 := Nat.lt_trans hty2w hw32
          have hcod32 : cod2 < 2 ^ 32 := Nat.lt_trans hcodw hw32
          wcallK2 hK.defeq with (re V x x2 σ2 φ2 (⟨ty2, x.a.ty, x.a.d⟩ : HHD)) (frame := F3)
          case hmem =>
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs => exact ⟨ld_lo hax2 hpk.1 hty232, zx32 hbx hT32, h13, hlty2, hlT.ext hX2⟩
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hΦ2 hφn
          case htop => exact Nat.le_trans hΦ2 hφt
          case hlo => exact hlo
          case hneed => exact hneed0
          case hacc => exact hacc.of_geom hG2
          case hxacc => trivial
          case harea => exact hareaC
          case hal => exact halC
          case hdf => rfl
          case hend =>
            intro ra' a' s'' hg hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
          case hret =>
            intro s3 r1 σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
            have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
            have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
            have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xrun hk
            ·
              have hz := ‹(BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false›
              have hr1 := resB_true hres3 hz
              subst hr1
              refine wpS_ctxOpen V hfree (F := ?F4) (by xtgt) hF (re V x x3 σ3 φ3 (⟨x.a.d, x.a.ty, true⟩ : OA)) (NestAt.nil σ3 x.a.d) rfl
                ⟨fun _ => rfl, fun _ => rfl⟩ ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hacc ?harea ?hal ?hdf ?hret ?hend
              case hmem =>
                simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                rw [← h14, ← h15]
                xent
              case h14 => exact h14
              case h15 => exact h15
              case hregs => exact ⟨h13, zx32 hbx hT32, ⟨fun _ => rfl, fun _ => rfl⟩, hlT.ext hX3⟩
              case hrep => exact hrep3
              case htop => exact Nat.le_trans hΦ3 hφt
              case hlo => exact hlo
              case hneed => exact hneedM
              case hacc => exact hacc.of_geom hG3
              case harea => exact hareaC
              case hal => exact halC
              case hdf => rfl
              case hend =>
                intro ra' a' s'' hg hm'
                exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
              case hret =>
                intro s4 fv _ σ4 x4 φ4 _ hm4 h29 hfv hlfv _ _ _ hrep4 hgeom4 hext4 hφ4 hext4_pk
                simp only [re] at hm4 h29 hrep4 hgeom4 hext4 hφ4 hext4_pk
                have hfv32 : fv < 2 ^ 32 := hlfv.lt32 hrep4.1.wf
                have hd32 : x.a.d < 2 ^ 32 := Nat.lt_trans h29 (by decide)
                have hd1 : (s.regs.r13.toBitVec + 1#64).toNat = x.a.d + 1 := add1_toNat h13 hd32
                have hG4 : KGeom V x.x x4 := hG3.trans hgeom4
                have hX4 : x.σ.store.Ext (σ4.store.withCtx x.σ.store.ctx) := ext_in (ext_self hX3) hext4
                have hX4_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ4.store.withCtx x.σ.store.ctx) x.x.img x4.img := pads_in (ext_self hX3) hext4 (pads_self hX3_pk) hext4_pk
                have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
                simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                rw [← h14, ← h15]
                xrun hk
                wcallK2 hIn with (re V x x4 σ4 φ4 (⟨x.a.body, fv, 0⟩ : HHN)) (frame := F5)
                case hmem =>
                  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                  rw [← h14, ← h15]
                  xent
                case h14 => exact h14
                case h15 => exact h15
                case hregs => exact ⟨zx32 hbp hB32, zx32 hfv hfv32, rfl, (live_in hlB hX4), hlfv⟩
                case hrep => exact hrep4
                case hn => exact Nat.le_trans hΦ4 hφt
                case htop => exact Nat.le_trans hΦ4 hφt
                case hlo => exact hlo
                case hneed => exact hneedM
                case hacc => exact hacc.of_geom hG4
                case hxacc => trivial
                case harea => exact hareaC
                case hal => exact halC
                case hdf => rfl
                case hend =>
                  intro ra' a' s'' hg hm'
                  exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
                case hret =>
                  intro s5 bd1 σ5 x5 φ5 hm5 hres5 hrep5 hgeom5 hext5 hφ5 hext5_pk
                  simp only [re] at hm5 hrep5 hgeom5 hext5 hφ5 hext5_pk
                  have hb1 : s5.regs.rax.toBitVec.toNat = bd1 := hres5.1
                  have hlb1 : LiveE σ5.store bd1 := hres5.2
                  have hb132 : bd1 < 2 ^ 32 := hlb1.lt32 hrep5.1.wf
                  have hG5 : KGeom V x.x x5 := hG4.trans hgeom5
                  have hX5 : x.σ.store.Ext (σ5.store.withCtx x.σ.store.ctx) := ext_put hX4 hext5
                  have hX5_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ5.store.withCtx x.σ.store.ctx) x.x.img x5.img := pads_put hX4 hext5 hX4_pk hext5_pk
                  have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
                  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                  rw [← h14, ← h15]
                  xrun hk
                  wcallK2 hA with (re V x x5 σ5 φ5 (⟨x.a.b, fv⟩ : HH)) (frame := F6)
                  case hmem =>
                    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                    rw [← h14, ← h15]
                    xent
                  case h14 => exact h14
                  case h15 => exact h15
                  case hregs => exact ⟨zx32 h12 hb32, hfv, (live_in hlb hX5), hlfv.ext hext5⟩
                  case hrep => exact hrep5
                  case hn => exact Nat.le_trans hΦ5 hφt
                  case htop => exact Nat.le_trans hΦ5 hφt
                  case hlo => exact hlo
                  case hneed => exact hneedM
                  case hacc => exact hacc.of_geom hG5
                  case hxacc => trivial
                  case harea => exact hareaC
                  case hal => exact halC
                  case hdf => rfl
                  case hend =>
                    intro ra' a' s'' hg hm'
                    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
                  case hret =>
                    intro s6 ba σ6 x6 φ6 hm6 hres6 hrep6 hgeom6 hext6 hφ6 hext6_pk
                    simp only [re] at hm6 hrep6 hgeom6 hext6 hφ6 hext6_pk
                    have hba : s6.regs.rax.toBitVec.toNat = ba := hres6.1
                    have hlba : LiveE σ6.store ba := hres6.2
                    have hba32 : ba < 2 ^ 32 := hlba.lt32 hrep6.1.wf
                    have hG6 : KGeom V x.x x6 := hG5.trans hgeom6
                    have hX6 : x.σ.store.Ext (σ6.store.withCtx x.σ.store.ctx) := ext_put hX5 hext6
                    have hX6_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ6.store.withCtx x.σ.store.ctx) x.x.img x6.img := pads_put hX5 hext6 hX5_pk hext6_pk
                    have hΦ6 : φ6 ≤ x.φ := Nat.le_trans hφ6 hΦ5
                    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                    rw [← h14, ← h15]
                    xrun hk
                    wcallK2 hK.defeq with (re V x x6 σ6 φ6 (⟨bd1, ba, x.a.d + 1⟩ : HHD)) (frame := F7)
                    case hmem =>
                      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                      rw [← h14, ← h15]
                      xent
                    case h14 => exact h14
                    case h15 => exact h15
                    case hregs => exact ⟨zx32 hb1 hb132, zx32 hba hba32, hd1, hlb1.ext hext6, hlba⟩
                    case hrep => exact hrep6
                    case hn => exact Nat.le_trans hΦ6 hφn
                    case htop => exact Nat.le_trans hΦ6 hφt
                    case hlo => exact hlo
                    case hneed => exact hneed0
                    case hacc => exact hacc.of_geom hG6
                    case hxacc => trivial
                    case harea => exact hareaC
                    case hal => exact halC
                    case hdf => rfl
                    case hend =>
                      intro ra' a' s'' hg hm'
                      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
                    case hret =>
                      intro s7 r2 σ7 x7 φ7 hm7 hres7 hrep7 hgeom7 hext7 hφ7 hext7_pk
                      simp only [re] at hm7 hrep7 hgeom7 hext7 hφ7 hext7_pk
                      have hG7 : KGeom V x.x x7 := hG6.trans hgeom7
                      have hX7 : x.σ.store.Ext (σ7.store.withCtx x.σ.store.ctx) := ext_put hX6 hext7
                      have hX7_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ7.store.withCtx x.σ.store.ctx) x.x.img x7.img := pads_put hX6 hext7 hX6_pk hext7_pk
                      have hΦ7 : φ7 ≤ x.φ := Nat.le_trans hφ7 hΦ6
                      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                      rw [← h14, ← h15]
                      xrun hk
                      ·
                        have hz := ‹(BitVec.setWidth 32 s7.regs.rax.toBitVec == 0#32) = false›
                        have hr2 := resB_true hres7 hz
                        subst hr2
                        wcallK2 hK.infer with (re V x x7 σ7 φ7 (⟨bd1, false, x.a.d + 1⟩ : HFD)) (frame := F8)
                        case hmem =>
                          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                          rw [← h14, ← h15]
                          xent
                        case h14 => exact h14
                        case h15 => exact h15
                        case hregs => exact ⟨zx32 hb1 hb132, rfl, hd1, hlb1.ext (hext6.trans hext7)⟩
                        case hrep => exact hrep7
                        case hn => exact Nat.le_trans hΦ7 hφn
                        case htop => exact Nat.le_trans hΦ7 hφt
                        case hlo => exact hlo
                        case hneed => exact hneed0
                        case hacc => exact hacc.of_geom hG7
                        case hxacc => trivial
                        case harea => exact hareaC
                        case hal => exact halC
                        case hdf => rfl
                        case hend =>
                          intro ra' a' s'' hg hm'
                          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
                        case hret =>
                          intro s8 t1 σ8 x8 φ8 hm8 hres8 hrep8 hgeom8 hext8 hφ8 hext8_pk
                          simp only [re, Bool.false_eq_true, ↓reduceIte] at hm8 hrep8 hgeom8 hext8 hφ8 hext8_pk
                          have ht1 : s8.regs.rax.toBitVec.toNat = t1 := hres8.1
                          have hlt1 : LiveE σ8.store t1 := hres8.2
                          have ht132 : t1 < 2 ^ 32 := hlt1.lt32 hrep8.1.wf
                          have hG8 : KGeom V x.x x8 := hG7.trans hgeom8
                          have hX8 : x.σ.store.Ext (σ8.store.withCtx x.σ.store.ctx) := ext_put hX7 hext8
                          have hX8_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ8.store.withCtx x.σ.store.ctx) x.x.img x8.img := pads_put hX7 hext8 hX7_pk hext8_pk
                          have hΦ8 : φ8 ≤ x.φ := Nat.le_trans hφ8 hΦ7
                          have hX48 : σ4.store.Ext σ8.store := hext5.trans (hext6.trans (hext7.trans hext8))
                          have hX28 : σ2.store.Ext (σ8.store.withCtx σ2.store.ctx) := ext_put (ext_in (ext_self hext3) hext4) hX48
                          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                          rw [← h14, ← h15]
                          xrun hk
                          wcallK2 hIn with (re V x x8 σ8 φ8 (⟨cod2, fv, 0⟩ : HHN)) (frame := F9)
                          case hmem =>
                            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                            rw [← h14, ← h15]
                            xent
                          case h14 => exact h14
                          case h15 => exact h15
                          case hregs =>
                            exact ⟨ld_hi hax2 hpk.2 hcod32, hfv, rfl, (live_in hlcod hX28), hlfv.ext hX48⟩
                          case hrep => exact hrep8
                          case hn => exact Nat.le_trans hΦ8 hφt
                          case htop => exact Nat.le_trans hΦ8 hφt
                          case hlo => exact hlo
                          case hneed => exact hneedM
                          case hacc => exact hacc.of_geom hG8
                          case hxacc => trivial
                          case harea => exact hareaC
                          case hal => exact halC
                          case hdf => rfl
                          case hend =>
                            intro ra' a' s'' hg hm'
                            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept (any_drop hm' (by xent))))
                          case hret =>
                            intro s9 t2 σ9 x9 φ9 hm9 hres9 hrep9 hgeom9 hext9 hφ9 hext9_pk
                            simp only [re] at hm9 hrep9 hgeom9 hext9 hφ9 hext9_pk
                            have ht2 : s9.regs.rax.toBitVec.toNat = t2 := hres9.1
                            have hlt2 : LiveE σ9.store t2 := hres9.2
                            have ht232 : t2 < 2 ^ 32 := hlt2.lt32 hrep9.1.wf
                            have hG9 : KGeom V x.x x9 := hG8.trans hgeom9
                            have hX9 : x.σ.store.Ext (σ9.store.withCtx x.σ.store.ctx) := ext_put hX8 hext9
                            have hX9_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ9.store.withCtx x.σ.store.ctx) x.x.img x9.img := pads_put hX8 hext9 hX8_pk hext9_pk
                            have hΦ9 : φ9 ≤ x.φ := Nat.le_trans hφ9 hΦ8
                            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                            rw [← h14, ← h15]
                            xrun hk
                            wcallK2 hK.defeq with (re V x x9 σ9 φ9 (⟨t1, t2, x.a.d + 1⟩ : HHD)) (frame := F10)
                            case hmem =>
                              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                              rw [← h14, ← h15]
                              xent
                            case h14 => exact h14
                            case h15 => exact h15
                            case hregs => exact ⟨zx32 ht1 ht132, zx32 ht2 ht232, hd1, hlt1.ext hext9, hlt2⟩
                            case hrep => exact hrep9
                            case hn => exact Nat.le_trans hΦ9 hφn
                            case htop => exact Nat.le_trans hΦ9 hφt
                            case hlo => exact hlo
                            case hneed => exact hneed0
                            case hacc => exact hacc.of_geom hG9
                            case hxacc => trivial
                            case harea => exact hareaC
                            case hal => exact halC
                            case hdf => rfl
                            case hend =>
                              intro ra' a' s'' hg hm'
                              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14' h15' hkept
                                (any_drop hm' (by xent))))
                            case hret =>
                              intro s10 r3 σ10 x10 φ10 hm10 hres10 hrep10 hgeom10 hext10 hφ10 hext10_pk
                              simp only [re] at hm10 hrep10 hgeom10 hext10 hφ10 hext10_pk
                              have hG10 : KGeom V x.x x10 := hG9.trans hgeom10
                              have hX10 : x.σ.store.Ext (σ10.store.withCtx x.σ.store.ctx) := ext_put hX9 hext10
                              have hX10_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store (σ10.store.withCtx x.σ.store.ctx) x.x.img x10.img := pads_put hX9 hext10 hX9_pk hext10_pk
                              have hΦ10 : φ10 ≤ x.φ := Nat.le_trans hφ10 hΦ9
                              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
                              rw [← h14, ← h15]
                              xrun hk
                              xend
                              refine ret_outB V K r3 (putCtx σ10 x.σ.store.ctx) x10 φ10 hsp hloB hb64 rfl rfl
                                ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
                                ⟨by rw [← hX3.ctx]; exact m_last hio1 hm1 hm2 hv2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10, hres10, hfree.rep _ hrep10, hG10,
                                  hX10, hΦ10, hX10_pk⟩ hm ?_
                              simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                              rw [← h14, ← h15]
                              xent
                      ·
                        have hz := ‹BitVec.setWidth 32 s7.regs.rax.toBitVec = 0#32›
                        have hr2 := resB_false hres7 hz
                        subst hr2
                        xend
                        refine ret_outB V K false (putCtx σ7 x.σ.store.ctx) x7 φ7 hsp hloB hb64 rfl rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
                          ⟨by rw [← hX3.ctx]; exact m_d2 hio1 hm1 hm2 hv2 hm3 hm4 hm5 hm6 hm7, rfl, hfree.rep _ hrep7, hG7, hX7, hΦ7, hX7_pk⟩ hm ?_
                        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                        rw [← h14, ← h15]
                        xent
            ·
              have hz := ‹BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32›
              have hr1 := resB_false hres3 hz
              subst hr1
              xend
              refine ret_outB V K false σ3 x3 φ3 hsp hloB hb64 rfl rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
                ⟨m_d1 hio1 hm1 hm2 hv2 hm3, rfl, hrep3, hG3, hX3, hΦ3, hX3_pk⟩ hm ?_
              simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← h14, ← h15]
              xent
        ·
          have h7 := ‹(BitVec.setWidth 32 (BitVec.setWidth 8 _) == 7#32) = false›
          rw [hax2] at h7
          have hne := notforall_of_tag hrep2.1.arena hv2 h7
          xend
          refine ret_outB V K false σ2 x2 φ2 hsp hloB hb64 rfl rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
            ⟨m_notpi hio1 hm1 hm2 hv2 hne, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
          simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
  all_goals
    first
    | (have h6 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 6#32 := by assumption
       rw [hecx] at h6
       have hn := neut6 h6
       xend
       refine ret_outB V K false x.σ x.x x.φ hsp hloB hb64 rfl hdf ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
         ⟨m_notneutral (hio.trans (by rw [hn])), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
       simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
       rw [← h14, ← h15]
       xent)
    | (have h8 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 8#32 := by assumption
       rw [hecx] at h8
       have hn := neut8 h8
       xend
       refine ret_outB V K false x.σ x.x x.φ hsp hloB hb64 rfl hdf ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
         ⟨m_notneutral (hio.trans (by rw [hn])), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
       simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
       rw [← h14, ← h15]
       xent)
    | (have h1 : BitVec.setWidth 32 s.regs.rcx.toBitVec = 1#32 := by assumption
       rw [hecx] at h1
       have hn := neut1 h1
       xend
       refine ret_outB V K false x.σ x.x x.φ hsp hloB hb64 rfl hdf ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept
         ⟨m_notneutral (hio.trans (by rw [hn])), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
       simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
       rw [← h14, ← h15]
       xent)

theorem eta_cert_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.EtaCert.code k) (n : Nat)
    (hK : ConLecheX86.F2.Prove.F7.KnotMeets V K n) (nd : Nat)
    (hnd : nd ≤ 65536)
    (hfree : CtxFree V) (hF : (ctxOpenC V nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hIn : (ConLecheX86.F2.Prove.F7.inst1K V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hA : (ConLecheX86.F2.Prove.F7.mkAppK V nd).Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (ConLecheX86.F2.Prove.F7.etaCertC V K n).Meets 0 (Kraken.Labels.label! "eta_cert") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label
    (fun | .entry => r_entry V K hk n x R ra t
         | .loop cur => r_loop V K hk n x R ra t cur
         | .hdEnd h v => r_hdEnd V K hk n hK nd hnd hfree hF hIn hA x R ra t h v) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.EtaCert
