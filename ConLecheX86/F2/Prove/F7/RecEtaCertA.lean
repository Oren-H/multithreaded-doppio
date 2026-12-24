import ConLecheX86.F2.Prove.F7.RecEtaCertC
import ConLecheX86.F2.Prove.F7.RecEtaCertM
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt RuleAt BitIs kindOf ckOf)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.RecEtaCert

/-! ## Small facts -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The state with `rax` and `rdx` given as the terms they equal (so that the reads through `rax` step). -/
theorem wpS_rax_rdx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

theorem rsp_sub8 (r : BitVec 64) (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

theorem sub40_toNat {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem t_of_s {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; lia

/-- Bits `0..31` of a word, zero-extended. -/
theorem lo32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, Store.fld, Nat.reducePow, Nat.div_one]; lia

/-- Bits `32..63` of a word, zero-extended. -/
theorem hi32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Store.fld, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have := w.isLt
  lia

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem to_any2 {A B F : SepProp} {m : Mem 64} (h : m ⊨ A ∗ (B ∗ F)) : m ⊨ anyHeap ∗ F := by
  rw [← sepConj_assoc] at h; exact any_frame h

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

/-! ## Tags of the head nodes -/

theorem tagOf_lt {v : NodeE} : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]

/-! ## The frame of 40 bytes -/

/-- The stack area at the frame of four pushed words and the pad (`[r - 40, r)`, `r` the entry's `rsp`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The saved registers and the pad below the return cell (`t` the entry). -/
def FrameCells (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8

/-- The frame relative to the stack pointer `b` of `rec_eta_cert__go` (`b = t.rsp - 40`). -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

theorem frame_rel {ra : Int64} {t : MachineData} {b : BitVec 64} (hb : t.regs.rsp.toBitVec = b + 40#64) :
    FrameCells ra t = FrameS ra t b := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameCells, FrameS, hb, e1, e2, e3, e4, e5]

/-- The memory at the return: the return cell, the four saved words and the pad given back to the stack area. -/
theorem ret_mem {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 40#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame5 h40]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- The return memory in the frame's `b`-relative form. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := @ret_mem m (b + 40#64) lo ra v1 v2 v3 v4 A B C R h40
  rw [e1, e2, e3, e4, e5] at this
  exact this hm

/-! ## The CREC a lookup found -/

/-- The eight state words of the environment's cells. -/
def EnvW (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- **A found CREC in one list**: the CREC `c` that `env_find` left at `rax` with its list base in `rdx` lies in a
list `ws` at `base` (ENV or the overlay's record area), its words below `lim ≤ |ws|`; the environment's cells are that
list and the rest. -/
theorem crec_split [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      (0 < base.toNat ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64) ∧ RdOK base (8 * ws.length) ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; lia, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    lia
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by lia)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      EnvW S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, ⟨hr.eb_geom.1, by have := hr.eb_geom.2; lia⟩, RdOK.of_wr ha.1, ?_⟩
    simp only [EnvCells, EnvW, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by lia)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      EnvW S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, ⟨hr.rb_geom.1, by have := hr.rb_geom.2; lia⟩, RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [EnvCells, EnvW, sepConj_assoc]
    ac_rfl

/-! ## The words of a CREC -/

theorem ckOf_lt (c : CInfoH) : ckOf c < 256 := by cases c <;> simp [ckOf]

/-- The kind byte of the CREC at word `o` (`cmpb $k, 0(%rax)` with `rax = base + 8o`). -/
theorem kind8 {ws : List (BitVec 64)} {ob : BitVec 64} {o lim : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c) :
    BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = BitVec.ofNat 8 (ckOf c) := by
  have e : (ob * 8#64).toNat / 8 = o := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia
  rw [e]
  have hk : (ws.getD o 0#64).toNat / 2 ^ 0 % 2 ^ 8 = ckOf c := hcr.kind
  have hlt := ckOf_lt c
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem ck_eq {ws : List (BitVec 64)} {ob : BitVec 64} {o lim k : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c)
    (h : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = BitVec.ofNat 8 k) (hk : k < 256) :
    ckOf c = k := by
  rw [kind8 hob hb hcr] at h
  have h' := congrArg BitVec.toNat h
  have hlt := ckOf_lt c
  simp only [BitVec.toNat_ofNat] at h'
  lia

theorem ck_ne {ws : List (BitVec 64)} {ob : BitVec 64} {o lim k : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == BitVec.ofNat 8 k) = false) (hk : k < 256) :
    ckOf c ≠ k := by
  rw [kind8 hob hb hcr] at h
  intro he
  rw [he] at h
  simp at h

/-- `testl $256, 0(%rax)`: bit 8 of the word. -/
theorem and256 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = Store.fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [land_shifted_mask _ 1 8 (by decide)]
  simp only [X86WP.Heap.fld, Store.fld]
  lia

theorem and65536 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 65536#32).toNat = Store.fld w 16 1 * 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [land_shifted_mask _ 1 16 (by decide)]
  simp only [X86WP.Heap.fld, Store.fld]
  lia

theorem bit8_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and256 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 256#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit8_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 8 v)
    (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : v = false := by
  unfold BitIs at hv
  have e := and256 w
  rw [h, hv] at e
  cases v
  · rfl
  · simp at e

theorem bit16_ne0 {w : BitVec 64} {v : Bool} (hv : BitIs w 16 v)
    (h : (BitVec.setWidth 32 w &&& 65536#32 == 0#32) = false) : v = true := by
  unfold BitIs at hv
  have e := and65536 w
  cases v
  · exfalso
    have : BitVec.setWidth 32 w &&& 65536#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [e, hv]; rfl
    rw [this] at h; simp at h
  · rfl

theorem bit16_eq0 {w : BitVec 64} {v : Bool} (hv : BitIs w 16 v)
    (h : BitVec.setWidth 32 w &&& 65536#32 = 0#32) : v = false := by
  unfold BitIs at hv
  have e := and65536 w
  rw [h, hv] at e
  cases v
  · rfl
  · simp at e

theorem idx_k {ob : BitVec 64} {o : Nat} (hob : ob.toNat = o) (k : Nat) (hk : 8 * o + k < 2 ^ 64) :
    (ob * 8#64 + BitVec.ofNat 64 k).toNat / 8 = o + k / 8 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

theorem idx_0 {ob : BitVec 64} {o : Nat} (hob : ob.toNat = o) (hk : 8 * o < 2 ^ 64) :
    (ob * 8#64).toNat / 8 = o := by
  rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; lia

/-- `nn = mI - nb + 1` in `r13`. -/
theorem count_val {a b : BitVec 64} {mI nb : Nat} (ha : a.toNat = mI) (hb : b.toNat = nb) (hle : nb ≤ mI)
    (hm : mI < 2 ^ 32) : (a - b + 1#64).toNat = mI + 1 - nb := by
  rw [BitVec.toNat_add, BitVec.toNat_sub, ha, hb]
  simp only [BitVec.toNat_ofNat]
  lia

theorem ult_true {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : a.ult b = true) : x < y := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; lia

theorem ult_false {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : a.ult b = false) :
    y ≤ x := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; lia

theorem w32_ne {w : BitVec 64} {k : Nat} (hk : k < 2 ^ 32) (h : (BitVec.setWidth 32 w == BitVec.ofNat 32 k) = false) :
    Store.fld w 0 32 ≠ k := by
  intro he
  have : BitVec.setWidth 32 w = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold Store.fld at he
    simp only [Nat.pow_zero, Nat.div_one] at he
    lia
  rw [this] at h; simp at h

theorem w32_eq {w : BitVec 64} {k : Nat} (hk : k < 2 ^ 32) (h : BitVec.setWidth 32 w = BitVec.ofNat 32 k) :
    Store.fld w 0 32 = k := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  unfold Store.fld
  simp only [Nat.pow_zero, Nat.div_one]
  lia

theorem fld32_lt (w : BitVec 64) (lo : Nat) : Store.fld w lo 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem bitK_ne0 {ws : List (BitVec 64)} {ob : BitVec 64} {o : Nat} {v : Bool} (hob : ob.toNat = o)
    (hb8 : 8 * o < 2 ^ 64) (hv : BitIs (ws.getD o 0) 8 v)
    (h : (BitVec.setWidth 32 (ws.getD ((ob * 8#64).toNat / 8) 0#64) &&& 256#32 == 0#32) = false) : v = true := by
  rw [idx_0 hob hb8] at h; exact bit8_ne0 hv h

theorem bitK_eq0 {ws : List (BitVec 64)} {ob : BitVec 64} {o : Nat} {v : Bool} (hob : ob.toNat = o)
    (hb8 : 8 * o < 2 ^ 64) (hv : BitIs (ws.getD o 0) 8 v)
    (h : BitVec.setWidth 32 (ws.getD ((ob * 8#64).toNat / 8) 0#64) &&& 256#32 = 0#32) : v = false := by
  rw [idx_0 hob hb8] at h; exact bit8_eq0 hv h

theorem bitE_ne0 {ws : List (BitVec 64)} {ob : BitVec 64} {o : Nat} {v : Bool} (hob : ob.toNat = o)
    (hb8 : 8 * o < 2 ^ 64) (hv : BitIs (ws.getD o 0) 16 v)
    (h : (BitVec.setWidth 32 (ws.getD ((ob * 8#64).toNat / 8) 0#64) &&& 65536#32 == 0#32) = false) : v = true := by
  rw [idx_0 hob hb8] at h; exact bit16_ne0 hv h

theorem bitE_eq0 {ws : List (BitVec 64)} {ob : BitVec 64} {o : Nat} {v : Bool} (hob : ob.toNat = o)
    (hb8 : 8 * o < 2 ^ 64) (hv : BitIs (ws.getD o 0) 16 v)
    (h : BitVec.setWidth 32 (ws.getD ((ob * 8#64).toNat / 8) 0#64) &&& 65536#32 = 0#32) : v = false := by
  rw [idx_0 hob hb8] at h; exact bit16_eq0 hv h

theorem len1_of {ws : List (BitVec 64)} {ob : BitVec 64} {o : Nat} (hob : ob.toNat = o) (hb8 : 8 * o + 32 < 2 ^ 64)
    (h : BitVec.setWidth 32 (ws.getD ((ob * 8#64 + 32#64).toNat / 8) 0#64) = 1#32) :
    Store.fld (ws.getD (o + 4) 0) 0 32 = 1 := by
  have e4 : (ob * 8#64 + 32#64).toNat / 8 = o + 4 := idx_k hob 32 hb8
  rw [e4] at h
  exact w32_eq (by decide) h

theorem one_of {rules : List RecRuleH} (h : rules.length = 1) : ∃ rl, rules = [rl] := by
  match rules, h with
  | [rl], _ => exact ⟨rl, rfl⟩

section Paths

variable {e : Bool} {k : KnotH} {fe : EnvV} {σ : RState} {d a b hb c us kb : Nat} {ci : CInfoH}
  {ws : List (BitVec 64)} {lim o : Nat} {ob : BitVec 64}

theorem rec_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 6#8) :
    ∃ v mI rP isK rules, ci = .recInfo v mI rP isK rules :=
  ConLecheX86.Prove.Env.ckOf_eq_rec.1 (ck_eq hob hb8 hcr h (by decide))

theorem notrec_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 6#8) = false) :
    ∀ v mI rP isK rules, ci ≠ .recInfo v mI rP isK rules :=
  fun _ _ _ _ _ he => ck_ne hob hb8 hcr h (by decide) (by rw [he]; rfl)

theorem ctor_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 5#8) :
    ∃ v np nf T, ci = .ctorInfo v np nf T :=
  ConLecheX86.Prove.Env.ckOf_eq_ctor.1 (ck_eq hob hb8 hcr h (by decide))

theorem notctor_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 5#8) = false) :
    ∀ v np nf T, ci ≠ .ctorInfo v np nf T :=
  fun _ _ _ _ he => ck_ne hob hb8 hcr h (by decide) (by rw [he]; rfl)

theorem ind_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 4#8) :
    ∃ v capsF2, ci = .indInfo v capsF2 :=
  ConLecheX86.Prove.Env.ckOf_eq_ind.1 (ck_eq hob hb8 hcr h (by decide))

theorem notind_of (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 4#8) = false) :
    ∀ v capsF2, ci ≠ .indInfo v capsF2 :=
  fun _ _ he => ck_ne hob hb8 hcr h (by decide) (by rw [he]; rfl)

/-- The kind byte is not 6: not a recursor, `false`. -/
theorem m_notrec (hioT : ioNeutralH a σ = .ok (true, σ)) (hhb : Red.appFnS σ.store b = some hb)
    (hvb : σ.store.viewE? hb = some (.const c us)) (hfc : fe.findV σ.store c = some ci)
    (hob : ob.toNat = o) (hb8 : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == 6#8) = false) :
    recEtaCertHF2 e k fe d a b σ = .ok (false, σ) :=
  cert_none hioT (p_notrec hhb hvb hfc (notrec_of hob hb8 hcr h))

/-- The count is above the recursor's major index: `false`. -/
theorem m_gt {r : BitVec 64} (hioT : ioNeutralH a σ = .ok (true, σ)) (hhb : Red.appFnS σ.store b = some hb)
    (hvb : σ.store.viewE? hb = some (.const c us)) (hfc : fe.findV σ.store c = some ci)
    (hkb : Red.numArgsS σ.store b 0 = some kb)
    (hob : ob.toNat = o) (hb8 : 8 * o + 48 < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h6 : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 6#8) (hr : r.toNat = kb)
    (hult : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64))).ult r = true) :
    recEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  obtain ⟨v, mI, rP, isK, rules, rfl⟩ := rec_of hob (by lia) hcr h6
  obtain ⟨-, -, hmI, -, -, -⟩ := hcr.2.2.2.2
  have e3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := idx_k hob 24 (by lia)
  have hmIv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64))).toNat = mI := by
    rw [e3, lo32_fld]; exact hmI
  have hlt := ult_true hmIv hr hult
  obtain ⟨bm, hbm⟩ := maj_ok fe rules σ
  exact cert_none hioT (p_rec_none hhb hvb hfc hkb hbm (by lia))

/-- Not a K recursor and not one rule: `false`. -/
theorem m_len (hioT : ioNeutralH a σ = .ok (true, σ)) (hhb : Red.appFnS σ.store b = some hb)
    (hvb : σ.store.viewE? hb = some (.const c us)) (hfc : fe.findV σ.store c = some ci)
    (hkb : Red.numArgsS σ.store b 0 = some kb)
    (hob : ob.toNat = o) (hb8 : 8 * o + 48 < 2 ^ 64) (hcr : CRecOK ws lim o ci)
    (h6 : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = 6#8)
    (hK : BitVec.setWidth 32 (ws.getD ((ob * 8#64).toNat / 8) 0#64) &&& 256#32 = 0#32)
    (hl : (BitVec.setWidth 32 (ws.getD ((ob * 8#64 + 32#64).toNat / 8) 0#64) == 1#32) = false) :
    recEtaCertHF2 e k fe d a b σ = .ok (false, σ) := by
  obtain ⟨v, mI, rP, isK, rules, rfl⟩ := rec_of hob (by lia) hcr h6
  obtain ⟨-, hisK, -, -, hlen, -⟩ := hcr.2.2.2.2
  have e0 : (ob * 8#64).toNat / 8 = o := idx_0 hob (by lia)
  have e4 : (ob * 8#64 + 32#64).toNat / 8 = o + 4 := idx_k hob 32 (by lia)
  rw [e0] at hK
  rw [e4] at hl
  have hK0 : isK = false := bit8_eq0 hisK hK
  have hl1 : rules.length ≠ 1 := by rw [← hlen]; exact w32_ne (by decide) hl
  exact cert_none hioT (p_rec_none hhb hvb hfc hkb (maj_len hl1 σ) (by simp [hK0]))

/-- A K recursor: both checks pass. -/
theorem m_isK {v : CValH} {mI rP : Nat} {rules : List RecRuleH} (hioT : ioNeutralH a σ = .ok (true, σ))
    (hhb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const c us))
    (hfc : fe.findV σ.store c = some (.recInfo v mI rP true rules)) (hkb : Red.numArgsS σ.store b 0 = some kb)
    (hle : kb ≤ mI) : recEtaCertHF2 e k fe d a b σ = goRest e k fe d a b (mI + 1 - kb) σ := by
  obtain ⟨bm, hbm⟩ := maj_ok fe rules σ
  exact cert_some hioT (p_rec_some hhb hvb hfc hkb hbm ⟨hle, Or.inl rfl⟩)

/-- One rule whose major premise has no eta: `false`. -/
theorem m_rule_false {v : CValH} {mI rP : Nat} {rl : RecRuleH} (hioT : ioNeutralH a σ = .ok (true, σ))
    (hhb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const c us))
    (hfc : fe.findV σ.store c = some (.recInfo v mI rP false [rl])) (hkb : Red.numArgsS σ.store b 0 = some kb)
    (hm : recMajorEtaH fe [rl] σ = .ok (false, σ)) : recEtaCertHF2 e k fe d a b σ = .ok (false, σ) :=
  cert_none hioT (p_rec_none hhb hvb hfc hkb hm (by simp))

/-- One rule whose major premise has eta: both checks pass. -/
theorem m_rule_true {v : CValH} {mI rP : Nat} {rl : RecRuleH} (hioT : ioNeutralH a σ = .ok (true, σ))
    (hhb : Red.appFnS σ.store b = some hb) (hvb : σ.store.viewE? hb = some (.const c us))
    (hfc : fe.findV σ.store c = some (.recInfo v mI rP false [rl])) (hkb : Red.numArgsS σ.store b 0 = some kb)
    (hle : kb ≤ mI) (hm : recMajorEtaH fe [rl] σ = .ok (true, σ)) :
    recEtaCertHF2 e k fe d a b σ = goRest e k fe d a b (mI + 1 - kb) σ :=
  cert_some hioT (p_rec_some hhb hvb hfc hkb hm ⟨hle, Or.inr rfl⟩)

end Paths

/-! ## Calling `spine_len` and `env_find` from the knot form -/

section Calls

variable [XHost]

/-- The cells of the image besides the arena. -/
def SRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- **`spine_len` called from a function in the knot form** (the native contract, reservation 0, no exit): the
callee gets the arena, everything else is framed; the image, the state and the fuel do not change. -/
theorem wpS_callSpineLen {V : KView} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : F2.Prove.F5.Spine.spineLenC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp) (eh : Handle)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F)
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = eh) (hlive : LiveE σ.store eh)
    (hok : StoreImgOK2 σ.store x.img) (hB : RdOK y.B (4 * x.img.us.length))
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (k h : Nat), Red.numArgsS σ.store eh 0 = some k → Red.appFnS σ.store eh = some h →
      (afterCall s s').regs.rax.toBitVec.toNat = k → (afterCall s s').regs.rdx.toBitVec.toNat = h →
      LiveE σ.store h →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8 s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let sa : F2.Prove.F5.Spine.SpArgs := { st := σ.store, img := x.img, e := eh }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := sa)
    (F := SRest V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (F2.Prove.F5.Spine.spineLenC2.pre sa (callEntry s 0).noMem ∗ _)
    simp only [F2.Prove.F5.Spine.spineLenC2, e15, e15', sa, KAt, KCells, StoreCells2, SRest]
    rw [hsplit]
    xent
  ·
    refine ⟨hok, hlive, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = eh
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨k, h, hk, hh, hax, hdx, hl⟩ := hres
    obtain ⟨hh0, hh1, hh2⟩ := hmm
    refine hret s' k h hk hh hax hdx hl mm ⟨hh0, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh0 hh1
    simp only [F2.Prove.F5.Spine.spineLenC2, sa, e15, e15', KAt, KCells, StoreCells2, SRest, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
    rw [e15]; exact hB
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

/-- What `env_find` answers for the name `nm` in the image `e`: the CREC of `findV st fe nm` (`rax`) with its list
base (`rdx`), or both 0. -/
def FindAnsW (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some c => CRecAt e c s.regs.rax.toBitVec s.regs.rdx.toBitVec

variable (W : KView)

theorem wpS_callEnvFindW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindC.Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → FindAnsW y.fe σ.store x.env nm (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8 s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let fa : FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindC, e14, e15, e14', e15', fa, KAt, KCells, KnotWords, FuelCell,
      ConLecheX86.Prove.Env.FuelCell, ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [envFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, -, -, -, -⟩ := hres
    refine hret s' φ' hφ' hans mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14, e15, e14', e15', KAt, KCells, KnotWords, FuelCell, ConLecheX86.Prove.Env.FuelCell,
      ConLecheX86.F2.Prove.F7.KView.withEnv_envCells, Reg64s.get64]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

end Calls

/-! ## The cut table -/

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

inductive Cut where
  | entry
  /-- `rec_eta_cert__go`: the count `nn` in `r13` (`mI + 1 - nb`), the fuel `φg` -/
  | go (nn φg : Nat)

/-- What holds at `rec_eta_cert__go` besides the memory: both checks passed with the count `nn`; the image and the
state are the entry's (the reads write nothing but `S_FUEL`). -/
def GoPre (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (t : MachineData) (nn φg : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  s.regs.r13.toBitVec.toNat = nn ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ n ∧ x.φ ≤ fuelTop ∧
  recEtaCertHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ =
    goRest x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b nn x.σ ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x.x x.σ ∧ φg ≤ x.φ ∧ LiveE x.σ.store x.a.a ∧ LiveE x.σ.store x.a.b ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x

def cuts (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "rec_eta_cert" | .go .. => "rec_eta_cert__go"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recEtaCertC W K n).args x s ∧ (recEtaCertC W K n).acc x s
    | .go nn φg => GoPre W K n x t nn φg
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .go _ φg => fun _ => SepProp.Satisfies (FrameCells ra t ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim φg x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 1
    | .go .. => fun _ => 0

/-- A return from the entry's frame (`s` the state at the entry): the frame's cells back into the stack area, the
return cell into a region. -/
theorem ret_out {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : recEtaCertHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ') ∧
      resB v σ' st.noMem ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧
      x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ memRegion s.regs.rsp.toBitVec 8 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗
      KnotWords x.S x.lim φ' x.e ∗ emp ∗
      (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
          (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
            memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat))))))) ∗ R)) :
    (recEtaCertC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, frame5 h40]
  exact Satisfies.mono hP hm

/-! ## `rec_eta_cert__go`: the certificate -/

set_option maxHeartbeats 8000000 in
theorem r_go {k : Nat} (hk : XInfixAt code k) (n : Nat) (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hRT : (RecEtaTele.recEtaTeleC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "rec_eta_tele"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (nn φg : Nat) :
    (cuts W K n x R ra t).Region ((recEtaCertC W K n).Outcome 0 x R ra t) (.go nn φg) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hbp, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, hφn, hφt, hmod,
    hrep, hφg, hla, hlb, hacc⟩ := hpre
  have hb := t_of_s hsp
  have ht40 : 40 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by rw [hsp]; exact sub40_toNat ht40
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  refine wpS_ent (P' := FrameS ra t s.regs.rsp.toBitVec ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
      KnotWords x.S x.lim φg x.e ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame_rel hb, ← hsp]
    exact SepProp.entails_refl _
  simp only [FrameS]
  obtain ⟨hsr, hsw⟩ : StackAt 40 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo1; lia)
  rw [hb] at hsr hsw
  have hneed0 : x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by unfold cStackSlack at hlo1; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hφg' : φg ≤ fuelTop := Nat.le_trans hφg hφt
  xrun hk
  xcallK hK.infer with (re x x.x x.σ φg (⟨x.a.b, true, x.a.d⟩ : HFD)) (frame := F1)
  case hmem =>
    simp only [KAt, re]
    xent
  case h14 => rw [h14]; exact hS14
  case h15 => rw [h15]; exact hB15
  case hregs => exact ⟨zext32 hbp hb32, rfl, h12, hlb⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφg hφn
  case htop => exact hφg'
  case hlo => exact hlo
  case hneed => exact hneed0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop hm' (by xent))))
  case hret =>
    intro s1 te σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    simp only [re, ↓reduceIte] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    have hte : s1.regs.rax.toBitVec.toNat = te := hres1.1
    have hlte : LiveE σ1.store te := hres1.2
    have hte32 : te < 2 ^ 32 := hlte.lt32 hrep1.1.wf
    simp only [KAt, re]
    xrun hk
    xcallK hRT with (re x x1 σ1 φ1 (⟨x.a.b, te, nn, x.a.d⟩ : RecEtaTele.TeleA)) (frame := F2)
    case hmem =>
      simp only [KAt, re]
      xent
    case h14 => rw [h14]; exact hS14
    case h15 => rw [h15]; exact hB15
    case hregs => exact ⟨zext32 hbp hb32, zext32 hte hte32, h13, h12, hlb.ext hext1, hlte⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφg hφn)
    case htop => exact Nat.le_trans hφ1 hφg'
    case hlo => exact hlo
    case hneed => exact hneed0
    case hacc => exact hacc.of_geom hgeom1
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop hm' (by xent))))
    case hret =>
      intro s2 o σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
      simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
      have hG2 := hgeom1.trans hgeom2
      have hX2 := hext1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 (Nat.le_trans hφ1 hφg)
      simp only [KAt, re]
      cases o with
      | none =>
        have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres2
        xrun hk
        xend
        refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ false σ2 x2 φ2 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨by rw [hmod]; exact go_none hm1 hm2, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ ?_
        · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
          rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [hb]
          refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
            (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
            (A := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x2) (B := KnotWords x.S x.lim φ2 x.e)
            (C := emp) (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono ?_ hm)
          xent
      | some lam =>
        have hlam : s2.regs.rax.toBitVec.toNat = lam := hres2.1
        have hllam : LiveE σ2.store lam := hres2.2
        obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hllam
        have hl1 : 1 ≤ lam := Nat.le_of_succ_le (F2.Prove.F5.Spine.live_facts hrep2.1 hvl).2.2.1
        have hlam32 : lam < 2 ^ 32 := hllam.lt32 hrep2.1.wf
        have h0 : (s2.regs.rax.toBitVec == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h
          have e : lam = 0 := by rw [← hlam, h]; rfl
          rw [e] at hl1; exact absurd hl1 (by decide)
        xrun hk
        xcallK hK.defeq with (re x x2 σ2 φ2 (⟨x.a.a, lam, x.a.d⟩ : HHD)) (frame := F3)
        case hmem =>
          simp only [KAt, re]
          xent
        case h14 => rw [h14]; exact hS14
        case h15 => rw [h15]; exact hB15
        case hregs => exact ⟨zext32 hbx ha32, zext32 hlam hlam32, h12, hla.ext hX2, hllam⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφn
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hlo
        case hneed => exact hneed0
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (any_drop hm' (by xent))))
        case hret =>
          intro s3 bb σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
          simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
          simp only [KAt, re]
          xrun hk
          xend
          refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ bb σ3 x3 φ3 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
            ⟨by rw [hmod]; exact go_some hm1 hm2 hm3, hres3, hrep3, hG2.trans hgeom3, hX2.trans hext3,
              Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)⟩ ?_
          · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
            rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · rw [hb]
            refine ret_mem_b (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
              (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec)
              (A := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x3) (B := KnotWords x.S x.lim φ3 x.e)
              (C := emp) (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono ?_ hm)
            xent

end Cuts

end ConLecheX86.F2.Prove.F7.RecEtaCert
