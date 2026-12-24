import ConLecheX86.F2.Prove.F7.LoopC
import ConLecheX86.F2.Prove.Head.CoreC
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Models.Head.Counts
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.Prove.F7.InstSpine
import ConLecheX86.Hand.Prove.Env.FindInline
import ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.Hand.Prove.F7.Infer.LoopTests
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack callEntry_r15)
open ConLecheX86.F2.Prove.F5.Spine (FillArgs spineFillC2)

namespace ConLecheX86.F2.Prove.UwL

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- A region of `4k` bytes is exactly `k` u32 cells of any contents. -/
theorem memRegion_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) =
      ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a old := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    ext hp
    constructor
    · intro he
      refine ⟨[], ?_⟩
      show (⌜([] : List (BitVec 32)).length = 0⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a []).holds hp
      rw [pure_sepConj]; exact ⟨rfl, he⟩
    · rintro ⟨old, hh⟩
      dsimp only at hh
      rw [pure_sepConj] at hh
      obtain ⟨hl, hh⟩ := hh
      rw [List.length_eq_zero_iff.mp hl] at hh; exact hh
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia), memRegion_four,
      ih _ (by lia)]
    ext hp
    constructor
    · rintro ⟨h1, h2, hd, rfl, ⟨v, hv⟩, ⟨old, ho⟩⟩
      dsimp only at ho hv
      rw [pure_sepConj] at ho
      refine ⟨v :: old, ?_⟩
      show (⌜(v :: old).length = k + 1⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a (v :: old)).holds _
      rw [pure_sepConj]
      exact ⟨by simp [ho.1], h1, h2, hd, rfl, hv, ho.2⟩
    · rintro ⟨old, hh⟩
      dsimp only at hh
      rw [pure_sepConj] at hh
      obtain ⟨hl, hh⟩ := hh
      cases old with
      | nil => simp at hl
      | cons v old =>
        rw [ConLecheX86.Prove.Store.pointsToWords32_cons] at hh
        obtain ⟨h1, h2, hd, rfl, hv, ho⟩ := hh
        refine ⟨h1, h2, hd, rfl, ⟨v, hv⟩, ⟨old, ?_⟩⟩
        show (⌜old.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) old).holds h2
        rw [pure_sepConj]
        exact ⟨by simpa using hl, ho⟩

/-- u32 cells are a region again (a buffer freed). -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (h : 4 * ws.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  rw [memRegion_words32 a ws.length h]
  intro hp hh
  refine ⟨ws, ?_⟩
  show (⌜ws.length = ws.length⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a ws).holds hp
  rw [pure_sepConj]; exact ⟨rfl, hh⟩

/-- The frame of `unfold_whnf_c` at its tail, relative to the stack pointer `b` (`b = t.rsp - 40`, `t` the entry):
the return cell, the four callee-saved registers of `t` (pushed at the entry), and `d` (`pushq %rdx` at the entry)
at `b`. -/
def TailFr (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ t.regs.rdx.toBitVec)

theorem tail_ent {b lo ra v1 v2 v3 v4 v5 : BitVec 64} {A B R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) :
    (((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R) ⊢
    ((b + 40#64) ↦₆₄ ra) ∗ memRegion (b + 40#64 - BitVec.ofNat 64 0) 0 ∗
      ((A ∗ B ∗ emp ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Prove.F7.Whnf.frame5 h40, e1, e2, e3, e4, e5, memRegion_zero, emp_sepConj]
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))) ?_
  xent

/-- The load of `d` from the frame (`popq %rdx`; the address in the stepper's form `b + 0`). -/
theorem rd_d0 {b ra v1 v2 v3 v4 v5 : BitVec 64} {Q : SepProp} :
    MemRd (SepProp.Satisfies ((((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗
      ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ Q)) (b + 0#64) .W64 v5 := by
  rw [show b + 0#64 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine MemRd.of_pts64 (F := ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗
      ((b + 16#64) ↦₆₄ v3) ∗ ((b + 8#64) ↦₆₄ v4) ∗ Q) ?_
  xent

theorem none_mem {b lo ra v1 v2 v3 v4 v5 : BitVec 64} {A B R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat) :
    (((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ (b ↦₆₄ v5)) ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R) ⊢
    memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ emp ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Prove.F7.Whnf.frame5 h40, e1, e2, e3, e4, e5]
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _))))))) ?_
  xent

theorem viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    (∃ v, st.node? n = some (.n v)) ∧ (∃ l, st.viewLs? us = some l) ∧ n < 2 ^ 32 ∧ us < 2 ^ 32 ∧
      u64At img.us (h + 2) = pack n us := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  rw [ConLecheX86.Link.decodeE_of_view hok.wf hv] at hd
  simp only at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nm, ls, hn, hls, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have hnn : ∃ v, st.viewN? n = some v := by
    rw [Store.decodeN] at hn
    cases hvn : st.viewN? n with
    | none => rw [hvn] at hn; cases hn
    | some v => exact ⟨v, rfl⟩
  have hll : ∃ l, st.viewLs? us = some l := by
    rw [Store.decodeLs] at hls
    cases hvl : st.viewLs? us with
    | none => rw [hvl] at hls; cases hls
    | some l => exact ⟨l, rfl⟩
  obtain ⟨vn, hvn⟩ := hnn
  obtain ⟨l, hvl⟩ := hll
  have hnd : st.node? n = some (.n vn) := ConLecheX86.Link.node?_of_viewN hvn
  have hld : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hvl
  have hn32 : n < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hnd).2
  have hus32 : us < 2 ^ 32 := (ConLecheX86.Prove.Store.handle_bounds hok.wf hld).2
  refine ⟨⟨vn, hnd⟩, ⟨l, hvl⟩, hn32, hus32, ?_⟩
  obtain ⟨ent, he, hnd⟩ := ConLecheX86.Prove.F7.viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hnd] at hf
  exact hf

theorem crec_split2 [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (ha : ConLecheX86.Prove.Env.EnvAcc e) (h : ConLecheX86.Prove.Env.CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ ConLecheX86.Prove.Env.CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧
      ConLecheX86.Prove.Env.EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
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
    have := hr.ews_cap
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by lia)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.UnfoldDef.EnvW S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F7.UnfoldDef.EnvW, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by
      have h64 := hr.rb_geom.2
      lia)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      ConLecheX86.Prove.F7.UnfoldDef.EnvW S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F7.UnfoldDef.EnvW, sepConj_assoc]
    ac_rfl

theorem viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle}
    {l : List Handle} (hv : st.viewLs? us = some l) :
    u64At img.us (us + 2) = BitVec.ofNat 64 l.length ∧ us + (Node.ls l).units ≤ img.us.length ∧
      4 ≤ (Node.ls l).units := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls l).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]
    lia
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  lia

/-- The high unit of a packed pair: `u64At us j = pack n m` gives unit `j + 1` = `m`. -/
theorem unit_hi_pack {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : (us.getD (j + 1) 0#32).toNat = m := by
  have h1 := ConLecheX86.Prove.Store.WordsU.u64At_hi us j
  rw [h] at h1
  rw [← h1, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

/-- A zero-extended unit. -/
theorem zext_unit {u : BitVec 32} {m : Nat} (h : u.toNat = m) : (BitVec.setWidth 64 u).toNat = m := by
  have := u.isLt
  rw [BitVec.toNat_setWidth, h]
  lia

/-- The level-list handle `rcx` at `cmpq %rsi, 8(%r15,%rcx,4)`: the unit at `hd + 3` of a const node at
`hd` (zero-extended), read through `rbp = zext32 rdx`. -/
theorem rcx_lsu {us : List (BitVec 32)} {r : BitVec 64} {hd nm lsu : Nat}
    (hr : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = hd) (hpk : u64At us (hd + 2) = pack nm lsu)
    (hn : nm < 2 ^ 32) (hm : lsu < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat + 3) 0#32)).toNat = lsu := by
  rw [hr]
  exact zext_unit (unit_hi_pack hpk hn hm)

/-- The bound of the 64-bit read of units `lsu + 2`, `lsu + 3`. -/
theorem lsb_of {a b L : Nat} (h1 : a + b ≤ L) (h2 : 4 ≤ b) : a + 8 / 4 + 1 < L := by lia

theorem viewLs_len_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle}
    {l : List Handle} (hv : st.viewLs? us = some l) : l.length < 2 ^ 33 := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false] at h1
  simp only [Handle] at h1 ⊢
  lia

/-- The stack area below the frame's top `r0` as the 80 bytes under `r0`, the walk's 1024 bytes under them
and the area below the 1104 bytes. -/
theorem walk_split1104 {lo r0 : BitVec 64} (h : lo.toNat + 1104 ≤ r0.toNat) :
    memRegion lo (r0.toNat - lo.toNat) =
      memRegion (r0 - 80#64) 80 ∗ (memRegion (r0 - 1104#64) 1024 ∗
        memRegion lo ((r0 - 1104#64).toNat - lo.toNat)) := by
  have hr := r0.isLt
  rw [memRegion_split_below (n := 80) (by lia)]
  have e1 : r0.toNat - 80 = (r0 - 80#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, memRegion_split_below (r := r0 - 80#64) (n := 1024) (by rw [← e1]; lia)]
  have e2 : r0 - 80#64 - BitVec.ofNat 64 1024 = r0 - 1104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : (r0 - 80#64).toNat - 1024 = (r0 - 1104#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e2, e3]

/-- The walk's frame bottom, `r - 40 - 1104 = r - 1144` (the form the tactics' simp leaves). -/
theorem sub40_1104 (r : BitVec 64) : r - 40#64 - 1104#64 = r - 1144#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem end_any_h {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The text's buffer size: `(4 k + 15) & -16`. -/
def bufSz (n : Nat) : Nat := (4 * n + 15) / 16 * 16

theorem bufSz_ge (k : Nat) : 4 * k ≤ bufSz k := by unfold bufSz; lia

theorem bufSz_lt (k : Nat) : bufSz k < 4 * k + 16 := by unfold bufSz; lia

theorem bufSz_mod (k : Nat) : bufSz k % 16 = 0 := by unfold bufSz; lia

theorem land_mask16 {n : Nat} (hn : n < 2 ^ 64) : n &&& (2 ^ 64 - 16) = n / 16 * 16 := by
  have hm : (2 ^ 64 - 16 : Nat) = (2 ^ 60 - 1) <<< 4 := by rw [Nat.shiftLeft_eq]
  have hq : n / 16 * 16 = (n >>> 4) <<< 4 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hm, hq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · by_cases h64 : i < 64
    · have e : 4 + (i - 4) = i := by lia
      simp [h4, show i - 4 < 60 by lia, e]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by lia) (by lia)))
      simp [this, h4, show ¬ i - 4 < 60 by lia]
  · simp [h4]

theorem bufSz_bv {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64) &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 15#64).toNat = 4 * k + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    lia
  have h2 : (18446744073709551600#64).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by lia), BitVec.toNat_ofNat]
  unfold bufSz; lia

theorem bufSz_bv95 {k : Nat} (hk : 4 * k + 95 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 95#64) &&& 18446744073709551600#64 = BitVec.ofNat 64 (80 + bufSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (r * 4#64 + 95#64).toNat = 4 * k + 95 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hr]
    simp only [BitVec.toNat_ofNat]
    lia
  have h2 : (18446744073709551600#64).toNat = 2 ^ 64 - 16 := by decide
  rw [h1, h2, land_mask16 (by lia), BitVec.toNat_ofNat]
  unfold bufSz; lia

/-- The stack layout: the `B` bytes below `r` are the padding at the bottom and the buffer's `4 k` bytes at the
top, right below `r`. -/
theorem alloc_split_top {lo r : BitVec 64} {B k : Nat} (hn : lo.toNat + B ≤ r.toNat) (hB : 4 * k ≤ B) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 B) (B - 4 * k) ∗
        (memRegion (r - BitVec.ofNat 64 (4 * k)) (4 * k) ∗
          memRegion lo ((r - BitVec.ofNat 64 B).toNat - lo.toNat)) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := B) hn]
  have e : (r - BitVec.ofNat 64 B).toNat = r.toNat - B := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]
  have hs := memRegion_split (r - BitVec.ofNat 64 B) (B - 4 * k) (4 * k) (by lia)
  rw [show B - 4 * k + 4 * k = B by lia] at hs
  rw [hs]
  have e2 : r - BitVec.ofNat 64 B + BitVec.ofNat 64 (B - 4 * k) = r - BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [e2, sepConj_assoc]

theorem numArgsS_le2 {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        by_cases hf : f < h
        · rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
          have := numArgsS_le2 N (h := f) (by simp only [Handle] at *; lia) hk
          simp only [Handle] at *; lia
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna'] at hk; cases hk; simp only [Handle] at *; lia

theorem addr_sub4 {r : BitVec 64} {j : Nat} (hj : j + 1 ≤ 256) (hr : r.toNat + 1024 < 2 ^ 64) :
    r + BitVec.ofNat 64 (1024 - 4 * (j + 1)) = r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem addr_sub8 {r : BitVec 64} {j : Nat} (hj : j + 1 + 1 ≤ 256) (hr : r.toNat + 1024 < 2 ^ 64) :
    r + BitVec.ofNat 64 (1024 - 4 * (j + 1 + 1)) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The test `cmpq %rsp, %r9` after the second store: equal exactly when 256 arguments are stored. -/
theorem back_len {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64)
    (h : r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 = r) : j = 254 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h'
  lia

theorem back_eq (r : BitVec 64) : r + BitVec.ofNat 64 (1024 - 4 * 254) - 8#64 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem addr_m8p4 (A : BitVec 64) : A - 8#64 + 4#64 = A - 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem addr_m4p4 (A : BitVec 64) : A - 4#64 + 4#64 = A := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The two cells a turn writes, split off the top of the free part of the reservation. -/
theorem walk_split {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64) :
    memRegion r (1024 - 4 * j) = memRegion r (1016 - 4 * j) ∗
      (memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64) 4 ∗
        memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64) 4) := by
  have e1 := memRegion_split r (1016 - 4 * j) 8 (by lia)
  have e2 := memRegion_split (r + BitVec.ofNat 64 (1016 - 4 * j)) 4 4 (by lia)
  rw [show 1016 - 4 * j + 8 = 1024 - 4 * j by lia] at e1
  rw [show (4 : Nat) + 4 = 8 by rfl] at e2
  rw [e1, e2]
  have a2 : r + BitVec.ofNat 64 (1016 - 4 * j) + BitVec.ofNat 64 4 =
      r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have a1 : r + BitVec.ofNat 64 (1016 - 4 * j) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [a2, a1]

/-- One more cell of the free part: the free part after one store. -/
theorem walk_join1 {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64) :
    memRegion r (1024 - 4 * (j + 1)) =
      memRegion r (1016 - 4 * j) ∗ memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64) 4 := by
  have e1 := memRegion_split r (1016 - 4 * j) 4 (by lia)
  rw [show 1016 - 4 * j + 4 = 1024 - 4 * (j + 1) by lia] at e1
  rw [e1]
  have a1 : r + BitVec.ofNat 64 (1016 - 4 * j) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [a1]

theorem cells_two (A : BitVec 64) (x y : BitVec 32) (vs : List (BitVec 32)) :
    ((A - 8#64) ↦₃₂ x) ∗ (((A - 4#64) ↦₃₂ y) ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs) =
      ConLecheX86.Prove.Store.pointsToWords32 (A - 8#64) (x :: y :: vs) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, addr_m8p4,
    addr_m4p4]

/-- 256 stored: the cells, the empty free part and the stored list are the reservation again. -/
theorem back_ent {A r9 : BitVec 64} {X Y : BitVec 32} {vs : List (BitVec 32)} {n : Nat} {P F : SepProp}
    (hA : r9 - 8#64 = A) (hn : n = 254) (hv : vs.length = n) :
    ((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ (P ∗ (memRegion A (1016 - 4 * n) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 r9 vs ∗ F)))) ⊢ P ∗ (memRegion A 1024 ∗ F) := by
  subst hn
  rw [show (1016 - 4 * 254 : Nat) = 0 from rfl, memRegion_zero, SepProp.emp_sepConj]
  have e1 : ((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ (P ∗ (ConLecheX86.Prove.Store.pointsToWords32 r9 vs ∗ F))) =
      (((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ ConLecheX86.Prove.Store.pointsToWords32 r9 vs)) ∗ (P ∗ F) := by
    ac_rfl
  rw [e1, cells_two]
  have hr : ConLecheX86.Prove.Store.pointsToWords32 (r9 - 8#64) (X :: Y :: vs) ⊢ memRegion A 1024 := by
    have h := words32_region (r9 - 8#64) (X :: Y :: vs) (by simp [hv])
    rw [show 4 * (X :: Y :: vs).length = 1024 by simp [hv]] at h
    rw [← hA]; exact h
  refine SepProp.entails_trans (sepConj_mono_left hr) ?_
  exact Entails.of_eq (by ac_rfl)

section

variable [XHost] (V : KView)

theorem callSpineFill2 {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineFillC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle) (buf : BitVec 64) (k : Nat) (old : List (BitVec 32))
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (ConLecheX86.Prove.Store.pointsToWords32 buf old ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hrsi : s.regs.rsi.toBitVec = buf) (hrdx : s.regs.rdx.toBitVec.toNat = k)
    (he : (σ.store.viewE? e).isSome) (hk : Red.numArgsS σ.store e 0 = some k)
    (hold : old.length = k) (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64) (hwr : WrOK buf (4 * k))
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
        (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := ConLecheX86.Prove.F7.rsp_sub8_toNat s.regs.rsp.toBitVec (by lia)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  let fa : FillArgs := { st := σ.store, img := x.img, e := e, buf := buf, k := k, old := old }
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (spineFillC2.pre fa (callEntry s 0).noMem ∗ _)
    simp only [spineFillC2, e15', fa, KAt, KCells, StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    rw [hsplit]
    xent
  ·
    refine ⟨hrep.1, he, ?_, ?_, ?_, hk, hold, hbuf⟩
    · show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = e
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrdi
    · show (callEntry s 0).noMem.regs.rsi.toBitVec = buf
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrsi
    · show (callEntry s 0).noMem.regs.rdx.toBitVec.toNat = k
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hrdx
  ·
    intro s' _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [spineFillC2, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨args, hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hargs, hh1⟩ := hh1
    refine hret s' args hargs mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e15', KAt, KCells, StoreCells2, Reg64s.get64, ConLecheX86.Prove.F7.p32_eq]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    refine ⟨?_, hwr⟩
    show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * x.img.us.length)
    rw [e15]
    exact hacc.1.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

/-- **`spine_fill` into a buffer that is still a region**: the buffer's `4 k` bytes are
opened as `k` u32 cells first, then `callSpineFill2`. -/
theorem callSpineFillR2 {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β : Type}
    (htgt : ∀ mm pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : spineFillC2.Meets 0 f)
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e : Handle) (buf : BitVec 64) (k : Nat)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (memRegion buf (4 * k) ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hrsi : s.regs.rsi.toBitVec = buf) (hrdx : s.regs.rdx.toBitVec.toNat = k)
    (he : (σ.store.viewE? e).isSome) (hk : Red.numArgsS σ.store e 0 = some k)
    (hbuf : buf.toNat + 4 * k ≤ 2 ^ 64) (hwr : WrOK buf (4 * k))
    (hrep : KRep V y.fe x σ)
    (hacc : KAcc V y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e [] = some args →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
        (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine ConLecheX86.Prove.F7.WhnfCore.R3Aux.wpS_words32 (a := buf) (k := k)
    (Y := KCells V y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗ xc ∗
      memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F) hbuf
    (SepProp.entails_trans hmem (by simp only [KAt]; xent)) ?_
  intro old hold
  exact callSpineFill2 V (fun mm _ pr => htgt mm pr) hc y x σ φ xc e buf k old (by simp only [KAt]; xent)
    h14 h15 hrdi hrsi hrdx he hk hold hbuf hwr hrep hacc harea hlo8 hal hdf hret

/-- The knot form's cells without the arena words (`KCells` is the arena words and these). -/
def KRest (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem kcells_split (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

end

end ConLecheX86.F2.Prove.UwL
