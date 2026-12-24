import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

omit [XHost] in
theorem hb_bv {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h]; simp

omit [XHost] in
theorem hb_nonconst_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 4) : ∀ nm us, v ≠ .const nm us := by
  intro nm us he; subst he; simp [tagOf] at h

omit [XHost] in
theorem hb_const_of_tag {v : NodeE} (h : tagOf (.e v) = 4) : ∃ nm us : Nat, v = .const nm us := by
  cases v <;> simp_all [tagOf]

omit [XHost] in
theorem hb_viewE_const2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Nat}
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

omit [XHost] in
/-- The two units of a packed pair: `u64At us j = pack n m` gives unit `j` = `n` and unit `j + 1` = `m`. -/
theorem hb_pack_units {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : us.getD j 0#32 = BitVec.ofNat 32 n ∧ us.getD (j + 1) 0#32 = BitVec.ofNat 32 m := by
  have h1 := fld_u64At_loU us j
  have h2 := fld_u64At_hiU us j
  rw [h] at h1 h2
  simp only [ConLecheX86.Prove.Store.fld, pack, BitVec.toNat_ofNat] at h1 h2
  constructor
  · apply BitVec.eq_of_toNat_eq
    show (us.getD j 0).toNat = _
    rw [← h1, BitVec.toNat_ofNat]; lia
  · apply BitVec.eq_of_toNat_eq
    show (us.getD (j + 1) 0).toNat = _
    rw [← h2, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem hb_viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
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
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    lia
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  lia

omit [XHost] in
/-- A constant node takes 8 units. -/
theorem hb_units_const (nm us : Handle) : (Node.e (NodeE.const nm us)).units = 8 := by
  simp [Node.units, Node.small, Node.words]

/-! ## The environment's CREC (8-byte words) -/

/-- `rax` written as the value it holds. -/
theorem hb_wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- `movl 4(%r15,%rax,4), %eax` at an application node `cur = rax`: its function child, unit `cur + 1`. -/
theorem hb_child {us : List (BitVec 32)} {r : BitVec 64} {cur f : Nat} (hr : r.toNat = cur)
    (hf : us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f) (hf32 : f < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- **A level list's count**: the 8 bytes `8(%r15,%rsi,4)` at units `u + 2`, `u + 3` of the arena. -/
theorem hb_count_read {P F : SepProp} {a idx : BitVec 64} {ws : List (BitVec 32)} {u : Nat} (hi : idx.toNat = u)
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ws ∗ F) (hb : u + 3 < ws.length) :
    MemRd (Satisfies P) (a + idx * 4#64 + 8#64) .W64 (u64At ws (u + 2)) := by
  have hr := MemRd.of_words32_pairU (j := u + 2) h (by lia)
  rwa [show a + BitVec.ofNat 64 (4 * (u + 2)) = a + idx * 4#64 + 8#64 by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, hi]; lia] at hr

/-- The access of `hb_count_read` stays in the arena. -/
theorem hb_count_acc {a idx : BitVec 64} {n u : Nat} (hi : idx.toNat = u) (h : RdOK a (4 * n)) (hb : u + 3 < n)
    (hu : u < 2 ^ 32) : RdOK (a + idx * 4#64 + 8#64) 8 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + 8#64 - a = idx * 4#64 + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

omit [XHost] in
/-- **A slot of the frame**: the 8 bytes at `8 * j` above the frame's base. -/
theorem hb_slot_read {P F : SepProp} {a d : BitVec 64} {sl : List (BitVec 64)} (j : Nat) (hd : BitVec.ofNat 64 (8 * j) = d)
    (h : P ⊢ X86WP.Heap.pointsToWords64 a sl ∗ F) (hb : j < sl.length) :
    MemRd (Satisfies P) (a + d) .W64 (sl.getD j 0#64) := by
  have hr := MemRd.of_words64_word (w := .W64) (o := 0) (j := j) h (by decide) hb
  simpa [hd] using hr

/-- The access of `hb_slot_read` stays in the frame. -/
theorem hb_slot_acc {a d : BitVec 64} {n : Nat} (h : RdOK a n) (hd : d.toNat + 8 ≤ n) : RdOK (a + d) 8 := by
  refine h.within ?_
  rwa [X86WP.bv_add_sub_cancel_left]

omit [XHost] in
/-- **A constant's level list**: the 4 bytes `12(%r15,%rax,4)` at unit `idx + 3` of the arena. -/
theorem hb_unit_read {P F : SepProp} {a idx : BitVec 64} {ws : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a ws ∗ F) (hb : idx.toNat + 3 < ws.length) :
    MemRd (Satisfies P) (a + idx * 4#64 + 12#64) .W32 (ws.getD (idx.toNat + 3) 0#32) :=
  MemRd.of_words32_ix (c := 12) (idx := idx) rfl rfl rfl (by decide) h hb

/-- The access of `hb_unit_read` stays in the arena. -/
theorem hb_unit_acc {a idx : BitVec 64} {n u : Nat} (hi : idx.toNat = u) (h : RdOK a (4 * n)) (hb : u + 3 < n)
    (hu : u < 2 ^ 32) : RdOK (a + idx * 4#64 + 12#64) 4 := by
  refine h.within ?_
  rw [show a + idx * 4#64 + 12#64 - a = idx * 4#64 + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]; lia

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
