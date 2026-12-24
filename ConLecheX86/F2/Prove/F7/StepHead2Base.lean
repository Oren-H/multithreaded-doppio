import ConLecheX86.F2.Prove.F7.StepBase2
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2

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
theorem ha_viewLs_len2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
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
    omega
  refine ⟨hF.1, ?_, hu⟩
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- A level list's length is below `2^33` (as `UnfoldWhnf.viewLs_len_lt2`). -/
theorem ha_viewLs_len_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat}
    {l : List Handle} (hv : st.viewLs? us = some l) : l.length < 2 ^ 33 := by
  have hnd : st.node? us = some (.ls l) := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  rw [hev] at h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false] at h1
  simp only [Handle] at h1 ⊢
  omega

omit [XHost] in
/-- The high unit of a packed pair (as `UnfoldWhnf.unit_hi_pack`). -/
theorem ha_unit_hi_pack {us : List (BitVec 32)} {j n m : Nat} (h : u64At us j = pack n m) (hn : n < 2 ^ 32)
    (hm : m < 2 ^ 32) : (us.getD (j + 1) 0#32).toNat = m := by
  have h1 := ConLecheX86.Prove.Store.WordsU.u64At_hi us j
  rw [h] at h1
  rw [← h1, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- A zero-extended unit (as `UnfoldWhnf.zext_unit`). -/
theorem ha_zext_unit {u : BitVec 32} {m : Nat} (h : u.toNat = m) : (BitVec.setWidth 64 u).toNat = m := by
  have := u.isLt
  rw [BitVec.toNat_setWidth, h]
  omega

omit [XHost] in
/-- `movl 8(%r15,%rax,4), %edi` at a const node `hd = rax`: the name, unit `hd + 2`. -/
theorem ha_unit_lo {us : List (BitVec 32)} {r : BitVec 64} {hd nm lsu : Nat} (hr : r.toNat = hd)
    (hpk : u64At us (hd + 2) = pack nm lsu) (hn : nm < 2 ^ 32) (hm : lsu < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = nm := by
  have h1 := ConLecheX86.Prove.Store.u64At_low us (hd + 2)
  rw [hpk] at h1
  rw [hr, BitVec.toNat_setWidth]
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1]
  simp only [pack, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `movl 12(%r15,%rsi,4), %esi` at a const node `hd = rsi`: the level-list handle, unit `hd + 3`. -/
theorem ha_unit_hi {us : List (BitVec 32)} {r : BitVec 64} {hd nm lsu : Nat} (hr : r.toNat = hd)
    (hpk : u64At us (hd + 2) = pack nm lsu) (hn : nm < 2 ^ 32) (hm : lsu < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32) = BitVec.ofNat 64 lsu := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, show hd + 3 = hd + 2 + 1 by omega, ha_zext_unit (ha_unit_hi_pack hpk hn hm), BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A constant node: its name is a smaller NAME node, its levels a level list. -/
theorem ha_const_parts {st : Store} (hwf : st.WF) {h nm us : Nat} (hv : st.viewE? h = some (.const nm us)) :
    nm < h ∧ (∃ v, st.node? nm = some (.n v)) ∧ ∃ l, st.viewLs? us = some l := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have h0 := ConLecheX86.Link.decodeE_of_view hwf hv
  rw [hE] at h0
  obtain ⟨N, U, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp h0.symm
  obtain ⟨nh, ush, hv', hlt, -, hN, hU⟩ := ConLecheX86.Link.decodeE_const_inv hE
  rw [hv] at hv'
  cases hv'
  refine ⟨hlt, ?_, ?_⟩
  · have hi := ConLecheX86.Link.decodeN_inv hN
    cases N with
    | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
    | str p x =>
      obtain ⟨ph, xh, hvn, -⟩ := hi
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
    | num p k =>
      obtain ⟨ph, hvn, -⟩ := hi
      exact ⟨_, ConLecheX86.Link.node?_of_viewN hvn⟩
  · obtain ⟨hs, hvl, -, -⟩ := ConLecheX86.Link.decodeLs_inv hU
    exact ⟨hs, hvl⟩

omit [XHost] in
/-- A state with `rax` and `rdx` written as the values they hold. -/
theorem ha_regs_eq {s : MachineData} {a d : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (hd : s.regs.rdx.toBitVec = d) :
    s = { s with regs := { s.regs with rax := { toBitVec := a }, rdx := { toBitVec := d } } } := by
  subst ha; subst hd; rfl

/-- `rcx` written as the value it holds. -/
theorem ha_wpS_rcx {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rcx.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rcx := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rcx := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

/-- `rsi` written as the value it holds. -/
theorem ha_wpS_rsi {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rsi.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rsi := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rsi := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- A 32-bit load of the high half of word `j`, zero-extended. -/
theorem ha_hi32_read {ws : List (BitVec 64)} {J S j : Nat} (hJ : J = j) (hS : S = 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD J 0#64 >>> S)) =
      BitVec.ofNat 64 (fld (ws.getD j 0#64) 32 32) := by
  subst hJ hS
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] <;> omega

omit [XHost] in
/-- A 32-bit load of the low half of word `j`, zero-extended. -/
theorem ha_lo32_read {ws : List (BitVec 64)} {J j : Nat} (hJ : J = j) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD J 0#64)) = BitVec.ofNat 64 (fld (ws.getD j 0#64) 0 32) := by
  subst hJ
  apply BitVec.eq_of_toNat_eq
  simp only [Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one] <;> omega

omit [XHost] in
/-- `cmpq`: a 64-bit word that differs from a count. -/
theorem ha_cmp_ne {ws : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At ws j = BitVec.ofNat 64 L)
    (_ha : a < 2 ^ 64) (hL : L < 2 ^ 64) (h : (BitVec.ofNat 64 a == u64At ws J) = false) : a ≠ L := by
  intro he; subst hJ he; rw [hw] at h; simp at h

omit [XHost] in
/-- `cmpq`: a 64-bit word equal to a count. -/
theorem ha_cmp_eq {ws : List (BitVec 32)} {J j a L : Nat} (hJ : J = j) (hw : u64At ws j = BitVec.ofNat 64 L)
    (ha : a < 2 ^ 64) (hL : L < 2 ^ 64) (h : BitVec.ofNat 64 a = u64At ws J) : a = L := by
  subst hJ; rw [hw] at h; exact (ofNat64_inj ha hL).mp h

omit [XHost] in
theorem ha_ofNat8_inj {x y : Nat} (hx : x < 2 ^ 8) (hy : y < 2 ^ 8) :
    BitVec.ofNat 8 x = BitVec.ofNat 8 y ↔ x = y := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · intro h; rw [h]

/-- `rax` written as the value it holds. -/
theorem ha_wpS_rax {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {v : BitVec 64} (h : s.regs.rax.toBitVec = v)
    (hw : wpS p Q E { s with regs := { s.regs with rax := { toBitVec := v } } } M) : wpS p Q E s M := by
  have e : s = { s with regs := { s.regs with rax := { toBitVec := v } } } := by subst h; rfl
  rw [e]; exact hw

omit [XHost] in
/-- `movl 4(%r15,%rax,4), %eax` at an application node `cur = rax`: its function child, unit `cur + 1`. -/
theorem ha_child {us : List (BitVec 32)} {r : BitVec 64} {cur f : Nat} (hr : r.toNat = cur)
    (hf : us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f) (hf32 : f < 2 ^ 32) :
    BitVec.setWidth 64 (us.getD (r.toNat + 1) 0#32) = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
