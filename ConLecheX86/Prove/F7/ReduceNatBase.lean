import ConLecheX86.Prove.F7.ReduceNatC
import ConLecheX86.M3b.Runs
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.RecEtaTele
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F7.ReduceNat

/-! ## Store facts the text's reads need -/

theorem viewLs_of_node {st : Store} {h : Handle} {l : List Handle} (hn : st.node? h = some (.ls l)) :
    st.viewLs? h = some l := by
  unfold Store.viewLs?; rw [hn]

theorem node_of_viewLs {st : Store} {h : Handle} {l : List Handle} (hv : st.viewLs? h = some l) :
    st.node? h = some (.ls l) := by
  unfold Store.viewLs? at hv; split at hv
  · cases hv; assumption
  · cases hv

theorem viewN_of_decodeN {st : Store} {c : Nat} (h : (st.decodeN c).isSome) :
    ∃ v, st.node? c = some (.n v) := by
  cases hn : st.viewN? c with
  | none => exfalso; rw [Store.decodeN.eq_def, hn] at h; simp at h
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hn; split at hn
    · cases hn; assumption
    · cases hn

theorem viewLs_of_decodeLs {st : Store} {u : Nat} (h : (st.decodeLs u).isSome) :
    ∃ l, st.viewLs? u = some l := by
  cases hn : st.viewLs? u with
  | none => exfalso; rw [Store.decodeLs, hn] at h; simp at h
  | some l => exact ⟨l, rfl⟩

/-- The children of a live `const` node: a name node and a level list. -/
theorem const_kids {st : Store} (hwf : st.WF) {h c u : Nat} (hv : st.viewE? h = some (.const c u)) :
    (∃ v, st.node? c = some (.n v)) ∧ (∃ l, st.viewLs? u = some l) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨viewN_of_decodeN (by rw [hN]; rfl), viewLs_of_decodeLs (by rw [hL]; rfl)⟩

/-- **The store is interned**: one handle per node. -/
theorem node_inj {st : Store} (hwf : st.WF) {h h' : Handle} {v : Node}
    (h1 : st.node? h = some v) (h2 : st.node? h' = some v) : h = h' := by
  have e1 := (hwf.index v h).2 h1
  have e2 := (hwf.index v h').2 h2
  rw [e1] at e2
  exact Option.some.inj e2

/-! ## The well-known name compare -/

theorem wkIs_iff {fe : EnvV} {c : Handle} {w : WkN} : wkIs fe c w = true ↔ c = fe.wk.get w := by
  simp [wkIs, nameIs]

/-! ## Tag bytes -/

theorem tag_const_iff (v : NodeE) : tagOf (.e v) = 4 ↔ ∃ c us, v = .const c us := by
  cases v <;> simp [tagOf]

theorem tag_natLit_iff (v : NodeE) : tagOf (.e v) = 9 ↔ ∃ n, v = .natLit n := by
  cases v <;> simp [tagOf]

theorem tag_lt (v : NodeE) : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]

/-! ## The level list's count word -/

/-! ## The flag byte -/

theorem ctorIdx_le (op : NatBinOp) : op.ctorIdx ≤ 13 := by cases op <;> decide

theorem op_of_idx : ∀ j : Nat, j ≤ 13 → ∃ op : NatBinOp, op.ctorIdx = j
  | 0, _ => ⟨.add, rfl⟩
  | 1, _ => ⟨.sub, rfl⟩
  | 2, _ => ⟨.mul, rfl⟩
  | 3, _ => ⟨.pow, rfl⟩
  | 4, _ => ⟨.beq, rfl⟩
  | 5, _ => ⟨.ble, rfl⟩
  | 6, _ => ⟨.div, rfl⟩
  | 7, _ => ⟨.mod, rfl⟩
  | 8, _ => ⟨.gcd, rfl⟩
  | 9, _ => ⟨.land, rfl⟩
  | 10, _ => ⟨.lor, rfl⟩
  | 11, _ => ⟨.xor, rfl⟩
  | 12, _ => ⟨.shiftLeft, rfl⟩
  | 13, _ => ⟨.shiftRight, rfl⟩
  | (_ + 14), h => absurd h (by lia)

/-! ## The inlined `raw(w)` of the text -/

/-! ## The model's `natLitV` is a read -/

theorem litV_run (fe : EnvV) (σ : RState) : natLitV fe σ = .ok (natLitH σ.store fe fe.wk, σ) := rfl

/-! ## The model's runs at the join labels of the text -/

variable {k : KnotH} {fe : EnvV}

/-! ## Packing the operation code and the first literal into `rbx` -/

theorem or_disjoint {a b j : Nat} (hb : b < 2 ^ j) (ha : 2 ^ j ∣ a) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := ha
  exact (Nat.two_pow_add_eq_or_of_lt hb q).symm

/-- `shlq $32, %rax; orq %rax, %rbx`: the low half keeps the operation, the high half the handle. -/
theorem or_shl32 {a b : BitVec 64} {i h : Nat} (ha : a.toNat = i) (hb : b.toNat = h)
    (hi : i < 2 ^ 32) (hh : h < 2 ^ 32) : (a ||| b <<< 32).toNat = i + h * 2 ^ 32 := by
  have e : (b <<< 32).toNat = h * 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by lia)
  rw [BitVec.or_comm, BitVec.toNat_or, e, ha,
    or_disjoint (j := 32) hi ⟨h, Nat.mul_comm h (2 ^ 32)⟩]
  exact Nat.add_comm _ _

/-! ## The 24-byte frame: the stack facts at a call -/

theorem sub24_nat (r : BitVec 64) (h : 24 ≤ r.toNat) : (r - 24#64).toNat = r.toNat - 24 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia

theorem sub24_8 (r : BitVec 64) (h : 32 ≤ r.toNat) : r - 24#64 - 8#64 = r - BitVec.ofNat 64 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia

theorem sub24_al (r : BitVec 64) (h : 24 ≤ r.toNat) (hal : r.toNat % 16 = 8) :
    (r - 24#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; lia

/-! ## The H area's slots: `8212(%r14)` is slot 5, `8472(%r14)` is slot 70 -/

theorem hs_off5 (a : BitVec 64) : (a + 8212#64 - (a + 8192#64)).toNat = 20 := by
  have e : a + 8212#64 - (a + 8192#64) = 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; rfl

theorem hs_off70 (a : BitVec 64) : (a + 8472#64 - (a + 8192#64)).toNat = 280 := by
  have e : a + 8472#64 - (a + 8192#64) = 280#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; rfl

/-- `cmpl <4j+8192>(%r14), %eax`: the branch taken, i.e. the handle IS the slot's word. -/
theorem slot_eq {hs : List (BitVec 32)} {j : Nat} {r : BitVec 64} {w : Nat} (hr : r.toNat = w)
    (hw : w < 2 ^ 32) (h : BitVec.setWidth 32 r = hs.getD j 0#32) : w = (hs.getD j 0).toNat := by
  have hd : hs.getD j 0#32 = hs.getD j 0 := rfl
  rw [hd] at h
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, hr] at h2
  have := (hs.getD j 0).isLt
  lia

/-- `cmpl <4j+8192>(%r14), %eax`: the branch not taken. -/
theorem slot_ne {hs : List (BitVec 32)} {j : Nat} {r : BitVec 64} {w : Nat} (hr : r.toNat = w)
    (hw : w < 2 ^ 32) (h : (BitVec.setWidth 32 r == hs.getD j 0#32) = false) :
    w ≠ (hs.getD j 0).toNat := by
  intro he
  have hd : hs.getD j 0#32 = hs.getD j 0 := rfl
  have h2 : BitVec.setWidth 32 r = hs.getD j 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [hd]
    simp only [BitVec.toNat_setWidth, hr]
    have := (hs.getD j 0).isLt
    lia
  rw [h2] at h
  exact absurd h (by simp)

/-! ## The region proof -/

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

open ConLecheX86.Prove.F7.RecEtaTele (to_any to_any2 any_drop)

/-- The saved registers below the return cell (`t` the entry). -/
def FrameC (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec)

theorem t_of_s {s t : BitVec 64} (h : s = t - 24#64) : t = s + 24#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The H area holds slot 70 (`BI_NAT_ZERO`): its handle is a node, so it is not past the area's end. -/
theorem slot70 {st : Store} (hwf : st.WF) {hs : List (BitVec 32)} {v : Node}
    (h : st.node? (hs.getD 70 0).toNat = some v) : 70 < hs.length := by
  rcases Nat.lt_or_ge 70 hs.length with hc | hc
  · exact hc
  · exfalso
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)] at h
    simp only [Option.getD_none] at h
    obtain ⟨ent, hent, -⟩ := node?_eq_some h
    exact absurd (hwf.span 0 ent hent).1 (by decide)

end ConLecheX86.Prove.F7.ReduceNat
