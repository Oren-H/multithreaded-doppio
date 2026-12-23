import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86Text.G7b1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.Prove.F7.IotaB.PiRes

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The buffer split at a range, and the call's argument -/

theorem buf_split3 (buf : BitVec 64) (vs : List (BitVec 32)) {j i : Nat} (hji : j ≤ i) (hi : i ≤ vs.length) :
    BufCells buf vs = BufCells buf (vs.take j) ∗ (BufCells (buf + BitVec.ofNat 64 (4 * j)) ((vs.drop j).take (i - j)) ∗
      BufCells (buf + BitVec.ofNat 64 (4 * i)) (vs.drop i)) := by
  unfold BufCells
  conv => lhs; rw [← List.take_append_drop j vs]
  rw [pointsToWords32_append, List.length_take, Nat.min_eq_left (by omega)]
  congr 1
  conv => lhs; rw [← List.take_append_drop (i - j) (vs.drop j)]
  rw [pointsToWords32_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have ha : buf + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * (i - j)) = buf + BitVec.ofNat 64 (4 * i) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have hd : (vs.drop j).drop (i - j) = vs.drop i := by rw [List.drop_drop]; congr 1; omega
  rw [ha, hd]

/-- The range argument of the call at the cursor `i`, start `j`. -/
def rangeArg (cur : Handle) (buf : BitVec 64) (vs : List (BitVec 32)) (j i : Nat) : RangeA :=
  ⟨cur, buf + BitVec.ofNat 64 (4 * i), (vs.drop j).take (i - j), 0⟩

theorem rangeArg_len {cur : Handle} {buf : BitVec 64} {vs : List (BitVec 32)} {j i : Nat} (hji : j ≤ i)
    (hi : i ≤ vs.length) : (rangeArg cur buf vs j i).cs.length = i - j := by
  simp [rangeArg]; omega

/-- The address of the range's first cell. -/
theorem rangeArg_base {cur : Handle} {buf : BitVec 64} {vs : List (BitVec 32)} {j i : Nat} (hji : j ≤ i)
    (hi : i ≤ vs.length) (hno : buf.toNat + 4 * vs.length < 2 ^ 64) :
    (rangeArg cur buf vs j i).top - BitVec.ofNat 64 (4 * (rangeArg cur buf vs j i).cs.length) =
      buf + BitVec.ofNat 64 (4 * j) := by
  rw [rangeArg_len hji hi]
  show buf + BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * (i - j)) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The cells of the call's range, in the buffer. -/
theorem buf_split_at {cur : Handle} {buf : BitVec 64} {vs : List (BitVec 32)} {j i : Nat} (hji : j ≤ i)
    (hi : i ≤ vs.length) (hno : buf.toNat + 4 * vs.length < 2 ^ 64) :
    BufCells buf vs = BufCells buf (vs.take j) ∗ ((rangeArg cur buf vs j i).xcells ∗
      BufCells (buf + BitVec.ofNat 64 (4 * i)) (vs.drop i)) := by
  unfold RangeA.xcells
  rw [rangeArg_base hji hi hno]
  exact buf_split3 buf vs hji hi

/-- A live handle of the buffer is live in every extension of the store. -/
theorem buf_live {st st' : Store} {buf : BitVec 64} {vs : List (BitVec 32)} (hb : BufOK LiveE st buf vs)
    (hx : st.Ext st') : ∀ h ∈ hs vs, LiveE st' h := by
  intro h hh
  simp only [hs, List.mem_map] at hh
  obtain ⟨v, hv, rfl⟩ := hh
  exact (hb.2.2.2 v hv).ext hx

/-- **The call's register facts**: the argument registers, the range below `top`, every
handle decodes (it is live, and the store is well formed). -/
theorem range_facts {σ : RState} {st0 : Store} {buf : BitVec 64} {vs : List (BitVec 32)} {cur j i : Nat}
    {t : MachineData} (hwf : σ.store.WF) (hb : BufOK LiveE st0 buf vs) (hx : st0.Ext σ.store)
    (hcur : LiveE σ.store cur) (hji : j ≤ i) (hi : i ≤ vs.length)
    (hdi : t.regs.rdi.toBitVec.toNat = cur) (hsi : t.regs.rsi.toBitVec = buf + BitVec.ofNat 64 (4 * i))
    (hdx : t.regs.rdx.toBitVec.toNat = i - j) (hcx : t.regs.rcx.toBitVec.toNat = 0) :
    RangeA.regs σ (rangeArg cur buf vs j i) t := by
  obtain ⟨-, hno, -, hlv⟩ := hb
  have hlen := rangeArg_len (cur := cur) (buf := buf) hji hi
  refine ⟨hdi, hsi, by rw [hlen]; exact hdx, hcx, ?_, Mdl.decodeE_isSome_of_live hwf hcur, ?_⟩
  · rw [hlen]; show 4 * (i - j) ≤ (buf + BitVec.ofNat 64 (4 * i)).toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro v hv
    simp only [rangeArg] at hv
    exact Mdl.decodeE_isSome_of_live hwf ((hlv v (List.mem_of_mem_drop (List.mem_of_mem_take hv))).ext hx)

/-- The call's access fact: the range inside the buffer. -/
theorem range_acc [XHost] {buf : BitVec 64} {vs : List (BitVec 32)} {cur j i : Nat} (hji : j ≤ i)
    (hi : i ≤ vs.length) (hno : buf.toNat + 4 * vs.length < 2 ^ 64) (ha : BufAcc buf vs) :
    (rangeArg cur buf vs j i).xacc := by
  unfold RangeA.xacc
  rw [rangeArg_base hji hi hno, rangeArg_len hji hi]
  exact RdOK.sub ha (4 * j) (4 * (i - j)) (by omega)

/-- The body of a live `forallE` node is a live expression node, and both children lie below the node. -/
theorem forall_kids {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨et, eb, -, hb, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨ty', b', hv', hty, hbb, -, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hE
  rw [hv] at hv'
  cases hv'
  refine ⟨hty, hbb, ?_⟩
  have hd : (st.decodeE b).isSome := by rw [hb]; rfl
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? b with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

theorem tag_eq7 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 7#32) : ∃ ty b, e = .forallE ty b := by
  cases e <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag_ne7 {e : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e e)) == 7#32) = false) :
    ∀ ty b, e ≠ .forallE ty b := by
  intro ty b he; subst he; simp only [tagOf] at h; exact absurd h (by decide)

theorem tag_eq1 {e : NodeE} (h : BitVec.ofNat 32 (tagOf (.e e)) = 1#32) : ∃ i, e = .bvar i := by
  cases e <;> simp only [tagOf] at h <;> first | exact ⟨_, rfl⟩ | exact absurd h (by decide)

theorem tag_ne1 {e : NodeE} (h : (BitVec.ofNat 32 (tagOf (.e e)) == 1#32) = false) : ∀ i, e ≠ .bvar i := by
  intro i he; subst he; simp only [tagOf] at h; exact absurd h (by decide)

theorem bv_ne {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro he
  have : a = b := BitVec.eq_of_toNat_eq he
  subst this
  simp at h

/-- `leaq (%rbx,%r12,4)`: the range's top. -/
theorem top_eq {bx r12 buf : BitVec 64} {i : Nat} (hbx : bx = buf) (h12 : r12.toNat = i) (hi : i < 2 ^ 32) :
    bx + r12 * 4#64 = buf + BitVec.ofNat 64 (4 * i) := by
  rw [hbx]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h12]
  omega

/-- `movq %r12, %rdx; subq %r13, %rdx`: the range's length. -/
theorem len_eq {r12 r13 : BitVec 64} {i j : Nat} (h12 : r12.toNat = i) (h13 : r13.toNat = j) (hji : j ≤ i) :
    (r12 - r13).toNat = i - j := by
  rw [BitVec.toNat_sub, h12, h13]
  have := r12.isLt
  omega

variable (V : KView) [XHost]

/-! ## The cut table -/

end ConLecheX86.Prove.F7.IotaB.PiRes
