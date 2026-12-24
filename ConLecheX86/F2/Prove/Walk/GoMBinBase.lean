import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoEBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MkApp2Kids

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

/-- The children of a binder node in the image: units h+1 (the type) and h+2 (the body), inside the image. -/
theorem rbin_units {us : List (BitVec 32)} {h : Nat} {lam : Bool} {ty b : Nat}
    (hf : FieldsOK2 us h (.e (binNode lam ty b))) (hu : h + (Node.e (binNode lam ty b)).units ≤ us.length) :
    us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧ h + 3 ≤ us.length := by
  cases lam
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩
  · exact ⟨hf.1, hf.2, by simpa [binNode, Node.units, Node.small] using hu⟩

/-- The tag byte of a unit through the zero-extension. -/
theorem rbin_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by lia : u.toNat < 2 ^ 64)]

/-- A decodable handle whose header's tag byte is 1 (`cmpb $1, 0(%r15,%c,4)` equal) is a bound variable. -/
theorem rbin_bv_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} {E : Expr}
    (hd : st.decodeE c = some E) (h : BitVec.setWidth 8 (img.us.getD c 0#32) = 1#8) :
    ∃ i, st.viewE? c = some (.bvar i) := by
  obtain ⟨v, hv, ht, -, -⟩ := node_at hok hd
  have h' : (BitVec.setWidth 64 (img.us.getD c 0#32)).setWidth 8 = BitVec.ofNat 8 1 := by
    rw [rbin_sw8]; exact h
  obtain ⟨i, rfl⟩ := view_tag1 (tag_of_eq (by lia) ht h')
  exact ⟨i, hv⟩

/-- The argument handle at a position of the argument words. -/
theorem rbin_args_get {V : Tables2} (x : GoMArgs V) {i : Nat} (hi : i < x.vs.length) :
    x.args[i]? = some (x.vs.getD i 0#32).toNat := by
  simp [ConLecheX86.F2.Prove.Walk.GoArgs.args, List.getD_eq_getElem?_getD, hi]

/-- An argument handle decodes. -/
theorem rbin_arg_dec {st : Store} {args : Array Handle} {As : Array Expr} (ha : ArgsDec st args As) {j w : Nat}
    (hj : args[j]? = some w) : ∃ E, st.decodeE w = some E := by
  obtain ⟨hs, hd⟩ := ha
  have hj' : j < args.size := by
    rcases Nat.lt_or_ge j args.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  rw [Array.getElem?_eq_getElem hj'] at hj
  have e := Option.some.inj hj
  exact ⟨_, e ▸ hd j hj' (hs ▸ hj')⟩

/-- `c(%r15,%r,4)` with `c = 4 i`, read as unit `r + i` of the arena. -/
theorem rbin_rd32 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat + i < us.length) (hc : c = 4 * i) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + BitVec.ofNat 64 c) .W32 (us.getD (r.toNat + i) 0#32) :=
  MemRd.of_words32_ix (c := c) rfl (IxForm.intro B r 4 c) (by lia) (by lia) h hi

/-- `c(%r15,%r,4)` with `c = 4 i`, read as the 64-bit word of units `r + i` and `r + i + 1`. -/
theorem rbin_rd64 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat + i + 1 < us.length) (hc : c = 4 * i) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + BitVec.ofNat 64 c) .W64 (u64At us (r.toNat + i)) :=
  MemRd.of_words32_ix_u64U (c := c) rfl (IxForm.intro B r 4 c) (by lia) (by lia) h hi

/-- `2(%r15,%r,4)`, a 16-bit read: the upper half of unit `r` (the range word of the node there). -/
theorem rbin_rd16 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + 2#64) .W16
      (BitVec.setWidth 16 (us.getD r.toNat 0#32 >>> 16)) :=
  MemRd.of_words32_ix_atU (c := 2) (o := 2) (w := .W16) rfl (IxForm.intro B r 4 2) rfl rfl h (by decide) hi

/-- `0(%r15,%r,4)`, an 8-bit read: the tag byte of unit `r`. -/
theorem rbin_rd8 {P F : SepProp} {B r : BitVec 64} {us : List (BitVec 32)}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length) :
    X86WP.MemRd (SepProp.Satisfies P) (B + r * 4#64 + 0#64) .W8 (BitVec.setWidth 8 (us.getD r.toNat 0#32)) :=
  MemRd.of_words32_ix_lowU (c := 0) (w := .W8) rfl (IxForm.intro B r 4 0) rfl rfl h (by decide) hi

/-- The displacement -4 of an address, as the subtraction of 4. -/
theorem rbin_m4 (a : BitVec 64) : a + 18446744073709551612#64 = a - 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- `-4(%r8,%rcx,4)` with `r8` the end `A` of the `n` argument cells and `rcx = -j`: cell `n - 1 - j`. -/
theorem rbin_argoff {A b : BitVec 64} {n j : Nat} (hb : b.toNat = j) (hj : j < n) (hA : 4 * n ≤ A.toNat) :
    (A + -b * 4#64 - 4#64 - (A - BitVec.ofNat 64 (4 * n))).toNat = 4 * (n - 1 - j) := by
  have hAl := A.isLt
  have hbl := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat, hb]
  lia

/-- The read of argument cell `j` from the end. -/
theorem rbin_rdarg {P F : SepProp} {A b : BitVec 64} {vs : List (BitVec 32)} (j : Nat)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (A - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F) (hb : b.toNat = j)
    (hj : j < vs.length) (hA : 4 * vs.length ≤ A.toNat) :
    X86WP.MemRd (SepProp.Satisfies P) (A + -b * 4#64 + 18446744073709551612#64) .W32
      (vs.getD (vs.length - 1 - j) 0#32) := by
  rw [rbin_m4]
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in h (rbin_argoff hb hj hA) (by lia) (by lia)
  rwa [show 4 * (vs.length - 1 - j) / 4 = vs.length - 1 - j by lia] at this

variable [XHost]

/-- The access check of a read of `n` bytes at `c(%r15,%r,4)`, inside the arena up to unit `r + i`. -/
theorem rbin_acc {B r : BitVec 64} {N : Nat} (c i n : Nat) (h : RdOK B (4 * N)) (hi : r.toNat + i < N)
    (hc : c + n ≤ 4 * i + 4) : RdOK (B + r * 4#64 + BitVec.ofNat 64 c) n :=
  RdOK.within h (by
    have := B.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia)

/-- The access check of `rbin_rdarg`. -/
theorem rbin_accarg {A b : BitVec 64} {n : Nat} (j : Nat) (h : RdOK (A - BitVec.ofNat 64 (4 * n)) (4 * n))
    (hb : b.toNat = j) (hj : j < n) (hA : 4 * n ≤ A.toNat) :
    RdOK (A + -b * 4#64 + 18446744073709551612#64) 4 := by
  rw [rbin_m4]
  exact RdOK.within h (by rw [rbin_argoff hb hj hA]; lia)

/-- `kid_argsB` with the cell's word `cw` named: `cw` is `kd48 k` of the callee's depth. -/
theorem kid_argsBe {V : Tables2} {dm dd dd' : Nat} {x : GoMArgs V} {t t' : MachineData} {S : BitVec 64}
    {c : St V} {E : Expr} {cw : BitVec 64} (hx : (goMC V dm true dd).args x t) (hc : StOK x S c)
    (hlp : x.q.on = true → E.hasLevelParam = false)
    (hcw : kd48 x.k t'.regs.rbp.toBitVec.toNat = cw)
    (hdi : t'.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : c.st.decodeE t'.regs.rdi.toBitVec.toNat = some E)
    (hsi : t'.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut c.st t'.regs.rdi.toBitVec.toNat t'.regs.rbp.toBitVec.toNat = false)
    (hrsp : x.lim.toNat ≤ t'.regs.rsp.toBitVec.toNat → t'.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (h13 : t'.regs.r13 = t.regs.r13 := by kd_r13) :
    (goMC V dm true dd').args (kidArgsW x c E cw) t' := by
  subst hcw
  exact kid_argsB hx hc hlp hdi hdec hsi hcut hrsp h13

/-- The block `inst_rev_go_m__bin_e` (the body of a binder at the saturated depth) in the function. -/
theorem rbin_at_e {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.code_inst_rev_go_m k) :
    ∃ k', XInfixAt ConLecheX86.F2.Prove.Walk.GoCode.g34 k' :=
  ⟨_, infix_append_right (infix_append_left hk)⟩

end ConLecheX86.F2.Prove.Walk.GoM
