import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.M3a.RedLink
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.UnfoldDefC
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F5.MkAppNKUnfold
import ConLecheX86.Hand.Prove.F7.InlineKnotMk
import ConLecheX86.Hand.Prove.F7.U79.CodeU
import ConLecheX86.Hand.Prove.F7.InlineKnotMkN
import ConLecheX86.Hand.Prove.F5.InlineLoopsN

open Kraken.X64

namespace ConLecheX86.Hand.Prove.F7.U79.Unfold
open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.U79

/-- The block `unfold_def__cv_k` (after `callq const_val_at` or the hit of its cached value), without its label. -/
def b0t455 : Program := ⸨prog|
    testq %r12, %r12
    je unfold_def__ret
    movl %eax, %ebp
    leaq (,%r12,4), %rcx
    andq $-16, %rcx
    movq %rsp, %r8
    subq 56(%r14), %r8
    jb cl_exhausted
    addq %rcx, %r8
    jae cl_exhausted⸩

/-- The code after the fill loop in the block `unfold_def__wm2f0l`. -/
def restF : Program := ⸨prog|
  movl %ebp, %eax
  movq %r12, %rbx⸩

/-- The code after the mk loop in the block `unfold_def__mk`. -/
def restM : Program := ⸨prog|
  movq %r13, %rsp
  jmp unfold_def__ret⸩

theorem d4_eq : UnfoldD.d4 = ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_def__wm2f0l" ++ restF := rfl
theorem d5_eq : UnfoldD.d5 = ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkN13 "unfold_def__mk" ++ restM := rfl

theorem hbF [XHost] {k : Nat} (hk : XInfixAt UnfoldD.code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_def__wm2f0l" ++ restF)
      (k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length +
        UnfoldD.d3.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left ((show XInfixAt (UnfoldD.d0 ++ UnfoldD.d1 ++ UnfoldD.d2 ++
      UnfoldD.d2k ++ UnfoldD.d2c ++ UnfoldD.d3 ++ UnfoldD.d4 ++ UnfoldD.d5 ++ UnfoldD.d6 ++ UnfoldD.d7 ++ UnfoldD.d8 ++
      UnfoldD.d9) k from hk)))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  rw [← d4_eq]; exact h

theorem heF (k : Nat) :
    k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length + UnfoldD.d3.length +
        (ConLecheX86.Hand.Prove.F5.InlineLoops.fillBlk "unfold_def__wm2f0l").length + restF.length =
      k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length + UnfoldD.d3.length + UnfoldD.d4.length := by
  rw [d4_eq, List.length_append]; omega

theorem hbM [XHost] {k : Nat} (hk : XInfixAt UnfoldD.code k) :
    XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkN13 "unfold_def__mk" ++ restM)
      (k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length +
        UnfoldD.d3.length + UnfoldD.d4.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left ((show XInfixAt (UnfoldD.d0 ++ UnfoldD.d1 ++ UnfoldD.d2 ++ UnfoldD.d2k ++ UnfoldD.d2c ++
      UnfoldD.d3 ++ UnfoldD.d4 ++ UnfoldD.d5 ++ UnfoldD.d6 ++ UnfoldD.d7 ++ UnfoldD.d8 ++ UnfoldD.d9) k from hk))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  rw [← d5_eq]; exact h

theorem heM (k : Nat) :
    k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length + UnfoldD.d3.length + UnfoldD.d4.length +
        (ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkN13 "unfold_def__mk").length + restM.length =
      k + UnfoldD.d0.length + UnfoldD.d1.length + UnfoldD.d2.length + UnfoldD.d2k.length + UnfoldD.d2c.length + UnfoldD.d3.length + UnfoldD.d4.length +
        UnfoldD.d5.length := by
  rw [d5_eq, List.length_append]; omega

end ConLecheX86.Hand.Prove.F7.U79.Unfold

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.UnfoldDef
open_if_ns ConLecheX86.Prove

private theorem end_any_t {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- `andq $-16` on a number below `2^64`: rounded down to a multiple of 16. -/
private theorem land16_t {m : Nat} (hm : m < 2 ^ 64) : m &&& 18446744073709551600 = m / 16 * 16 := by
  have hc : (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 := by decide
  have hr : m / 16 * 16 = (m >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hc, hr]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ j
  · have e : 4 + (j - 4) = j := by omega
    rw [e]
    by_cases h64 : j < 64
    · simp [h4, show j - 4 < 60 by omega]
    · have : m.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h4]

/-- The room test not taken: `rsp - S_STACK_LIMIT` does not borrow and is at least the buffer. -/
private theorem room_t {r0 lim : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) (h1 : r0.ult lim = false)
    (h2 : (r0 - lim).ult (BitVec.ofNat 64 c) = false) : lim.toNat + c ≤ r0.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at h2
  have := r0.isLt; have := lim.isLt
  omega

private theorem mr_cons_t (a b : BitVec 64) (i n : Nat) (hab : b.toNat = a.toNat + i) (hn : i ≤ n)
    (htop : a.toNat + n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b (n - i) := by
  have := memRegion_split a i (n - i) (by omega)
  rw [show i + (n - i) = n by omega] at this
  rw [this]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sp8_eq (r : BitVec 64) (c : Nat) (h : 48 + c ≤ r.toNat) :
    r - 40#64 - BitVec.ofNat 64 c - 8#64 = r - BitVec.ofNat 64 (48 + c) := by
  have := r.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem wr_in [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat) : WrOK a n :=
  h.2.2.within (by have := a.isLt; have := lo.isLt; simp only [BitVec.toNat_sub]; omega)

private theorem live_of_dec_t {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    LiveE st h := by
  have hd' : (st.decodeE h).isSome := by rw [hd]; rfl
  rw [Store.decodeE.eq_def] at hd'
  show (st.viewE? h).isSome
  cases hv : st.viewE? h with
  | none => rw [hv] at hd'; simp at hd'
  | some _ => rfl

/-- The arguments `spine_fill` writes are live. -/
private theorem args_live_t {st : Store} (hwf : st.WF) {e : Handle} {args : List Handle} (hl : LiveE st e)
    (ha : Red.appArgsAccS st e [] = some args) : ∀ a ∈ args, LiveE st a := by
  obtain ⟨vv, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨hs, hhs, hd⟩ := ConLecheX86.Link.appArgsAccS_decode hE ha
  rw [List.append_nil] at hhs
  subst hhs
  intro a hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
  obtain ⟨hlen, hel⟩ := ConLecheX86.Link.decEs_getElem hd
  exact live_of_dec_t (hel i hi (hlen ▸ hi))

/-- The frame's cells read back after the buffer is given back: the offsets are zero. -/
private theorem off0 (r : BitVec 64) (c d : Nat) (h : c + d = 40) :
    r - 40#64 + BitVec.ofNat 64 c - (r - BitVec.ofNat 64 d) = 0#64 := by
  have := r.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem off40 (r : BitVec 64) : r - 40#64 + 40#64 - r = 0#64 := by
  rw [BitVec.sub_add_cancel, BitVec.sub_self]

section KAtBuf
variable [XHost]

/-- The buffer carved below `r0`: `cN` bytes, of which the top `4 k` are the argument cells (at `r0 - 4 k`). -/
private theorem kat_openN {β : Type} (V : KView) (y : KArgs V β) (xi : KImg V) (φ : Nat) (xc F : SepProp)
    {r0 : BitVec 64} {cN k : Nat} (h4 : 4 * k ≤ cN) (hc : y.lo.toNat + cN ≤ r0.toNat) :
    KAt V y xi φ xc r0 F ⊢ memRegion (r0 - BitVec.ofNat 64 (4 * k)) (4 * k) ∗
      KAt V y xi φ xc (r0 - BitVec.ofNat 64 cN)
        (memRegion (r0 - BitVec.ofNat 64 cN) (cN - 4 * k) ∗ F) := by
  have hr := r0.isLt
  have e3 := sub_toNat r0 cN (by omega)
  have e4 := sub_toNat r0 (4 * k) (by omega)
  simp only [KAt]
  rw [memRegion_split_below (lo := y.lo) (r := r0) (n := cN) hc,
    mr_cons_t (r0 - BitVec.ofNat 64 cN) (r0 - BitVec.ofNat 64 (4 * k)) (cN - 4 * k) cN
      (by rw [e3, e4]; omega) (by omega) (by omega), e3,
    show cN - (cN - 4 * k) = 4 * k by omega]
  xent

/-- The buffer given back: the argument cells and the gap below them are the stack area again. -/
private theorem kat_closeN {β : Type} (V : KView) (y : KArgs V β) (xi : KImg V) (φ : Nat) (xc F : SepProp)
    {r0 : BitVec 64} {cN k : Nat} {ws : List (BitVec 32)} (hlen : ws.length = k) (h4 : 4 * k ≤ cN)
    (hc : y.lo.toNat + cN ≤ r0.toNat) :
    KAt V y xi φ xc (r0 - BitVec.ofNat 64 cN)
        (ConLecheX86.Prove.Store.pointsToWords32 (r0 - BitVec.ofNat 64 (4 * k)) ws ∗
          (memRegion (r0 - BitVec.ofNat 64 cN) (cN - 4 * k) ∗ F)) ⊢
      KAt V y xi φ xc r0 F := by
  have hr := r0.isLt
  have e3 := sub_toNat r0 cN (by omega)
  have e4 := sub_toNat r0 (4 * k) (by omega)
  have hw : ConLecheX86.Prove.Store.pointsToWords32 (r0 - BitVec.ofNat 64 (4 * k)) ws ⊢
      memRegion (r0 - BitVec.ofNat 64 (4 * k)) (4 * k) := by
    have := words32_region (r0 - BitVec.ofNat 64 (4 * k)) ws (by omega)
    rw [hlen] at this; exact this
  simp only [KAt]
  rw [memRegion_split_below (lo := y.lo) (r := r0) (n := cN) hc,
    mr_cons_t (r0 - BitVec.ofNat 64 cN) (r0 - BitVec.ofNat 64 (4 * k)) (cN - 4 * k) cN
      (by rw [e3, e4]; omega) (by omega) (by omega), e3,
    show cN - (cN - 4 * k) = 4 * k by omega]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left hw))))) ?_
  xent

end KAtBuf

/-- The count negated: `0 - k` is zero only for `k = 0`. -/
private theorem negk_eq0 {kk : Nat} (hk : kk < 2 ^ 64) (h : 0#64 - BitVec.ofNat 64 kk = 0#64) : kk = 0 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  omega

/-- The buffer size the text computes from the negated count: `leaq (,%r12,4), %rcx; andq $-16, %rcx` is
`-need`, `need = (4 k + 15) / 16 * 16`. -/
private theorem maskN (x : BitVec 64) {k : Nat} (hx : x = 0#64 - BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    (x * 4#64 &&& 18446744073709551600#64) = 0#64 - BitVec.ofNat 64 ((4 * k + 15) / 16 * 16) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    rw [show (18446744073709551600#64).toNat = 18446744073709551600 from rfl]
    simp
  have : ((0#64 - BitVec.ofNat 64 k) * 4#64).toNat = 2 ^ 64 - 4 * k := by
    simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [this, show (18446744073709551600#64).toNat = 18446744073709551600 from rfl, land16_t (by omega)]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The negated count, negated again (`negq`): the count. -/
private theorem negneg {r : BitVec 64} {k : Nat} (hr : r = 0#64 - BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    (-r).toNat = k := by
  subst hr
  simp only [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem sub_neg_eq (a : BitVec 64) (c : Nat) : a + (0#64 - BitVec.ofNat 64 c) = a - BitVec.ofNat 64 c := by
  rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]

private theorem negc_add (a : BitVec 64) (c : Nat) : (0#64 - BitVec.ofNat 64 c) + a = a - BitVec.ofNat 64 c := by
  rw [BitVec.add_comm, sub_neg_eq]

private theorem idx_neg (a : BitVec 64) (k : Nat) :
    a + (0#64 - BitVec.ofNat 64 k) * 4#64 = a - BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

variable [XHost] (W : KView)

set_option maxHeartbeats 8000000 in
/-- **The tail of `unfold_def`** after `const_val_at` returned `v` (state `u`), the spine's count `kk` negated in
`r12`; for any cut table (the target's measure is `0`). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.U79.Unfold.tail79 {k : Nat}
    (hk : XInfixAt ConLecheX86.Hand.Prove.F7.U79.UnfoldD.code k) (nd nu : Nat) (hnd : nd ≤ 65536) (hnu : 128 ≤ nu)
    (hV : TablesKeep2 (ConLecheX86.F2.Prove.F7.KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t s : MachineData)
    {ι : Type} {C : Cuts ι}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hlive : LiveE x.σ.store x.a) (hφt : x.φ ≤ fuelTop) (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat)
    (hneed' : x.lo.toNat + nu ≤ s.regs.rsp.toBitVec.toNat) (harea : StackArea x.lo s.regs.rsp.toBitVec)
    (hacc0 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x)
    {kk hd nm us : Nat} {cv : CValH} {av : Handle} {bv : ConLeche.ReducibilityHint}
    (hnum : Red.numArgsS x.σ.store x.a 0 = some kk)
    (hfn : Red.appFnS x.σ.store x.a = some hd) (hvhd : x.σ.store.viewE? hd = some (.const nm us))
    (hfv : x.fe.findV x.σ.store nm = some (.defnInfo cv av bv))
    (hl : x.σ.store.lsLen? us = some cv.lps.length)
    {φ2 : Nat} (hφ2 : φ2 ≤ x.φ)
    {v : Handle} {σ1 : RState} {x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φ1 : Nat}
    (hres1 : constValAtFH x.fe (constValMissHF2 x.fe) hd x.σ = .ok (v, σ1))
    (hlv : LiveE σ1.store v) (hrep1 : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x1 σ1)
    (hgeom1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1) (hext1 : x.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ φ2) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img)
    (u : MachineData) (hu_rsp : u.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64)
    (hu_r12 : u.regs.r12.toBitVec = 0#64 - BitVec.ofNat 64 kk) (hu_rbx : u.regs.rbx.toBitVec.toNat = x.a)
    (hu_rax : u.regs.rax.toBitVec.toNat = v)
    (hu_r14 : u.regs.r14.toBitVec = x.S) (hu_r15 : u.regs.r15.toBitVec = x.B) (hu_df : u.df = false)
    (hu_kept : Kept t u) :
    wpS ConLecheX86.Hand.Prove.F7.U79.Unfold.b0t455
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d0 +
          List.length ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d1 + List.length ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2 +
          List.length ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2k + List.length ConLecheX86.Hand.Prove.F7.U79.UnfoldD.d2c)) s'
        (C.Tgt ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t) 0))
      (fun a s' => Runs a s' (C.Tgt ((ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Outcome 0 x R ra t) 0))
      u
      (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) (re x x.x x.σ φ2 (⟨hd⟩ : ConLecheX86.Prove.F5c.CK)) x1 φ1 emp
        (s.regs.rsp.toBitVec - 40#64)
        (Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
          s.regs.rbx.toBitVec R))) := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, ⟨rspb⟩, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩ := u
  simp only at hu_rsp hu_r14 hu_r15 hu_df hu_r12 hu_rbx hu_rax
  have e14 : r14 = s.regs.r14 := UInt64.toBitVec_inj.mp (hu_r14.trans h14.symm)
  have e15 : r15 = s.regs.r15 := UInt64.toBitVec_inj.mp (hu_r15.trans h15.symm)
  subst hu_rsp hu_df e14 e15
  have hacc := hacc0
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  rw [← h14] at hS
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfrR, hfrW⟩ := harea.guard h40
  have hkk : kk ≤ x.a := numArgs_le x.a hnum
  have hnum1 : Red.numArgsS σ1.store x.a 0 = some kk := numArgsS_ext hext1 x.a hnum
  have hlive1 : LiveE σ1.store x.a := LiveE.ext hext1 hlive
  have ha32 : x.a < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlive1
  have hk32 : kk < 2 ^ 32 := Nat.lt_of_le_of_lt hkk ha32
  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re, Fr]
  rw [← h14, ← h15]
  xrun hk stops ["unfold_def__wm2f0l"]
  all_goals first
    | (xend
       exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 rfl hu_kept
         (end_any_t hm (by xent)))
    | skip
  ·
    have h0 : kk = 0 := by
      have e : r12.toBitVec = 0#64 := by assumption
      exact negk_eq0 (by omega) (hu_r12.symm.trans e)
    subst h0
    xend
    refine ret_out W (some v) σ1 x1 φ1 hsp h40 rfl rfl ?_ ?_ ?_ hm ?_
    · exact hsaved
    · exact hu_kept
    · exact ⟨ud_ok hfn hvhd hfv hl hres1 (args_zero hnum1) (mkAppN_nil v σ1), ⟨hu_rax, hlv⟩, hrep1, hgeom1,
        hext1, Nat.le_trans hφ1 hφ2, hext1_pk⟩
    · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xent
  ·
    have hb1 : (s.regs.rsp.toBitVec - 40#64).ult x.lim = false := by assumption
    have hne : (r12.toBitVec == 0#64) = false := by assumption
    have hb3 : decide (18446744073709551616 ≤
        BitVec.toNat (r12.toBitVec * 4#64 &&& 18446744073709551600#64) +
          BitVec.toNat (s.regs.rsp.toBitVec - 40#64 - x.lim)) = true := by assumption
    have hk1 : 1 ≤ kk := by
      rcases Nat.eq_zero_or_pos kk with h0 | h0
      · subst h0
        rw [hu_r12] at hne
        exact absurd hne (by decide)
      · exact h0
    have hlv1 : LiveE σ1.store x.a := hlive1
    have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv
    rw [maskN r12.toBitVec hu_r12 hk32] at hb3 ⊢
    have hc1 : 4 * kk ≤ (4 * kk + 15) / 16 * 16 := by omega
    have hc2 : (4 * kk + 15) / 16 * 16 ≤ 4 * kk + 15 := by omega
    have hc3 : (4 * kk + 15) / 16 * 16 % 16 = 0 := by omega
    have hc0 : 0 < (4 * kk + 15) / 16 * 16 := by omega
    generalize hcN : (4 * kk + 15) / 16 * 16 = cN at hb3 hc1 hc2 hc3 hc0 ⊢
    have hroom : x.lim.toNat + cN ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by
      have h1 := hb1
      have h3 := hb3
      have hcl : cN < 2 ^ 64 := by omega
      generalize s.regs.rsp.toBitVec - 40#64 = X at h1 h3 ⊢
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1
      simp only [decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at h3
      have := X.isLt; have := x.lim.isLt
      omega
    simp only [negc_add]
    have hr40 := sub40_nat s.regs.rsp.toBitVec (by omega)
    have hlo' : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
    have hsp0 : x.lo.toNat + cN ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    have hspN := sub_toNat (s.regs.rsp.toBitVec - 40#64) cN (by omega)
    have hsp4 := sub_toNat (s.regs.rsp.toBitVec - 40#64) (4 * kk) (by omega)
    have hrspl := s.regs.rsp.toBitVec.isLt
    have hacc1 : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 := hacc0.of_geom hgeom1
    have hareaS : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN - 8#64) := by
      rw [sp8_eq _ _ (by omega)]; exact harea.below (by omega)
    have halS : (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN).toNat % 16 = 0 := by omega
    have hwr : WrOK (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (4 * kk)) (4 * kk) :=
      wr_in harea (by omega) (by omega)
    have hlo8 : x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN).toNat := by omega
    have hxc : ∀ (P Q : SepProp) (bf : BitVec 64) (xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)),
        KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xi φ1 emp bf (P ∗ Q) ⊢
          KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x xi φ1 P bf Q := by
      intro P Q bf xi
      simp only [KAt]
      xent
    refine ConLecheX86.Hand.Prove.F7.InlineKnot.fill_exit_knotR (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (ConLecheX86.Hand.Prove.F7.U79.Unfold.hbF hk) (ConLecheX86.Hand.Prove.F7.U79.Unfold.heF k)
      x x1 σ1 φ1 emp
      (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN) (cN - 4 * kk) ∗
        Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
          s.regs.rbx.toBitVec R)
      (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN) x.a
      (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (4 * kk)) kk
      ?_ h15 (zext32 hu_rbx ha32) ?_ ?_ hk1 hnum1 (by omega) hwr hrep1 hacc1 ?_
    · intro m hm
      refine SepProp.Satisfies.mono ?_ hm
      refine SepProp.entails_trans ?_ (SepProp.entails_trans
        (kat_openN (ConLecheX86.F2.Prove.F7.KView.withEnv W) x x1 φ1 emp
          (Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
            s.regs.rbx.toBitVec R) hc1 hsp0) ?_)
      · simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, Fr]
        rw [← h14, ← h15]
        xent
      · simp only [KAt]
        xent
    · dsimp only
      rw [hu_r12, idx_neg]
    · dsimp only
      exact negneg hu_r12 (by omega)
    intro s4 args hargs hlen
    have hlargs : ∀ a ∈ args, LiveE σ1.store a := args_live_t hrep1.1.wf hlive1 hargs
    have hlt : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 (hlargs a ha)
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoops.fillOut]
    xrun hk stops ["unfold_def__mk"]
    refine ConLecheX86.Hand.Prove.F7.InlineKnotN.mk_exit_knotN13 (ConLecheX86.F2.Prove.F7.KView.withEnv W) hV
      (ConLecheX86.Hand.Prove.F7.U79.Unfold.hbM hk) (ConLecheX86.Hand.Prove.F7.U79.Unfold.heM k) nd (by omega) hmk
      x x1 σ1 φ1
      (memRegion (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 cN) (cN - 4 * kk) ∗
        Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
          s.regs.rbx.toBitVec R)
      v 0 kk (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (4 * kk)) (args.map (BitVec.ofNat 32))
      ?hmem h14 h15 halS rfl ?hrbx ?hr13 hk1 (by simp [hlen]) ?hwb ?hrax hlv ?hcells hrep1 hacc1 ?hra hlo8 hareaS
      ?hret ?hgu
    case hmem =>
      intro m hm
      exact SepProp.Satisfies.mono (hxc _ _ _ _) hm
    case hrbx =>
      first
        | exact hu_r12
        | (dsimp only; exact hu_r12)
        | simpa using hu_r12
    case hr13 =>
      show (s.regs.rsp.toBitVec - 40#64).toNat =
        (s.regs.rsp.toBitVec - 40#64 - BitVec.ofNat 64 (4 * kk)).toNat + 4 * (0 + kk)
      rw [hsp4]
      omega
    case hwb =>
      simp only [List.length_map, hlen]
      omega
    case hrax =>
      first
        | exact zext32 hu_rax hv32
        | exact zz32 hu_rax hv32
    case hcells =>
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt a ha)]
      exact hlargs a ha
    case hra =>
      simp only [List.length_map, hlen]
      exact RdOK.of_wr hwr
    case hgu =>
      intro st hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg
        hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hu_kept
        (ConLecheX86.Hand.Prove.F7.InlineKnot.any_drop hm' (by simp only [Fr]; xent))))
    case hret =>
      intro s6 r st' img' hK hbx6 hW hr hlr hkrep2 hgeom2 hext2 hpads2
      have hcells : (((args.map (BitVec.ofNat 32)).drop 0).take kk).map BitVec.toNat = args := by
        rw [List.drop_zero, List.take_of_length_le (by simp [hlen]),
          ConLecheX86.F2.Prove.F5.MkAppNK.map_ofNat_toNat hlt]
      rw [hcells] at hW
      have hmk2 := ConLecheX86.F2.Prove.F5.MkAppNK.mkAppN_of_W args (σ := σ1) hW
      refine wpS_conseq (M' := SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) x
          (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 img') φ1 emp
          (s.regs.rsp.toBitVec - 40#64)
          (Fr s.regs.rsp.toBitVec ra.toBitVec s.regs.r13.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
            s.regs.rbx.toBitVec R)))
        (fun m hm => SepProp.Satisfies.mono ?_ hm) ?_
      · refine SepProp.entails_trans ?_ (kat_closeN (ConLecheX86.F2.Prove.F7.KView.withEnv W) x _ φ1 emp _
          (ws := args.map (BitVec.ofNat 32)) (by simp [hlen]) hc1 hsp0)
        simp only [KAt]
        xent
      simp only [ConLecheX86.Hand.Prove.F7.InlineKnot.mkOut, KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell,
        StoreCells2, Fr]
      rw [← h14, ← h15]
      xrun hk
      try simp only [off40 s.regs.rsp.toBitVec, off0 s.regs.rsp.toBitVec 32 8 rfl,
        off0 s.regs.rsp.toBitVec 24 16 rfl, off0 s.regs.rsp.toBitVec 16 24 rfl, off0 s.regs.rsp.toBitVec 8 32 rfl,
        BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, BitVec.ushiftRight_zero, Int64.ofBitVec_toBitVec]
      xend
      refine ret_out W (some r) { σ1 with store := st' }
        (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf (ConLecheX86.F2.Prove.F7.KView.withEnv W) x1 img') φ1 hsp h40 rfl
        rfl ?_ ?_ ?_ hm ?_
      · exact hsaved
      · exact hu_kept
      · exact ⟨ud_ok hfn hvhd hfv hl hres1 hargs hmk2, ⟨hr, hlr⟩, hkrep2, hgeom1.trans hgeom2, hext1.trans hext2,
          Nat.le_trans hφ1 hφ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hpads2)⟩
      · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14, ← h15]
        xent

end ConLecheX86.F2.Prove.F7.UnfoldDef
