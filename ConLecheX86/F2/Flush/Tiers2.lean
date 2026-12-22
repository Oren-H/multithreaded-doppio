import ConLecheX86.Prove.F0.LayoutSpec
import X86WP.Loop.Cuts
import X86WP.Loop.Tactic
import ConLecheX86Text.F2
import ConLecheX86Text.Version9

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.F2.Flush.Tiers

namespace R0CAP16

/-- `S_SMALL`: 1 iff `entry_layout` laid out the small map, 0 = the full map. -/
def S_SMALL : Nat := 2184

/-- `S_ARENA_END`: `A`, the arena's words in the chosen map; the arena is handles
`[0, A)`. -/
def S_ARENA_END : Nat := 2192

def C_PROMO_Z : Nat := 67108864

/-- `C_SCR_MARK_CAP`: the most scratch words before a flush mark (2^40; never the bound in
a real map, a test aid for a layout variant that makes every input flush). -/
def C_SCR_MARK_CAP : Nat := 1099511627776

/-- `S_ARENA_LIMIT_APP`: the arena limit less `NW_APP` = 3, the word the app makers compare the
arena top with. -/
def S_ARENA_LIMIT_APP : Nat := 88

end R0CAP16

/-! ## 2. The two values the step computes -/

/-- The first handle of the scratch tier: the arena top at the call plus the promotion zone
(`leaq 67108864(%rax), %rcx`). -/
def scrBase (P : Nat) : Nat := P + R0CAP16.C_PROMO_Z

/-- The flush mark: three quarters of the scratch tier `[scrBase P, A)`, capped by `C_SCR_MARK_CAP`
(`subq`/`shrq $2`/`subq`, then `cmpq`/`cmovaq`, then `addq %rcx, %r8`). -/
def scrMark (P A : Nat) : Nat :=
  scrBase P + min ((A - scrBase P) - (A - scrBase P) / 4) R0CAP16.C_SCR_MARK_CAP

/-! ## 3. The contract -/

/-- The ghost values of the call: the small-map flag, the arena top `P` and the arena's words `A` as the three
words it reads hold them, and the old values of the five other words it may write. -/
structure Args where
  /-- `[S + S_SMALL]` at the call. -/
  small : Nat
  /-- `[S + S_ARENA_TOP]` at the call: the first handle above everything the parse, the prelude and `bi_init`
  made. -/
  P : Nat
  /-- `[S + S_ARENA_END]`: the arena's words in the chosen map. -/
  A : Nat
  /-- The old values of the six words besides the arena top. -/
  old : Nat → BitVec 64

/-- The two words it reads and does not write. -/
def reads (S : BitVec 64) (x : Args) : SepProp :=
  ((S + BitVec.ofNat 64 R0CAP16.S_SMALL) ↦₆₄ nb x.small) ∗ ((S + BitVec.ofNat 64 R0CAP16.S_ARENA_END) ↦₆₄ nb x.A)

/-- The seven words it may write, with their values at the call. -/
def inWords (x : Args) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb x.P), (S_ARENA_LIMIT, x.old S_ARENA_LIMIT),
    (R0CAP16.S_ARENA_LIMIT_APP, x.old R0CAP16.S_ARENA_LIMIT_APP), (S_PROMO_TOP, x.old S_PROMO_TOP),
    (S_PROMO_LIMIT, x.old S_PROMO_LIMIT), (S_SCR_BASE, x.old S_SCR_BASE), (S_SCR_MARK, x.old S_SCR_MARK)]

/-- The same seven words at a return: unchanged in the full map, the new tiering in the small map. (The third
case, `A < scrBase P` in the small map, does not return: it is the contract's end.) -/
def outWords (x : Args) : List (Nat × BitVec 64) :=
  if x.small = 0 then inWords x
  else
    [(S_ARENA_TOP, nb (scrBase x.P)), (S_ARENA_LIMIT, nb x.A), (R0CAP16.S_ARENA_LIMIT_APP, nb (x.A - 3)),
      (S_PROMO_TOP, nb x.P),
      (S_PROMO_LIMIT, nb (scrBase x.P)), (S_SCR_BASE, nb (scrBase x.P)),
      (S_SCR_MARK, nb (scrMark x.P x.A))]

/-- **The contract of `cap_tiers`** (reservation 0: a leaf, no push). pre: the two words it reads and the six it
may write (any old values, the arena top `P`), at `S = r14`. A return: the two read words unchanged and the seven
at `outWords` -- unchanged when `S_SMALL` = 0, the new tiering otherwise -- with `rbx rbp r12 r13 r14 r15 rsp`
as at the call and nothing else written; it returns in the full map and whenever the
promotion zone fits (`res`). An end: the jump to `cl_exhausted` when the zone does not fit, in the one give-up
form (`GiveUpAt`) with `rsp` as at the call. acc: the state block is writable (`RdOK.of_wr` gives the three
reads). -/
def capTiersC [XHost] : Contract Args where
  pre x t := reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (inWords x)
  args x _ := x.small < 2 ^ 64 ∧ x.P ≤ x.A ∧ x.A ≤ C_ARENA_WORDS
  post x t _ := reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (outWords x)
  res x _ _ := x.small = 0 ∨ scrBase x.P ≤ x.A
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.small ≠ 0 ∧ x.A < scrBase x.P ∧ s.regs.rsp = t.regs.rsp
  acc _ t := WrOK t.regs.r14.toBitVec S_SIZE

def CapTiersMeets [XHost] : Prop := capTiersC.Meets 0 (Kraken.Labels.label! "cap_tiers")

/-! ## 4. What the caller reads off the contract -/

/-- In the full map the step is the identity on the six words, and it always returns: `cl_check` needs no case
split on its side. -/
theorem outWords_full (x : Args) (h : x.small = 0) : outWords x = inWords x := by
  simp [outWords, h]

/-- Every word of this contract is below 2^64: the arena's words are at most `C_ARENA_WORDS` = 2^32. -/
theorem lt_bound {a : Nat} (h : a ≤ C_ARENA_WORDS) : a < 2 ^ 64 := by
  simp only [C_ARENA_WORDS] at h; omega

/-- `cmpq $0, 2184(%r14)` / `je`: the full-map test. -/
theorem nb_eq_zero_iff {a : Nat} (h : a < 2 ^ 64) : nb a = 0#64 ↔ a = 0 := by
  constructor
  · intro he
    have ht : (nb a).toNat = (0#64 : BitVec 64).toNat := by rw [he]
    simp only [nb, BitVec.toNat_ofNat] at ht
    omega
  · rintro rfl; rfl

/-- `leaq 67108864(%rax), %rcx` and `addq %rcx, %r8`. -/
theorem nb_add {a b : Nat} (_h : a + b < 2 ^ 64) : nb a + nb b = nb (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `subq %rcx, %r8` (the scratch tier's width) and `subq %r9, %r8` (three quarters of it). -/
theorem nb_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : nb a - nb b = nb (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `shrq $2, %r9`. -/
theorem nb_shr2 {a : Nat} (h : a < 2 ^ 64) : nb a >>> 2 = nb (a / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The unsigned compare behind `ja cl_exhausted` and behind `cmovaq`. -/
theorem nb_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (nb a).ult (nb b) = decide (a < b) := by
  simp only [BitVec.ult_eq_decide, nb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The scratch base is below 2^64 whenever the zone fits. -/
theorem scrBase_lt_bound {P A : Nat} (hPA : scrBase P ≤ A) (hA : A ≤ C_ARENA_WORDS) :
    scrBase P < 2 ^ 64 :=
  lt_bound (Nat.le_trans hPA hA)

section Region

variable [XHost]

theorem capTiersC_pre (x : Args) (t : MachineData) :
    capTiersC.pre x t = (reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (inWords x)) := rfl

/-- The nine cells of `pre`, with the offsets as the text writes them (the shape the stepper needs). -/
theorem pre_num (S : BitVec 64) (x : Args) :
    reads S x ∗ cellsAt S (inWords x) =
      (((S + 2184#64) ↦₆₄ nb x.small) ∗ ((S + 2192#64) ↦₆₄ nb x.A)) ∗
        ((S + 72#64) ↦₆₄ nb x.P) ∗ ((S + 80#64) ↦₆₄ x.old S_ARENA_LIMIT) ∗
          ((S + 88#64) ↦₆₄ x.old R0CAP16.S_ARENA_LIMIT_APP) ∗
          ((S + 2104#64) ↦₆₄ x.old S_PROMO_TOP) ∗ ((S + 2112#64) ↦₆₄ x.old S_PROMO_LIMIT) ∗
            ((S + 2048#64) ↦₆₄ x.old S_SCR_BASE) ∗ ((S + 2056#64) ↦₆₄ x.old S_SCR_MARK) ∗ emp := rfl

theorem capTiersC_post (x : Args) (t s : MachineData) :
    capTiersC.post x t s = (reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (outWords x)) := rfl

/-- Two regions: the body, and the shared `cap_tiers__ret` the `jz` jumps to and the retiering path falls into.
No loop. -/
inductive Cut | entry | ret

/-- The regions' conditions and memory, at reservation 0 (no push, so the reservation below the return cell is
empty). At `cap_tiers__ret` the six words hold `outWords x` on both paths -- unchanged in the full map, the new
tiering otherwise -- and the path is recorded by the contract's own `res`. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "cap_tiers"
    | .ret => "cap_tiers__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        capTiersC.args x s ∧ capTiersC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .ret => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (x.small = 0 ∨ scrBase x.P ≤ x.A) ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (capTiersC.pre x t.noMem ∗ R))
    | .ret => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          ((reads s.regs.r14.toBitVec x ∗ cellsAt s.regs.r14.toBitVec (outWords x)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .ret => fun _ => 0

/-- **The return** (`retq`, both the full-map path and the retiering path): what the contract's outcome asks,
from the registers and the six words. -/
theorem ct_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.small = 0 ∨ scrBase x.P ≤ x.A)
    (hm : st.dmem ⊨ cellsAt t.regs.r14.toBitVec (outWords x) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (reads t.regs.r14.toBitVec x ∗ R))) :
    capTiersC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [capTiersC_post, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
    (reads t.regs.r14.toBitVec x ∗ cellsAt t.regs.r14.toBitVec (outWords x)) ∗ R
  exact SepProp.Satisfies.mono (Entails.trans (Entails.of_eq (by ac_rfl))
    (SepProp.sepConj_mono (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec) (SepProp.entails_refl _))) hm

/-- **The end** (`ja cl_exhausted`, the zone that does not fit): the one give-up form, `rsp` as at the call.
Nothing is written before the jump, but the outcome at an end hands the caller `anyHeap ∗ R` in any case, so
the memory is only framed here. -/
theorem ct_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hsm : x.small ≠ 0) (hfit : x.A < scrBase x.P)
    (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    capTiersC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl, hsm, hfit, hsp⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

end Region

section Proof

variable [XHost]

def b0 : Program := ⸨prog|
cap_tiers:
    cmpq $0, 2184(%r14)
    je cap_tiers__ret
    movq 72(%r14), %rax
    leaq 67108864(%rax), %rcx
    movq 2192(%r14), %rdx
    cmpq %rdx, %rcx
    ja cl_exhausted
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, %r9
    shrq $2, %r9
    subq %r9, %r8
    movabsq $1099511627776, %r9
    cmpq %r9, %r8
    cmovaq %r9, %r8
    addq %rcx, %r8
    movq %rax, 2104(%r14)
    movq %rcx, 2048(%r14)
    movq %rcx, 2112(%r14)
    movq %r8, 2056(%r14)
    movq %rcx, 72(%r14)
    movq %rdx, 80(%r14)
    movq %rdx, 88(%r14)
    subq $3, 88(%r14)⸩

/-- The shared tail: the `jz` of the full map and the fall-through of the retiering path both end here. -/
def b1 : Program := ⸨prog|
cap_tiers__ret:
    retq⸩

/-- The two blocks, in the text's order. -/
def code : Program := b0 ++ b1

/-- **The blocks are the pinned text**, checked by the kernel: `code` is the reader's reading of
`cap_tiers.s`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version9.fn.cap_tiers := by rfl

/-- The `cmpq $0` / `jz` test, fallen through: the flag word is not zero. -/
theorem small_ne_zero {a : Nat} (h : (nb a == 0#64) = false) : a ≠ 0 := by
  intro h0; subst h0; simp at h

/-- The `cmpq %rdx, %rcx` / `ja cl_exhausted` test, taken: the zone does not fit. -/
theorem ja_cond {P A : Nat} (hPA : P ≤ A) (hA : A ≤ C_ARENA_WORDS)
    (h : (nb A).ult (nb P + 67108864#64) = true) : A < scrBase P := by
  have hA64 : A < 2 ^ 64 := lt_bound hA
  have hb : nb P + 67108864#64 = nb (scrBase P) := by
    apply nb_add; simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega
  rw [hb, nb_ult hA64 (by simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega)] at h
  exact of_decide_eq_true h

/-- The `ja` test, fallen through: the zone fits. -/
theorem ja_cond' {P A : Nat} (hPA : P ≤ A) (hA : A ≤ C_ARENA_WORDS)
    (h : (nb A).ult (nb P + 67108864#64) = false) : scrBase P ≤ A := by
  have hA64 : A < 2 ^ 64 := lt_bound hA
  have hb : nb P + 67108864#64 = nb (scrBase P) := by
    apply nb_add; simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega
  rw [hb, nb_ult hA64 (by simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega)] at h
  exact Nat.le_of_not_lt (of_decide_eq_false h)

/-- **The mark the text computes is `scrMark`**: `subq`/`shrq $2`/`subq`, the cap by `cmpq`/`cmovaq`, then
`addq %rcx, %r8`, all in the machine's own words as the stepper leaves them. -/
theorem mark_bv {P A : Nat} (hPA : scrBase P ≤ A) (hA : A ≤ C_ARENA_WORDS) :
    nb P + 67108864#64 +
        (if (1099511627776#64).ult (nb A - (nb P + 67108864#64) - (nb A - (nb P + 67108864#64)) >>> 2) = true
          then 1099511627776#64
          else nb A - (nb P + 67108864#64) - (nb A - (nb P + 67108864#64)) >>> 2)
      = nb (scrMark P A) := by
  have hA64 : A < 2 ^ 64 := lt_bound hA
  have hbb : scrBase P < 2 ^ 64 := scrBase_lt_bound hPA hA
  have hb : nb P + 67108864#64 = nb (scrBase P) := by
    apply nb_add; simp only [scrBase, R0CAP16.C_PROMO_Z] at *; omega
  rw [hb, nb_sub hPA hA64, nb_shr2 (by omega), nb_sub (by omega) (by omega),
    show (1099511627776#64 : BitVec 64) = nb R0CAP16.C_SCR_MARK_CAP from rfl,
    nb_ult (by simp only [R0CAP16.C_SCR_MARK_CAP]; omega) (by omega)]
  simp only [scrMark]
  split
  · next hc =>
    have h : R0CAP16.C_SCR_MARK_CAP < A - scrBase P - (A - scrBase P) / 4 := by simpa using hc
    rw [nb_add (by simp only [R0CAP16.C_SCR_MARK_CAP, C_ARENA_WORDS] at *; omega)]
    congr 1
    omega
  · next hc =>
    have h : ¬ R0CAP16.C_SCR_MARK_CAP < A - scrBase P - (A - scrBase P) / 4 := by simpa using hc
    rw [nb_add (by omega)]
    congr 1
    omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (capTiersC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hsm, hPA, hAc⟩ := hargs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc
  clear hacc
  simp only [capTiersC_pre, pre_num, MachineData.noMem] at hmem ⊢
  rw [← h14] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have hz0 : x.small = 0 := (nb_eq_zero_iff hsm).1 hz
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inl hz0, hrs⟩
    · rw [outWords_full x hz0, pre_num]
      xsep hm
  ·
    rename_i hnz hja
    xend
    exact ct_exh hsp h14 h15 hdf hkept (small_ne_zero hnz) (ja_cond hPA hAc hja) hm
  ·
    rename_i hnz hja _ _
    have hne : x.small ≠ 0 := small_ne_zero hnz
    have hfit : scrBase x.P ≤ x.A := ja_cond' hPA hAc hja
    have hbv : nb x.P + 67108864#64 = nb (scrBase x.P) := by
      apply nb_add; simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega
    have happ : nb x.A - 3#64 = nb (x.A - 3) :=
      nb_sub (by simp only [scrBase, R0CAP16.C_PROMO_Z] at hfit; omega) (lt_bound hAc)
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inr hfit, hrs⟩
    · rw [mark_bv hfit hAc, hbv, happ] at hm
      simp only [outWords, hne, ↓reduceIte, cellsAt, reads, SepProp.sepConj_emp, S_ARENA_TOP,
        S_ARENA_LIMIT, R0CAP16.S_ARENA_LIMIT_APP, S_PROMO_TOP, S_PROMO_LIMIT, S_SCR_BASE, S_SCR_MARK, R0CAP16.S_SMALL,
        R0CAP16.S_ARENA_END]
      xsep hm

/-- **The region at `cap_tiers__ret`**: the `retq`, reached by the `jz` of the full map and by the fall-through
of the retiering path. The six words hold `outWords x` on both. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (capTiersC.Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hres, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  xend
  refine ct_ret (by rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hres ?_
  rw [← h14, ← hsp]
  xsep hm

/-- **`cap_tiers` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem cap_tiers_meets_code {k : Nat} (hk : XInfixAt code k) :
    capTiersC.Meets 0 (Kraken.Labels.label! "cap_tiers") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .ret => r_ret hk x R ra t)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

theorem cap_tiers_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.cap_tiers k) :
    CapTiersMeets :=
  cap_tiers_meets_code (code_eq_text ▸ hk)

end Proof

end ConLecheX86.F2.Flush.Tiers
