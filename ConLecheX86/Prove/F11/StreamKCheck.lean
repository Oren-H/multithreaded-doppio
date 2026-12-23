import ConLecheX86.Prove.F11.StreamKCheckC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.StreamKCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.RecK ConLecheX86.Model ConLecheX86.Model.Ind

variable [XHost]

/-! ## The model's side -/

/-- Pair `(rc, g)` passes both checks of `streamKCheck`. -/
def PairOK (p : Ind.BlockShape) (rc : RecShape) (g : CValH × TargetMajor × List Handle) : Prop :=
  (p.noRules && !rc.rules.isEmpty) = false ∧ rc.isK = recKExpected p g.2.1

omit [XHost] in
/-- **The model returns `()`** when every pair up to the shorter list's end passes. -/
theorem kok_of {p : Ind.BlockShape} : ∀ {rcs : List RecShape} {gs : List (CValH × TargetMajor × List Handle)},
    (∀ i (h1 : i < rcs.length) (h2 : i < gs.length), PairOK p rcs[i] gs[i]) → KOK p rcs gs
  | [], gs, _ => by intro s0; cases gs <;> rfl
  | _ :: _, [], _ => by intro s0; rfl
  | rc :: rcs, g :: gs, h => by
    intro s0
    obtain ⟨h1, h2⟩ := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h1 h2
    have ih : KOK p rcs gs := kok_of (fun i hi1 hi2 => by
      have := h (i + 1) (by simpa using hi1) (by simpa using hi2)
      simpa using this)
    simp only [streamKCheck, h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact ih s0

/-! ## Records in the chunks: runs, access -/

omit [XHost] in
/-- A run of a record of the chunks is a record of the chunks. -/
theorem InRO.run {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (i L : Nat)
    (hL : i + L ≤ rec.length) : InRO R (a + BitVec.ofNat 64 (8 * i)) ((rec.drop i).take L) := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := h
  refine ⟨c, hc, o + i, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · have hmin : min L (rec.length - i) = L := by omega
    simp only [List.length_take, List.length_drop, hmin]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < L
    · have hk2 : i + k < rec.length := by omega
      have e : rec[i + k]? = c.2[o + (i + k)]? := by
        conv => lhs; rw [hr]
        simp only [List.getElem?_take, List.getElem?_drop, hk2, ↓reduceIte]
      simp only [hk, ↓reduceIte, e, Nat.add_assoc]
    · simp only [hk, ↓reduceIte]

/-- A record of readable chunks is readable. -/
theorem ROAcc.rd {R : RO} (hR : ROAcc R) {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hR.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih hR.2 ⟨c', hc', o, rfl, hl, hr⟩

omit [XHost] in
theorem oe_getD (ow : List (BitVec 64)) (n : Nat) : ((ow.drop n).take 4).getD 2 0#64 = ow.getD (n + 2) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  simp

omit [XHost] in
theorem and4_eq_zero (X : BitVec 32) : (X &&& 4#32 = 0#32) ↔ X.getLsbD 2 = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.getLsbD 2) h
    simpa [BitVec.getLsbD_and] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi2 : i = 2
    · subst hi2; rw [h]; rfl
    · have : (4#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (4:Nat) = 2^2 from rfl, Nat.testBit_two_pow]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      rw [this, Bool.and_false]

omit [XHost] in
theorem and1_eq_zero (X : BitVec 32) : (X &&& 1#32 = 0#32) ↔ X.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.getLsbD 0) h
    simpa [BitVec.getLsbD_and] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; rw [h]; rfl
    · have : (1#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      rw [this, Bool.and_false]

omit [XHost] in
theorem subN {T : BitVec 64} {n : Nat} (h : n ≤ T.toNat) : (T - BitVec.ofNat 64 n).toNat = T.toNat - n := by
  have := T.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

omit [XHost] in
theorem subsub {T : BitVec 64} {a b : Nat} (h : a + b ≤ T.toNat) :
    T - BitVec.ofNat 64 a - BitVec.ofNat 64 b = T - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [subN (by rw [subN (by omega)]; omega), subN (by omega), subN h]; omega

omit [XHost] in
theorem addN {r : BitVec 64} {n : Nat} (h : r.toNat + n < 2 ^ 64) : (r + BitVec.ofNat 64 n).toNat = r.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

omit [XHost] in
/-- The function's five frame words at the top of the stack area. -/
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have e1 : T - 8#64 - 8#64 = T - 16#64 := subsub (a := 8) (b := 8) (by omega)
  have e2 : T - 16#64 - 8#64 = T - 24#64 := subsub (a := 16) (b := 8) (by omega)
  have e3 : T - 24#64 - 8#64 = T - 32#64 := subsub (a := 24) (b := 8) (by omega)
  have e4 : T - 32#64 - 8#64 = T - 40#64 := subsub (a := 32) (b := 8) (by omega)
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (by omega),
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 8#64) (by rw [subN (by omega)]; omega), e1,
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 16#64) (by rw [subN (by omega)]; omega), e2,
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 24#64) (by rw [subN (by omega)]; omega), e3,
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 32#64) (by rw [subN (by omega)]; omega), e4]

/-! ## The cuts -/

/-- `KRecsIn` with its two word lists named. -/
def KIn (x : KcArgs) (shw ow : List (BitVec 64)) : Prop :=
  InRO x.R x.sh shw ∧ shw.length = 9 ∧ (lo32 shw 1).toNat = x.rcs.length ∧ ShNoRules x.p shw ∧
    (∀ j (hj : j < x.rcs.length), ∃ e, InRO x.R (shw.getD 8 0#64 + BitVec.ofNat 64 (48 * j)) e ∧
      e.length = rsWords ∧ RsNRules x.rcs[j] e ∧ RsIsK x.rcs[j] e) ∧
    InRO x.R x.o ow ∧ ow.length = 1 + 4 * x.gs.length ∧ OutN x.gs ow ∧
    ∀ j (hj : j < x.gs.length), ∃ tw cw, InRO x.R (ow.getD (1 + 4 * j + 2) 0#64) tw ∧ tw.length = tmWords ∧
      TmMember x.gs[j].2.1 tw ∧ TmNCtors x.gs[j].2.1 tw ∧ InRO x.R (tmCtors tw) cw ∧ CsNF x.gs[j].2.1 cw

/-- The pairs the loop runs over: the shorter list's length. -/
abbrev nOf (x : KcArgs) : Nat := min x.rcs.length x.gs.length

/-- The pairs done at a loop cut: `n - r12`. -/
abbrev jOf (x : KcArgs) (s : MachineData) : Nat := nOf x - s.regs.r12.toBitVec.toNat

/-- The pairs before `j` passed. -/
def Good (x : KcArgs) (j : Nat) : Prop :=
  ∀ i (h1 : i < x.rcs.length) (h2 : i < x.gs.length), i < j → PairOK x.p x.rcs[i] x.gs[i]

/-- What holds at every cut after the prologue: the kept registers, the arguments' facts, the access facts, the
frame (`rsp` 40 bytes below the entry's). -/
def Base (V : ShapeV) (x : KcArgs) (shw ow : List (BitVec 64)) (t s : MachineData) : Prop :=
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  KIn x shw ow ∧ V.ok x.p x.sh ∧ VIn V x.R x.p x.sh ∧
  x.lo.toNat + 64 + V.need ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  ROAcc x.R ∧ V.acc x.p x.sh ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ RdOK s.regs.rsp.toBitVec 48 ∧
  RdOK x.sh (8 * shw.length) ∧ RdOK x.o (8 * ow.length)

/-- The loop's registers after `j = jOf x s` pairs: `r13` the block's no-rules bit, `r12 = n - j > 0`, `rbx` the
`j`-th RS entry, `rbp` the `j`-th OUT entry, the pairs before `j` passed. -/
def LoopRegs (V : ShapeV) (x : KcArgs) (shw ow : List (BitVec 64)) (t s : MachineData) : Prop :=
  Base V x shw ow t s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 x.p.noRules.toNat ∧
  0 < s.regs.r12.toBitVec.toNat ∧ s.regs.r12.toBitVec.toNat ≤ nOf x ∧
  s.regs.rbx.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * jOf x s) ∧
  s.regs.rbp.toBitVec = x.o + BitVec.ofNat 64 (8 + 32 * jOf x s) ∧ Good x (jOf x s)

/-- The memory at every cut after the prologue: the frame (the saved SHAPE address, the four pushed words, the return
cell), the rest of the stack area, the copies of the SHAPE and OUT records, the chunks, the caller's frame. -/
def KMem (x : KcArgs) (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t s : MachineData) :
    DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ x.sh) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
    memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
    ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (ROCells x.R ∗ R))

inductive Cut | entry | nr | min | loop | k | done

def cuts (V : ShapeV) (x : KcArgs) (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab
    | .entry => "ib_stream_k_check" | .nr => "ib_stream_k_check__nr" | .min => "ib_stream_k_check__min"
    | .loop => "ib_stream_k_check__loop" | .k => "ib_stream_k_check__k" | .done => "ib_stream_k_check__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (kcC V).args x s ∧ (kcC V).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec ∧
        KIn x shw ow
    | .nr => fun s => Base V x shw ow t s ∧ s.regs.rdi.toBitVec = x.sh ∧ s.regs.rsi.toBitVec = x.o ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 x.p.noRules.toNat
    | .min => fun s => Base V x shw ow t s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 x.p.noRules.toNat ∧
        s.regs.r12.toBitVec.toNat = nOf x ∧ s.regs.rbx.toBitVec = shw.getD 8 0#64 ∧
        s.regs.rbp.toBitVec = x.o + 8#64
    | .loop => fun s => LoopRegs V x shw ow t s
    | .k => fun s => LoopRegs V x shw ow t s ∧
        ∀ h : jOf x s < x.rcs.length, (x.p.noRules && !(x.rcs[jOf x s]).rules.isEmpty) = false
    | .done => fun s => Base V x shw ow t s ∧ KOK x.p x.rcs x.gs
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((kcC V).pre x t.noMem ∗ R))
    | .nr => fun s => KMem x shw ow R ra t s
    | .min => fun s => KMem x shw ow R ra t s
    | .loop => fun s => KMem x shw ow R ra t s
    | .k => fun s => KMem x shw ow R ra t s
    | .done => fun s => KMem x shw ow R ra t s
  meas
    | .entry => fun _ => 2 ^ 66 + 2
    | .nr => fun _ => 2 ^ 66 + 1
    | .min => fun _ => 2 ^ 66
    | .loop => fun s => 2 * s.regs.r12.toBitVec.toNat + 1
    | .k => fun s => 2 * s.regs.r12.toBitVec.toNat
    | .done => fun _ => 0

open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The return -/

omit [XHost] in
/-- The frame's addresses below the entry's `T` in the form `r + c`, `r = T - 40`. -/
theorem frame_eqs {r T : BitVec 64} (h : r.toNat + 40 = T.toNat) :
    T - 8#64 = r + 32#64 ∧ T - 16#64 = r + 24#64 ∧ T - 24#64 = r + 16#64 ∧ T - 32#64 = r + 8#64 ∧
      T - 40#64 = r ∧ T = r + 40#64 := by
  have hT := T.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    first
    | (rw [subN (by omega), addN (by omega)]; omega)
    | (rw [subN (by omega)]; omega)
    | (rw [addN (by omega)]; omega)

/-- A return of `ib_stream_k_check` (after the epilogue at `r = T - 40`): what the contract's outcome asks. -/
theorem kc_ret {V : ShapeV} {x : KcArgs} {shw ow : List (BitVec 64)} {R : SepProp} {ra : Int64}
    {t st : MachineData} {r : BitVec 64} (hT : r.toNat + 40 = t.regs.rsp.toBitVec.toNat)
    (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = r + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hkin : KIn x shw ow)
    (hres : KOK x.p x.rcs x.gs)
    (hm : st.dmem ⊨ (r ↦₆₄ x.sh) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
      memRegion x.lo (r.toNat - x.lo.toNat) ∗ ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (ROCells x.R ∗ R)) :
    (kcC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨e8, e16, e24, e32, e40, eT⟩ := frame_eqs hT
  obtain ⟨hsh, -, -, -, -, ho, -⟩ := hkin
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, eT, BitVec.add_assoc]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept,
    hres⟩
  simp only [kcC, MachineData.noMem]
  rw [memRegion_zero, split40 hlo, e8, e16, e24, e32, e40, eT]
  have hg : ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ ROCells x.R ⊢ ROCells x.R :=
    entails_trans (by xent) (entails_trans (sepConj_mono_left (ro_give hsh)) (ro_give ho))
  refine SepProp.Satisfies.mono (sw (G := ?G) ?a hg ?b) hm
  case a => xent
  case b => xent

/-! ## The no-rules bit (SH_BITS bits 2 and 0) -/

omit [XHost] in
theorem nr_v0 {p : Ind.BlockShape} {shw : List (BitVec 64)} (h : ShNoRules p shw)
    (hb : BitVec.setWidth 32 (shw.getD 3 0#64 >>> 0) &&& 4#32 = 0#32) : p.noRules = false := by
  rw [BitVec.ushiftRight_zero, and4_eq_zero] at hb
  unfold ShNoRules at h; rw [h]; simp only [lo32, hb, Bool.false_and]

omit [XHost] in
theorem nr_v1 {p : Ind.BlockShape} {shw : List (BitVec 64)} (h : ShNoRules p shw)
    (_hb4 : (BitVec.setWidth 32 (shw.getD 3 0#64 >>> 0) &&& 4#32 == 0#32) = false)
    (hb1 : (BitVec.setWidth 32 (shw.getD 3 0#64 >>> 0) &&& 1#32 == 0#32) = false) : p.noRules = false := by
  simp only [beq_eq_false_iff_ne, ne_eq, BitVec.ushiftRight_zero, and1_eq_zero, Bool.not_eq_false] at hb1
  unfold ShNoRules at h; rw [h]; simp only [lo32, hb1, Bool.not_true, Bool.and_false]

omit [XHost] in
theorem nr_v2 {p : Ind.BlockShape} {shw : List (BitVec 64)} (h : ShNoRules p shw)
    (hb4 : (BitVec.setWidth 32 (shw.getD 3 0#64 >>> 0) &&& 4#32 == 0#32) = false)
    (hb1 : BitVec.setWidth 32 (shw.getD 3 0#64 >>> 0) &&& 1#32 = 0#32) : p.noRules = true := by
  simp only [beq_eq_false_iff_ne, ne_eq, BitVec.ushiftRight_zero, and4_eq_zero, Bool.not_eq_false] at hb4
  rw [BitVec.ushiftRight_zero, and1_eq_zero] at hb1
  unfold ShNoRules at h; rw [h]; simp only [lo32, hb4, hb1, Bool.not_false, Bool.and_self]

omit [XHost] in
/-- The memory after the prologue, as the cuts state it (`r = T - 40`). -/
theorem nr_mem {x : KcArgs} {shw ow : List (BitVec 64)} {R : SepProp} {ra : Int64} {t s s2 : MachineData}
    {m : DataMem} (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdi : s.regs.rdi.toBitVec = x.sh)
    (h40 : 40 ≤ s.regs.rsp.toBitVec.toNat) (hr : s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64)
    (hm : m ⊨ (s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rdi.toBitVec ∗
      (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
        (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
          (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
            (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
              s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
                  ((s.regs.rdi.toBitVec ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (ROCells x.R ∗ R)) :
    KMem x shw ow R ra t s2 m := by
  obtain ⟨e8, e16, e24, e32, -, eT⟩ := frame_eqs (r := s.regs.rsp.toBitVec - 40#64) (T := s.regs.rsp.toBitVec)
    (by rw [subN h40]; omega)
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
  unfold KMem
  rw [hr, ← e8, ← e16, ← e24, ← e32, ← eT]
  rw [hbx, hbp, h12, h13, hdi] at hm
  exact hm

/-- `Base` at a later state with the same kept registers, flags and `rsp`. -/
theorem Base.mono {V : ShapeV} {x : KcArgs} {shw ow : List (BitVec 64)} {t s s2 : MachineData}
    (h : Base V x shw ow t s) (h14 : s2.regs.r14 = s.regs.r14) (h15 : s2.regs.r15 = s.regs.r15)
    (hdf : s2.df = false) (hk : Kept s s2) (hsp : s2.regs.rsp = s.regs.rsp) : Base V x shw ow t s2 := by
  obtain ⟨g14, g15, -, gk, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩ := h
  exact ⟨h14.trans g14, h15.trans g15, hdf, ConLecheX86.Prove.Exit.kept_trans gk hk, hkin, hok, hvin, hlo, hal,
    hroa, hva, hsa, by rw [hsp]; exact hT, by rw [hsp]; exact hrS, hrsh, hro⟩

omit [XHost] in
/-- The memory after the call of `ib_rec_k_expected`: the copies of the RS and OUT entries given back, the return
slot joined to the stack area again. -/
theorem k_back {x : KcArgs} {shw ow : List (BitVec 64)} {R : SepProp} {ra : Int64} {t : MachineData}
    {r a b : BitVec 64} {e oe : List (BitVec 64)} (he : InRO x.R a e) (hoe : InRO x.R b oe)
    (h8 : x.lo.toNat + 8 ≤ r.toNat) {m : DataMem}
    (hm : m ⊨ memRegion (r - 8#64) 8 ∗ (ROCells x.R ∗ memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) ∗
      (r ↦₆₄ x.sh) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (a ↦₆₄ᵣ* e) ∗ (b ↦₆₄ᵣ* oe) ∗ R) :
    m ⊨ (r ↦₆₄ x.sh) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
      ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (ROCells x.R ∗ R) := by
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 h8]
  have hg : (ROCells x.R ∗ (a ↦₆₄ᵣ* e)) ∗ (b ↦₆₄ᵣ* oe) ⊢ ROCells x.R :=
    entails_trans (sepConj_mono_left (ro_give he)) (ro_give hoe)
  exact SepProp.Satisfies.mono (sw (G := ?G) (by xent) hg (by xent)) hm

omit [XHost] in
theorem isK_eq {b c : Bool} {v w : BitVec 64} (hv : v = BitVec.ofNat 64 b.toNat)
    (hw : (BitVec.setWidth 32 w).toNat = c.toNat) (h : BitVec.setWidth 32 v = BitVec.setWidth 32 (w >>> 0)) :
    c = b := by
  rw [BitVec.ushiftRight_zero] at h
  have h' := congrArg BitVec.toNat h
  rw [hw, hv] at h'
  cases b <;> cases c <;> first | rfl | exact absurd h' (by decide)

omit [XHost] in
theorem good_succ {x : KcArgs} {j : Nat} (hg : Good x j) (hj1 : j < x.rcs.length) (hj2 : j < x.gs.length)
    (hp : PairOK x.p (x.rcs[j]) (x.gs[j])) : Good x (j + 1) := by
  intro i h1 h2 hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · exact hg i h1 h2 h
  · subst h; exact hp

omit [XHost] in
theorem dec_toNat {v : BitVec 64} (h : 0 < v.toNat) : (v - 1#64).toNat = v.toNat - 1 := by
  have := v.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

/-- The loop's registers after one more pair. -/
theorem loop_next {V : ShapeV} {x : KcArgs} {shw ow : List (BitVec 64)} {t s s3 : MachineData}
    (hB : Base V x shw ow t s3) (h13 : s3.regs.r13.toBitVec = BitVec.ofNat 64 x.p.noRules.toNat)
    (h12 : s3.regs.r12.toBitVec = s.regs.r12.toBitVec - 1#64)
    (hbx3 : s3.regs.rbx.toBitVec = s.regs.rbx.toBitVec + 48#64)
    (hbp3 : s3.regs.rbp.toBitVec = s.regs.rbp.toBitVec + 32#64) (hpos : 0 < s.regs.r12.toBitVec.toNat)
    (hne : (s.regs.r12.toBitVec - 1#64 == 0#64) = false) (hle : s.regs.r12.toBitVec.toNat ≤ nOf x)
    (hbx : s.regs.rbx.toBitVec = shw.getD 8 0#64 + BitVec.ofNat 64 (48 * jOf x s))
    (hbp : s.regs.rbp.toBitVec = x.o + BitVec.ofNat 64 (8 + 32 * jOf x s)) (hg : Good x (jOf x s + 1)) :
    LoopRegs V x shw ow t s3 := by
  have hr1 := dec_toNat hpos
  have hpos1 : 0 < (s.regs.r12.toBitVec - 1#64).toNat := by
    have := beq_eq_false_iff_ne.1 hne
    rcases Nat.eq_zero_or_pos (s.regs.r12.toBitVec - 1#64).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
    · exact h
  have hj3 : jOf x s3 = jOf x s + 1 := by simp only [jOf, h12, hr1]; omega
  refine ⟨hB, h13, by rw [h12]; exact hpos1, by rw [h12, hr1]; omega, ?_, ?_, by rw [hj3]; exact hg⟩
  · rw [hbx3, hj3, hbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [hbp3, hj3, hbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The last pair passed: the model returns `()`. -/
theorem done_kok {x : KcArgs} {s : MachineData} (hz : s.regs.r12.toBitVec - 1#64 = 0#64)
    (hpos : 0 < s.regs.r12.toBitVec.toNat) (hle : s.regs.r12.toBitVec.toNat ≤ nOf x) (hg : Good x (jOf x s + 1)) :
    ∀ i (h1 : i < x.rcs.length) (h2 : i < x.gs.length), PairOK x.p x.rcs[i] x.gs[i] := by
  have hr1 := dec_toNat hpos
  rw [hz] at hr1
  have h1 : s.regs.r12.toBitVec.toNat = 1 := by simp only [BitVec.toNat_zero] at hr1; omega
  intro i h1' h2'
  refine hg i h1' h2' ?_
  simp only [jOf, nOf] at *; omega

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_done {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .done := by
  xenter hk
  obtain ⟨⟨h14, h15, hdf, hkept, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩, hres⟩ := hpre
  unfold KMem at hmem ⊢
  xrun hk
  xend
  exact kc_ret (r := s.regs.rsp.toBitVec) hT (by omega) rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hkin hres hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, -, hok, hvin, hlo⟩, ⟨hroa, hva, hsa⟩, hstk, hkin⟩ := hpre
  have hkin' := hkin
  obtain ⟨hsh, hshl, hnr, hnoR, hrs, ho, hol, hon, htm⟩ := hkin'
  have hT := s.regs.rsp.toBitVec.isLt
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have ⟨hr40, hw40⟩ := StackArea.guard (slack := 40) hsa (by omega)
  have hrsh : RdOK x.sh (8 * shw.length) := ROAcc.rd hroa hsh
  have hro : RdOK x.o (8 * ow.length) := ROAcc.rd hroa ho
  have hrdi : RdOK s.regs.rdi.toBitVec (8 * shw.length) := by rw [hdi]; exact hrsh
  have hcp : ROCells x.R ⊢ ROCells x.R ∗ ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) :=
    entails_trans (ro_take hsh) (entails_trans (sepConj_mono_left (ro_take ho)) (by xent))
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      ((s.regs.rdi.toBitVec ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ (ROCells x.R ∗ R)))
    (fun m hm => SepProp.Satisfies.mono ?ent hm) ?_
  case ent =>
    simp only [kcC, MachineData.noMem]
    rw [hdi, hsp', split40 h40]
    refine sw (G := ?G) ?a hcp ?b
    case a => xent
    case b => xent
  xrun hk
  ·
    have hv : x.p.noRules = false := nr_v0 hnoR (by assumption)
    xcut .nr
    · refine ⟨?_, hdi, hsi, by rw [hv]; rfl⟩
      unfold Base
      exact ⟨hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hkin, hok, hvin, by rw [hsp']; exact hlo,
        by rw [hsp']; exact hal, hroa, hva, by rw [hsp']; exact hsa, by rw [hsp', subN (by omega)]; omega, hr40,
        hrsh, hro⟩
    · exact nr_mem hsaved hdi (by omega) rfl hm
  ·
    have hv : x.p.noRules = false := nr_v1 hnoR (by assumption) (by assumption)
    xcut .nr
    · refine ⟨?_, hdi, hsi, by rw [hv]; rfl⟩
      unfold Base
      exact ⟨hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hkin, hok, hvin, by rw [hsp']; exact hlo,
        by rw [hsp']; exact hal, hroa, hva, by rw [hsp']; exact hsa, by rw [hsp', subN (by omega)]; omega, hr40,
        hrsh, hro⟩
    · exact nr_mem hsaved hdi (by omega) rfl hm
  ·
    have hv : x.p.noRules = true := nr_v2 hnoR (by assumption) (by assumption)
    xcut .nr
    · refine ⟨?_, hdi, hsi, by rw [hv]; rfl⟩
      unfold Base
      exact ⟨hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hkin, hok, hvin, by rw [hsp']; exact hlo,
        by rw [hsp']; exact hal, hroa, hva, by rw [hsp']; exact hsa, by rw [hsp', subN (by omega)]; omega, hr40,
        hrsh, hro⟩
    · exact nr_mem hsaved hdi (by omega) rfl hm

set_option maxHeartbeats 4000000 in
theorem r_nr {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .nr := by
  xenter hk
  obtain ⟨⟨h14, h15, hdf, hkept, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩, hdi, hsi, h13⟩ :=
    hpre
  have hkin' := hkin
  obtain ⟨hsh, hshl, hnr, hnoR, hrs, ho, hol, hon, htm⟩ := hkin'
  unfold KMem at hmem ⊢
  rw [← hdi, ← hsi]
  have hB : Base V x shw ow t s :=
    ⟨h14, h15, hdf, hkept, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩
  have hrdi : RdOK s.regs.rdi.toBitVec (8 * shw.length) := by rw [hdi]; exact hrsh
  have hrsi : RdOK s.regs.rsi.toBitVec (8 * ow.length) := by rw [hsi]; exact hro
  have hol1 : 0 < ow.length := by omega
  have hn32 : x.rcs.length < 2 ^ 32 := by rw [← hnr]; exact BitVec.isLt _
  have hr12 : (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))).toNat = x.rcs.length := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hnr
  have hon' : (ow.getD 0 0#64).toNat = x.gs.length := hon
  xrun hk
  ·
    have hle := ‹(ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = false›
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hr12, hon'] at hle
    xcut .min
    · exact ⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, h13, by rw [hr12]; simp only [nOf]; omega, rfl,
        by rw [hsi]⟩
    · unfold KMem; rw [hdi, hsi] at hm; exact hm
  ·
    have hlt := ‹(ow.getD 0 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (shw.getD 1 0#64 >>> 0))) = true›
    simp only [BitVec.ult, decide_eq_true_eq, hr12, hon'] at hlt
    xcut .min
    · exact ⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, h13, by rw [hon']; simp only [nOf]; omega, rfl,
        by rw [hsi]⟩
    · unfold KMem; rw [hdi, hsi] at hm; exact hm

set_option maxHeartbeats 4000000 in
theorem r_min {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .min := by
  xenter hk
  obtain ⟨hB, h13, hr12, hbx, hbp⟩ := hpre
  have hdf : s.df = false := hB.2.2.1
  unfold KMem at hmem ⊢
  xrun hk
  ·
    have hz : s.regs.r12.toBitVec = 0#64 := by assumption
    have hn : nOf x = 0 := by rw [← hr12, hz]; rfl
    xcut .done
    · refine ⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, kok_of (fun i h1 h2 => ?_)⟩
      simp only [nOf] at hn; omega
    · unfold KMem; exact hm
  ·
    have hne : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.r12.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.r12.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hj : jOf x s = 0 := by simp only [jOf]; omega
    xcut .loop
    · unfold LoopRegs
      refine ⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, h13, hpos,
        by show s.regs.r12.toBitVec.toNat ≤ _; omega, ?_, ?_, ?_⟩
      · show s.regs.rbx.toBitVec = _; rw [hj, hbx]; simp
      · show s.regs.rbp.toBitVec = _; rw [hj, hbp]
      · intro i _ _ h; rw [hj] at h; omega
    · unfold KMem; exact hm
    · have := s.regs.r12.toBitVec.isLt; omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hB, h13, hpos, hle, hbx, hbp, hgood⟩ := hpre
  have hB' := hB
  obtain ⟨h14, h15, hdf, hkept, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩ := hB'
  have hkin' := hkin
  obtain ⟨hsh, hshl, hnr, hnoR, hrs, ho, hol, hon, htm⟩ := hkin'
  have hj : jOf x s < x.rcs.length := by simp only [jOf, nOf] at *; omega
  obtain ⟨e, he, hel, hnru, hisk⟩ := hrs _ hj
  rw [← hbx] at he
  have hre : RdOK s.regs.rbx.toBitVec (8 * e.length) := ROAcc.rd hroa he
  simp only [rsWords] at hel
  unfold KMem at hmem ⊢
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ x.sh) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ ((s.regs.rbx.toBitVec ↦₆₄ᵣ* e) ∗ (ROCells x.R ∗ R))))
    (fun m hm => SepProp.Satisfies.mono ?ent hm) ?_
  case ent =>
    refine sw (G := ?G) ?a (ro_take he) ?b
    case a => xent
    case b => xent
  xrun hk
  ·
    have hz := ‹BitVec.setWidth 32 s.regs.r13.toBitVec = 0#32›
    have hv : x.p.noRules = false := by
      cases hn : x.p.noRules
      · rfl
      · rw [h13, hn] at hz; exact absurd hz (by decide)
    xcut .k
    · exact ⟨⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, h13, hpos, hle, hbx, hbp, hgood⟩,
        fun _ => by rw [hv]; rfl⟩
    · unfold KMem; dsimp only
      refine SepProp.Satisfies.mono (sw (G := ?G) ?a (ro_give he) ?b) hm
      case a => xent
      case b => xent
    · omega
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14, h15, hdf, hkept⟩, ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
  ·
    have hz := ‹BitVec.setWidth 32 (e.getD 2 0#64 >>> 32) = 0#32›
    unfold RsNRules at hnru
    simp only [hi32] at hnru
    rw [hz] at hnru
    have hr0 : (x.rcs[jOf x s]).rules.length = 0 := by rw [← hnru]; rfl
    xcut .k
    · refine ⟨⟨hB.mono rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl, h13, hpos, hle, hbx, hbp, hgood⟩, fun h => ?_⟩
      show (x.p.noRules && !(x.rcs[jOf x s]'h).rules.isEmpty) = false
      have he0 : (x.rcs[jOf x s]'h).rules.isEmpty = true := List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp hr0)
      rw [he0]; simp
    · unfold KMem; dsimp only
      refine SepProp.Satisfies.mono (sw (G := ?G) ?a (ro_give he) ?b) hm
      case a => xent
      case b => xent
    · omega

set_option maxHeartbeats 8000000 in
theorem r_k {k : Nat} (hk : XInfixAt StreamKCheckCode.code k) (V : ShapeV)
    (hrk : (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected")) (x : KcArgs)
    (shw ow : List (BitVec 64)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x shw ow R ra t).Region ((kcC V).Outcome 0 x R ra t) .k := by
  xenter hk
  obtain ⟨⟨hB, h13, hpos, hle, hbx, hbp, hgood⟩, hfirst⟩ := hpre
  have hB' := hB
  obtain ⟨h14, h15, hdf, hkept, hkin, hok, hvin, hlo, hal, hroa, hva, hsa, hT, hrS, hrsh, hro⟩ := hB'
  have hkin' := hkin
  obtain ⟨hsh, hshl, hnr, hnoR, hrs, ho, hol, hon, htm⟩ := hkin'
  have hj : jOf x s < x.rcs.length := by simp only [jOf, nOf] at *; omega
  have hjg : jOf x s < x.gs.length := by simp only [jOf, nOf] at *; omega
  obtain ⟨e, he, hel, hnru, hisk⟩ := hrs _ hj
  rw [← hbx] at he
  have hre : RdOK s.regs.rbx.toBitVec (8 * e.length) := ROAcc.rd hroa he
  simp only [rsWords] at hel
  have hoe : InRO x.R s.regs.rbp.toBitVec ((ow.drop (1 + 4 * jOf x s)).take 4) := by
    rw [hbp, show 8 + 32 * jOf x s = 8 * (1 + 4 * jOf x s) by omega]
    exact InRO.run ho _ _ (by omega)
  have hoel : ((ow.drop (1 + 4 * jOf x s)).take 4).length = 4 := by
    simp only [List.length_take, List.length_drop]; omega
  have hrbp : RdOK s.regs.rbp.toBitVec (8 * ((ow.drop (1 + 4 * jOf x s)).take 4).length) := ROAcc.rd hroa hoe
  unfold KMem at hmem ⊢
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ x.sh) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
      ((x.sh ↦₆₄ᵣ* shw) ∗ (x.o ↦₆₄ᵣ* ow)) ∗ ((s.regs.rbx.toBitVec ↦₆₄ᵣ* e) ∗
        (s.regs.rbp.toBitVec ↦₆₄ᵣ* (ow.drop (1 + 4 * jOf x s)).take 4) ∗ (ROCells x.R ∗ R))))
    (fun m hm => SepProp.Satisfies.mono ?ent hm) ?_
  case ent =>
    refine sw (G := ?G) ?a (entails_trans (ro_take he) (entails_trans (sepConj_mono_left (ro_take hoe))
      (by xent : (ROCells x.R ∗ _) ∗ _ ⊢ _))) ?b
    case a => xent
    case b => xent
  obtain ⟨tw, cw, htw, htwl, htmm, htmn, hcw, hcsnf⟩ := htm _ hjg
  have hrtw : RdOK (ow.getD (1 + 4 * jOf x s + 2) 0#64) (8 * tw.length) := ROAcc.rd hroa htw
  have hrcw : RdOK (tmCtors tw) (8 * cw.length) := ROAcc.rd hroa hcw
  have hspl : RkArgs.Splits V ⟨x.p, (x.gs[jOf x s]).2.1, x.sh, ow.getD (1 + 4 * jOf x s + 2) 0#64, tw, cw,
      ROCells x.R, ROCells x.R, ROCells x.R, x.lo⟩ := by
    unfold RkArgs.Splits RkArgs.mine
    dsimp only
    refine ⟨?_, ?_, hvin.1, hvin.2⟩
    · exact entails_trans (ro_take htw) (entails_trans (sepConj_mono_left (ro_take hcw)) (by xent))
    · exact entails_trans (by xent) (entails_trans (sepConj_mono_left (ro_give htw)) (ro_give hcw))
  have hT8 : 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := subN hT8
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h48 := StackArea.below (n := 48) hsa (by omega)
    have e48 : t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq; rw [subN (by omega), subN hT8]; omega
    rwa [e48] at h48
  xrun hk
  xcallHe hrk with (⟨x.p, (x.gs[jOf x s]).2.1, x.sh, ow.getD (1 + 4 * jOf x s + 2) 0#64, tw, cw,
      ROCells x.R, ROCells x.R, ROCells x.R, x.lo⟩ : RkArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [rkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, ConLecheX86.Prove.Lvl.Zeroness.split8 (r := s.regs.rsp.toBitVec) (by omega)]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    simp only [rkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨trivial, oe_getD _ _, htwl, htmm, htmn, hcsnf, hok, hspl, ?_⟩
    show x.lo.toNat + 16 + V.need ≤ (s.regs.rsp.toBitVec - 8#64).toNat
    rw [hsub8]; omega
  case hacc =>
    simp only [rkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hva, hrtw, hrcw, hsa8⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) hsa8 (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [rkC, afterCall, MachineData.noMem] at hres
    simp only [rkC, MachineData.noMem]
    have hTk : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨GiveUp.reject, h14, h15, rfl, hkept⟩, ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
    ·
      have heq := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.setWidth 32 (e.getD 5 0#64 >>> 0)›
      have hne := ‹(s.regs.r12.toBitVec - 1#64 == 0#64) = false›
      have hp : PairOK x.p x.rcs[jOf x s] x.gs[jOf x s] := ⟨hfirst hj, isK_eq hres hisk heq⟩
      have hg1 := good_succ hgood hj hjg hp
      xcut .loop
      · exact loop_next (hB.mono rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) h13 rfl rfl rfl hpos hne hle hbx hbp hg1
      · unfold KMem; dsimp only; exact k_back he hoe hTk hm
      · show 2 * (s.regs.r12.toBitVec - 1#64).toNat + 1 < _
        rw [dec_toNat hpos]; omega
    ·
      have heq := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.setWidth 32 (e.getD 5 0#64 >>> 0)›
      have hz := ‹s.regs.r12.toBitVec - 1#64 = 0#64›
      have hp : PairOK x.p x.rcs[jOf x s] x.gs[jOf x s] := ⟨hfirst hj, isK_eq hres hisk heq⟩
      have hg1 := good_succ hgood hj hjg hp
      xcut .done
      · exact ⟨hB.mono rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, kok_of (done_kok hz hpos hle hg1)⟩
      · unfold KMem; dsimp only; exact k_back he hoe hTk hm
      · omega

/-! ## The theorems -/

theorem kc_meets_code (V : ShapeV) {k : Nat} (hk : XInfixAt StreamKCheckCode.code k)
    (hrk : (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected")) :
    (kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨shw, ow, hkin⟩ := hargs.2.2.1
  exact (cuts V x shw ow R ra t).runs_label (fun
      | .entry => r_entry hk V x shw ow R ra t
      | .nr => r_nr hk V x shw ow R ra t
      | .min => r_min hk V x shw ow R ra t
      | .loop => r_loop hk V x shw ow R ra t
      | .k => r_k hk V hrk x shw ow R ra t
      | .done => r_done hk V x shw ow R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, hkin⟩ hmem

theorem ib_stream_k_check_meets (V : ShapeV) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Stream1.fn.ib_stream_k_check k)
    (hrk : (rkC V).Meets 0 (Kraken.Labels.label! "ib_rec_k_expected")) :
    (kcC V).Meets 0 (Kraken.Labels.label! "ib_stream_k_check") :=
  kc_meets_code V (StreamKCheckCode.code_eq_text ▸ hk) hrk

end ConLecheX86.Prove.F11.StreamKCheck
