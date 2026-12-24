import ConLecheX86.Prove.F11.Records
import ConLecheX86.Prove.F11.View
import ConLecheX86.Prove.Lvl.Zeroness

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.OutAll

open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

def b0 : Program := ⸨prog|
ib_rule_out_all:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movq 0(%rdi), %rbp
  movq %rbp, %rdi
  shlq $5, %rdi
  movq %rbp, %rax
  shlq $6, %rax
  addq %rax, %rdi
  addq $8, %rdi
  callq ib_alloc
  movq %rbp, 0(%rax)
  leaq 8(%rbx), %rcx
  leaq 8(%rax), %rdx
  movq %rbp, %r8
  shlq $5, %r8
  addq %rdx, %r8⸩

def b1 : Program := ⸨prog|
ib_rule_out_all__loop:
  testq %rbp, %rbp
  je ib_rule_out_all__ret
  movq 0(%rcx), %rsi
  movq 8(%rcx), %rdi
  movq 16(%rcx), %r9
  movq %rsi, 0(%rdx)
  movq %rdi, 8(%rdx)
  movq %r8, 16(%rdx)
  movq $0, 24(%rdx)
  movq 0(%r9), %rsi
  movq %rsi, 0(%r8)
  movq 8(%r9), %rsi
  movq %rsi, 8(%r8)
  movq 16(%r9), %rsi
  movq %rsi, 16(%r8)
  movq 24(%r9), %rsi
  movq %rsi, 24(%r8)
  movq 32(%r9), %rsi
  movq %rsi, 32(%r8)
  movq 40(%r9), %rsi
  movq %rsi, 40(%r8)
  movq 48(%r9), %rsi
  movq %rsi, 48(%r8)
  movl 60(%r9), %esi
  shlq $32, %rsi
  movq %rsi, 56(%r8)
  addq $32, %rcx
  addq $32, %rdx
  addq $64, %r8
  subq $1, %rbp
  jmp ib_rule_out_all__loop⸩

def b2 : Program := ⸨prog|
ib_rule_out_all__ret:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The words the copy writes -/

/-- A TMAJ's copy with `TMAJ_NCTORS` cleared: words 0..6 as they are, word 7 = `TMAJ_NNFS << 32`. -/
def clear7 (tm : List (BitVec 64)) : List (BitVec 64) :=
  [tm.getD 0 0#64, tm.getD 1 0#64, tm.getD 2 0#64, tm.getD 3 0#64, tm.getD 4 0#64, tm.getD 5 0#64,
    tm.getD 6 0#64, BitVec.setWidth 64 (hi32 tm 7) <<< 32]

/-- The copy of OUT entry `i`, its new TMAJ at `tA`: name|type and lps kept, rhss 0. -/
def oeCopy (ows : List (BitVec 64)) (tA : BitVec 64) (i : Nat) : List (BitVec 64) :=
  [ows.getD (1 + 4 * i) 0#64, ows.getD (2 + 4 * i) 0#64, tA, 0#64]

/-- The new TMAJ addresses: `T + 64 i`. -/
def tmA (T : BitVec 64) (i : Nat) : BitVec 64 := T + BitVec.ofNat 64 (64 * i)

def doneE (ows : List (BitVec 64)) (T : BitVec 64) : Nat → List (BitVec 64)
  | 0 => []
  | i + 1 => doneE ows T i ++ oeCopy ows (tmA T i) i

def doneT (tms : List (List (BitVec 64))) : Nat → List (BitVec 64)
  | 0 => []
  | i + 1 => doneT tms i ++ clear7 (tms.getD i [])

/-- The TMAJs read, one read-only view each. -/
def tmajsRO : List (BitVec 64) → List (List (BitVec 64)) → SepProp
  | a :: as, w :: ws => (a ↦₆₄ᵣ* w) ∗ tmajsRO as ws
  | _, _ => emp

/-! ## The representation -/

/-- How an OUT stands for its triples (abstract: its maker gives it), with the two facts the copy needs. -/
structure OutV where
  /-- a constant value in an entry's words 0 (name | type) and 1 (lps) -/
  cv : CValH → BitVec 64 → BitVec 64 → Prop
  /-- a major in a TMAJ's eight words -/
  tm : TargetMajor → List (BitVec 64) → Prop
  /-- the rule right-hand sides at an L address, with the TMAJ's count -/
  rh : List Handle → BitVec 64 → Nat → Prop
  /-- a TMAJ with its count cleared stands for the major without constructors -/
  tm_clear : ∀ M w, tm M w → tm { M with ctors := [] } (clear7 w)
  /-- the address 0 with count 0 stands for `[]` -/
  rh_nil : rh [] 0#64 0

/-- **An OUT at its words**: the count, and per entry `i` the constant value, the TMAJ address `tas[i]` with its
eight words `tms[i]` standing for the major, the rule right-hand sides with the TMAJ's count. -/
def OutRep (V : OutV) (out : List (CValH × TargetMajor × List Handle)) (ows tas : List (BitVec 64))
    (tms : List (List (BitVec 64))) : Prop :=
  ows.length = 1 + 4 * out.length ∧ (ows.getD 0 0#64).toNat = out.length ∧ tas.length = out.length ∧
    tms.length = out.length ∧
    ∀ i (hi : i < out.length), V.cv out[i].1 (ows.getD (1 + 4 * i) 0#64) (ows.getD (2 + 4 * i) 0#64) ∧
      ows.getD (3 + 4 * i) 0#64 = tas.getD i 0#64 ∧ (tms.getD i []).length = 8 ∧
      V.tm out[i].2.1 (tms.getD i []) ∧ V.rh out[i].2.2 (ows.getD (4 + 4 * i) 0#64) (lo32 (tms.getD i []) 7).toNat

/-! ## The contract -/

/-- The ghost values: the state block and the room, the OUT (its triples, address, words, TMAJ addresses and
words), the stack area's bottom. -/
structure Args where
  S : BitVec 64
  base : BitVec 64
  top : BitVec 64
  lim : BitVec 64
  out : List (CValH × TargetMajor × List Handle)
  a : BitVec 64
  ows : List (BitVec 64)
  tas : List (BitVec 64)
  tms : List (List (BitVec 64))
  lo : BitVec 64

/-- The room's bytes: `OUT_FIRST + n * (OE_BYTES + TMAJ_BYTES)`. -/
abbrev Args.nb (x : Args) : Nat := 96 * x.out.length + 8

/-- The new TMAJs' address: after the new OUT. -/
abbrev Args.T (x : Args) : BitVec 64 := x.top + BitVec.ofNat 64 (8 + 32 * x.out.length)

variable [XHost]

/-- Read access to every TMAJ the copy reads (64 bytes each). -/
def TmajsAcc (tas : List (BitVec 64)) : Prop := ∀ i, i < tas.length → RdOK (tas.getD i 0#64) 64

/-- **The contract of `ib_rule_out_all`** (System V, reservation 0): `rdi` an OUT standing for `out` (`OutRep V`),
`r14 = S` with the W_IB room; the call returns `rax` = the old top, the room's top advanced by `96 n + 8`, the new
OUT and its TMAJs written there and standing for `ruleOutAll out`; the inputs, the room's other words and the stack
area as they were (the area's contents any); or gives up where `ib_alloc` does. -/
def roC (V : OutV) : Contract Args where
  pre x t := IbRoom x.S x.base x.top x.lim ∗ (x.a ↦₆₄ᵣ* x.ows) ∗ tmajsRO x.tas x.tms ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.rdi.toBitVec = x.a ∧ IbRoomOK x.base x.top x.lim ∧
    OutRep V x.out x.ows x.tas x.tms ∧ x.out.length < 2 ^ 40 ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := IbRoom x.S x.base (x.top + BitVec.ofNat 64 x.nb) x.lim ∗ (x.a ↦₆₄ᵣ* x.ows) ∗
    tmajsRO x.tas x.tms ∗ (x.top ↦₆₄* (BitVec.ofNat 64 x.out.length :: doneE x.ows x.T x.out.length)) ∗
    (x.T ↦₆₄* doneT x.tms x.out.length) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  res x _ s := s.regs.rax.toBitVec = x.top ∧
    OutRep V (ruleOutAll x.out) (BitVec.ofNat 64 x.out.length :: doneE x.ows x.T x.out.length)
      ((List.range x.out.length).map (tmA x.T)) (x.tms.map clear7) ∧
    x.top.toNat + x.nb ≤ x.lim.toNat
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := IbRoomAcc x.S x.top x.lim ∧ RdOK x.a (8 * x.ows.length) ∧ TmajsAcc x.tas ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## The words written: lengths and entries -/

omit [XHost] in
theorem doneE_length (ows : List (BitVec 64)) (T : BitVec 64) : ∀ i, (doneE ows T i).length = 4 * i
  | 0 => rfl
  | i + 1 => by
    simp only [doneE, List.length_append, doneE_length ows T i, oeCopy, List.length_cons, List.length_nil]; lia

omit [XHost] in
theorem doneT_length (tms : List (List (BitVec 64))) : ∀ i, (doneT tms i).length = 8 * i
  | 0 => rfl
  | i + 1 => by
    simp only [doneT, List.length_append, doneT_length tms i, clear7, List.length_cons, List.length_nil]; lia

omit [XHost] in
theorem getD_app_left {l l' : List (BitVec 64)} {n : Nat} (h : n < l.length) :
    (l ++ l').getD n 0#64 = l.getD n 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem getD_app_right {l l' : List (BitVec 64)} {n : Nat} (h : l.length ≤ n) :
    (l ++ l').getD n 0#64 = l'.getD (n - l.length) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

omit [XHost] in
theorem getD_cons1 (c : BitVec 64) (l : List (BitVec 64)) (n : Nat) : (c :: l).getD (n + 1) 0#64 = l.getD n 0#64 :=
  rfl

omit [XHost] in
theorem doneE_getD (ows : List (BitVec 64)) (T : BitVec 64) :
    ∀ i j k, j < i → k < 4 → (doneE ows T i).getD (4 * j + k) 0#64 = (oeCopy ows (tmA T j) j).getD k 0#64
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, k, h, hk => by
    simp only [doneE]
    rcases Nat.lt_or_ge j i with hj | hj
    · rw [getD_app_left (by rw [doneE_length]; lia)]; exact doneE_getD ows T i j k hj hk
    · have e : j = i := by lia
      subst e
      rw [getD_app_right (by rw [doneE_length]; lia), doneE_length]
      congr 1; lia

omit [XHost] in
theorem setWidth_shl32 (y : BitVec 64) : BitVec.setWidth 32 (y <<< 32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  simp

omit [XHost] in
/-- **The new OUT stands for `ruleOutAll out`.** -/
theorem outRep_done (V : OutV) {out : List (CValH × TargetMajor × List Handle)} {ows tas : List (BitVec 64)}
    {tms : List (List (BitVec 64))} (h : OutRep V out ows tas tms) (T : BitVec 64) (hn : out.length < 2 ^ 64) :
    OutRep V (ruleOutAll out) (BitVec.ofNat 64 out.length :: doneE ows T out.length)
      ((List.range out.length).map (tmA T)) (tms.map clear7) := by
  obtain ⟨hl, _, htl, hml, hall⟩ := h
  have hro : (ruleOutAll out).length = out.length := by simp only [ruleOutAll, List.length_map]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, doneE_length, hro]; lia
  · simp only [List.getD_cons_zero, BitVec.toNat_ofNat, hro]; exact Nat.mod_eq_of_lt hn
  · simp only [List.length_map, List.length_range, hro]
  · simp only [List.length_map, hml, hro]
  · intro i hi
    rw [hro] at hi
    obtain ⟨hcv, h3, h8, htm, _⟩ := hall i hi
    have hg : (ruleOutAll out)[i] = (out[i].1, { out[i].2.1 with ctors := [] }, []) := by
      simp only [ruleOutAll, List.getElem_map]
    have e1 : (BitVec.ofNat 64 out.length :: doneE ows T out.length).getD (1 + 4 * i) 0#64 = ows.getD (1 + 4 * i) 0#64 := by
      have h0 := doneE_getD ows T _ i 0 hi (by lia)
      rw [Nat.add_zero] at h0
      rw [show 1 + 4 * i = (4 * i) + 1 by lia, getD_cons1, h0]
      simp only [oeCopy, List.getD_cons_zero]; congr 1; lia
    have e2 : (BitVec.ofNat 64 out.length :: doneE ows T out.length).getD (2 + 4 * i) 0#64 = ows.getD (2 + 4 * i) 0#64 := by
      rw [show 2 + 4 * i = (4 * i + 1) + 1 by lia, getD_cons1, doneE_getD ows T _ i 1 hi (by lia)]
      simp only [oeCopy, List.getD_cons_succ, List.getD_cons_zero]; congr 1; lia
    have e3 : (BitVec.ofNat 64 out.length :: doneE ows T out.length).getD (3 + 4 * i) 0#64 = tmA T i := by
      rw [show 3 + 4 * i = (4 * i + 2) + 1 by lia, getD_cons1, doneE_getD ows T _ i 2 hi (by lia)]
      simp only [oeCopy, List.getD_cons_succ, List.getD_cons_zero]
    have e4 : (BitVec.ofNat 64 out.length :: doneE ows T out.length).getD (4 + 4 * i) 0#64 = 0#64 := by
      rw [show 4 + 4 * i = (4 * i + 3) + 1 by lia, getD_cons1, doneE_getD ows T _ i 3 hi (by lia)]
      simp only [oeCopy, List.getD_cons_succ, List.getD_cons_zero]
    have e5 : ((List.range out.length).map (tmA T)).getD i 0#64 = tmA T i := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    have e6 : (tms.map clear7).getD i [] = clear7 (tms.getD i []) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by lia)]; rfl
    rw [hg, e1, e2, e3, e4, e5, e6]
    refine ⟨hcv, rfl, by simp only [clear7, List.length_cons, List.length_nil], V.tm_clear _ _ htm, ?_⟩
    have e7 : (lo32 (clear7 (tms.getD i [])) 7).toNat = 0 := by
      simp only [lo32, clear7, List.getD_cons_succ, List.getD_cons_zero, setWidth_shl32, BitVec.toNat_ofNat]
    rw [e7]; exact V.rh_nil

/-! ## Memory: the TMAJ views, the room's cells, the copies' words -/

omit [XHost] in
/-- The `i`-th TMAJ's view taken out of the list (and put back: an equation). -/
theorem tmajsRO_split : ∀ (tas : List (BitVec 64)) (tms : List (List (BitVec 64))) (i : Nat),
    i < tas.length → tas.length = tms.length →
    tmajsRO tas tms = (tmajsRO (tas.take i) (tms.take i) ∗ ((tas.getD i 0#64) ↦₆₄ᵣ* (tms.getD i [])) ∗
      tmajsRO (tas.drop (i + 1)) (tms.drop (i + 1)))
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hl => by simp at hl
  | a :: as, w :: ws, 0, _, _ => by
    simp only [tmajsRO, List.take_zero, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, emp_sepConj]
  | a :: as, w :: ws, i + 1, h, hl => by
    have h' : i < as.length := by simp only [List.length_cons] at h; lia
    have hl' : as.length = ws.length := by simp only [List.length_cons] at hl; lia
    simp only [tmajsRO, List.take_succ_cons, List.drop_succ_cons, getD_cons1]
    rw [tmajsRO_split as ws i h' hl']
    simp only [List.getD_cons_succ, sepConj_assoc]

omit [XHost] in
theorem addr_norm (b : BitVec 64) (m n : Nat) :
    b + BitVec.ofNat 64 m + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
/-- An OUT entry's 32 bytes as four cells, and the rest. -/
theorem mr32 (b : BitVec 64) (k : Nat) (hk : 32 * (k + 1) ≤ 2 ^ 64) :
    memRegion b (32 * (k + 1)) = (memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) (32 * k)) := by
  rw [show 32 * (k + 1) = 8 + (8 + (8 + (8 + 32 * k))) by lia,
    memRegion_split b 8 _ (by lia), memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia),
    memRegion_split _ 8 _ (by lia), addr_norm, addr_norm, addr_norm]

omit [XHost] in
/-- A TMAJ copy's 64 bytes as eight cells, and the rest. -/
theorem mr64 (b : BitVec 64) (k : Nat) (hk : 64 * (k + 1) ≤ 2 ^ 64) :
    memRegion b (64 * (k + 1)) = (memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) (64 * k)) := by
  rw [show 64 * (k + 1) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 64 * k))))))) by lia,
    memRegion_split b 8 _ (by lia), memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia),
    memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia),
    memRegion_split _ 8 _ (by lia), memRegion_split _ 8 _ (by lia),
    addr_norm, addr_norm, addr_norm, addr_norm, addr_norm, addr_norm, addr_norm]

omit [XHost] in
/-- The room `ib_alloc` hands back: the count word, the entries' bytes, the TMAJ copies' bytes. -/
theorem room_split (top : BitVec 64) (n : Nat) (hn : 96 * n + 8 ≤ 2 ^ 64) :
    memRegion top (96 * n + 8) = (memRegion top 8 ∗ memRegion (top + 8#64) (32 * n) ∗
      memRegion (top + BitVec.ofNat 64 (8 + 32 * n)) (64 * n)) := by
  rw [show 96 * n + 8 = 8 + (32 * n + 64 * n) by lia, memRegion_split top 8 _ (by lia),
    memRegion_split _ (32 * n) _ (by lia), addr_norm]

omit [XHost] in
theorem stepE (top b c : BitVec 64) (ows : List (BitVec 64)) (T : BitVec 64) (i : Nat)
    (hb : b = top + BitVec.ofNat 64 (8 + 32 * i)) :
    ((top ↦₆₄* (c :: doneE ows T i)) ∗ (b ↦₆₄* oeCopy ows (tmA T i) i)) =
      (top ↦₆₄* (c :: doneE ows T (i + 1))) := by
  rw [show c :: doneE ows T (i + 1) = (c :: doneE ows T i) ++ oeCopy ows (tmA T i) i from rfl,
    WordList.words_append, List.length_cons, doneE_length, hb, show 8 * (4 * i + 1) = 8 + 32 * i by lia]

omit [XHost] in
/-- One more TMAJ copy joins the copies' words. -/
theorem stepT (T b : BitVec 64) (tms : List (List (BitVec 64))) (i : Nat)
    (hb : b = T + BitVec.ofNat 64 (64 * i)) :
    ((T ↦₆₄* doneT tms i) ∗ (b ↦₆₄* clear7 (tms.getD i []))) = (T ↦₆₄* doneT tms (i + 1)) := by
  rw [show doneT tms (i + 1) = doneT tms i ++ clear7 (tms.getD i []) from rfl, WordList.words_append,
    doneT_length, hb, show 8 * (8 * i) = 64 * i by lia]

/-! ## The cuts -/

inductive Cut | entry | loop

abbrev iOf (x : Args) (s : MachineData) : Nat := x.out.length - s.regs.rbp.toBitVec.toNat

def LoopRegs (V : OutV) (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧ s.regs.rax.toBitVec = x.top ∧
    s.regs.rbp.toBitVec.toNat ≤ x.out.length ∧
    s.regs.rcx.toBitVec = x.a + BitVec.ofNat 64 (8 + 32 * iOf x s) ∧
    s.regs.rdx.toBitVec = x.top + BitVec.ofNat 64 (8 + 32 * iOf x s) ∧
    s.regs.r8.toBitVec = x.T + BitVec.ofNat 64 (64 * iOf x s) ∧
    t.regs.r14.toBitVec = x.S ∧ IbRoomOK x.base x.top x.lim ∧ OutRep V x.out x.ows x.tas x.tms ∧
    x.out.length < 2 ^ 40 ∧ x.nb ≤ x.lim.toNat - x.top.toNat ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
    IbRoomAcc x.S x.top x.lim ∧ RdOK x.a (8 * x.ows.length) ∧ TmajsAcc x.tas ∧
    StackArea x.lo t.regs.rsp.toBitVec

def Body (x : Args) (s : MachineData) : SepProp :=
  IbRoom x.S x.base (x.top + BitVec.ofNat 64 x.nb) x.lim ∗ (x.a ↦₆₄ᵣ* x.ows) ∗ tmajsRO x.tas x.tms ∗
    (x.top ↦₆₄* (BitVec.ofNat 64 x.out.length :: doneE x.ows x.T (iOf x s))) ∗
    memRegion s.regs.rdx.toBitVec (32 * s.regs.rbp.toBitVec.toNat) ∗
    (x.T ↦₆₄* doneT x.tms (iOf x s)) ∗ memRegion s.regs.r8.toBitVec (64 * s.regs.rbp.toBitVec.toNat)

def cuts (V : OutV) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_rule_out_all" | .loop => "ib_rule_out_all__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (roC V).args x s ∧ (roC V).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs V x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((roC V).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ (Body x s ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rbp.toBitVec.toNat

set_option maxHeartbeats 4000000 in
theorem wpS_copy {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {ws tm : List (BitVec 64)}
    (h : P ⊢ (u.regs.rcx.toBitVec ↦₆₄ᵣ* ws) ∗ (ws.getD 2 0#64 ↦₆₄ᵣ* tm) ∗
      (memRegion u.regs.rdx.toBitVec 8 ∗ memRegion (u.regs.rdx.toBitVec + 8#64) 8 ∗ memRegion (u.regs.rdx.toBitVec + 16#64) 8 ∗ memRegion (u.regs.rdx.toBitVec + 24#64) 8) ∗
      (memRegion u.regs.r8.toBitVec 8 ∗ memRegion (u.regs.r8.toBitVec + 8#64) 8 ∗ memRegion (u.regs.r8.toBitVec + 16#64) 8 ∗ memRegion (u.regs.r8.toBitVec + 24#64) 8 ∗
        memRegion (u.regs.r8.toBitVec + 32#64) 8 ∗ memRegion (u.regs.r8.toBitVec + 40#64) 8 ∗ memRegion (u.regs.r8.toBitVec + 48#64) 8 ∗ memRegion (u.regs.r8.toBitVec + 56#64) 8) ∗ F)
    (hc : RdOK u.regs.rcx.toBitVec (8 * ws.length)) (h9 : RdOK (ws.getD 2 0#64) (8 * tm.length))
    (hd : WrOK u.regs.rdx.toBitVec 32) (h8 : WrOK u.regs.r8.toBitVec 64) (hl : 2 < ws.length) (ht : tm.length = 8)
    (k : ∀ st, wpS rest Q E { u with
        regs := { u.regs with
          rsi := .ofBitVec (BitVec.setWidth 64 (hi32 tm 7) <<< 32)
          rdi := .ofBitVec (ws.getD 1 0#64)
          r9 := .ofBitVec (ws.getD 2 0#64) }
        status := st }
      (Satisfies ((u.regs.rcx.toBitVec ↦₆₄ᵣ* ws) ∗ (ws.getD 2 0#64 ↦₆₄ᵣ* tm) ∗
        ((u.regs.rdx.toBitVec ↦₆₄ ws.getD 0 0#64) ∗ ((u.regs.rdx.toBitVec + 8#64) ↦₆₄ ws.getD 1 0#64) ∗ ((u.regs.rdx.toBitVec + 16#64) ↦₆₄ u.regs.r8.toBitVec) ∗ ((u.regs.rdx.toBitVec + 24#64) ↦₆₄ 0#64)) ∗
        ((u.regs.r8.toBitVec ↦₆₄ tm.getD 0 0#64) ∗ ((u.regs.r8.toBitVec + 8#64) ↦₆₄ tm.getD 1 0#64) ∗ ((u.regs.r8.toBitVec + 16#64) ↦₆₄ tm.getD 2 0#64) ∗
          ((u.regs.r8.toBitVec + 24#64) ↦₆₄ tm.getD 3 0#64) ∗ ((u.regs.r8.toBitVec + 32#64) ↦₆₄ tm.getD 4 0#64) ∗ ((u.regs.r8.toBitVec + 40#64) ↦₆₄ tm.getD 5 0#64) ∗ ((u.regs.r8.toBitVec + 48#64) ↦₆₄ tm.getD 6 0#64) ∗
          ((u.regs.r8.toBitVec + 56#64) ↦₆₄ BitVec.setWidth 64 (hi32 tm 7) <<< 32)) ∗ F))) :
    wpS (⸨prog|
      movq 0(%rcx), %rsi
      movq 8(%rcx), %rdi
      movq 16(%rcx), %r9
      movq %rsi, 0(%rdx)
      movq %rdi, 8(%rdx)
      movq %r8, 16(%rdx)
      movq $0, 24(%rdx)
      movq 0(%r9), %rsi
      movq %rsi, 0(%r8)
      movq 8(%r9), %rsi
      movq %rsi, 8(%r8)
      movq 16(%r9), %rsi
      movq %rsi, 16(%r8)
      movq 24(%r9), %rsi
      movq %rsi, 24(%r8)
      movq 32(%r9), %rsi
      movq %rsi, 32(%r8)
      movq 40(%r9), %rsi
      movq %rsi, 40(%r8)
      movq 48(%r9), %rsi
      movq %rsi, 48(%r8)
      movl 60(%r9), %esi
      shlq $32, %rsi
      movq %rsi, 56(%r8)⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 24
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

set_option maxHeartbeats 4000000 in
theorem r_loop (V : OutV) {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V x R ra t).Region ((roC V).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hT, hal16, h12, h13, h14, h15, hdf, hkept, hax, hbp, hcx, hdx, hr8, hS, hok, hrep, hn40, hnb, hlo,
    hrA, hrW, htA, hsa⟩ := hpre
  simp only [Body]
  generalize hiq : iOf x s = i at hcx hdx hr8 ⊢
  have hiq' : x.out.length - s.regs.rbp.toBitVec.toNat = i := hiq
  have hTn := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
  have hrs : RdOK s.regs.rsp.toBitVec 32 := hr32.within (by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrep' := hrep
  obtain ⟨hl, hw0, htl, hml, hall⟩ := hrep'
  by_cases hz : s.regs.rbp.toBitVec = 0#64
  · have hz0 : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz]; rfl
    have hin : i = x.out.length := by lia
    xstep 3
    all_goals try (exfalso; exact ‹(s.regs.rbp.toBitVec == 0#64) = false› ▸ (by simp [hz]))
    xrun hk
    xend
    have hs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := by rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, h12, h13, h14, h15⟩, sysv_ret_mem (by decide) ?_⟩, hkept,
      ⟨hax, outRep_done V hrep x.T (by lia), by have : x.nb = 96 * x.out.length + 8 := rfl; lia⟩⟩
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [roC, MachineData.noMem]
      rw [hz0, hin] at hm
      rw [hs, show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
      simp only [Nat.mul_zero, memRegion_zero, emp_sepConj, sepConj_emp] at hm
      rw [memRegion_zero, split24 (by lia),
        split8 (r := t.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
  · have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hz
      · exact h
    have hi : i < x.out.length := by lia
    obtain ⟨hcv, h3, h8, htm, hrh⟩ := hall _ hi
    have hlen1 : (x.ows.take (1 + 4 * i)).length = 1 + 4 * i := by rw [List.length_take]; lia
    rw [wordsRO_split x.a x.ows (1 + 4 * i), hlen1, show 8 * (1 + 4 * i) = 8 + 32 * i by lia, ← hcx]
    have hrc : RdOK s.regs.rcx.toBitVec (8 * (x.ows.drop (1 + 4 * i)).length) := by
      rw [hcx, List.length_drop]; exact hrW.sub _ _ (by lia)
    have hlenc : 2 < (x.ows.drop (1 + 4 * i)).length := by rw [List.length_drop]; lia
    have h3' : (x.ows.drop (1 + 4 * i)).getD 2 0#64 = x.tas.getD i 0#64 := by
      rw [getD_drop', ← h3]; congr 1; lia
    rw [tmajsRO_split x.tas x.tms i (by lia) (by lia), ← h3']
    have hr9 : RdOK ((x.ows.drop (1 + 4 * i)).getD 2 0#64) (8 * (x.tms.getD i []).length) := by
      rw [h3', h8]; exact htA _ (by lia)
    have hk1 : s.regs.rbp.toBitVec.toNat = (s.regs.rbp.toBitVec.toNat - 1) + 1 := by lia
    have hnb' : x.nb = 96 * x.out.length + 8 := rfl
    rw [hk1, mr32 _ _ (by lia), mr64 _ _ (by lia)]
    have hwd : WrOK s.regs.rdx.toBitVec 32 := by
      rw [hdx]; exact hrA.2.2.2.sub _ _ (by lia)
    have hw8 : WrOK s.regs.r8.toBitVec 64 := by
      rw [hr8]
      rw [show x.T + BitVec.ofNat 64 (64 * i) = x.top + BitVec.ofNat 64 (8 + 32 * x.out.length + 64 * i)
        by simp only [Args.T]; rw [addr_norm]]
      exact hrA.2.2.2.sub _ _ (by lia)
    xstep 3
    · exact absurd (by assumption) hz
    refine wpS_copy (ws := x.ows.drop (1 + 4 * i)) (tm := x.tms.getD i []) (F := ?FF) (by xent) hrc hr9 hwd hw8 hlenc h8 ?_
    intro st
    xrun hk
    have hb1 : (s.regs.rbp.toBitVec - 1#64).toNat = s.regs.rbp.toBitVec.toNat - 1 := by
      have := s.regs.rbp.toBitVec.isLt
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    have hi1 : x.out.length - (s.regs.rbp.toBitVec.toNat - 1) = i + 1 := by lia
    xcut .loop
    · refine ⟨hT, hal16, h12, h13, h14, h15, hdf, hkept, hax, ?_, ?_, ?_, ?_, hS, hok, hrep, hn40, hnb, hlo, hrA,
        hrW, htA, hsa⟩
      · show (s.regs.rbp.toBitVec - 1#64).toNat ≤ _; lia
      · show s.regs.rcx.toBitVec + 32#64 =
          x.a + BitVec.ofNat 64 (8 + 32 * (x.out.length - (s.regs.rbp.toBitVec - 1#64).toNat))
        rw [hb1, hi1, hcx, addr_norm, show 8 + 32 * i + 32 = 8 + 32 * (i + 1) by lia]
      · show s.regs.rdx.toBitVec + 32#64 =
          x.top + BitVec.ofNat 64 (8 + 32 * (x.out.length - (s.regs.rbp.toBitVec - 1#64).toNat))
        rw [hb1, hi1, hdx, addr_norm, show 8 + 32 * i + 32 = 8 + 32 * (i + 1) by lia]
      · show s.regs.r8.toBitVec + 64#64 =
          x.T + BitVec.ofNat 64 (64 * (x.out.length - (s.regs.rbp.toBitVec - 1#64).toNat))
        rw [hb1, hi1, hr8, addr_norm, show 64 * i + 64 = 64 * (i + 1) by lia]
    · simp only [Body, iOf, hb1, hi1]
      rw [← stepE x.top s.regs.rdx.toBitVec _ x.ows x.T i hdx, ← stepT x.T s.regs.r8.toBitVec x.tms i hr8,
        wordsRO_split x.a x.ows (1 + 4 * i), hlen1, show 8 * (1 + 4 * i) = 8 + 32 * i by lia, ← hcx,
        tmajsRO_split x.tas x.tms i (by lia) (by lia), ← h3']
      simp only [oeCopy, clear7, tmA, ← hr8, hi32] 
      simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp,
        getD_drop', Nat.add_zero, show 2 + 4 * i = 1 + 4 * i + 1 by lia] at hm ⊢
      xsep hm
    · rw [hb1]; lia

theorem wpS_pure_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

omit [XHost] in
theorem nb_bits {w : BitVec 64} {n : Nat} (hw : w.toNat = n) (hn : n < 2 ^ 40) :
    (w <<< 6 + w <<< 5 + 8#64).toNat = 96 * n + 8 := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem round8_nb (n : Nat) : round8 (96 * n + 8) = 96 * n + 8 := by
  show (96 * n + 8 + 7) / 8 * 8 = 96 * n + 8
  lia

set_option maxHeartbeats 4000000 in
theorem r_entry (V : OutV) {k : Nat} (hk : XInfixAt code k)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V x R ra t).Region ((roC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, hdi, hok, hrep, hn40, hlo⟩, ⟨hrA, hrW, htA, hsa⟩, hstk⟩ := hpre
  have hrep' := hrep
  obtain ⟨hl, hw0, htl, hml, hall⟩ := hrep'
  simp only [roC]
  rw [← h14, ← hdi]
  rw [← h14] at hrA
  rw [← hdi] at hrW
  have hT := s.regs.rsp.toBitVec.isLt
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
  rw [← hsp, split24 (by lia),
    split8 (r := s.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have hlen0 : 0 < x.ows.length := by lia
  xrun hk
  xcallHe ha with (⟨x.base, x.top, x.lim⟩ : AllocArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hok
  case hacc =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact hrA
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hr32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [ibAllocC, afterCall, MachineData.noMem] at hres
    obtain ⟨hrax, hrdi⟩ := hres
    simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_assoc,
      sepConj_pure_left_comm]
    apply wpS_pure_front
    intro ⟨hle, _⟩
    have hw0' : x.ows.getD 0 0#64 = BitVec.ofNat 64 x.out.length := by
      apply BitVec.eq_of_toNat_eq; rw [hw0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hnbv := nb_bits hw0 hn40
    rw [hnbv, round8_nb, room_split _ _ (by lia)]
    rw [hnbv] at hle
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hrax]
    have hwt : WrOK s'.regs.rax.toBitVec 8 := by
      rw [hrax]; have h := hrA.2.2.2.sub 0 8 (by lia); simpa using h
    have hr8e : x.top + 8#64 + x.ows.getD 0 0#64 <<< 5 = x.top + BitVec.ofNat 64 (8 + 32 * x.out.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw0, BitVec.toNat_ofNat]
      lia
    xrun hk
    xcut .loop
    · refine ⟨?_, ?_, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hrax, ?_, ?_,
        ?_, ?_, ?_, hok, hrep, hn40, hle, ?_, h14 ▸ hrA, hdi ▸ hrW, htA, hsp ▸ hsa⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (x.ows.getD 0 0#64).toNat ≤ x.out.length
        rw [hw0]; exact Nat.le_refl _
      · show s.regs.rdi.toBitVec + 8#64 = x.a + BitVec.ofNat 64 (8 + 32 * (x.out.length - (x.ows.getD 0 0#64).toNat))
        rw [hw0, Nat.sub_self, hdi]
      · show s'.regs.rax.toBitVec + 8#64 =
          x.top + BitVec.ofNat 64 (8 + 32 * (x.out.length - (x.ows.getD 0 0#64).toNat))
        rw [hw0, Nat.sub_self, hrax]
      · show s'.regs.rax.toBitVec + 8#64 + x.ows.getD 0 0#64 <<< 5 =
          x.top + BitVec.ofNat 64 (8 + 32 * x.out.length) + BitVec.ofNat 64 (64 * (x.out.length - (x.ows.getD 0 0#64).toNat))
        rw [hrax, hr8e, hw0, Nat.sub_self]; simp
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsp]; exact hlo
    · rw [hsaved.1, hsaved.2.1, hrax, h14, hw0', hdi] at hm
      simp only [Body, iOf, Args.nb, hw0, Nat.sub_self, doneE, doneT, pointsToWords64_cons, pointsToWords64_nil,
        sepConj_emp, emp_sepConj]
      rw [hrax, hr8e]
      xsep hm
    · exact BitVec.isLt _

theorem ro_meets_code (V : OutV) {k : Nat} (hk : XInfixAt code k)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (roC V).Meets 0 (Kraken.Labels.label! "ib_rule_out_all") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label
    (fun | .entry => r_entry V hk ha x R ra t | .loop => r_loop V hk x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F11.OutAll
