import ConLecheX86Text.Lvl1
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M1.LinkBase
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Prove.Lvl.Zeroness

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

def b0 : Program := ⸨prog|
lvl_zeroness:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl $1, %ebp⸩

def b1 : Program := ⸨prog|
lvl_zeroness__loop:
  movzbl (%r15, %rbx, 8), %eax
  cmpl $18, %eax
  jz lvl_zeroness__max
  cmpl $19, %eax
  jz lvl_zeroness__imax
  cmpl $17, %eax
  jz lvl_zeroness__never
  cmpl $16, %eax
  jz lvl_zeroness__zero
  cmpl $20, %eax
  jnz cl_exhausted
  movl $2, %eax
  jmp lvl_zeroness__out⸩

def b2 : Program := ⸨prog|
lvl_zeroness__zero:
  movl %ebp, %eax
  jmp lvl_zeroness__out⸩

def b3 : Program := ⸨prog|
lvl_zeroness__never:
  xorl %eax, %eax
  jmp lvl_zeroness__out⸩

def b4 : Program := ⸨prog|
lvl_zeroness__imax:
  movl 12(%r15, %rbx, 8), %ebx
  jmp lvl_zeroness__loop⸩

def b5 : Program := ⸨prog|
lvl_zeroness__max:
  movl 8(%r15, %rbx, 8), %edi
  call lvl_zeroness
  testl %eax, %eax
  jz lvl_zeroness__out
  cmpl %eax, %ebp
  cmovb %eax, %ebp
  movl 12(%r15, %rbx, 8), %ebx
  jmp lvl_zeroness__loop⸩

def b6 : Program := ⸨prog|
lvl_zeroness__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Lvl1.fn.lvl_zeroness := by rfl

/-! ## The value: the zero-ness class -/

/-- The class of a `PropWhen`: `0` never zero, `1` always zero, `2` zero exactly when some parameters are. -/
def zcode : PropWhen → Nat
  | .never => 0
  | .ifAllZero [] => 1
  | .ifAllZero (_ :: _) => 2

theorem zo_zero : Level.zeronessOf .zero = .ifAllZero [] := rfl
theorem zo_succ (a : Level) : Level.zeronessOf (.succ a) = .never := rfl
theorem zo_param (n : Name) : Level.zeronessOf (.param n) = .ifAllZero [n] := rfl
theorem zo_max (a b : Level) : Level.zeronessOf (.max a b) = (Level.zeronessOf a).inter (Level.zeronessOf b) := rfl
theorem zo_imax (a b : Level) : Level.zeronessOf (.imax a b) = Level.zeronessOf b := rfl
theorem inter_nv (q : PropWhen) : PropWhen.inter .never q = .never := rfl
theorem inter_iz_nv (ps : List Name) : PropWhen.inter (.ifAllZero ps) .never = .never := rfl
theorem inter_iz_iz (ps qs : List Name) :
    PropWhen.inter (.ifAllZero ps) (.ifAllZero qs) = .ifAllZero (ps ++ qs) := rfl

/-- The zero-ness class of a level: what `lvl_zeroness` answers. -/
def zclass (l : Level) : Nat := zcode (Level.zeronessOf l)

theorem zcode_le (p : PropWhen) : zcode p ≤ 2 := by
  rcases p with _ | _ | _ <;> simp [zcode]

theorem zclass_le (l : Level) : zclass l ≤ 2 := zcode_le _

/-- `0` exactly when `(zeronessOf l).isNever`. -/
theorem zclass_eq_zero_iff (l : Level) : zclass l = 0 ↔ (Level.zeronessOf l).isNever = true := by
  unfold zclass
  rw [PropWhen.isNever_iff]
  rcases Level.zeronessOf l with _ | _ | _ <;> simp [zcode]

/-- `1` exactly when `isAlwaysZero l`. -/
theorem zclass_eq_one_iff (l : Level) : zclass l = 1 ↔ Level.isAlwaysZero l = true := by
  have e : ∀ p : PropWhen, (zcode p = 1 ↔ (match p with | .ifAllZero [] => true | _ => false) = true) := by
    intro p; rcases p with _ | _ | _ <;> simp [zcode]
  exact e (Level.zeronessOf l)

theorem zcode_inter (p q : PropWhen) :
    zcode (p.inter q) = if zcode p = 0 ∨ zcode q = 0 then 0 else max (zcode p) (zcode q) := by
  rcases p with _ | ps <;> rcases q with _ | qs <;> simp only [inter_nv, inter_iz_nv, inter_iz_iz, zcode]
  · simp
  · simp
  · simp
  · rcases ps with _ | _ <;> rcases qs with _ | _ <;> simp [zcode]

/-- The loop's combination: `acc` stands for the `max`-left parts already read (none of them never zero). -/
def comb (acc c : Nat) : Nat := if c = 0 then 0 else max acc c

theorem comb_one {c : Nat} (h : c ≤ 2) : comb 1 c = c := by
  unfold comb; split <;> omega

theorem comb_zero (acc : Nat) : comb acc 0 = 0 := by simp [comb]

theorem comb_max {acc c d : Nat} (hc : c ≠ 0) :
    comb acc (if c = 0 ∨ d = 0 then 0 else max c d) = comb (max acc c) d := by
  unfold comb
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hc, hd, or_self, ite_false]
    split <;> omega

theorem zclass_zero : zclass .zero = 1 := rfl
theorem zclass_succ (a : Level) : zclass (.succ a) = 0 := rfl
theorem zclass_param (n : Name) : zclass (.param n) = 2 := rfl
theorem zclass_imax (a b : Level) : zclass (.imax a b) = zclass b := rfl
theorem zclass_max (a b : Level) :
    zclass (.max a b) = if zclass a = 0 ∨ zclass b = 0 then 0 else max (zclass a) (zclass b) :=
  zcode_inter _ _

/-! ## Reading a level node in the arena -/

/-- A level node `h` of the store: its header byte is its tag, its words `h + 1` hold its fields, and it lies
inside the arena words. -/
theorem lnode {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {h : Nat} {v : NodeL}
    (hv : st.viewL? h = some v) :
    h + 3 ≤ ws.length ∧ fld (ws.getD h 0) 0 8 = tagOf (.l v) ∧ FieldsOK ws h (.l v) := by
  delta Store.viewL? Store.node? at hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv; simp at hv
  · rw [he] at hv
    have hn : ent.node = .l v := by
      simp only [Option.map_some] at hv
      split at hv <;> simp_all
    have hsp := hwf.span h ent he
    obtain ⟨hhd, hfo⟩ := har.node h ent he
    rw [hn] at hsp hhd hfo
    refine ⟨?_, hhd.tag, hfo⟩
    have := hwf.top_le
    have h2 : h + 3 ≤ st.top := by simpa [Node.words] using hsp.2
    rw [har.len]; exact Nat.le_trans h2 this

/-! ## The contract -/

/-- The ghost values of a call: the state block `S`, the arena `B` and its words, the store, the stack area's
bottom `lo` and the limit word `lim`, the handle and its level. -/
structure Args where
  S : BitVec 64
  B : BitVec 64
  st : Store
  ws : List (BitVec 64)
  lo : BitVec 64
  lim : BitVec 64
  u : Nat
  l : Level

/-- The memory of a call: the arena (read only), the limit word, and the stack area from `lo` up to `rsp`. -/
def Cells (x : Args) (rsp : BitVec 64) : SepProp :=
  (x.B ↦₆₄* x.ws) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The static facts of a call (no register). -/
def Stat (x : Args) : Prop :=
  x.st.WF ∧ ArenaOK x.st x.ws ∧ x.st.decodeL x.u = some x.l ∧ x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

def zC : Contract Args where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.u ∧ Stat x
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (zclass x.l)
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.B (8 * x.ws.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def zBelow (n : Nat) : Contract Args :=
  { zC with args := fun x t => zC.args x t ∧ x.u < n }

/-! ## The stack area -/

omit [XHost] in
/-- The top 8 bytes of a stack area `[lo, r)` beside the rest `[lo, r - 8)`. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The function's three frame words at the top of the stack area. -/
theorem split24 {lo T : BitVec 64} (h : lo.toNat + 24 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion lo ((T - 24#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e8 : (T - 8#64).toNat = T.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e16 : (T - 16#64).toNat = T.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : T - 8#64 - 8#64 = T - 16#64 := by bv_omega
  have e2 : T - 16#64 - 8#64 = T - 24#64 := by bv_omega
  rw [split8 (by omega), split8 (r := T - 8#64) (by omega), e1, split8 (r := T - 16#64) (by omega), e2]

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (zBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-! ## The tag read -/

omit [XHost] in
/-- The tag byte the loop reads (`movzbl (%r15,%rbx,8), %eax` and the 32-bit compares), as the normaliser writes it. -/
theorem tagX {ws : List (BitVec 64)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (ht : Store.fld (ws.getD h 0) 0 8 = c) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD ((r * 8#64).toNat / 8) 0#64)) = BitVec.ofNat 32 c := by
  have e : (r * 8#64).toNat / 8 = h := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  delta Store.fld at ht
  have : c < 256 := by rw [← ht]; exact Nat.mod_lt _ (by decide)
  rw [← ht]; simp

omit [XHost] in
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The return of the function (`addq $8, %rsp; popq %rbp; popq %rbx; ret`), from the loop's frame at `r` (the
entry's `rsp - 24`): the System V return with the stack area whole again. -/
theorem z_ret {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (zclass x.l)) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗
        (((x.B ↦₆₄* x.ws) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (zBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; bv_omega, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [zBelow, zC, Cells, MachineData.noMem]
  rw [memRegion_zero, split24 (by omega), hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by bv_omega
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by bv_omega
  have e3 : r + 24#64 - 24#64 = r := by bv_omega
  rw [e1, e2, e3]
  xsep hm

omit [XHost] in
/-- The high half of word `h + 1` (`movl 12(%r15,%rbx,8), %ebx`), as the normaliser writes it. -/
theorem hi_half {ws : List (BitVec 64)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : ws.getD (h + 1) 0 = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (r.toNat + 1) 0#64 >>> 32))).toNat = b := by
  rw [hr, show (0#64 : BitVec 64) = 0 from rfl, hf]
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have : a + b * 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- The low half of word `h + 1` (`movl 8(%r15,%rbx,8), %edi`), as the normaliser writes it. -/
theorem lo_half {ws : List (BitVec 64)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : ws.getD (h + 1) 0 = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hh : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((r * 8#64 + 8#64).toNat / 8) 0#64))).toNat % 2 ^ 32 = a := by
  have e : (r * 8#64 + 8#64).toNat / 8 = h + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e, show (0#64 : BitVec 64) = 0 from rfl, hf]
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The cut table -/

inductive Cut | entry | loop

/-- At the loop head (`rsp` = the entry's `rsp - 24`): the handle `h` in `rbx` with its level `lh`, the
accumulated class `acc` in `rbp`, and `zclass l = comb acc (zclass lh)`. -/
def LoopRegs (n : Nat) (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ Stat x ∧ x.u < n ∧
  RdOK x.B (8 * x.ws.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
  ∃ (h : Nat) (lh : Level) (acc : Nat), s.regs.rbx.toBitVec.toNat = h ∧ s.regs.rbp.toBitVec.toNat = acc ∧
    h ≤ x.u ∧ x.st.decodeL h = some lh ∧ (acc = 1 ∨ acc = 2) ∧ zclass x.l = comb acc (zclass lh)

def cuts (n : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_zeroness" | .loop => "lvl_zeroness__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (zBelow n).args x s ∧ (zBelow n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((zBelow n).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ (Cells x s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rbx.toBitVec.toNat

theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((zBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hst⟩, hun⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [zBelow, zC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    obtain ⟨hwf, har, hdl, hlim⟩ := hst
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by omega)
    rw [← hsp, split24 (by omega)]
    xrun hk
    xcut .loop
    · obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      unfold LoopRegs
      refine ⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, ⟨hwf, har, hdl, hlim⟩, hun, hrB, h14 ▸ hrS,
        hsp ▸ hsa, ?_, ?_, ?_, x.u, x.l, 1, ?_, rfl, Nat.le_refl _, hdl, Or.inl rfl,
        (comb_one (zclass_le _)).symm⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [hsp]; bv_omega
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        bv_omega
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hr32
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]; exact hw32
      · rw [← hsp]; omega

      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.u
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by omega)]
        exact hdi
    · obtain ⟨hbx, hbp, -, -, -, -⟩ := hsaved
      simp only [Cells]
      rw [← hbx, ← hbp, ← h14, ← h15]
      xsep hm
    · have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
      omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hrec : (zBelow n).Meets 0 (Kraken.Labels.label! "lvl_zeroness")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((zBelow (n + 1)).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, h, lh, acc, hbx, hbp, hhu, hdh, hacc, hinv⟩ := hpre
  simp only [Cells]
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  have hcap := hwf.cap_le
  have hlenc := har.len
  rcases lh with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | p
  ·
    have hv := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : Store.fld (x.ws.getD h 0) 0 8 = 16 := htag
    have hj : s.regs.rbx.toBitVec.toNat < x.ws.length := by omega
    have hX := tagX (ws := x.ws) hbx (by omega) htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp]
      rw [hinv, zclass_zero]
      rcases hacc with rfl | rfl <;> decide
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : Store.fld (x.ws.getD h 0) 0 8 = 17 := htag
    have hj : s.regs.rbx.toBitVec.toNat < x.ws.length := by omega
    have hX := tagX (ws := x.ws) hbx (by omega) htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · rw [hinv, zclass_succ, comb_zero]
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : Store.fld (x.ws.getD h 0) 0 8 = 18 := htag
    replace hfo : x.ws.getD (h + 1) 0 = pack a b := hfo
    have hj : s.regs.rbx.toBitVec.toNat < x.ws.length := by omega
    have hX := tagX (ws := x.ws) hbx (by omega) htag
    have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    have hh : h < 2 ^ 32 := by omega
    have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hsa.2.1; rw [hsp] at hlo32 this ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; omega
    rw [split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with (⟨x.S, x.B, x.st, x.ws, x.lo, x.lim, a, l1⟩ : Args) (frame := F)
    case hd => decide
    case hmem =>
      simp only [zBelow, zC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [zBelow, zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hS, hB, lo_half hbx hfo (by omega) (by omega) hh, hwf, har, hda, hlim⟩, by omega⟩
    case hacc =>
      simp only [zBelow, zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by omega)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [zBelow, zC, afterCall, MachineData.noMem] at hres
      simp only [zBelow, zC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      have hc := zclass_le l1
      have e1 : (BitVec.setWidth 32 s.regs.rbp.toBitVec).toNat = acc := by
        simp only [BitVec.toNat_setWidth, hbp]; omega
      have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = zclass l1 := by
        rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hbn := hi_half hbx hfo (by omega) (by omega)
      xrun hk
      ·
        have hc0 : zclass l1 ≠ 0 := by
          intro h0
          have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          rw [hres, h0] at h1
          exact absurd h1 (by decide)
        have hbp' : (BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 32 s'.regs.rax.toBitVec) = true then BitVec.setWidth 32 s'.regs.rax.toBitVec
            else BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = max acc (zclass l1) := by
          rw [BitVec.toNat_setWidth]
          split
          · rename_i hu
            simp only [BitVec.ult, e1, e2, decide_eq_true_eq] at hu
            rw [e2]; omega
          · rename_i hu
            simp only [BitVec.ult, e1, e2, decide_eq_true_eq] at hu
            rw [e1]; omega
        xcut .loop
        · unfold LoopRegs
          exact ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB,
            hS ▸ hrS, hsa, hr40, hw40, hlo32, b, l2, max acc (zclass l1), hbn, hbp', by omega, hdb,
            by omega, by rw [hinv, zclass_max, comb_max hc0]⟩
        · simp only [Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          rw [← hS, ← hB]
          xsep hm
        · rw [hbn, hbx]; exact hb
      ·
        have hc0 : zclass l1 = 0 := by
          have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          have h2 := congrArg BitVec.toNat h1
          rw [e2] at h2
          exact h2
        xend
        refine z_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = _
          rw [hres, hinv, zclass_max, hc0]
          simp only [true_or, ite_true, comb_zero]
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by omega)]
          rw [← hS, ← hB]
          xsep hm

  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : Store.fld (x.ws.getD h 0) 0 8 = 19 := htag
    replace hfo : x.ws.getD (h + 1) 0 = pack a b := hfo
    have hj : s.regs.rbx.toBitVec.toNat < x.ws.length := by omega
    have hX := tagX (ws := x.ws) hbx (by omega) htag
    have n18 := tagNe hX 18; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20

    xrun hk
    have hh : h < 2 ^ 32 := by omega
    have hbn := hi_half hbx hfo (by omega) (by omega)
    xcut .loop
    · unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB, hS ▸ hrS,
        hsa, hr40, hw40, hlo32, b, l2, acc, hbn, hbp, by omega, hdb, hacc, by rw [hinv, zclass_imax]⟩
    · simp only [Cells]; rw [← hS, ← hB]; xsep hm
    · rw [hbn, hbx]; exact hb

  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : Store.fld (x.ws.getD h 0) 0 8 = 20 := htag
    have hj : s.regs.rbx.toBitVec.toNat < x.ws.length := by omega
    have hX := tagX (ws := x.ws) hbx (by omega) htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n17 := tagNe hX 17
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · rw [hinv, zclass_param]
      rcases hacc with rfl | rfl <;> rfl
    · rw [← hS, ← hB]; exact hm

/-! ## The whole function, by induction on the handle -/

/-- Every call whose handle is below `n` meets the contract: the recursive call (on the left child of a `max`
node, a smaller handle) is the induction hypothesis. -/
theorem meets_below {k : Nat} (hk : XInfixAt code k) :
    ∀ n, (zBelow n).Meets 0 (Kraken.Labels.label! "lvl_zeroness")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun | .entry => r_entry hk (n + 1) x R ra t | .loop => r_loop hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem zC_meets_code {k : Nat} (hk : XInfixAt code k) : zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk (x.u + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

/-- **`lvl_zeroness` meets its contract.** The code the reader reads from the pinned text of `lvl_zeroness`, placed anywhere in any host program, meets `zC` with no stack reservation (the
function checks its own stack against the limit word at `56(%r14)`): for every store `st` whose image `ws` is
in memory at `r15` (`ArenaOK`, `WF`) and every handle `u` in `edi` that decodes to a level `l`, with the stack
area `[lo, rsp)` handed over and `lo + 32 ≤ lim`, the call returns with the System V registers kept and
`rax = zclass l` (0: `(zeronessOf l).isNever`, 1: `isAlwaysZero l`, 2: otherwise), the arena, the limit word
and the stack area as they were (any contents in the area); or it ends at `cl_exhausted` (`GiveUpAt`). -/
theorem lvl_zeroness_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Lvl1.fn.lvl_zeroness k) :
    zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") :=
  zC_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Lvl.Zeroness
