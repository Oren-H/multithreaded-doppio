import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import ConLecheX86.Isa.Bits
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.DivmodCuts
import ConLecheX86.F2.Prove.Nat.DivWords.Code
import ConLecheX86.F2.Prove.Nat.DivWords.Guess
import ConLecheX86.F2.Prove.Nat.DivWords.Pass

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-- The dividend of the digit of place `j`: the next word of `a` below the remainder `Rl`. -/
abbrev dvd (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) : List (BitVec 64) := x.a.getD j 0#64 :: Rl

/-- Its low `n` words: the window. -/
abbrev low (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) : List (BitVec 64) := (dvd x j Rl).take x.b.length

/-- Its top word. -/
abbrev topW (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) : BitVec 64 := (dvd x j Rl).getD x.b.length 0#64

/-- The window's address. -/
abbrev winA (x : DivArgs) (j : Nat) : BitVec 64 := x.pq + BitVec.ofNat 64 (8 * j)

/-- The end of `b`, and of a window. -/
abbrev endA (x : DivArgs) (p : BitVec 64) : BitVec 64 := p + BitVec.ofNat 64 (8 * x.b.length)

/-- The words above the window: the digits already found, then the caller's. -/
abbrev above (x : DivArgs) (j : Nat) (Q : List (BitVec 64)) : List (BitVec 64) := Q.take (x.mw - 1 - j) ++ x.q.drop x.a.length

/-- The words of the quotient's buffer behind the last digit. -/
abbrev qLast (x : DivArgs) (Q W : List (BitVec 64)) : List (BitVec 64) := W.take (x.b.length - 1) ++ (Q.take x.mw ++ x.q.drop x.a.length)

/-- The words of the remainder's buffer behind the last digit, before the remainder goes there. -/
abbrev rLast (x : DivArgs) : List (BitVec 64) :=
  BitVec.ofNat 64 x.b.length :: 0#64 :: BitVec.ofNat 64 x.mw :: x.r.drop 3

inductive Cut
  | entry | sLoop | wLoop | cLoop
  | digit (j : Nat) (Q Rl : List (BitVec 64))
  | guess (j : Nat) (Q Rl : List (BitVec 64))
  | sub4 (j : Nat) (Q Rl : List (BitVec 64)) (k : Nat)
  | sub (j : Nat) (Q Rl : List (BitVec 64)) (k : Nat)
  | top (j : Nat) (Q Rl : List (BitVec 64))
  | add (j : Nat) (Q Rl W : List (BitVec 64)) (u k : Nat)
  | right (j : Nat) (Q Rl W : List (BitVec 64))
  | rLoop (Q W : List (BitVec 64))
  | dLoop (Q W : List (BitVec 64))
  | stripR (c : Nat) (q' r' : List (BitVec 64))
  | stripQ (c : Nat) (q' r' : List (BitVec 64))

variable [XHost]

/-- What every cut keeps: the stack pointer, the caller's registers, the direction flag; the return cell and the word below it. -/
def Frame8 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ StackAt 8 t.regs.rsp.toBitVec

/-- What holds in every cut of the digit of place `j`: the pointers, the lengths, the digits above and the remainder. -/
structure At (x : DivArgs) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) (s : MachineData) : Prop where
  saved : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false
  kept : Kept t s
  stk : StackAt 8 t.regs.rsp.toBitVec
  facts : Facts x
  two : 2 ≤ x.b.length
  le : x.b.length ≤ x.a.length
  lt : j < x.mw
  dig : Digits x.a x.b (j + 1) Q Rl
  rdi : s.regs.rdi.toBitVec = endA x x.pb
  r8 : s.regs.r8.toBitVec = endA x (winA x j)
  rsi : s.regs.rsi.toBitVec = x.pr

/-- `rcx` is the digit of place `j` or at most 2 more. -/
def Near (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) (g : BitVec 64) : Prop :=
  natOfWords (dvd x j Rl) / x.B ≤ g.toNat ∧ g.toNat ≤ natOfWords (dvd x j Rl) / x.B + 2

/-- The quotient's buffer in the digit of place `j`, with the words `W` in the window. -/
def Win (x : DivArgs) (j : Nat) (Q W : List (BitVec 64)) : SepProp :=
  (x.pq ↦₆₄* x.a.take j) ∗ (winA x j ↦₆₄* W) ∗ (endA x (winA x j) ↦₆₄* above x j Q)

/-- The remainder's buffer in the digits: `n`, the digits left, `m`, the caller's words. -/
def Cells (x : DivArgs) (d : Nat) : SepProp :=
  (x.pr ↦₆₄ BitVec.ofNat 64 x.b.length) ∗ ((x.pr + 8#64) ↦₆₄ BitVec.ofNat 64 d) ∗ ((x.pr + 16#64) ↦₆₄ BitVec.ofNat 64 x.mw) ∗
    ((x.pr + 24#64) ↦₆₄* x.r.drop 3)

/-- The memory in the digit of place `j`; `Z` is the word below the return cell. -/
def DMem (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q W : List (BitVec 64)) (Z : SepProp) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Z ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ Win x j Q W ∗ Cells x (j + 1)) ∗ R)

/-- The word below the return cell, unused. -/
abbrev below (t : MachineData) : SepProp := memRegion (t.regs.rsp.toBitVec - 8#64) 8

/-- The memory outside the digits: the four buffers. -/
def BMem (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q' r' : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ below t ∗ (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b) ∗ (x.pq ↦₆₄* q') ∗ (x.pr ↦₆₄* r')) ∗ R)

/-- The words of the window after `k` columns of the pass. -/
abbrev passW (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) (g : BitVec 64) (k : Nat) : List (BitVec 64) :=
  (passLoop g (dvd x j Rl) x.b k).1 ++ (low x j Rl).drop k

/-- `r9` in the loops over the window: `k - n`. -/
abbrev idx (x : DivArgs) (k : Nat) : BitVec 64 := BitVec.ofNat 64 k - BitVec.ofNat 64 x.b.length

/-- What the strips keep of the two buffers: only `q[0, la)` and `r[0, n + 1)` were written; the first `c` words of the one are the quotient, the first `n` of the other the remainder. -/
structure Res (x : DivArgs) (c : Nat) (q' r' : List (BitVec 64)) : Prop where
  ql : q'.length = x.q.length
  qd : q'.drop x.a.length = x.q.drop x.a.length
  rl : r'.length = x.r.length
  rd : r'.drop (x.b.length + 1) = x.r.drop (x.b.length + 1)
  cl : c ≤ x.a.length
  qv : natOfWords (q'.take c) = x.A / x.B
  rv : natOfWords (r'.take x.b.length) = x.A % x.B

def cuts (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "nat_divmod" | .sLoop => "nat_divmod__s_loop" | .wLoop => "nat_divmod__w_loop" | .cLoop => "nat_divmod__c_loop"
    | .digit .. => "nat_divmod__digit" | .guess .. => "nat_divmod__guess" | .sub4 .. => "nat_divmod__sub4" | .sub .. => "nat_divmod__sub"
    | .top .. => "nat_divmod__top" | .add .. => "nat_divmod__add" | .right .. => "nat_divmod__right"
    | .rLoop .. => "nat_divmod__r_loop" | .dLoop .. => "nat_divmod__d_loop" | .stripR .. => "nat_divmod__strip_r" | .stripQ .. => "nat_divmod__strip_q_loop"
  pre
    | .entry => fun s => Frame8 t s ∧ natDivC.args x s ∧ natDivC.acc x s
    | .sLoop => fun s => Frame8 t s ∧ Facts x ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
        s.regs.r9.toBitVec = x.pr ∧ x.a.length < x.b.length ∧ s.regs.r10.toBitVec.toNat ≤ x.a.length
    | .wLoop => fun s => Frame8 t s ∧ Facts x ∧ s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
        s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧ x.b.length = 1 ∧
        s.regs.r10.toBitVec = x.b.getD 0 0#64 ∧ s.regs.rcx.toBitVec.toNat ≤ x.a.length ∧
        s.regs.rdx.toBitVec.toNat = natOfWords (x.a.drop s.regs.rcx.toBitVec.toNat) % x.B
    | .cLoop => fun s => Frame8 t s ∧ Facts x ∧ 2 ≤ x.b.length ∧ x.b.length ≤ x.a.length ∧
        s.regs.rdi.toBitVec = x.pa ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧ s.regs.rdx.toBitVec = x.pb ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧ s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧
        s.regs.r11.toBitVec.toNat < x.a.length
    | .digit j Q Rl => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.r10.toBitVec = topW x j Rl
    | .guess j Q Rl => fun s => At x t j Q Rl s ∧ s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ Near x j Rl s.regs.rcx.toBitVec
    | .sub4 j Q Rl k => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.r10.toBitVec = topW x j Rl ∧ Near x j Rl s.regs.rcx.toBitVec ∧
        k + 4 ≤ x.b.length ∧ s.regs.r9.toBitVec = idx x k ∧ s.regs.r11.toBitVec = (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b k).2
    | .sub j Q Rl k => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.r10.toBitVec = topW x j Rl ∧ Near x j Rl s.regs.rcx.toBitVec ∧
        k < x.b.length ∧ s.regs.r9.toBitVec = idx x k ∧ s.regs.r11.toBitVec = (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b k).2
    | .top j Q Rl => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.r10.toBitVec = topW x j Rl ∧ Near x j Rl s.regs.rcx.toBitVec ∧
        s.regs.r9.toBitVec = 0#64 ∧ s.regs.r11.toBitVec = (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b x.b.length).2
    | .add j Q Rl W u k => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧
        Mid (dvd x j Rl) x.b W (s.regs.rcx.toBitVec + 1#64) s.regs.r10.toBitVec u ∧ s.regs.r10.toBitVec ≠ 0#64 ∧
        k < x.b.length ∧ s.regs.r9.toBitVec = idx x k ∧ s.regs.r11.toBitVec = ConLecheX86.Prove.Nat.mask (addLoop W x.b k).2
    | .right j Q Rl W => fun s => At x t j Q Rl s ∧ s.regs.rsp = t.regs.rsp ∧ Mid (dvd x j Rl) x.b W s.regs.rcx.toBitVec 0#64 0
    | .rLoop Q W => fun s => Frame8 t s ∧ Facts x ∧ 2 ≤ x.b.length ∧ x.b.length ≤ x.a.length ∧ Digits x.a x.b 0 Q W ∧
        s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.mw ∧
        s.regs.rdi.toBitVec = x.pq + BitVec.ofNat 64 (8 * (x.b.length - 1)) ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (x.b.length - 1) ∧
        s.regs.r10.toBitVec = W.getD (x.b.length - 1) 0#64 ∧ s.regs.r11.toBitVec.toNat < x.b.length - 1
    | .dLoop Q W => fun s => Frame8 t s ∧ Facts x ∧ 2 ≤ x.b.length ∧ x.b.length ≤ x.a.length ∧ Digits x.a x.b 0 Q W ∧
        s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.mw ∧
        s.regs.rdi.toBitVec = x.pq + BitVec.ofNat 64 (8 * (x.b.length - 1)) ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 x.b.length ∧
        s.regs.r11.toBitVec.toNat < x.mw
    | .stripR c q' r' => fun s => Frame8 t s ∧ Facts x ∧ Res x c q' r' ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 c ∧ s.regs.r8.toBitVec = x.pq ∧ s.regs.r9.toBitVec = x.pr ∧
        s.regs.rdx.toBitVec.toNat ≤ x.b.length ∧ ∀ i, s.regs.rdx.toBitVec.toNat ≤ i → i < x.b.length → r'.getD i 0#64 = 0#64
    | .stripQ c q' r' => fun s => Frame8 t s ∧ Facts x ∧ Res x c q' r' ∧ s.regs.r8.toBitVec = x.pq ∧
        s.regs.rdx.toBitVec.toNat ≤ x.b.length ∧ natOfWords (r'.take s.regs.rdx.toBitVec.toNat) = x.A % x.B ∧ Canonical (r'.take s.regs.rdx.toBitVec.toNat) ∧
        s.regs.rax.toBitVec.toNat ≤ c ∧ ∀ i, s.regs.rax.toBitVec.toNat ≤ i → i < c → q'.getD i 0#64 = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (natDivC.pre x t.noMem ∗ R))
    | .sLoop => fun s => SepProp.Satisfies (BMem x R ra t x.q (x.a.take s.regs.r10.toBitVec.toNat ++ x.r.drop s.regs.r10.toBitVec.toNat))
    | .wLoop => fun s => SepProp.Satisfies (BMem x R ra t (x.q.take s.regs.rcx.toBitVec.toNat ++
        wordsOf (x.a.length - s.regs.rcx.toBitVec.toNat) (natOfWords (x.a.drop s.regs.rcx.toBitVec.toNat) / x.B) ++ x.q.drop x.a.length) x.r)
    | .cLoop => fun s => SepProp.Satisfies (BMem x R ra t (x.a.take s.regs.r11.toBitVec.toNat ++ x.q.drop s.regs.r11.toBitVec.toNat) x.r)
    | .digit j Q Rl => fun _ => SepProp.Satisfies (DMem x R ra t j Q (low x j Rl) (below t))
    | .guess j Q Rl => fun _ => SepProp.Satisfies (DMem x R ra t j Q (low x j Rl) ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ topW x j Rl))
    | .sub4 j Q Rl k | .sub j Q Rl k => fun s => SepProp.Satisfies (DMem x R ra t j Q (passW x j Rl s.regs.rcx.toBitVec k) (below t))
    | .top j Q Rl => fun s => SepProp.Satisfies (DMem x R ra t j Q (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b x.b.length).1 (below t))
    | .add j Q _ W _ k => fun _ => SepProp.Satisfies (DMem x R ra t j Q ((addLoop W x.b k).1 ++ W.drop k) (below t))
    | .right j Q _ W => fun _ => SepProp.Satisfies (DMem x R ra t j Q W (below t))
    | .rLoop Q W => fun s => SepProp.Satisfies (BMem x R ra t (qLast x Q W) (W.take s.regs.r11.toBitVec.toNat ++ (rLast x).drop s.regs.r11.toBitVec.toNat))
    | .dLoop Q W => fun s => SepProp.Satisfies (BMem x R ra t (Q.take s.regs.r11.toBitVec.toNat ++ (qLast x Q W).drop s.regs.r11.toBitVec.toNat)
        (W ++ (rLast x).drop x.b.length))
    | .stripR _ q' r' | .stripQ _ q' r' => fun _ => SepProp.Satisfies (BMem x R ra t q' r')
  meas
    | .entry => fun _ => 2 ^ 200
    | .sLoop => fun s => 2 ^ 54 - s.regs.r10.toBitVec.toNat
    | .wLoop => fun s => 2 ^ 62 + s.regs.rcx.toBitVec.toNat
    | .cLoop => fun s => 2 ^ 190 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .digit j _ _ => fun _ => 2 ^ 130 * (j + 1) + (2 ^ 130 - 1)
    | .guess j _ _ => fun _ => 2 ^ 130 * (j + 1) + (2 ^ 130 - 2)
    | .sub4 j _ _ k | .sub j _ _ k => fun _ => 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
    | .top j _ _ => fun _ => 2 ^ 130 * (j + 1) + 2 ^ 129
    | .add j _ _ _ _ k => fun s => 2 ^ 130 * (j + 1) + 2 ^ 60 * (s.regs.rcx.toBitVec.toNat + 1) + (x.b.length - k)
    | .right j _ _ _ => fun _ => 2 ^ 130 * (j + 1)
    | .rLoop _ _ => fun s => 2 ^ 63 + 2 ^ 60 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .dLoop _ _ => fun s => 2 ^ 63 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
    | .stripR _ _ _ => fun s => 2 ^ 60 + s.regs.rdx.toBitVec.toNat
    | .stripQ _ _ _ => fun s => s.regs.rax.toBitVec.toNat + 1

/-- A return: what the contract's outcome asks, from the result relation and the memory. -/
theorem dw_ret {x : DivArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (q' r' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : DivResult x st.regs.rax.toBitVec st.regs.rdx.toBitVec q' r') (hm : st.dmem ⊨ BMem x R ra t q' r') :
    natDivC.Outcome 8 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [natDivC_eq]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (SepProp.entails_refl _) ?_)
  refine SepProp.sepConj_mono_left ?_
  exact X86WP.Heap.Entails.sepExists_right q' (X86WP.Heap.Entails.sepExists_right r' (SepProp.pure_intro hres))

end ConLecheX86.F2.Prove.Nat.DivWords
