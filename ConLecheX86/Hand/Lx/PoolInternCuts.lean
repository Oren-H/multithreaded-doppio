import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import ConLecheX86.Hand.Lx.Pool
import ConLecheX86.Prove.F5c.ILPGoConst
import X86WP.Loop.Tactic
import X86WP.Heap.Field

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx.PoolIntern

/-! ## Word lists after narrow stores -/

/-- The words `ws` after a 4-byte store of `v` at byte `off`, as `MemWr.of_words64_in_at` leaves them. -/
def wr32 (ws : List (BitVec 64)) (off : Nat) (v : BitVec 32) : List (BitVec 64) :=
  ws.set (off / 8) (putW (ws.getD (off / 8) 0#64) (off % 8) .W32 v)

theorem getD_set_ne64 {l : List (BitVec 64)} {i j : Nat} {x : BitVec 64} (h : i ≠ j) :
    (l.set i x).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self64 {l : List (BitVec 64)} {i : Nat} {x : BitVec 64} (h : i < l.length) :
    (l.set i x).getD i 0#64 = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem length_wr32 (ws : List (BitVec 64)) (off : Nat) (v : BitVec 32) : (wr32 ws off v).length = ws.length := by
  simp only [wr32, List.length_set]

theorem u32Of_fld (ws : List (BitVec 64)) (m : Nat) :
    u32Of ws m = fld (ws.getD (m / 2) 0#64).toNat (32 * (m % 2)) 32 := rfl

/-- **A u32 cell after a 4-byte store at the cell `c`**: the value stored at `c`, the old cell elsewhere. -/
theorem u32Of_wr32 (ws : List (BitVec 64)) (c c' : Nat) (v : BitVec 32) (hc : c / 2 < ws.length) :
    u32Of (wr32 ws (4 * c) v) c' = if c' = c then v.toNat else u32Of ws c' := by
  have e1 : 4 * c / 8 = c / 2 := by omega
  have e2 : 4 * c % 8 = 4 * (c % 2) := by omega
  have hb : 4 * (c % 2) + Width.W32.bytes ≤ 8 := by show 4 * (c % 2) + 4 ≤ 8; omega
  simp only [wr32, e1, e2, u32Of_fld]
  by_cases h : c' / 2 = c / 2
  · rw [h, getD_set_self64 hc]
    by_cases hcc : c' = c
    · subst hcc
      rw [if_pos rfl, show 32 * (c' % 2) = 8 * (4 * (c' % 2)) + 0 by omega, fld_putW_in _ _ hb (by decide),
        fld_zero_lo, Nat.mod_eq_of_lt v.isLt]
    · rw [if_neg hcc]
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h0
      · have h1 : c' % 2 = 1 := by omega
        rw [h0, h1, fld_putW_above _ _ (by decide : 4 * 0 + Width.W32.bytes ≤ 8) (by decide)]
      · have h1 : c' % 2 = 0 := by omega
        rw [h0, h1, fld_putW_below _ _ (by decide : 4 * 1 + Width.W32.bytes ≤ 8) (by decide)]
  · have hne : c' ≠ c := fun e => h (by rw [e])
    rw [if_neg hne, getD_set_ne64 (Ne.symm h)]

/-- A u32 cell `c ≥ 2` after a store of word 0 (the bump). -/
theorem u32Of_set0 (ws : List (BitVec 64)) (v : BitVec 64) {c : Nat} (hc : 2 ≤ c) :
    u32Of (ws.set 0 v) c = u32Of ws c := by
  simp only [u32Of_fld]
  rw [getD_set_ne64 (by omega)]

theorem bumpOf_set0 (ws : List (BitVec 64)) (v : BitVec 64) (h : 0 < ws.length) : bumpOf (ws.set 0 v) = v.toNat := by
  simp only [bumpOf, getD_set_self64 h]

theorem bumpOf_wr32 (ws : List (BitVec 64)) {off : Nat} (v : BitVec 32) (h : 8 ≤ off) :
    bumpOf (wr32 ws off v) = bumpOf ws := by
  simp only [bumpOf, wr32]
  rw [getD_set_ne64 (by omega)]

/-! ## Reads and stores in the pool's words -/

/-- A 4-byte load at the u32 cell `m` of a word list, as `MemRd.of_words64_in_at` reads it. -/
theorem rd32m (W : List (BitVec 64)) (m : Nat) :
    BitVec.setWidth 32 (W.getD (4 * m / 8) 0#64 >>> (8 * (4 * m % 8))) = BitVec.ofNat 32 (u32Of W m) := by
  have e1 : 4 * m / 8 = m / 2 := by omega
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by omega
  rw [e1, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
  have : (W.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

/-- The u32 cell `m` of the words at `B`. -/
theorem rdCell {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {m : Nat} (h : P ⊢ (B ↦₆₄* W) ∗ F)
    (hea : (ea - B).toNat = 4 * m) (hm : m / 2 < W.length) :
    MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32Of W m)) := by
  have hr := MemRd.of_words64_in_at (w := .W32) h hea (by show 4 * m % 8 + 4 ≤ 8; omega) (by omega)
  rw [rd32m] at hr
  exact hr

/-- Word 0 of the words at `B`. -/
theorem rdW0 {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} (h : P ⊢ (B ↦₆₄* W) ∗ F)
    (hea : ea = B) (hl : 0 < W.length) : MemRd (Satisfies P) ea .W64 (W.getD 0 0#64) :=
  MemRd.of_words64_in (off := 0) h (by rw [hea, BitVec.sub_self]; rfl) rfl hl

/-- A 4-byte store at the u32 cell `m` of the words at `B`. -/
theorem wrCell {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {m : Nat} {v : BitVec 32}
    (h : P ⊢ (B ↦₆₄* W) ∗ F) (hea : (ea - B).toNat = 4 * m) (hm : m / 2 < W.length) :
    MemWr (Satisfies P) ea .W32 v (Satisfies ((B ↦₆₄* wr32 W (4 * m) v) ∗ F)) :=
  MemWr.of_words64_in_at h hea (by show 4 * m % 8 + 4 ≤ 8; omega) (by omega)

/-- A store of word 0 of the words at `B`. -/
theorem wrW0 {P F : SepProp} {B ea : BitVec 64} {W : List (BitVec 64)} {v : BitVec 64}
    (h : P ⊢ (B ↦₆₄* W) ∗ F) (hea : ea = B) (hl : 0 < W.length) :
    MemWr (Satisfies P) ea .W64 v (Satisfies ((B ↦₆₄* W.set 0 v) ∗ F)) :=
  MemWr.of_words64_in (off := 0) h (by rw [hea, BitVec.sub_self]; rfl) rfl hl

/-! ## The pool after the append -/

/-- The pool after the three header stores of an append at byte `r` (bump `r + 4 + 4n`, count `n`, index cell
`8 + j4`). -/
def hdr (ws : List (BitVec 64)) (j4 r n : Nat) : List (BitVec 64) :=
  wr32 (wr32 (ws.set 0 (BitVec.ofNat 64 (r + 4 + 4 * n))) r (BitVec.ofNat 32 n)) (8 + j4) (BitVec.ofNat 32 r)

def cpy (ws : List (BitVec 64)) (r : Nat) (ks : List Handle) : Nat → List (BitVec 64)
  | 0 => ws
  | i + 1 => wr32 (cpy ws r ks i) (r + 4 + 4 * i) (BitVec.ofNat 32 (ks.getD i 0))

/-! ## The ghosts, the memory, the registers kept -/

/-- The ghosts of the region: the state at `inst_lparams_x__nh`, LX's base word, the pool's words, the count and
the names, the frame (everything else: the names' cells and the stack among them). -/
structure PIA where
  t : MachineData
  lxb : BitVec 64
  pws : List (BitVec 64)
  n : Nat
  ks : List Handle
  F : SepProp

/-- The memory: the base cell `[S + 3632]`, the pool's words `ws`, the frame. -/
def pm (S lxb : BitVec 64) (ws : List (BitVec 64)) (F : SepProp) : SepProp :=
  (((S + 3632#64) ↦₆₄ lxb) ∗ (poolBase lxb ↦₆₄* ws)) ∗ F

/-- The registers the region leaves as they were (`rax rbx r8 r9 r10 r11` and the status flags are free). -/
def Kept (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
    s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.zmms = t.zmms ∧ s.df = t.df

variable [XHost]

/-- The names' reads: `ks[i]` at `rdi + 4i` is readable and is read as `ks[i]` from every memory with the frame. -/
def KsRd (a : PIA) : Prop :=
  ∀ (Q : SepProp) (i : Nat) (w : BitVec 64), i < a.n → w.toNat = i →
    RdOK (a.t.regs.rdi.toBitVec + w * 4#64) 4 ∧
      MemRd (Satisfies (Q ∗ a.F)) (a.t.regs.rdi.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0))

/-- The facts of the ghosts: `1 ≤ n < 2^32`, `n` names below `2^32`, a well-formed pool, the base cell readable,
the pool writable, the names readable. -/
def Facts (a : PIA) : Prop :=
  1 ≤ a.n ∧ a.n < 2 ^ 32 ∧ a.ks.length = a.n ∧ (∀ i, i < a.n → a.ks.getD i 0 < 2 ^ 32) ∧
    PoolOK (poolBase a.lxb) a.pws ∧ RdOK (a.t.regs.r14.toBitVec + 3632#64) 8 ∧
    WrOK (poolBase a.lxb) poolBytes ∧ KsRd a

/-- The words behind the records (the window's last 64 KiB) are as before. -/
def FarSame (pws pws' : List (BitVec 64)) : Prop := ∀ j, poolLimit ≤ 8 * j → pws'.getD j 0#64 = pws.getD j 0#64

def post (a : PIA) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "inst_lparams_x__npnote" ∧ Kept a.t st.data ∧
      ∃ pws' pa, PoolGot (poolBase a.lxb) a.pws pws' a.n a.ks pa ∧ FarSame a.pws pws' ∧
        st.data.regs.rbx.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * pa) ∧
        Satisfies (pm a.t.regs.r14.toBitVec a.lxb pws' a.F) st.data.dmem) ∨
    (st.pc = Kraken.Labels.label! "inst_lparams_x__npfull" ∧ Kept a.t st.data ∧
      Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) st.data.dmem)

/-! ## The cut table -/

inductive Cut
  | nh (i : Nat)
  | npc (j4 off i : Nat)
  | npnew (j4 : Nat)
  | npb (j4 b0 : Nat) (sk : Bool)
  | npcp (j4 r i : Nat)

/-- An index cell's byte offset past 8: a multiple of 4 below `2^18`. -/
def J4 (j4 : Nat) : Prop := j4 % 4 = 0 ∧ j4 < 262144

def start0 (ws : List (BitVec 64)) : Nat := if bumpOf ws = 0 then poolRec0 else bumpOf ws

def NewAt (a : PIA) (r : Nat) : Prop :=
  start0 a.pws ≤ r ∧ r ≤ start0 a.pws + 4 ∧ r % 4 = 0 ∧ r + 4 + 4 * a.n ≤ poolLimit ∧
    (poolBase a.lxb + BitVec.ofNat 64 (r + 4)).setWidth 32 ≠ 0#32

/-- The phase weight of the measures (above every count). -/
abbrev MW : Nat := 2 ^ 33

def cuts (a : PIA) : Cuts Cut where
  lab
    | .nh _ => "inst_lparams_x__nh"
    | .npc _ _ _ => "inst_lparams_x__npc"
    | .npnew _ => "inst_lparams_x__npnew"
    | .npb _ _ _ => "inst_lparams_x__npb"
    | .npcp _ _ _ => "inst_lparams_x__npcp"
  pre
    | .nh i => fun s => Kept a.t s ∧ s.regs.r9.toBitVec.toNat = i ∧ i < a.n
    | .npc j4 off i => fun s => Kept a.t s ∧ s.regs.rbx.toBitVec = poolBase a.lxb ∧
        s.regs.r8.toBitVec.toNat = j4 ∧ J4 j4 ∧ idxCell a.pws (j4 / 4) = off ∧
        RecOK (poolBase a.lxb) a.pws (bumpOf a.pws) off ∧ recN a.pws off = a.n ∧
        s.regs.r10.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (off + 4) ∧ s.regs.r9.toBitVec.toNat = i ∧
        i < a.n ∧ ∀ i', i' < i → u32Of a.pws (off / 4 + 1 + i') = a.ks.getD i' 0
    | .npnew j4 => fun s => Kept a.t s ∧ s.regs.rbx.toBitVec = poolBase a.lxb ∧
        s.regs.r8.toBitVec.toNat = j4 ∧ J4 j4
    | .npb j4 b0 sk => fun s => Kept a.t s ∧ s.regs.rbx.toBitVec = poolBase a.lxb ∧
        s.regs.r8.toBitVec.toNat = j4 ∧ J4 j4 ∧ b0 = start0 a.pws ∧
        s.regs.r9.toBitVec.toNat = b0 + (if sk then 4 else 0) ∧
        (sk = true → (poolBase a.lxb + BitVec.ofNat 64 (b0 + 4)).setWidth 32 = 0#32)
    | .npcp j4 r i => fun s => Kept a.t s ∧ s.regs.rbx.toBitVec = poolBase a.lxb ∧
        s.regs.r8.toBitVec.toNat = j4 ∧ J4 j4 ∧ NewAt a r ∧
        s.regs.rax.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (r + 4) ∧ s.regs.r9.toBitVec.toNat = i ∧ i < a.n
  mem
    | .npcp j4 r i => fun s => Satisfies (pm s.regs.r14.toBitVec a.lxb (cpy (hdr a.pws j4 r a.n) r a.ks i) a.F)
    | _ => fun s => Satisfies (pm s.regs.r14.toBitVec a.lxb a.pws a.F)
  meas
    | .nh i => fun _ => 5 * MW + (a.n - i)
    | .npc _ _ i => fun _ => 4 * MW + (a.n - i)
    | .npnew _ => fun _ => 3 * MW
    | .npb _ _ sk => fun _ => 2 * MW + (if sk then 0 else 1)
    | .npcp _ _ i => fun _ => MW + (a.n - i)

end ConLecheX86.Hand.Lx.PoolIntern
