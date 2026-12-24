import ConLecheX86.F2.Prove.F1.PsLines2FnH
import ConLecheX86.F2.Prove.F1.PsLines2Ahead
import ConLecheX86.F2.Prove.F1.PsLines3Num
import ConLecheX86.F2.Prove.F1.PsLines6Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.Masks (Covers NamesOf)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The words of the loop at `S + 2425088`: `w` the ids' digits less 8 (99: none), `v` the word to xor a number with. -/
def LpWords (S : BitVec 64) (w : BitVec 32) (v : BitVec 64) : SepProp :=
  ((S + 2425088#64) ↦₃₂ w) ∗ memRegion (S + 2425092#64) 4 ∗ ((S + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((S + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗
    ((S + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((S + 2425120#64) ↦₆₄ v) ∗ ((S + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗
    ((S + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((S + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((S + 2425152#64) ↦₆₄ 281470681808895#64) ∗
    ((S + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((S + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((S + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗
    ((S + 2425184#64) ↦₆₄* [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8])

/-- The words set for ids of `n` digits. -/
abbrev LpCells (S : BitVec 64) (n : Nat) : SepProp := LpWords S (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)

/-- What the words say between the loops: set for no number of digits, or for six, seven or eight. -/
def LpInv (S : BitVec 64) : SepProp :=
  ∃∗ w : BitVec 32, ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧ w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v

/-- The image as the memory has it inside a loop: the count's word and the word of the arena's top are stale. -/
abbrev qSt (q : PImg V (withTab W)) (c0 t0 : Nat) : PImg V (withTab W) := { q with img := { q.img with top := t0 }, ids := { q.ids with ne := c0 } }

/-- The first bytes of a line by which a loop knows its kind: `kApp0` for an application, these for a lambda and for an arrow. -/
abbrev kLamW : List UInt8 := kLam0
abbrev kPiW : List UInt8 := kPi0.take 6

/-- The words set for ids of `n` digits, or for none: what the loops for nine digits find there. -/
abbrev LpSet (w : BitVec 32) (v : BitVec 64) : Prop := w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧ w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n

/-- Byte `i` of line `j`. -/
abbrev lpAt (x : LsArgs V (withTab W)) (j i : Nat) : BitVec 64 := x.base + BitVec.ofNat 64 (off x.ls j + i)

/-- What is safe to make: the counter and the lines still set aside. -/
def lpCnt (g : Rd) (N : Nat) : BitVec 64 := g.cnt + BitVec.ofNat 64 (2 * (10 - N % 10))

/-- **What a loop holds before and inside line `j`**, whose first bytes are `kw`. -/
structure LpStW (kw : List UInt8) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  lt : j < x.ls.length
  win : Win (bytesU x.L) (off x.ls j) kw
  rbx : s.regs.rbx.toBitVec = lpAt x j 0
  r8 : s.regs.r8.toBitVec = q.ids.ex.base
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  r11 : 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64
  /-- the line before is the arena's last node -/
  top : s.regs.r11.toBitVec.toNat + 3 = q.img.top
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  last : Due n (p.exprs.size - 1) s.regs.r12.toBitVec ∧ (n = 9 → ∃ d1, g.ie = ieW d1 ∧ d1 = first9 (p.exprs.size - 1))
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63
  cnt : CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size)

/-- Before and inside an application line. -/
abbrev LpSt (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LpStW kApp0 LG room dc x t n j p q g s

/-- The word that stands at the place of the next number's mask: the loops lay the mask of the line's children there before the node is made. -/
abbrev lpM (p : PState) (q : PImg V (withTab W)) : BitVec 32 := q.ids.exm.getD p.exprs.size 0#32

/-- The mask `k` covers the level names of the expression `a`. -/
abbrev LpCov (p : PState) (q : PImg V (withTab W)) (k : BitVec 32) (a : Nat) : Prop := Covers q.ids.tab k (NamesOf p.st (exAt q.ids a).toNat)

/-- `rcx` holds a mask that covers the expression `a`. -/
def LpRcx (p : PState) (q : PImg V (withTab W)) (a : Nat) (s : MachineData) : Prop := ∃ k : BitVec 32, s.regs.rcx.toBitVec = k.setWidth 64 ∧ LpCov p q k a

/-- The argument `a` is read. -/
def LpArg (x : LsArgs V (withTab W)) (j : Nat) (p : PState) (q : PImg V (withTab W)) (P : List UInt8) (a : Nat) (s : MachineData) : Prop :=
  ArgOK P a ∧ Win (bytesU x.L) (off x.ls j) P ∧ a < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdx.toBitVec = lpAt x j P.length

/-- The function `f` is read too; `rdx` stands `n + 6` bytes before its end. -/
def LpFn (x : LsArgs V (withTab W)) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (P : List UInt8) (a f : Nat) (s : MachineData) : Prop :=
  FnOK P a f ∧ Win (bytesU x.L) (off x.ls j) P ∧ a < p.exprs.size ∧ f < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 ∧ s.regs.rdx.toBitVec + BitVec.ofNat 64 (n + 6) = lpAt x j P.length

def LpPrev (x : LsArgs V (withTab W)) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (P : List UInt8) (a : Nat) (s : MachineData) : Prop :=
  FnOK P a (p.exprs.size - 1) ∧ Win (bytesU x.L) (off x.ls j) P ∧ a < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdx.toBitVec + BitVec.ofNat 64 (n + 6) = lpAt x j P.length

def LpNum (x : LsArgs V (withTab W)) (j : Nat) (p : PState) (q : PImg V (withTab W)) (d i : Nat) (s : MachineData) : Prop :=
  d ≤ 8 ∧ NumAt (x.L.drop (off x.ls j + 14)) d i ∧ i < p.exprs.size ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 d ∧
    s.regs.rsi.toBitVec = (exAt q.ids i).setWidth 64 ∧ LpRcx p q i s

def LpText (x : LsArgs V (withTab W)) (j : Nat) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = win x.L (off x.ls j + 14) ∧ s.regs.rcx.toBitVec = (11400714819323198485#64 * win x.L (off x.ls j + 14)) >>> 52

/-- The marks of the bytes that are no digits in the window that ends where a number of `n` digits at `o` would. -/
def LpMark (x : LsArgs V (withTab W)) (n o : Nat) (s : MachineData) : Prop :=
  (n = 9 → ConLecheX86.Prove.F1.Swar.IsD ((x.L[o]?).getD 0#8)) ∧ (x.L[o]?).getD 0#8 ≠ 0x30#8 ∧ s.regs.rcx.toBitVec ≠ 0#64 ∧
    s.regs.rcx.toBitVec = ConLecheX86.Prove.F1.Swar.mk (padB (min n 8) (x.L.drop (o + n - min n 8)))

/-- **Line `j` is whole**: con-leche's application of `f` to `a` with the next id; line `j + 1` begins with `kw`. -/
structure LpLine (kw : List UInt8) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f : Nat) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)
  len : ∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 128
  next : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kw
  a_lt : a < p.exprs.size
  f_lt : f < p.exprs.size
  /-- the word at the next number's place covers both children -/
  cov : LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f
  rsi : s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64
  rdi : s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64
  rbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0
  r8 : s.regs.r8.toBitVec = q.ids.ex.base
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  r11 : 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64
  top : s.regs.r11.toBitVec.toNat + 3 = q.img.top
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63
  cnt : CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size)

/-- **A lambda or arrow line `j` is whole**: con-leche's record `e` with the next id; its type is the id `ty`, its body the line before.
(`e` is `.lam nm bi ty body` or `.forallE nm bi ty body`, `body = size - 1`, whatever the number `nm`.) -/
structure LmLine (e : ExprRec) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (ty : Nat) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size e
  len : ∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 128
  ty_lt : ty < p.exprs.size
  /-- the word at the next number's place covers the type and the body -/
  cov : LpCov p q (lpM p q) ty ∧ LpCov p q (lpM p q) (p.exprs.size - 1)
  rdi : s.regs.rdi.toBitVec = (exAt q.ids ty).setWidth 64
  rbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0
  r8 : s.regs.r8.toBitVec = q.ids.ex.base
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  r11 : 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64
  top : s.regs.r11.toBitVec.toNat + 3 = q.img.top
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63
  cnt : CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size)

/-! ## The masks inside a line -/

omit [XHost] in
/-- A smaller counter is safe too. -/
theorem CntOK.less {ls : List (List UInt8)} {k top limit room ne cap : Nat} {c c' : BitVec 64} (h : CntOK ls k top limit room ne cap c)
    (h0 : 0 ≤ c'.toInt) (h1 : c'.toInt ≤ c.toInt) : CntOK ls k top limit room ne cap c' :=
  ⟨by lia, fun h2 => by have := h.bytes (by lia); lia, fun h2 => by have := h.arena (by lia); lia,
    fun h2 => by have := h.slots (by lia); lia, fun h2 => by have := h.ids (by lia); lia⟩

omit [XHost] in
theorem lpCnt_toInt {g : Rd} {N : Nat} (h0 : 0 ≤ g.cnt.toInt) (h1 : g.cnt.toInt + 20 < 2 ^ 63) :
    (lpCnt g N).toInt = g.cnt.toInt + ((2 * (10 - N % 10) : Nat) : Int) := by
  have e : (BitVec.ofNat 64 (2 * (10 - N % 10))).toInt = ((2 * (10 - N % 10) : Nat) : Int) := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> lia
  unfold lpCnt
  rw [BitVec.toInt_add, e, Int.bmod_eq_of_le] <;> lia

section
variable {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd}
  {s : MachineData} {a f ty : Nat} {e : ExprRec}

theorem LpCov.left {k : BitVec 32} (h : LpCov p q k a) (k' : BitVec 32) : LpCov p q (k ||| k') a := Covers.or_left h k'

theorem LpCov.right {k : BitVec 32} (h : LpCov p q k a) (k' : BitVec 32) : LpCov p q (k' ||| k) a := Covers.or_right h k'

/-- The word laid at the next number's place is the one that is read there. -/
theorem lpM_ahead (hl : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28) (hN : p.exprs.size < q.ids.xl) (m : BitVec 32) : lpM p (q.ahead p.exprs.size m) = m := by
  show (q.ids.exm.set p.exprs.size m).getD p.exprs.size 0#32 = m
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]; rfl

theorem LoopCore.pok (h : LoopCore LG room dc x t j p q g s) : ImgOK p q.img q.ids := h.2.2.2.2.2.2.2.2.2.1.1

/-- The masks' list has the length that the word at 4048 says. -/
theorem LpStW.xlen (h : LpStW kw LG room dc x t n j p q g s) : q.ids.exm.length = q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := xlen2 h.core.pok

/-- **The next number has a place for its mask.** -/
theorem LpStW.lt28 (h : LpStW kw LG room dc x t n j p q g s) : p.exprs.size + 2 ≤ q.ids.xl ∧ q.ids.xl ≤ 2 ^ 28 := by
  have hx := (xlen2 h.core.pok).2
  have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
  have h0 := h.low.1
  have h1 := h.cnt.ids (by rw [e]; lia)
  have h2 := h.core.pok.ex.size
  rw [e] at h1; lia

theorem LpStW.big (h : LpStW kw LG room dc x t n j p q g s) : p.exprs.size < 2 ^ 28 := by have := h.lt28; lia

theorem LpStW.bigx (h : LpStW kw LG room dc x t n j p q g s) : p.exprs.size < q.ids.xl := by have := h.lt28; lia

/-- **The mask of a number below the count covers its expression.** -/
theorem LpStW.cov_at (h : LpStW kw LG room dc x t n j p q g s) (ha : a < p.exprs.size) : LpCov p q (q.ids.exm.getD a 0#32) a := by
  have h1 := mcov_at h.core.pok ha
  rwa [maskAt_lt h.core.pok (by have := h.lt28; lia)] at h1

/-- **The mask of a line's children is laid at the next number's place**: the state is as before. -/
theorem LpStW.ahead (h : LpStW kw LG room dc x t n j p q g s) (m : BitVec 32) : LpStW kw LG room dc x t n j p (q.ahead p.exprs.size m) g s :=
  ⟨h.core.ahead m, h.lt, h.win, h.rbx, h.r8, h.r9, h.r10, h.r11, h.top, h.due, h.last, h.low, h.cnt⟩

theorem LpStW.setAcc (h : LpStW kw LG room dc x t n j p q g s) (k : BitVec 32) : LpStW kw LG room dc x t n j p q { g with macc := k } s := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩

end

/-- What holds behind a line when the ids go one on (`StepRegs` with the loop's registers); the line's node is the arena's last. -/
def LpStep (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LoopCore LG room dc x t j p q g s ∧ j < x.ls.length ∧ s.regs.rbx.toBitVec = lpAt x j 0 ∧
    s.regs.r8.toBitVec = q.ids.ex.base ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
    0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64 ∧ s.regs.r11.toBitVec.toNat + 3 = q.img.top

/-- **At a wrap**: the due id ends in 0, its image has the byte behind `9` for its last digit; line `j` begins with `kw`. -/
def LpWrapW (kw : List UInt8) (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LpStep LG room dc x t j p q g s ∧ Win (bytesU x.L) (off x.ls j) kw ∧ LiveN n (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
    s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63 ∧ LoopCnt x j q g

inductive XCut (V : Tables2) (W : RestView) where
  /-- line `j` begins with `{"app":{"arg":`, room for the lines up to the next id that ends in 0 is set aside -/
  | on (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  /-- the argument is not the last id -/
  | arg (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  /-- the argument has not as many digits as the ids: asked in the table of number texts -/
  | tab (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | digs (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | tabin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (d i : Nat)
  /-- the argument `a` is read, `P` is the line up to its end; the function is another id than the last -/
  | fnum2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- the argument or (`b`) the function is the last id, both are read; `rdx` as if the function had `n` digits -/
  | ie1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | ie2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | prev (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- a function of fewer digits: `rcx` marks the bytes that are no digits -/
  | fshort1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | fshort2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- line `j` is whole, line `j + 1` begins like an application line, one of the children is the line before: the node goes behind it -/
  | mk (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  | any (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  /-- the younger child is not the last node: the look-up (`PsLines3OldX`, `Z`, with cut tables of their own) -/
  | nold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  | look (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  /-- the node of line `j` was made (`p'`, `q'`) as the arena's last, its handle in `r11`; the map does not have it yet -/
  | nmade (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (t0 : Nat) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W))
  /-- the due id ends in 0: its image has the byte behind `9` for its last digit -/
  | wrap (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | carry (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | noroom (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  /-- the function is no loop's: the argument is the line before (`ffar`), or another whose mask is laid already (`ffar2`); `ffar3`: the line's word covers it -/
  | ffar (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | ffar2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | ffar3 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | out (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  /-- the line's own id is read, what follows is no application line's: `rax` = the eight bytes there -/
  | fin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | finpi (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | finold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | gen (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | slow (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)

/-- **The cut table of the loop for six to eight digits (`n`)**, over the words of the loop (`LpCells`) in front of the caller's frame `R`. -/
def xcuts (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (n : Nat) : Cuts (XCut V W) where
  lab
    | .on .. => "ps_lines__x_on"
    | .arg .. => "ps_lines__x_arg"
    | .tab .. => "ps_lines__x_tab"
    | .digs .. => "ps_lines_more__x_short"
    | .tabin .. => "ps_lines__x_tab_in"
    | .prev .. => "ps_lines_more__x_prev"
    | .look .. => "ps_lines_more__x_look"
    | .fnum2 .. => "ps_lines__x_fnum2"
    | .ie1 .. => "ps_lines__x_ie1"
    | .ie2 .. => "ps_lines__x_ie2"
    | .fshort1 .. => "ps_lines__x_fshort1"
    | .fshort2 .. => "ps_lines__x_fshort2"
    | .mk .. => "ps_lines__x_mk"
    | .any .. => "ps_lines__x_any"
    | .nold .. => "ps_lines__x_nold"
    | .nmade .. => "ps_lines__x_nmade"
    | .wrap .. => "ps_lines__x_wrap"
    | .carry .. => "ps_lines__x_carry"
    | .noroom .. => "ps_lines__x_noroom"
    | .ffar .. => "ps_lines__x_ffar"
    | .ffar2 .. => "ps_lines__x_ffar2"
    | .ffar3 .. => "ps_lines__x_ffar3"
    | .out .. => "ps_lines__x_out"
    | .fin .. => "ps_lines__x_end"
    | .finpi .. => "ps_lines__x_end_pi"
    | .finold .. => "ps_lines__x_end_old"
    | .gen .. => "ps_lines__x_gen"
    | .slow .. => "ps_lines__x_slow"
  pre
    | .on j p q g _ _ | .tab j p q g _ _ | .gen j p q g _ _ | .slow j p q g _ _ => LpSt LG room dc x t n j p q g
    | .digs j p q g _ _ => fun s => LpSt LG room dc x t n j p q g s ∧ LpText x j s
    | .tabin j p q g _ _ d i => fun s => LpSt LG room dc x t n j p q g s ∧ LpNum x j p q d i s
    | .prev j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpPrev x n j p q P a s ∧ LpRcx p q a s
    | .look j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t n j p q g a f s ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat ∧ s.regs.rax.toBitVec.toNat + 3 ≠ q.img.top
    | .arg j p q g _ _ => fun s => LpSt LG room dc x t n j p q g s ∧ s.regs.rdx.toBitVec = lpAt x j (14 + n)
    | .fnum2 j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧ LpRcx p q a s
    | .ffar j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧ a = p.exprs.size - 1
    | .ffar2 j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q (lpM p q) a
    | .ffar3 j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q g.macc a
    | .ie1 j p q g _ _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧
        ((a = p.exprs.size - 1 ∧ LpRcx p q f s) ∨ (f = p.exprs.size - 1 ∧ LpRcx p q a s))
    | .ie2 j p q g _ _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧ LpCov p q (lpM p q) a ∧ LpRcx p q f s
    | .out j p q g _ _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧ LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f
    | .fin j p q g _ _ P a f | .finpi j p q g _ _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧
        (LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f) ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size) ∧
        s.regs.rax.toBitVec = win x.L (off x.ls j + P.length + 7 + n)
    | .finold j p q g _ _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧
        (LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f) ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size)
    | .fshort1 j p q g _ _ P a => fun s => a = p.exprs.size - 1 ∧ LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x n (off x.ls j + P.length + 6) s
    | .fshort2 j p q g _ _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q (lpM p q) a ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x n (off x.ls j + P.length + 6) s
    | .mk j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t n j p q g a f s ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat = s.regs.r11.toBitVec.toNat
    | .any j p q g _ _ a f => LpLine kApp0 LG room dc x t n j p q g a f
    | .nold j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t n j p q g a f s ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧ s.regs.rax.toBitVec.toNat ≠ q.img.top
    | .nmade j p q g _ e h p' q' => fun s => LoopCore (fun _ => LG p') room dc x t j p q g s ∧ MadeOK room x t.regs.r14.toBitVec j p q e h p' q' ∧
        Covers q.ids.tab (lpM p q) (NamesOf p'.st h) ∧ p.exprs.size < q.ids.cap ∧ j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 ∧
        s.regs.rbx.toBitVec = lpAt x (j + 1) 0 ∧ s.regs.r11.toBitVec.toNat = h ∧ h + 3 = q'.img.top ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
        LiveN n p.exprs.size s.regs.r13.toBitVec g ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63 ∧
        CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64)
    | .wrap j p q g _ _ => LpWrapW kApp0 LG room dc x t n j p q g
    | .carry j p q g _ _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN n (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ LoopCnt x j q g
    | .noroom j p q g => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0 ∧
        s.regs.r10.toBitVec = g.off.signExtend 64
  mem
    | .on _ _ q g c0 t0 | .digs _ _ q g c0 t0 | .tabin _ _ q g c0 t0 .. | .prev _ _ q g c0 t0 .. | .look _ _ q g c0 t0 .. | .arg _ _ q g c0 t0 | .tab _ _ q g c0 t0 | .fnum2 _ _ q g c0 t0 .. | .ie1 _ _ q g c0 t0 .. | .ie2 _ _ q g c0 t0 ..
    | .fshort1 _ _ q g c0 t0 .. | .fshort2 _ _ q g c0 t0 .. | .mk _ _ q g c0 t0 .. | .any _ _ q g c0 t0 .. | .nold _ _ q g c0 t0 .. | .wrap _ _ q g c0 t0
    | .carry _ _ q g c0 t0 | .ffar _ _ q g c0 t0 .. | .ffar2 _ _ q g c0 t0 .. | .ffar3 _ _ q g c0 t0 .. | .out _ _ q g c0 t0 .. | .fin _ _ q g c0 t0 .. | .finpi _ _ q g c0 t0 .. | .finold _ _ q g c0 t0 ..
    | .gen _ _ q g c0 t0 | .slow _ _ q g c0 t0 =>
        fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    | .nmade _ _ _ g t0 _ _ _ q => fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qSt q q.ids.ne t0) g s.regs.rsp.toBitVec)
    | .noroom _ _ q g => fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .on j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 22
    | .wrap j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 24
    | .carry j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 23
    | .arg j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 21
    | .tab j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 20
    | .digs j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 19
    | .tabin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 18
    | .prev j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .look j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .fnum2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 17
    | .fshort1 j .. | .fshort2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .ie1 j .. | .ie2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 15
    | .fin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 14
    | .finpi j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 13
    | .finold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .ffar j .. | .ffar2 j .. | .out j .. | .gen j .. | .slow j .. | .noroom j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .any j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .mk j .. | .ffar3 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 10
    | .nold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 9
    | .nmade j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2

inductive ZCut (V : Tables2) (W : RestView) where
  /-- line `j` begins with `{"app":{"arg":`, room for the lines up to the next id that ends in 0 is set aside -/
  | on (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  /-- the argument is not the last id -/
  | arg (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  /-- the argument has not as many digits as the ids: asked in the table of number texts -/
  | tab (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | digs (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | tabin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (d i : Nat)
  /-- the argument `a` is read, `P` is the line up to its end; the function is another id than the last -/
  | fnum2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- the argument or (`b`) the function is the last id, both are read; `rdx` as if the function had `n` digits -/
  | ie1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | ie2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | prev (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- a function of fewer digits: `rcx` marks the bytes that are no digits -/
  | fshort1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | fshort2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  /-- line `j` is whole, line `j + 1` begins like an application line, one of the children is the line before: the node goes behind it -/
  | mk (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  | any (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  /-- the younger child is not the last node: the look-up (`PsLines3OldX`, `Z`, with cut tables of their own) -/
  | nold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  | look (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 a f : Nat)
  /-- the node of line `j` was made (`p'`, `q'`) as the arena's last, its handle in `r11`; the map does not have it yet -/
  | nmade (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (t0 : Nat) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W))
  /-- the due id ends in 0: its image has the byte behind `9` for its last digit -/
  | wrap (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | carry (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | noroom (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  /-- the function is no loop's: the argument is the line before (`ffar`), or another whose mask is laid already (`ffar2`); `ffar3`: the line's word covers it -/
  | ffar (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | ffar2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | ffar3 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a : Nat)
  | out (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  /-- the line's own id is read, what follows is no application line's: `rax` = the eight bytes there -/
  | fin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | finpi (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | finold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (P : List UInt8) (a f : Nat)
  | gen (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)
  | slow (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat)

/-- **The cut table of the loop for nine digits**, over the words of the loop (`LpCells`) in front of the caller's frame `R`. -/
def zcuts (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) : Cuts (ZCut V W) where
  lab
    | .on .. => "ps_lines__z_on"
    | .arg .. => "ps_lines__z_arg"
    | .tab .. => "ps_lines__z_tab"
    | .digs .. => "ps_lines_more__z_short"
    | .tabin .. => "ps_lines__z_tab_in"
    | .prev .. => "ps_lines_more__z_prev"
    | .look .. => "ps_lines_more__z_look"
    | .fnum2 .. => "ps_lines__z_fnum2"
    | .ie1 .. => "ps_lines__z_ie1"
    | .ie2 .. => "ps_lines__z_ie2"
    | .fshort1 .. => "ps_lines__z_fshort1"
    | .fshort2 .. => "ps_lines__z_fshort2"
    | .mk .. => "ps_lines__z_mk"
    | .any .. => "ps_lines__z_any"
    | .nold .. => "ps_lines__z_nold"
    | .nmade .. => "ps_lines__z_nmade"
    | .wrap .. => "ps_lines__z_wrap"
    | .carry .. => "ps_lines__z_carry"
    | .noroom .. => "ps_lines__z_noroom"
    | .ffar .. => "ps_lines__z_ffar"
    | .ffar2 .. => "ps_lines__z_ffar2"
    | .ffar3 .. => "ps_lines__z_ffar3"
    | .out .. => "ps_lines__z_out"
    | .fin .. => "ps_lines__z_end"
    | .finpi .. => "ps_lines__z_end_pi"
    | .finold .. => "ps_lines__z_end_old"
    | .gen .. => "ps_lines__z_gen"
    | .slow .. => "ps_lines__z_slow"
  pre
    | .on j p q g _ _ | .tab j p q g _ _ | .gen j p q g _ _ | .slow j p q g _ _ => LpSt LG room dc x t 9 j p q g
    | .digs j p q g _ _ => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpText x j s
    | .tabin j p q g _ _ d i => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpNum x j p q d i s
    | .prev j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpPrev x 9 j p q P a s ∧ LpRcx p q a s
    | .look j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t 9 j p q g a f s ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat ∧ s.regs.rax.toBitVec.toNat + 3 ≠ q.img.top
    | .arg j p q g _ _ => fun s => LpSt LG room dc x t 9 j p q g s ∧ s.regs.rdx.toBitVec = lpAt x j (14 + 9)
    | .fnum2 j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧ LpRcx p q a s
    | .ffar j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧ a = p.exprs.size - 1
    | .ffar2 j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q (lpM p q) a
    | .ffar3 j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q g.macc a
    | .ie1 j p q g _ _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧
        ((a = p.exprs.size - 1 ∧ LpRcx p q f s) ∨ (f = p.exprs.size - 1 ∧ LpRcx p q a s))
    | .ie2 j p q g _ _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧ LpCov p q (lpM p q) a ∧ LpRcx p q f s
    | .out j p q g _ _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧ LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f
    | .fin j p q g _ _ P a f | .finpi j p q g _ _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧
        (LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f) ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size) ∧
        s.regs.rax.toBitVec = win x.L (off x.ls j + P.length + 7 + 9)
    | .finold j p q g _ _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧
        (LpCov p q (lpM p q) a ∧ LpCov p q (lpM p q) f) ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size)
    | .fshort1 j p q g _ _ P a => fun s => a = p.exprs.size - 1 ∧ LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x 9 (off x.ls j + P.length + 6) s
    | .fshort2 j p q g _ _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧ LpCov p q (lpM p q) a ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x 9 (off x.ls j + P.length + 6) s
    | .mk j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t 9 j p q g a f s ∧
        max (exAt q.ids f).toNat (exAt q.ids a).toNat = s.regs.r11.toBitVec.toNat
    | .any j p q g _ _ a f => LpLine kApp0 LG room dc x t 9 j p q g a f
    | .nold j p q g _ _ a f => fun s => LpLine kApp0 LG room dc x t 9 j p q g a f s ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧ s.regs.rax.toBitVec.toNat ≠ q.img.top
    | .nmade j p q g _ e h p' q' => fun s => LoopCore (fun _ => LG p') room dc x t j p q g s ∧ MadeOK room x t.regs.r14.toBitVec j p q e h p' q' ∧
        Covers q.ids.tab (lpM p q) (NamesOf p'.st h) ∧ p.exprs.size < q.ids.cap ∧ j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 ∧
        s.regs.rbx.toBitVec = lpAt x (j + 1) 0 ∧ s.regs.r11.toBitVec.toNat = h ∧ h + 3 = q'.img.top ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
        LiveN 9 p.exprs.size s.regs.r13.toBitVec g ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 20 < 2 ^ 63 ∧
        CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (lpCnt g p.exprs.size - 2#64)
    | .wrap j p q g _ _ => LpWrapW kApp0 LG room dc x t 9 j p q g
    | .carry j p q g _ _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN 9 (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ LoopCnt x j q g
    | .noroom j p q g => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0 ∧
        s.regs.r10.toBitVec = g.off.signExtend 64
  mem
    | .on _ _ q g c0 t0 | .digs _ _ q g c0 t0 | .tabin _ _ q g c0 t0 .. | .prev _ _ q g c0 t0 .. | .look _ _ q g c0 t0 .. | .arg _ _ q g c0 t0 | .tab _ _ q g c0 t0 | .fnum2 _ _ q g c0 t0 .. | .ie1 _ _ q g c0 t0 .. | .ie2 _ _ q g c0 t0 ..
    | .fshort1 _ _ q g c0 t0 .. | .fshort2 _ _ q g c0 t0 .. | .mk _ _ q g c0 t0 .. | .any _ _ q g c0 t0 .. | .nold _ _ q g c0 t0 .. | .wrap _ _ q g c0 t0
    | .carry _ _ q g c0 t0 | .ffar _ _ q g c0 t0 .. | .ffar2 _ _ q g c0 t0 .. | .ffar3 _ _ q g c0 t0 .. | .out _ _ q g c0 t0 .. | .fin _ _ q g c0 t0 .. | .finpi _ _ q g c0 t0 .. | .finold _ _ q g c0 t0 ..
    | .gen _ _ q g c0 t0 | .slow _ _ q g c0 t0 =>
        fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec)
    | .nmade _ _ _ g t0 _ _ _ q => fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q q.ids.ne t0) g s.regs.rsp.toBitVec)
    | .noroom _ _ q g => fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .on j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 22
    | .wrap j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 24
    | .carry j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 23
    | .arg j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 21
    | .tab j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 20
    | .digs j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 19
    | .tabin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 18
    | .prev j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .look j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .fnum2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 17
    | .fshort1 j .. | .fshort2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .ie1 j .. | .ie2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 15
    | .fin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 14
    | .finpi j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 13
    | .finold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .ffar j .. | .ffar2 j .. | .out j .. | .gen j .. | .slow j .. | .noroom j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .any j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .mk j .. | .ffar3 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 10
    | .nold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 9
    | .nmade j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2

/-! ## Where the loops are entered and left -/

section
variable (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
  (ra : Int64) (t : MachineData) (j : Nat) (T : MachineState → Prop)

/-- The first form at `ps_lines__fnread`: the argument `a` is read, `rax` the eight bytes behind it, which are not `,"fn":` with the last id. -/
def FnreadH (p : PState) (q : PImg V (withTab W)) : Prop := ∀ (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData), ArF false LG room dc x t j p q g P a s →
  s.regs.rax.toBitVec = win x.L (off x.ls j + P.length) → Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem →
  Runs (Kraken.Labels.label! "ps_lines__fnread") s T

def LnOldH (kw : List UInt8) (lab : String) (p : PState) (q : PImg V (withTab W)) : Prop := ∀ (g : Rd) (s : MachineData), Ln LG room dc x t j p q g kw s →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! lab) s T

/-- The first form at `ps_lines__step`: the line before made the last expression, `r13` still holds its image. -/
def StepH (p : PState) (q : PImg V (withTab W)) : Prop := ∀ (g : Rd) (s : MachineData), StepRegs LG room dc x t j p q g s → LoopCnt x j q g →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__step") s T

/-- The first form at `ps_lines__next`. -/
def NxtH (p : PState) (q : PImg V (withTab W)) : Prop := ∀ (g : Rd) (s : MachineData), LoopRegs LG room dc x t j p q g s → LoopCnt x j q g →
  Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__next") s T

/-- **A run from a loop's head `lab` at line `j`**, which begins with `kw`; ids of `n` digits, `w` and `v` the loops' words. -/
def LpH (kw : List UInt8) (lab : String) (n : Nat) (w : BitVec 32) (v : BitVec 64) : Prop :=
  ∀ (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (s : MachineData), LpStW kw LG room dc x t n j p q g s →
    Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! lab) s T

/-- **A run from a loop's wrap `lab` at line `j`.** -/
def LpWrapH (kw : List UInt8) (lab : String) (n : Nat) (w : BitVec 32) (v : BitVec 64) : Prop :=
  ∀ (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 t0 : Nat) (s : MachineData), LpWrapW kw LG room dc x t n j p q g s →
    Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qSt q c0 t0) g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! lab) s T

/-- **The next line, of each kind, in the loops for `n` digits**: the exits of a line that was read inside a loop. `X`, `L`, `P`: the labels' first letters. -/
structure NextLn (X L P : String) (n : Nat) (w : BitVec 32) (v : BitVec 64) : Prop where
  app : LpH LG room dc x R ra t j T kApp0 (X ++ "_on") n w v
  appw : LpWrapH LG room dc x R ra t j T kApp0 (X ++ "_wrap") n w v
  lam : LpH LG room dc x R ra t j T kLamW L n w v
  lamw : LpWrapH LG room dc x R ra t j T kLamW (L ++ "_wrap") n w v
  pi : LpH LG room dc x R ra t j T kPiW P n w v
  piw : LpWrapH LG room dc x R ra t j T kPiW (P ++ "_wrap") n w v

/-- The next line for six to eight digits, and for nine. -/
abbrev NextX (n : Nat) : Prop := NextLn LG room dc x R ra t j T "ps_lines__x" "ps_lines__kl" "ps_lines__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)
abbrev NextZ (w : BitVec 32) (v : BitVec 64) : Prop := NextLn LG room dc x R ra t j T "ps_lines__z" "ps_lines__ql" "ps_lines__qp" 9 w v

/-- **The ways out of the loops into the first form**, at whatever line from `j0` on they are left, with the loops' words somewhere in the frame `R'`. -/
structure Outs (j0 : Nat) (R' : SepProp) : Prop where
  gen : ∀ j p q, j0 ≤ j → j < x.ls.length → GenH LG room dc x R' ra t j p q T
  on : ∀ j p q, j0 ≤ j → j < x.ls.length → OnH LG room dc x R' ra t j p q T
  fnread : ∀ j p q, j0 ≤ j → j < x.ls.length → FnreadH LG room dc x R' ra t j T p q
  ie : ∀ j p q, j0 ≤ j → j < x.ls.length → IeH LG room dc x R' ra t j p q T
  appmk : ∀ j p q, j0 ≤ j → j < x.ls.length → AppMkH LG room dc x R' ra t j p q T
  lam : ∀ j p q, j0 ≤ j → j < x.ls.length → LnOldH LG room dc x R' ra t j T kLam0 "ps_lines__lam_old" p q
  pi : ∀ j p q, j0 ≤ j → j < x.ls.length → LnOldH LG room dc x R' ra t j T kPiW "ps_lines__pi_old" p q
  carry : ∀ j p q, j0 < j → j < x.ls.length → CarryH LG room dc x R' ra t j p q T
  step : ∀ j p q, j0 < j → j ≤ x.ls.length → StepH LG room dc x R' ra t j T p q
  next : ∀ j p q, j0 < j → j ≤ x.ls.length → NxtH LG room dc x R' ra t j T p q
  give : GiveH R' t T

end

def LoopStatement (V : Tables2) (W : RestView) : Prop :=
  ∀ (LG : LGT) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (R : SepProp) (ra : Int64) (t : MachineData) (T : MachineState → Prop) (j0 : Nat) (_ : RdLoopAcc t.regs.r14.toBitVec),
    Outs LG room dc x ra t T j0 (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec ∗ R) →
    (∀ p q, ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec ∗ R) ra t j0 p q T) ∧
    (∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kLamW "ps_lines__kl" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∧
      LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kPiW "ps_lines__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) ∧
    (∀ w v, LpSet w v → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kLamW "ps_lines__ql" 9 w v ∧
      LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j0 T kPiW "ps_lines__qp" 9 w v)

end ConLecheX86.F2.Prove.F1.PsLines2
