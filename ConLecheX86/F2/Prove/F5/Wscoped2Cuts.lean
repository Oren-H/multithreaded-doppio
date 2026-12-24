import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import X86WP.Mech.CallRoom
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

variable [XHost]

/-- `wscopedGoC` for handles below `n`. -/
def goCn (n : Nat) : Contract WsArgs :=
  { wscopedGoC with args := fun x t => wscopedGoC.args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-- The visited handle and cursor of the entry. -/
abbrev e0 (t : MachineData) : Nat := t.regs.rdi.toBitVec.toNat
abbrev c0 (t : MachineData) : Nat := t.regs.rsi.toBitVec.toNat

/-- The table slot of a visit of `cur` (the text's `imulq %rdi, %rcx; shrq $40; andq $-8`: the byte
`8 j` of the table, `j` the top 21 bits of the product) and its address. -/
def slotIx (cur : Nat) : Nat := (11400714819323198485 * cur % 2 ^ 64) / 2 ^ 43

def slotAddr (S : BitVec 64) (cur : Nat) : BitVec 64 := S + 37748736#64 + BitVec.ofNat 64 (8 * slotIx cur)

/-- The facts of the entry (register-free in the current state). -/
def Ent (n : Nat) (x : WsArgs) (t : MachineData) : Prop :=
  (goCn (n + 1)).args x t ∧ WsAcc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

omit [XHost] in
/-- A table reached from the entry: its length and its promise. -/
structure WsOK (x : WsArgs) (ws1 : List (BitVec 64)) : Prop where
  len : ws1.length = wscWords
  ok : ConLecheX86.Hand.WscTab.WscOK x.st ws1

omit [XHost] in
/-- The visit `(c, cur)` reached from the entry. -/
def Inv (n : Nat) (x : WsArgs) (t : MachineData) (c cur : Nat) : Prop :=
  (x.st.decodeE cur).isSome ∧ x.st.hasFV cur = true ∧ cur ≤ n ∧
    wscopedBW x.st (c0 t) (e0 t) = wscopedBW x.st c cur

omit [XHost] in
/-- The registers at a cut before the frame: as at the entry. -/
def Top (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The registers and facts at a cut after the frame (40 bytes pushed). -/
def Arm (n : Nat) (x : WsArgs) (t : MachineData) (c cur : Nat) (ws1 : List (BitVec 64)) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec + 40#64 = t.regs.rsp.toBitVec ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = c ∧
  Inv n x t c cur ∧ Ent n x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ WsOK x ws1

omit [XHost] in
/-- The memory at a cut after the frame (`r` the stack pointer, `B = r15`, `S = r14`): the return cell, the pushed
handle, the slot address, the saved `rbx` `rbp`, the pad word, the callee's return cell, the rest of the stack
area, the arena, the walk words (the T14 area `x.ws`), the table WSC at `ws1`, the caller's frame. -/
def FM (x : WsArgs) (R : SepProp) (ra : Int64) (r B S : BitVec 64) (ws1 : List (BitVec 64))
    (key sl v1 v2 : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ key) ∗ ((r + 24#64) ↦₆₄ sl) ∗ ((r + 16#64) ↦₆₄ v1) ∗
    ((r + 8#64) ↦₆₄ v2) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion x.lo ((r - 8#64).toNat - x.lo.toNat) ∗
    ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ LiftCells S x.lim x.gen x.wbase x.ws ∗ WscCells S ws1 ∗ R)

/-- `FM` at the state `s` for the visit `cur` of the entry `t`. -/
abbrev ArmMem (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) (cur : Nat) (ws1 : List (BitVec 64))
    (s : MachineData) : SepProp :=
  FM x R ra s.regs.rsp.toBitVec s.regs.r15.toBitVec s.regs.r14.toBitVec ws1 (BitVec.ofNat 64 cur)
    (slotAddr t.regs.r14.toBitVec cur) t.regs.rbx.toBitVec t.regs.rbp.toBitVec

/-- The memory at a cut before the frame: as at the entry. -/
abbrev TopMem (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (wscopedGoC.pre x t.noMem ∗ R)

inductive Cut
  | entry
  | loop (c cur : Nat)
  | miss (c cur : Nat)
  | two (c cur f a : Nat) (ws1 : List (BitVec 64))
  | lett (c cur ty v b : Nat) (ws1 : List (BitVec 64))
  | letV (c cur ty v b : Nat) (ws1 : List (BitVec 64))
  | last (c cur lc : Nat) (ws1 : List (BitVec 64))
  | out1 (c cur : Nat) (ws1 : List (BitVec 64))
  | out0 (c cur : Nat) (ws1 : List (BitVec 64))

/-- The node facts of the arm `two`: an app, lam or forallE node `cur` (12 bytes) whose units 1 and 2 are `f`, `a`. -/
def TwoP (n : Nat) (x : WsArgs) (c cur f a : Nat) : Prop :=
  (x.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 a) ∧ f < cur ∧ a < cur ∧ (x.st.decodeE f).isSome ∧
    (x.st.decodeE a).isSome ∧ wscopedBW x.st c cur = andO (wscopedBW x.st c f) (fun _ => wscopedBW x.st c a) ∧
    cur + 3 ≤ x.img.us.length ∧ n = n

/-- The node facts of the arm `let`: word 1 `pack ty v` (units 2, 3), word 3 `pack b 0` (unit 6 is `b`). -/
def LetP (x : WsArgs) (c cur ty v b : Nat) : Prop :=
  (x.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 ty ∧ x.img.us.getD (cur + 3) 0 = BitVec.ofNat 32 v) ∧
    x.img.us.getD (cur + 6) 0 = BitVec.ofNat 32 b ∧ ty < cur ∧ v < cur ∧
    b < cur ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE v).isSome ∧ (x.st.decodeE b).isSome ∧
    cur + 8 ≤ x.img.us.length

def cuts (n : Nat) (x : WsArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "wscoped_go" | .loop .. => "wscoped_go__loop" | .miss .. => "wscoped_go__miss"
    | .two .. => "wscoped_go__two" | .lett .. => "wscoped_go__let" | .letV .. => "wscoped_go__let_v"
    | .last .. => "wscoped_go__last" | .out1 .. => "wscoped_go__out1" | .out0 .. => "wscoped_go__out0"
  pre
    | .entry => fun s => Top t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ Ent n x t ∧
        RdOK s.regs.rsp.toBitVec 8
    | .loop c cur => fun s => Top t s ∧ s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.rsi.toBitVec.toNat = c ∧
        Inv n x t c cur ∧ Ent n x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK s.regs.rsp.toBitVec 8
    | .miss c cur => fun s => Top t s ∧ s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.rsi.toBitVec.toNat = c ∧
        Inv n x t c cur ∧ Ent n x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        s.regs.rax.toBitVec = hdrAt x.img.us cur ∧
        s.regs.rcx.toBitVec = slotAddr t.regs.r14.toBitVec cur ∧
        (∀ v, x.st.viewE? cur = some v → tagOf (.e v) ≠ 2 ∧ tagOf (.e v) ≠ 11)
    | .two c cur f a ws1 => fun s => Arm n x t c cur ws1 s ∧ TwoP n x c cur f a
    | .lett c cur ty v b ws1 => fun s => Arm n x t c cur ws1 s ∧ LetP x c cur ty v b ∧
        wscopedBW x.st c cur =
          andO (wscopedBW x.st c ty) (fun _ => andO (wscopedBW x.st c v) (fun _ => wscopedBW x.st c b))
    | .letV c cur ty v b ws1 => fun s => Arm n x t c cur ws1 s ∧ LetP x c cur ty v b ∧
        wscopedBW x.st c cur = andO (wscopedBW x.st c v) (fun _ => wscopedBW x.st c b)
    | .last c cur lc ws1 => fun s => Arm n x t c cur ws1 s ∧ s.regs.rdi.toBitVec.toNat = lc ∧ lc < cur ∧
        (x.st.decodeE lc).isSome ∧ wscopedBW x.st c cur = wscopedBW x.st c lc
    | .out1 c cur ws1 => fun s => Arm n x t c cur ws1 s ∧ wscopedBW x.st c cur = some true
    | .out0 c cur ws1 => fun s => Arm n x t c cur ws1 s ∧ wscopedBW x.st c cur = some false
  mem
    | .entry | .loop .. | .miss .. => fun _ => SepProp.Satisfies (TopMem x R ra t)
    | .two c cur _ _ ws1 | .lett c cur _ _ _ ws1 | .letV c cur _ _ _ ws1 | .last c cur _ ws1 | .out1 c cur ws1
    | .out0 c cur ws1 => fun s => SepProp.Satisfies (ArmMem x R ra t cur ws1 s)
  meas
    | .entry => fun _ => n + 11
    | .loop _ cur => fun _ => cur + 10
    | .miss .. => fun _ => 9
    | .two .. => fun _ => 8 | .lett .. => fun _ => 8 | .letV .. => fun _ => 7 | .last .. => fun _ => 6
    | .out1 .. => fun _ => 2 | .out0 .. => fun _ => 1

/-! ## Facts the regions share (the table WSC) -/

omit [XHost] in
theorem slotIx_lt (cur : Nat) : slotIx cur < wscWords := by
  unfold slotIx wscWords
  have := Nat.mod_lt (11400714819323198485 * cur) (show 0 < 2 ^ 64 by decide)
  lia

omit [XHost] in
/-- The mask `-8` clears the low three bits. -/
theorem and_m8_toNat (y : BitVec 64) : (y &&& 18446744073709551608#64).toNat = 8 * (y.toNat / 8) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551608#64).toNat = (2 ^ 61 - 1) <<< 3 := by decide
  rw [hm, and_mask]
  have := y.isLt
  lia

omit [XHost] in
/-- **The slot offset of the text**: `(K * rdi) >>> 40 &&& -8` is the byte `8 * slotIx rdi` of the table. -/
theorem probe_off (rdi : BitVec 64) :
    ((11400714819323198485#64 * rdi) >>> 40 &&& 18446744073709551608#64).toNat = 8 * slotIx rdi.toNat := by
  rw [and_m8_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul]
  unfold slotIx
  simp only [BitVec.toNat_ofNat]
  rw [Nat.div_div_eq_div_mul, show 2 ^ 43 = 2 ^ 40 * 8 by decide]

omit [XHost] in
/-- The slot address's offset from the table's base. -/
theorem slotAddr_off (S : BitVec 64) (cur : Nat) :
    (slotAddr S cur - (S + 37748736#64)).toNat = 8 * slotIx cur := by
  have := slotIx_lt cur
  unfold slotAddr wscWords at *
  rw [show S + 37748736#64 + BitVec.ofNat 64 (8 * slotIx cur) - (S + 37748736#64) =
      BitVec.ofNat 64 (8 * slotIx cur) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The word `cur | c << 32` written at `wscoped_go__out1`: its halves are `cur` and `c`. -/
theorem word_halves {c cur : Nat} (hc : c < 2 ^ 32) (hcur : cur < 2 ^ 32) (r : BitVec 64) (hr : r.toNat = c) :
    ConLecheX86.Prove.Lvl.LvlC.lo32 (r <<< 32 ||| BitVec.ofNat 64 cur) = cur ∧
      ConLecheX86.Prove.Lvl.LvlC.hi32 (r <<< 32 ||| BitVec.ofNat 64 cur) = c := by
  have e : (r <<< 32 ||| BitVec.ofNat 64 cur).toNat = 2 ^ 32 * c + cur := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hr, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show cur < 2 ^ 64 by lia), Nat.mod_eq_of_lt (show c * 2 ^ 32 < 2 ^ 64 by lia),
      Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hcur]
  unfold ConLecheX86.Prove.Lvl.LvlC.lo32 ConLecheX86.Prove.Lvl.LvlC.hi32
  rw [e]
  lia

end ConLecheX86.F2.Prove.F5.Wscoped2
