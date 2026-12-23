import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M3a.Scope
import ConLecheX86.M3b.ProjGuard
import ConLecheX86.M3k.LBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.Read

/-- The ghost of a call of a read-only walk: the store, its image, the stack-limit word, the stack area's
lowest byte. -/
structure RdArgs where
  st : Store
  img : StoreImg
  lim : BitVec 64
  lo : BitVec 64

/-- The cells a reader is handed: the arena words, the stack-limit word, the stack area below the entry. -/
def RdCells (x : RdArgs) (t : MachineData) : SepProp :=
  (t.regs.r15.toBitVec ↦₆₄* x.img.ws) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)

variable [XHost]

/-- **The reader form**: `model st t` is the model's answer on the argument registers of `t`, `need st t` what
the reader asks of them. -/
def readC (need : Store → MachineData → Prop) (model : Store → MachineData → Option Bool) : Contract RdArgs where
  pre x t := RdCells x t
  args x t := StoreImgOK x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧ need x.st t
  post x t _ := RdCells x t
  res x t s := ∃ b : Bool, model x.st t = some b ∧ s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- LBV's base word in the state block (R0 `S_LBV_BASE`). -/
def sLbvBase : Nat := 1488

/-- LBV's slots: `2 ^ 22` of 16 bytes, `2 ^ 26` bytes in all (R0 `LBV_IDX_SHIFT` 38). -/
def lbvSlots : Nat := 2 ^ 22

/-- LBV's words: the two of each slot. -/
def lbvWords : Nat := 2 * lbvSlots

/-- LBV's image: where the table is and the words it holds, two per slot. -/
structure LbvImg where
  base : BitVec 64
  ws : List (BitVec 64)

/-- What slot `i` holds, when both its words are in the image: the key `e + 2 ^ 32 * c` of the first word, and
the width and the answer word of the two halves of the second (`has_loose_bvar_in.s` writes `[0]` the key as one
8-byte store, `[8]` the width and `[12]` the answer as two u32 stores). The answer comes out as the WORD that is
there, not as a `Bool`: a hit returns it to `rax` unchanged, so what it holds is part of what the table must
guarantee. -/
def LbvImg.claim (li : LbvImg) (i : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match li.ws[2 * i]?, li.ws[2 * i + 1]? with
  | some k, some v => some (k.toNat % 2 ^ 32, k.toNat / 2 ^ 32, v.toNat % 2 ^ 32, v.toNat / 2 ^ 32)
  | _, _ => none

def LbvImg.OK (li : LbvImg) (st : Store) : Prop :=
  ∀ i < lbvSlots, ∀ e c w a, li.claim i = some (e, c, w, a) → w ≠ 0 → lbvSlot e c = i →
    (st.nodes[e]?).isSome ∧ a ≤ 1 ∧ looseBVarInS st w e c = some (decide (a ≠ 0))

/-- LBV's cells at the state block `S`: the base word, and the table's words at that base. -/
def LbvImg.cells (li : LbvImg) (S : BitVec 64) : SepProp :=
  ((S + BitVec.ofNat 64 sLbvBase) ↦₆₄ li.base) ∗ (li.base ↦₆₄* li.ws)

def LbvImg.acc (li : LbvImg) (S : BitVec 64) : Prop :=
  RdOK (S + BitVec.ofNat 64 sLbvBase) 8 ∧ RdOK li.base (8 * lbvWords) ∧ WrOK li.base (8 * lbvWords)

/-- The ghost values of a reader that is lent LBV as well. -/
structure LbvArgs extends RdArgs where
  li : LbvImg

/-- The cells such a reader is handed: `RdCells` and LBV's, the table at the state block. -/
def LbvCells (x : LbvArgs) (t : MachineData) : SepProp :=
  RdCells x.toRdArgs t ∗ x.li.cells t.regs.r14.toBitVec

/-- **The reader form that is lent LBV**: `readC` with the memo's table in the cells, the access facts, the
arguments and the post. The store is not touched, so the answer is the same model read as `readC`'s; what the
post gives back is the table's words, of the same length and sound for the same store. -/
def lbvReadC (need : Store → MachineData → Prop) (model : Store → MachineData → Option Bool) :
    Contract LbvArgs where
  pre x t := LbvCells x t
  args x t := StoreImgOK x.st x.img ∧ x.lo.toNat + 64 ≤ x.lim.toNat ∧
    x.li.ws.length = lbvWords ∧ x.li.base.toNat + 8 * lbvWords ≤ 2 ^ 64 ∧ x.li.OK x.st ∧ need x.st t
  post x t _ := ∃∗ ws' : List (BitVec 64),
    ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨x.li.base, ws'⟩ x.st⌝ ∗
      (RdCells x.toRdArgs t ∗ LbvImg.cells ⟨x.li.base, ws'⟩ t.regs.r14.toBitVec)
  res x t s := ∃ b : Bool, model x.st t = some b ∧ s.regs.rax.toBitVec.toNat = b.toNat
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (8 * x.img.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.li.acc t.regs.r14.toBitVec

/-- **LBV's table at `S` with SOME words**: the length and the invariant kept, which is what `lbvReadC`'s `post`
hands back. -/
def LAny (base : BitVec 64) (st : Store) (S : BitVec 64) : SepProp :=
  ∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
    LbvImg.cells ⟨base, ws'⟩ S

omit [XHost] in
/-- The table as it was lent is one such table: the witness is its own words. -/
theorem cells_any {li : LbvImg} {st : Store} {S : BitVec 64} (hlen : li.ws.length = lbvWords)
    (hok : li.OK st) : li.cells S ⊢ LAny li.base st S := by
  unfold LAny
  exact Entails.sepExists_right li.ws (SepProp.pure_intro ⟨hlen, hok⟩)

omit [XHost] in
/-- **`lbvReadC`'s `post` is the reader's own cells beside some table**: the existential and its pure facts move
out past `A`, which is how a caller matches the post against a frame it already holds. -/
theorem post_eq (A : SepProp) (base : BitVec 64) (st : Store) (S : BitVec 64) :
    (∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
      (A ∗ LbvImg.cells ⟨base, ws'⟩ S)) = A ∗ LAny base st S := by
  unfold LAny
  rw [SepProp.sepConj_sepExists]
  congr 1
  funext ws'
  exact (sepConj_pure_left_comm _ _ _).symm

/-- **`wscoped(rdi d, rsi e)`**: `wscopedBW st d e`; `e` a live expression handle. -/
def wscopedC : Contract RdArgs :=
  readC (fun st t => (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => wscopedBW st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)

/-- **`has_loose_bvar_in(rdi d, rsi w, rdx e)`**: `hasLooseBVarInH d w e`'s value; `e` a live expression handle.
Lent LBV: the walk takes the memo arm when byte 1 of the root node is at least 240. -/
def hasLooseBVarInC : Contract LbvArgs :=
  lbvReadC (fun st t => (st.decodeE t.regs.rdx.toBitVec.toNat).isSome)
    (fun st t => if t.regs.rsi.toBitVec.toNat = 0 then some false
      else looseBVarInS st t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rdi.toBitVec.toNat)

/-- **`has_loose_bvar(rdi i, rsi e)`**: `hasLooseBVarBH i e`'s value; `e` a live expression handle. Lent LBV as
`hasLooseBVarInC` is. -/
def hasLooseBVarC : Contract LbvArgs :=
  lbvReadC (fun st t => (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => looseBVarBS st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat)

end ConLecheX86.Prove.F5.Read
