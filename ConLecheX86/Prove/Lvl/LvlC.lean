import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M3k.Model
import X86WP.Heap.Store
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Lvl.LvlC

/-! ## The level-simplification cells -/

/-- A level node of the store. -/
def IsL (st : Store) (h : Nat) : Prop := ∃ v, st.viewL? h = some v

/-- The low and high halves of a word. -/
def lo32 (w : BitVec 64) : Nat := w.toNat % 2 ^ 32
def hi32 (w : BitVec 64) : Nat := w.toNat / 2 ^ 32

/-- A u32 memo cell: `0` = no entry. -/
def dec32 (v : Nat) : Option Nat := if v = 0 then none else some v

/-- **The machine's lsimp cells EQUAL the model's memo `lsimp`**: at every level node `h` the low half of word
`h + 2`; no entry at any other key; every entry backed (the `lsimp` clause of M3k's `KOK`). -/
structure LsRel (σ : RState) (ws : List (BitVec 64)) : Prop where
  cell : ∀ h, IsL σ.store h → σ.lsimp.get? h = dec32 (lo32 (ws.getD (h + 2) 0))
  dom : ∀ h v, σ.lsimp.get? h = some v → IsL σ.store h
  back : ∀ u v, σ.lsimp.get? u = some v → ∃ lu,
    σ.store.decodeL u = some lu ∧ σ.store.decodeL v = some (Level.simplify lu)

/-- The machine's memo write (`movl %eax, 16(%r15,%rbx,8)`): the low half of word `h + 2` := `v`. -/
def lput (ws : List (BitVec 64)) (h v : Nat) : List (BitVec 64) :=
  ws.set (h + 2) (putW (ws.getD (h + 2) 0#64) 0 .W32 (BitVec.ofNat 32 v))

/-- **What a level call leaves of the image** (`st'` the store after it): the arena's length, the hot tables'
place and size, the top only grows; below the old top a word is unchanged or it is the lsimp cell of a level node
of `st'` with its high half unchanged. (A maker's `Grow` is one; the chain of two is one, `LGrow.trans`.) -/
structure LGrow (st' : Store) (img img' : StoreImg) : Prop where
  len : img'.ws.length = img.ws.length
  top : img.top ≤ img'.top
  old : ∀ j, j < img.top → img'.ws.getD j 0 = img.ws.getD j 0 ∨
    ∃ h, j = h + 2 ∧ IsL st' h ∧ hi32 (img'.ws.getD j 0) = hi32 (img.ws.getD j 0)
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg

/-- **The other tables do not read the lsimp cells**: a write of the low half of a level node's word 2 keeps
`V.ok` (T_GEN, the bvar table: they read no level node's word 2). -/
def LKeep (V : Tables) : Prop :=
  ∀ {st : Store} {img : StoreImg} {vi : V.Img} {h v : Nat}, st.WF → IsL st h → V.ok st img vi →
    V.ok st { img with ws := lput img.ws h v } vi

/-! ## The contract form -/

/-- The ghost values of a level call: the model state, the store's image, the other tables' image, the stack
area's lowest byte, the limit word's value. -/
structure LArgs (V : Tables) where
  σ : RState
  img : StoreImg
  vi : V.Img
  lo : BitVec 64
  lim : BitVec 64

/-- The cells at `B` (`r15`) and `S` (`r14`): the store, the other tables, the limit word `S_STACK_LIMIT` (R0 56). -/
def LCells (V : Tables) (B S : BitVec 64) (img : StoreImg) (vi : V.Img) (lim : BitVec 64) : SepProp :=
  StoreCells B S img ∗ V.cells S vi ∗ ((S + 56#64) ↦₆₄ lim)

abbrev cSlack : Nat := 1048576

/-- **What a level call leaves besides its value**: the image of the new state, the change confined to the store
and `lsimp`. -/
structure LPost (V : Tables) (S : BitVec 64) (σ σ' : RState) (img img' : StoreImg) (vi' : V.Img) : Prop where
  imgOK : StoreImgOK σ'.store img'
  tabs : V.ok σ'.store img' vi'
  tacc : V.acc S vi'
  ls : LsRel σ' img'.ws
  grow : LGrow σ'.store img img'
  ext : σ.store.Ext σ'.store
  only : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp }
  fresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent → σ.store.nodes[h]? = none →
    ∀ w ∈ ConLecheX86.Prove.F7.cacheWords ent.node, img'.ws.getD (h + w) 0#64 = 0#64 ∨
      (w = 2 ∧ IsL σ'.store h ∧ hi32 (img'.ws.getD (h + 2) 0#64) = 0)
  /-- The declaration words and the two literal flags are unchanged (a level run only interns). -/
  decl : σ'.store.decl = σ.store.decl
  natRes : σ'.store.natRes = σ.store.natRes
  strRes : σ'.store.strRes = σ.store.strRes
  /-- The R clause of the step. -/
  rbits : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store

variable [XHost]

def lvC (V : Tables) (need : Nat) (ok : LArgs V → MachineData → Prop) {α : Type} (run : MachineData → RM α)
    (res : MachineData → RState → RState → α → MachineData → Prop) : Contract (LArgs V) where
  pre x t := LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := StoreImgOK x.σ.store x.img ∧ V.ok x.σ.store x.img x.vi ∧ LsRel x.σ x.img.ws ∧
    x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat ∧ ok x t
  post x t s := ∃∗ σ' : RState, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
    ⌜∃ v, run t x.σ = .ok (v, σ') ∧ res t x.σ σ' v s ∧ LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi'⌝ ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- A level handle argument: the register's 64 bits are the handle (zero-extended) and it decodes. -/
def LArg (σ : RState) (r : BitVec 64) : Prop := r.toNat < 2 ^ 32 ∧ (σ.store.decodeL r.toNat).isSome

/-! ## The contracts -/

/-- **`lvl_simplify(edi u) -> eax`**: `simplifyLH u` (the memo `lsimp` at the call's key; on a miss the walk and
ONE row); `rax` the result, zero-extended, a level handle of `Level.simplify` of `u`'s decode. Guarded. -/
def simpC (V : Tables) : Contract (LArgs V) :=
  lvC V 0 (fun x t => LArg x.σ t.regs.rdi.toBitVec) (fun t => simplifyLH t.regs.rdi.toBitVec.toNat)
    (fun t σ σ' r s => s.regs.rax.toBitVec.toNat = r ∧ ∃ l, σ.store.decodeL t.regs.rdi.toBitVec.toNat = some l ∧
      σ'.store.decodeL r = some (Level.simplify l))

/-- `combiningLH` at the decode of its first handle (`Level.combining`'s recursion index). -/
def combLH (a b : Handle) : RM Handle := do
  match (← get).store.decodeL a with
  | some la => combiningLH la a b
  | none => throw .exhausted

/-- **`lvl_combining(edi a, esi b) -> eax`**: `combiningLH` (`Level.combining` on two handles; interns the `max`
node and the `succ` chain); `rax` the result, a level handle of `Level.combining` of the decodes. Unguarded:
16 bytes (`rbx`, a maker's return cell). -/
def combC (V : Tables) : Contract (LArgs V) :=
  lvC V 16 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => combLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun t σ σ' c s => s.regs.rax.toBitVec.toNat = c ∧ ∃ la lb, σ.store.decodeL t.regs.rdi.toBitVec.toNat = some la ∧
      σ.store.decodeL t.regs.rsi.toBitVec.toNat = some lb ∧ σ'.store.decodeL c = some (Level.combining la lb))

/-- The answer code of the comparisons: `1` some true, `0` some false, `2` none. -/
def ocode : Option Bool → Nat
  | some true => 1
  | some false => 0
  | none => 2

def leqCoreC (V : Tables) : Contract (LArgs V) :=
  lvC V 0 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec ∧
      t.regs.rdx.toBitVec.toInt.natAbs + t.regs.rcx.toBitVec.toNat % 2 ^ 32 < 2 ^ 63)
    (fun t => leqCoreLH (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toInt)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

/-- **`lvl_leq(edi u, esi v) -> eax`**: `leqLH u v` (both sides simplified, then `leqCoreLH` at
`Level.defaultFuel`); `rax` its code. Unguarded: 32 bytes (`rbx`, `rbp`, 8 of padding, the return cell of
`lvl_simplify`), then a tail jump to `lvl_leq_core`. -/
def leqC (V : Tables) : Contract (LArgs V) :=
  lvC V 32 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => leqLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

end ConLecheX86.Prove.Lvl.LvlC
