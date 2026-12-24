import ConLecheX86.Prove.Lvl.LvlC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.LvlC

open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)

/-! ## The level-simplification cells (NONMECH: unit `h + 4`) -/

/-- **The machine's lsimp cells EQUAL the model's memo `lsimp`**: at every level node `h` the 32-bit unit `h + 4`;
no entry at any other key; every entry backed (the `lsimp` clause of M3k's `KOK`). -/
structure LsRel (σ : RState) (us : List (BitVec 32)) : Prop where
  cell : ∀ h, IsL σ.store h → σ.lsimp.get? h = dec32 (us.getD (h + 4) 0#32).toNat
  dom : ∀ h v, σ.lsimp.get? h = some v → IsL σ.store h
  back : ∀ u v, σ.lsimp.get? u = some v → ∃ lu,
    σ.store.decodeL u = some lu ∧ σ.store.decodeL v = some (Level.simplify lu)

/-- The machine's memo write (`movl %eax, 16(%r15,%rbx,4)`): unit `h + 4` := `v`. -/
def lput (us : List (BitVec 32)) (h v : Nat) : List (BitVec 32) :=
  us.set (h + 4) (BitVec.ofNat 32 v)

/-- **What a level call leaves of the image** (`st'` the store after it): the arena's length, the hot tables'
place and size, the top only grows; below the old top a unit is unchanged or it is the lsimp cell (unit `h + 4`)
of a level node `h` of `st'`. -/
structure LGrow (st' : Store) (img img' : StoreImg2) : Prop where
  len : img'.us.length = img.us.length
  top : img.top ≤ img'.top
  old : ∀ j, j < img.top → img'.us.getD j 0 = img.us.getD j 0 ∨ ∃ h, j = h + 4 ∧ IsL st' h
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg
  keep : img'.fl = img.fl ∧ img'.old = img.old

/-- **The other tables do not read the lsimp cells**: a write of unit `h + 4` of a level node keeps `V.ok`. -/
def LKeep (V : Tables2) : Prop :=
  ∀ {st : Store} {img : StoreImg2} {vi : V.Img} {h v : Nat}, st.WF2 → IsL st h → V.ok st img vi →
    V.ok st { img with us := lput img.us h v } vi

/-! ## The contract form -/

/-- The ghost values of a level call: the model state, the store's image, the other tables' image, the stack
area's lowest byte, the limit word's value. -/
structure LArgs (V : Tables2) where
  σ : RState
  img : StoreImg2
  vi : V.Img
  lo : BitVec 64
  lim : BitVec 64

/-- The cells at `B` (`r15`) and `S` (`r14`): the store, the other tables, the limit word `S_STACK_LIMIT` (R0 56). -/
def LCells (V : Tables2) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (lim : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ ((S + 56#64) ↦₆₄ lim)

/-- **What a level call leaves besides its value**: the image of the new state, the change confined to the store
and `lsimp`. -/
structure LPost (V : Tables2) (S : BitVec 64) (σ σ' : RState) (img img' : StoreImg2) (vi' : V.Img) : Prop where
  imgOK : StoreImgOK2 σ'.store img'
  tabs : V.ok σ'.store img' vi'
  tacc : V.acc S vi'
  ls : LsRel σ' img'.us
  grow : LGrow σ'.store img img'
  ext : σ.store.Ext σ'.store
  only : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp }
  fresh : ∀ (h : Handle) (ent : Entry), σ'.store.nodes[h]? = some ent → σ.store.nodes[h]? = none →
    ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent.node, u64At img'.us (h + 2 * w) = 0#64 ∨
      (w = 2 ∧ IsL σ'.store h ∧ img'.us.getD (h + 5) 0#32 = 0#32)
  /-- The declaration words and the two literal flags are unchanged (a level run only interns). -/
  decl : σ'.store.decl = σ.store.decl
  natRes : σ'.store.natRes = σ.store.natRes
  strRes : σ'.store.strRes = σ.store.strRes
  /-- The R clause of the step. -/
  rbits : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store

variable [XHost]

def lvC (V : Tables2) (need : Nat) (ok : LArgs V → MachineData → Prop) {α : Type} (run : MachineData → RM α)
    (res : MachineData → RState → RState → α → MachineData → Prop) : Contract (LArgs V) where
  pre x t := LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := StoreImgOK2 x.σ.store x.img ∧ V.ok x.σ.store x.img x.vi ∧ LsRel x.σ x.img.us ∧
    x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lo.toNat + need ≤ t.regs.rsp.toBitVec.toNat ∧ ok x t
  post x t s := ∃∗ σ' : RState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜∃ v, run t x.σ = .ok (v, σ') ∧ res t x.σ σ' v s ∧ LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi'⌝ ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-! ## The contracts -/

def simpC (V : Tables2) : Contract (LArgs V) :=
  lvC V 0 (fun x t => LArg x.σ t.regs.rdi.toBitVec) (fun t => simplifyLHF2 t.regs.rdi.toBitVec.toNat)
    (fun t σ σ' r s => s.regs.rax.toBitVec.toNat = r ∧ ∃ l, σ.store.decodeL t.regs.rdi.toBitVec.toNat = some l ∧
      σ'.store.decodeL r = some (Level.simplify l))

/-- `combiningLHF2` at the decode of its first handle (`Level.combining`'s recursion index). -/
noncomputable def combLH (a b : Handle) : RM Handle := do
  match (← get).store.decodeL a with
  | some la => combiningLHF2 la a b
  | none => throw .exhausted

noncomputable def combC (V : Tables2) : Contract (LArgs V) :=
  lvC V 16 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => combLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun t σ σ' c s => s.regs.rax.toBitVec.toNat = c ∧ ∃ la lb, σ.store.decodeL t.regs.rdi.toBitVec.toNat = some la ∧
      σ.store.decodeL t.regs.rsi.toBitVec.toNat = some lb ∧ σ'.store.decodeL c = some (Level.combining la lb))

def leqCoreC (V : Tables2) : Contract (LArgs V) :=
  lvC V 0 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec ∧
      t.regs.rdx.toBitVec.toInt.natAbs + t.regs.rcx.toBitVec.toNat % 2 ^ 32 < 2 ^ 63)
    (fun t => leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toInt)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

noncomputable def splitC (V : Tables2) : Contract (LArgs V) :=
  lvC V 0 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => leqSplitLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

def leqC (V : Tables2) : Contract (LArgs V) :=
  lvC V 32 (fun x t => LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec)
    (fun t => leqLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

end ConLecheX86.F2.Prove.Lvl.LvlC
