import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoT
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove

variable [XHost]

/-- The ghost values of a call of `cap_promote_go` or `cap_promote_kid`: the store with its image, the other
tables' image, the scratch base, and the stack area's lowest byte. The zone words are the state's arena words
here -- `cap_promote` has already set `S_ARENA_TOP` and `S_ARENA_LIMIT` to the zone's (171-174) -- so they
ride inside `img` and need no cell of their own. -/
structure GoArgs (V : Tables2) where
  /-- **The store the promotion READS**: the one the flush left, with the scratch tier above `sb`. It is NOT
  the store the makers build in (`st` below), whose top is the promotion zone's: the two differ inside
  `cap_promote` by construction. They agree below the
  scratch base (`SrcAgree`) and the arena words of `src`'s nodes are in the same word array (`ScratchOK`). -/
  src : Store
  /-- The scratch tier's words (`ScratchCells`), read and never written. -/
  sus : List (BitVec 32)
  st : Store
  img : StoreImg2
  vi : V.Img
  sb : Nat
  lim : BitVec 64
  lo : BitVec 64
  lr : BitVec 64

/-- The cells these two functions hold: the store, the other tables, `S_SCR_BASE`, `S_STACK_LIMIT` and the
stack area below `rsp`. -/
def GoArgs.cells {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
    LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
    ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit x.sus

/-- **The contract of `cap_promote_go`** (`rdi` = a handle at or above `S_SCR_BASE`, zero-extended; `rax` =
its promotion). `need` is the stack the deepest unguarded stretch below this call uses. -/
def goC (V : Tables2) : Contract (GoArgs V) where
  pre x t := x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src) ∧
    LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.sb ≤ t.regs.rdi.toBitVec.toNat ∧
    t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needGo ∧
    ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus

def goBelow (V : Tables2) (n : Nat) : Contract (GoArgs V) :=
  { goC V with args := fun x t => (goC V).args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-- **The contract of `cap_promote_kid`**: `goC` with the lower bound on `rdi` dropped. A handle below the
scratch base comes back unchanged (`Promoted.of_low`), one at or above it is promoted. -/
def kidC (V : Tables2) : Contract (GoArgs V) :=
  { goC V with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src) ∧
      LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      (x.sb ≤ t.regs.rdi.toBitVec.toNat →
        t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome) ∧
      StackFit x.lo x.lim t.regs.rsp.toBitVec needKid ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜PromotedW x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
        (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
          ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
        ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
      x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec }

end ConLecheX86.F2.Prove.Cap16
