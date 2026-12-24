import ConLecheX86.F2.FlushCone.Cap16.MovedLaw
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

structure GoArgs (V : Tables2) where
  src : Store
  old : List (BitVec 32)
  sus : List (BitVec 32)
  st : Store
  img : StoreImg2
  vi : V.Img
  sb : Nat
  lim : BitVec 64
  lo : BitVec 64
  lr : BitVec 64

def GoArgs.cells {V : Tables2} (x : GoArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (r : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
    LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
    ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit x.sus

def goC (V : Tables2) : Contract (GoArgs V) where
  pre x t := x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ x.sb ≤ 2 ^ 32 ∧
    LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.sb ≤ t.regs.rdi.toBitVec.toNat ∧
    t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needGo ∧
    ConLecheX86.Model.Store.PadsOK2 x.st x.img.us ∧
    Moved.Marks x.src x.st x.img.limit x.sb x.old x.sus
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ sus' : List (BitVec 32),
    ⌜Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us ∧
      Moved.Marks x.src st' x.img.limit x.sb x.old sus' ∧ Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus sus'⌝ ∗
    ({ x with sus := sus' } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus

def goBelow (V : Tables2) (n : Nat) : Contract (GoArgs V) :=
  { goC V with args := fun x t => (goC V).args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-- **The contract of `cap_promote_kid`**: `goC` with the lower bound on `rdi` dropped. A handle below the scratch base comes back unchanged (`Promoted.of_low`), one at
or above it is promoted. -/
def kidC (V : Tables2) : Contract (GoArgs V) :=
  { goC V with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ x.sb ≤ 2 ^ 32 ∧
      LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      (x.sb ≤ t.regs.rdi.toBitVec.toNat →
        t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome) ∧
      StackFit x.lo x.lim t.regs.rsp.toBitVec needKid ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us ∧
      Moved.Marks x.src x.st x.img.limit x.sb x.old x.sus
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ sus' : List (BitVec 32),
      ⌜PromotedW x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
        (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
          ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
        ConLecheX86.Model.Store.PadsOK2 st' img'.us ∧
        Moved.Marks x.src st' x.img.limit x.sb x.old sus' ∧ Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus sus'⌝ ∗
      ({ x with sus := sus' } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec }

structure Scr (V : Tables2) where
  old : List (BitVec 32)
  cur : V.Img → List (BitVec 32)

omit [XHost] in
def movT (W : Tables2) (src : Store) (sb : Nat) (old : List (BitVec 32)) : Tables2 where
  Img := W.Img × List (BitVec 32)
  cells S vi := W.cells S vi.1
  ok st img vi := W.ok st img vi.1 ∧ Moved.Marks src st img.limit sb old vi.2
  acc S vi := W.acc S vi.1
  noro S vi := W.noro S vi.1

def scrOf (W : Tables2) (src : Store) (sb : Nat) (old : List (BitVec 32)) : Scr (movT W src sb old) := ⟨old, Prod.snd⟩

def SrcIs (V : Tables2) (src : Store) (sb : Nat) (sc : Scr V) : Prop :=
  ∃ (W : Tables2) (src' : Store) (sb' : Nat) (old : List (BitVec 32)), (goC W).Meets 0 (Kraken.Labels.label! "cap_promote_go") ∧
    (kidC W).Meets 0 (Kraken.Labels.label! "cap_promote_kid") ∧ V = movT W src' sb' old ∧ HEq sc (scrOf W src' sb' old) ∧ src = src' ∧ sb = sb'

structure CallArgs (V : Tables2) where
  src : Store
  sus : Scr V
  st : Store
  img : StoreImg2
  vi : V.Img
  sb : Nat
  lim : BitVec 64
  lo : BitVec 64
  lr : BitVec 64

def CallArgs.cells {V : Tables2} (x : CallArgs V) (B S : BitVec 64) (img : StoreImg2) (vi : V.Img) (r : BitVec 64) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 x.sb) ∗
    LitCell S x.lr ∗ ConLecheX86.Prove.F7.LimitCell S x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗
    ConLecheX86.F2.Flush.Promote.ScratchCells2 B x.img.limit (x.sus.cur vi)

def goCallC (V : Tables2) : Contract (CallArgs V) where
  pre x t := x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi t.regs.rsp.toBitVec
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧
    LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.sb ≤ t.regs.rdi.toBitVec.toNat ∧
    t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec needGo ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
    x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec
  res _ _ s := s.regs.rax.toBitVec.toNat < 2 ^ 32
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old

def kidCallC (V : Tables2) : Contract (CallArgs V) :=
  { goCallC V with
    args := fun x t => StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ x.st.WF2 ∧ (x.sb ≤ 2 ^ 32 ∧ SrcIs V x.src x.sb x.sus) ∧
      LitResOK x.st x.lr ∧ ScratchOK x.src x.img.us x.sus.old ∧ SrcAgree x.src x.st x.sb ∧ x.img.limit ≤ x.sb ∧
      t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
      (x.sb ≤ t.regs.rdi.toBitVec.toNat →
        t.regs.rdi.toBitVec.toNat < x.src.top ∧ (x.src.node? t.regs.rdi.toBitVec.toNat).isSome) ∧
      StackFit x.lo x.lim t.regs.rsp.toBitVec needKid ∧ ConLecheX86.Model.Store.PadsOK2 x.st x.img.us
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜PromotedW x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
        LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.sus.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
        (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
          ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
        ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
        ConLecheX86.Model.Store.PadsOK2 st' img'.us⌝ ∗
      x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' t.regs.rsp.toBitVec }

end ConLecheX86.F2.Prove.Cap16
