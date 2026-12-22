import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F8Tower1
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept.FreshUse (FStep FreshNext)
open ConLecheX86.Prove.Kept (PairImg PairCells TowerCell PairOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.PmPut

/-- The ghost values of a call: `kr_fresh`'s (at key `a`), the PAIR image, the tower, the keys, the verdict. -/
structure Args where
  fx : FArgs
  p : PairImg
  e : Bool
  a : Nat
  b : Nat
  r : Bool
  /-- the generation of the overlay, `S_OVL_GEN` -/
  gen : Nat

/-- The store and image after: none, one or two calls of `kr_fresh`, as the code makes them. -/
def Post (x : Args) (st' : Store) (img' : StoreImg2) : Prop :=
  if nres x.fx.img.us x.a then
    ∃ st1 img1, FStep x.fx.st x.fx.V x.fx.img x.a st1 img1 ∧
      (if nres img1.us x.a then st' = st1 ∧ img' = img1
       else if nres img1.us x.b then FStep st1 x.fx.V img1 x.b st' img'
       else st' = st1 ∧ img' = img1)
  else if nres x.fx.img.us x.b then FStep x.fx.st x.fx.V x.fx.img x.b st' img'
  else st' = x.fx.st ∧ img' = x.fx.img

/-- The PAIR after, from the image after: a lasting entry when both bits are clear in the image after; else a phase
entry when an overlay is in use (`S_OVL_N` is not 0); else nothing. -/
def pAfter (x : Args) (img' : StoreImg2) : PairImg :=
  if nres img'.us x.a || nres img'.us x.b then
    (if x.fx.ovl = 0#64 then x.p else x.p.putP x.e x.a x.b x.r x.gen)
  else x.p.put x.e x.a x.b x.r

/-- The cell `S_OVL_GEN`. -/
def GenCell (S : BitVec 64) (g : Nat) : SepProp := (S + 528#64) ↦₃₂ BitVec.ofNat 32 g

variable [XHost]

/-- The contract of `pm_put` (reservation 48). -/
def pmPutC : Contract Args where
  pre x t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
    (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e ∗ GenCell t.regs.r14.toBitVec x.gen)
  args x t := t.regs.rdi.toBitVec.toNat = x.a ∧ t.regs.rsi.toBitVec.toNat = x.b ∧ x.a < x.fx.img.us.length ∧
    x.b < x.fx.img.us.length ∧ x.fx.img.us.length ≤ 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat % 2 = x.r.toNat ∧
    x.fx.h = x.a ∧ FreshOK x.fx ∧ (x.fx.st.decodeE x.b).isSome ∧ PairOK x.p ∧ x.gen < 2 ^ 32
  post x t _ := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜Post x st' img'⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx img' (t.regs.rsp.toBitVec - 32#64) ∗
      (PairCells t.regs.r14.toBitVec (pAfter x img') ∗ TowerCell t.regs.r14.toBitVec x.e ∗
        GenCell t.regs.r14.toBitVec x.gen))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx.img ∧
    StackArea x.fx.lo (t.regs.rsp.toBitVec - 48#64) ∧ WrOK x.p.base (8 * x.p.ws.length)

theorem pmPutC_pre (x : Args) (t : MachineData) :
    pmPutC.pre x t = (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img (t.regs.rsp.toBitVec - 32#64) ∗
      (PairCells t.regs.r14.toBitVec x.p ∗ TowerCell t.regs.r14.toBitVec x.e ∗ GenCell t.regs.r14.toBitVec x.gen)) := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pmPutC.args x s ∧ pmPutC.acc x s ∧ StackOK 48 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (pmPutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

end ConLecheX86.F2.Prove.Kept.PmPut
