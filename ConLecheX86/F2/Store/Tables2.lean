import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.PadsN2
import ConLecheX86.Prove.Store.Tables

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

structure Tables2 where
  Img : Type
  cells : BitVec 64 → Img → SepProp
  ok : Store → StoreImg2 → Img → Prop
  /-- The access facts of the cells, at the state block S. -/
  acc : BitVec 64 → Img → Prop
  /-- The cells hold no read-only cell. -/
  noro : ∀ S vi, SepProp.NoRO (cells S vi)

structure TablesKeep2 (V : Tables2) : Prop where
  app : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
    st.mkApp2 f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
    V.ok st img vi → V.ok st' img' vi
  lam : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
    st.mkLam2 f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
    V.ok st img vi → V.ok st' img' vi
  pi : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
    st.mkForallE2 f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
    V.ok st img vi → V.ok st' img' vi

/-- The ghost values of a maker call over the other tables, second form. -/
structure MkArgs2 (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img

variable [XHost]

def mkVC2 (V : Tables2) (need : Store → StoreImg2 → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat := [])
    (E : MachineData → SepProp := fun _ => emp) (eacc : MachineData → Prop := fun _ => True) :
    Contract (MkArgs2 V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ E t
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ need x.st x.img t
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜model x.st t = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      (∀ w ∈ fw, Fresh02 x.img img' s.regs.rax.toBitVec.toNat w) ∧
      (Store.PadsOK2 x.st x.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ E t)
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ eacc t

end ConLecheX86.Prove.Store
