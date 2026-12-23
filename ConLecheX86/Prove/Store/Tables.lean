import ConLecheX86.Prove.Store.MakerC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

/-- The store's tables beside the arena and T_APP/T_LAM/T_PI, as one view: an image type, its cells (at the
state block S), and what an image says of the store (it may read the arena image). -/
structure Tables where
  Img : Type
  cells : BitVec 64 → Img → SepProp
  ok : Store → StoreImg → Img → Prop
  /-- The access facts of the cells, at the state block S. -/
  acc : BitVec 64 → Img → Prop
  /-- The cells hold no read-only cell: a caller that lends its own cells read-only to a maker
  over `V` (`X86WP.Heap.meets_lend`) keeps `V.cells` from the callee's post. -/
  noro : ∀ S vi, SepProp.NoRO (cells S vi)

/-- The hot makers keep the other tables' predicate: a node `app`/`lam`/`forallE` added by M1's maker, with the
hot image grown and the made node's cache word 0 (`Fresh0 img img' h 2`, in the hot maker's post), leaves `V.ok`
true. The cache-word fact is for views
that carry the made nodes' cache words. -/
structure TablesKeep (V : Tables) : Prop where
  app : ∀ {st st' : Store} {img img' : StoreImg} {vi : V.Img} {f a h : Handle},
    st.mkApp f a = some (h, st') → StoreImgOK st img → StoreImgOK st' img' → Grow img img' →
    Fresh0 img img' h 2 → V.ok st img vi → V.ok st' img' vi
  lam : ∀ {st st' : Store} {img img' : StoreImg} {vi : V.Img} {f a h : Handle},
    st.mkLam f a = some (h, st') → StoreImgOK st img → StoreImgOK st' img' → Grow img img' →
    Fresh0 img img' h 2 → V.ok st img vi → V.ok st' img' vi
  pi : ∀ {st st' : Store} {img img' : StoreImg} {vi : V.Img} {f a h : Handle},
    st.mkForallE f a = some (h, st') → StoreImgOK st img → StoreImgOK st' img' → Grow img img' →
    Fresh0 img img' h 2 → V.ok st img vi → V.ok st' img' vi

variable [XHost]

/-! ## The makers the walk calls -/

/-- The ghost values of a maker call over the other tables. -/
structure MkArgs (V : Tables) where
  st : Store
  img : StoreImg
  vi : V.Img

/-- A maker over the arena, the hot tables and the other tables: `model st t` is M1's maker on the argument
registers of `t`; `fw` the cache words of the node it makes (each `Fresh0`); `E t` the caller's extra cells
it reads and keeps (st_intern_str's bytes, st_mk_llist's u32 handles), `eacc t` their access facts; `need st img t` what it asks of them (it may read the arena image, e.g. a name's declaration word). -/
def mkVC (V : Tables) (need : Store → StoreImg → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat := [])
    (E : MachineData → SepProp := fun _ => emp) (eacc : MachineData → Prop := fun _ => True) :
    Contract (MkArgs V) where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ E t
  args x t := StoreImgOK x.st x.img ∧ V.ok x.st x.img x.vi ∧ need x.st x.img t
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg, ∃∗ vi' : V.Img,
    ⌜model x.st t = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow x.img img' ∧
      ∀ w ∈ fw, Fresh0 x.img img' s.regs.rax.toBitVec.toNat w⌝ ∗
    (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ E t)
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ eacc t

end ConLecheX86.Prove.Store
