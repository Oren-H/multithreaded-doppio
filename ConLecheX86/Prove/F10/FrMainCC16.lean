import ConLecheX86.Prove.F10.FrMainCode
import ConLecheX86.Prove.F10.BiInit.Defs
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.PrepC
import ConLecheX86.Prove.F1.FrViewC16
import ConLecheX86.Prove.Pins.Init
import ConLecheX86.M6.BuiltinLink
import ConLecheX86.Prove.F1.PgView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.FrViewC16 ConLecheX86.Prove.F1.PgView
open ConLecheX86.Prove.F10.BiInit (BiTabs biInitC BiCells HCells RoCells HRel NameW2 boolW)
open ConLecheX86.Prove.F10.ResetIds (frResetC IdsRoom)
open ConLecheX86.Prove.F10.Prep (HoistSpec OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMain (b0 b1 b1f b2 b3 code code_eq_text)

/-! ## The name flags -/

/-- **The name-flag invariant** of an arena image: word 2 of every live name node is
its con-leche flag in byte 4 and 0 elsewhere (no declaration installed during the front), and every name with a
nonzero flag is in the store (so a name made later is not one of them). -/
def FlagsOK (st : Store) (ws : List (BitVec 64)) : Prop :=
  (∀ h n, st.decodeN h = some n → ws.getD (h + 2) 0#64 = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32)) ∧
  (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, st.decodeN h = some n)

def frV (T : BiTabs) : Tables where
  Img := T.V.Img
  cells := T.V.cells
  ok st img vi := T.V.ok st img vi ∧ FlagsOK st img.ws ∧ BiInit.ElW2 st img.ws ∧ BiInit.ConstW3 st img.ws ∧
    ∀ h, st.declOf h = 0
  acc := T.V.acc
  noro := T.V.noro

/-- What the table run leaves of the flags (M6's `biInitT_spec` on the pinned table): the FLAG list answers
`flagOf` on every live name, and every flagged name is live. -/
def BiFlags {T : BiTabs} (x : BiInit.Args T) : Prop :=
  ∀ rN, runSteps x.bs x.mws x.r0 = some rN →
    (∀ h n, rN.st.decodeN h = some n → flagT rN.flags h = (ConLecheX86.Link.flagOf n).toNat) ∧
    (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, rN.st.decodeN h = some n)

/-! ## The prelude -/

def KeyOK : DeclH → Prop
  | .indDecl block _ => (firstType block).isSome
  | _ => True

/-! ## The contract -/

def OrdRoom (F : RestFam) (wi : F.Img) (o : OrderImg) : Prop :=
  (F.d wi).cap ≤ o.cells.length ∧ (F.d wi).cap ≤ 2 ^ 28 ∧ ∀ w, F.keep wi w → (F.d w).cap = (F.d wi).cap

def BcapKeep (F : RestFam) (wi : F.Img) : Prop :=
  ∀ w, F.keep wi w → (F.d w).bcap = (F.d wi).bcap

/-- The ghost values of a call: bi_init's (the store, its images, the H slots, the table), the id maps', the
reader's rest, TAIL's base and size (the word `S_PBUF_BYTES`, below `2 ^ 32`), the input (`S_IN` and its bytes),
the old `S_DECL_IN0`, ORDER's, the hoist area's, the four pin words' old values. -/
structure Args (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  bi : BiInit.Args T
  ids : IdImg
  wi : F.Img
  tb : BitVec 64
  pb : Nat
  hpb : pb < 2 ^ 32
  inA : BitVec 64
  inB : List (BitVec 8)
  i0 : BitVec 64
  o : OrderImg
  hi : H.Img
  pa : BitVec 64
  pl : BitVec 64
  c0 : BitVec 64
  d0 : BitVec 64

variable [XHost]

/-- The `.rodata` labels of the prelude's bytes and their count. -/
abbrev preA : BitVec 64 := (Kraken.Labels.label! "fr_main__prelude_text").toBitVec
abbrev preLenA : BitVec 64 := (Kraken.Labels.label! "fr_main__prelude_len").toBitVec

/-- The cells the front only reads or lends (TAIL is lent to fr_parse and comes back with any bytes; its size is
the word `S_PBUF_BYTES` at `S + 2168`, which fr_parse reads). -/
def Fixed {T : BiTabs} {F : RestFam} {H : HoistSpec} (preB : List (BitVec 8)) (x : Args T F H)
    (S : BitVec 64) : SepProp :=
  ((S + 744#64) ↦₆₄ x.tb) ∗ ((S + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ F.ro ∗ (preA ↦ᵣ preB) ∗
    (preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length) ∗ ((S + 1408#64) ↦₆₄ x.inA) ∗
    ((S + 520#64) ↦₆₄ BitVec.ofNat 64 x.inB.length) ∗ (x.inA ↦ᵣ x.inB)

/-- What pr_hoist's view may ask at fr_main's call of pr_prepare: the store's image, DECL, the name flags, every
record decoding. -/
def NeedsFrom (st : Store) (img : StoreImg) (all : Array DeclH) (d : DeclImg) : Prop :=
  StoreImgOK st img ∧ DeclsOK all d ∧ FlagsOK st img.ws ∧ ∀ r ∈ all.toList, (st.decD r).isSome

/-- The ghost values of the return: the table run's state, the four parse states, the final images, the H
slots, the order, the hoist area. -/
structure Out (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  rN : BiSt
  p0 : PState
  p1 : PState
  p2 : PState
  p3 : PState
  img : StoreImg
  vi : T.V.Img
  ids : IdImg
  wi : F.Img
  hs : List (BitVec 32)
  ord : List Nat
  hi : H.Img

/-- **The contract of `fr_main`** over bi_init's tables `T`, the reader's rest `F`, the room test `room`, the
hoist view `H` and the prelude's bytes `preB` (reservation: the pad, a return slot, the callees'). The post's
last conjunct, `Geom x.bi.img g.img`, keeps the arena's word count and the three hot
tables' bases and logs from the entry image to the return image: bi_init's post gives it, and every later call
that writes the store grows it (`Grow`, `Geom.of_grow`). It is what the junction's `TabsZeroOK` reads. -/
def frMainC (T : BiTabs) (F : RestFam) (room : Room) (H : HoistSpec) (preB : List (BitVec 8)) :
    Contract (Args T F H) where
  pre x t :=
    BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec x.bi.img x.bi.vi x.bi.hs x.bi.bt x.bi.bf x.bi.ws x.bi.bs ∗
    (IdCells t.regs.r14.toBitVec x.ids ∗ (DeclCells t.regs.r14.toBitVec (F.d x.wi) ∗ F.cells t.regs.r14.toBitVec x.wi)) ∗
    Fixed preB x t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 1104#64) ↦₆₄ x.i0) ∗
    (OrderCells t.regs.r14.toBitVec x.o ∗ H.cells t.regs.r14.toBitVec x.hi) ∗
    (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ x.pa) ∗ ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ x.pl) ∗
      ((t.regs.r14.toBitVec + 848#64) ↦₆₄ x.c0) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ x.d0))
  args x _ :=
    BiInit.ArgsOK x.bi ∧ BiFlags x.bi ∧ IdsRoom x.ids ∧ DeclsOK #[] (F.d x.wi) ∧
    (∀ rN p, runSteps x.bi.bs x.bi.mws x.bi.r0 = some rN → startM rN.st = .ok p → F.ok #[] p x.wi) ∧
    preB.length < 2 ^ 64 ∧ x.inB.length < 2 ^ 64 ∧
    OrdRoom F x.wi x.o ∧
    (BcapKeep F x.wi ∧ ∀ st img all d, NeedsFrom st img all d → d.cap = (F.d x.wi).cap →
      d.bcap = (F.d x.wi).bcap → H.needs st img all d x.hi)
  acc x t :=
    BiInit.ArgsAcc x.bi t ∧ IdAcc x.ids ∧ DeclAcc t.regs.r14.toBitVec (F.d x.wi) ∧ F.acc t.regs.r14.toBitVec x.wi ∧
    RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧ RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ RdOK preA preB.length ∧ RdOK preLenA 8 ∧
    RdOK x.inA x.inB.length ∧ OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi
  post x t _ := ∃∗ g : Out T F H,
    ⌜runSteps x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startM g.rN.st = .ok g.p0 ∧ streamM room g.p0 (splitLines (bytesU preB)) = .ok g.p1 ∧
      startM g.p1.st = .ok g.p2 ∧ streamM room g.p2 (splitLines (bytesU x.inB)) = .ok g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ImgOK g.p3 g.img g.ids ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec g.img ∧ T.V.acc t.regs.r14.toBitVec g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc t.regs.r14.toBitVec g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc t.regs.r14.toBitVec g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ BiInit.Geom x.bi.img g.img⌝ ∗
    (BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
      (IdCells t.regs.r14.toBitVec g.ids ∗ (DeclCells t.regs.r14.toBitVec (F.d g.wi) ∗ F.cells t.regs.r14.toBitVec g.wi)) ∗
      Fixed preB x t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 1104#64) ↦₆₄ 6#64) ∗
      (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
        H.cells t.regs.r14.toBitVec g.hi) ∗
      (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ x.pa) ∗ ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ x.pl) ∗
        ((t.regs.r14.toBitVec + 848#64) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ 0#64)))
  ends _ t a s := GiveUpAt t a s

end ConLecheX86.Prove.F10.FrMainC16
