import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.BiInit.LitT
import ConLecheX86.F2.Prove.F1.Gap.ResetG
import ConLecheX86.F2.Prove.F1.Gap.FarMem
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.RdLend
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.Prove.Pins.Init
import ConLecheX86.M6.BuiltinLink
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.FrontPads2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.Hand.Own.PinConst

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Model.Prep
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16 ConLecheX86.F2.Prove.F1.PgView
open ConLecheX86.Prove.F1.PsView (nilBytes LineAt LinesAt)
open ConLecheX86.F2.Prove.F10.BiInit (BiTabs biInitC BiCells NameW2)
open ConLecheX86.Prove.F10.BiInit (HCells RoCells HRel boolW)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.F2.Prove.F10.Prep (HoistSpec)
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.F2.Prove.F10.PrepC16 (prPrepC)
open ConLecheX86.Prove.F1 (GiveUpAt bytesU)

namespace ConLecheX86.F2.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove.F10.FrMainC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.F2.Prove.F10.FrMain (b0 b1 b1f b2 b3 code)

/-! ## The parse of a stream -/

/-- **A stream's parse**: the lines applied with the renumbering of the ids beside the parse state, from the start of
the renumbering. -/
def InputM (room : Room) (p : PState) (ls : List (List UInt8)) (p' : PState) : Prop :=
  ∃ m', ConLecheX86.Prove.F1.RenumLines.streamR (applyLineMF2 room) (p, .start) ls = .ok (p', m')

/-! ## The name flags -/

def FlagsOK (st : Store) (us : List (BitVec 32)) : Prop :=
  (∀ h n, st.decodeN h = some n → us.getD (h + 4) 0 = 0 ∧ us.getD (h + 5) 0 = BitVec.ofNat 32 (ConLecheX86.Link.flagOf n).toNat) ∧
  (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, st.decodeN h = some n)

def frV (T : BiTabs) : Tables2 where
  Img := T.V.Img
  cells := T.V.cells
  ok st img vi := T.V.ok st img vi ∧ FlagsOK st img.us ∧ ConLecheX86.F2.Prove.F10.BiInit.ElW2 st img.us ∧ ConLecheX86.F2.Prove.F10.BiInit.ConstW3 st img.us ∧
    (∀ h, st.declOf h = 0) ∧ ConLecheX86.Model.Store.FrontPads2 st img.us
  acc := T.V.acc
  noro := T.V.noro

theorem declNone_of_bi {T : BiTabs} {x : ConLecheX86.F2.Prove.F10.BiInit.Args T} (hok : ConLecheX86.F2.Prove.F10.BiInit.ArgsOK x) {rN : ConLecheX86.Model.Builtin.BiSt}
    (hrun : ConLecheX86.Model.Builtin.runStepsF2 x.bs x.mws x.r0 = some rN) : ∀ h, rN.st.declOf h = 0 := by
  obtain ⟨hso, -, -, hR, hF, -, -, -, hd0, -, hg, -, -, -, hctx, -⟩ := hok
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hg
  have hG := (ConLecheX86.Link.runSteps_specF2 (r := x.r0) (g := x.g0) hctx hso.wf hR hF hrun hg').2.1
  intro h
  have h0 := hd0 h
  unfold Store.declOf at h0 ⊢
  rw [hG.decl]
  exact h0

/-- What the table run leaves of the flags (M6's `biInitT_spec` on the pinned table): the FLAG list answers
`flagOf` on every live name, and every flagged name is live. -/
def BiFlags {T : BiTabs} (x : ConLecheX86.F2.Prove.F10.BiInit.Args T) : Prop :=
  ∀ rN, runStepsF2 x.bs x.mws x.r0 = some rN →
    (∀ h n, rN.st.decodeN h = some n → flagT rN.flags h = (ConLecheX86.Link.flagOf n).toNat) ∧
    (∀ n, ConLecheX86.Link.flagOf n ≠ 0 → ∃ h, rN.st.decodeN h = some n)

/-! ## The prelude -/

/-! ## The contract -/

def OrdRoom (F : RestFam) (wi : F.Img) (o : OrderImg) : Prop :=
  (F.d wi).cap ≤ o.cells.length ∧ (F.d wi).cap ≤ 2 ^ 28 ∧ ∀ w, F.keep wi w → (F.d w).cap = (F.d wi).cap

def BcapKeep (F : RestFam) (wi : F.Img) : Prop :=
  ∀ w, F.keep wi w → (F.d w).bcap = (F.d wi).bcap

/-- The ghost values of a call: bi_init's (the store, its images, the H slots, the table), the id maps', the
reader's rest, TAIL's base and size (the word `S_PBUF_BYTES`, below `2 ^ 32`), the input (`S_IN` and its bytes),
the old `S_DECL_IN0`, ORDER's, the hoist area's, the four pin words' old values. -/
structure Args (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  bi : ConLecheX86.F2.Prove.F10.BiInit.Args T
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
  /-- The state word `S_SMALL`, which says where the list of far numbers lies. -/
  sm : BitVec 64

variable [XHost]

/-- The cells the front only reads or lends (TAIL is lent to fr_parse and comes back with any bytes; its size is
the word `S_PBUF_BYTES` at `S + 2168`, which fr_parse reads; the word at `pn_data__len`, the number of the text's
pin bytes, which `fr_main` hands to `pn_init`). -/
def Fixed {T : BiTabs} {F : RestFam} {H : HoistSpec} (preB : List (BitVec 8)) (x : Args T F H)
    (S : BitVec 64) : SepProp :=
  ((S + 744#64) ↦₆₄ x.tb) ∗ ((S + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ F.ro ∗ (ConLecheX86.Prove.F10.FrMainC16.preA ↦ᵣ preB) ∗
    (ConLecheX86.Prove.F10.FrMainC16.preLenA ↦₆₄ᵣ BitVec.ofNat 64 preB.length) ∗ ((S + 1408#64) ↦₆₄ x.inA) ∗
    ((S + 520#64) ↦₆₄ BitVec.ofNat 64 x.inB.length) ∗ (x.inA ↦ᵣ x.inB) ∗
    (ConLecheX86.Hand.Own.PinConst.pnLenA ↦₆₄ᵣ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen)

/-- What pr_hoist's view may ask at fr_main's call of pr_prepare: the store's image, DECL, the name flags, every
record decoding. -/
def NeedsFrom (st : Store) (img : StoreImg2) (all : Array DeclH) (d : DeclImg) : Prop :=
  StoreImgOK2 st img ∧ DeclsOK all d ∧ FlagsOK st img.us ∧ ∀ r ∈ all.toList, (st.decD r).isSome

/-- The ghost values of the return: the table run's state, the four parse states, the final images, the H
slots, the order, the hoist area. -/
structure Out (T : BiTabs) (F : RestFam) (H : HoistSpec) where
  rN : BiSt
  p0 : PState
  p1 : PState
  p2 : PState
  p3 : PState
  img : StoreImg2
  vi : T.V.Img
  ids : IdImg
  wi : F.Img
  hs : List (BitVec 32)
  ord : List Nat
  hi : H.Img
  gp : Bool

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
      ((t.regs.r14.toBitVec + 848#64) ↦₆₄ x.c0) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ x.d0)) ∗
    ConLecheX86.F2.Prove.F1.Gap.GapCells t.regs.r14.toBitVec false ∗
    ConLecheX86.F2.Prove.F1.PsLines2.RdMem t.regs.r14.toBitVec ∗
    ConLecheX86.F2.Prove.F1.Gap.FarMem t.regs.r14.toBitVec x.sm false
  args x _ :=
    ConLecheX86.F2.Prove.F10.BiInit.ArgsOK x.bi ∧ BiFlags x.bi ∧ ConLecheX86.F2.Prove.F1.Gap.ResetOK x.ids false ∧ DeclsOK #[] (F.d x.wi) ∧
    (LitResOK x.bi.st (F.lit x.wi) ∧
      ∀ rN p, runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some rN → startMF2 rN.st = .ok p → F.ok #[] p x.wi) ∧
    preB.length < 2 ^ 64 ∧ x.inB.length < 2 ^ 64 ∧
    OrdRoom F x.wi x.o ∧
    (BcapKeep F x.wi ∧ ∀ st img all d, NeedsFrom st img all d → d.cap = (F.d x.wi).cap →
      d.bcap = (F.d x.wi).bcap → H.needs st img all d x.hi)
  acc x t :=
    ConLecheX86.F2.Prove.F10.BiInit.ArgsAcc x.bi t ∧ IdAcc x.ids ∧ DeclAcc t.regs.r14.toBitVec (F.d x.wi) ∧ F.acc t.regs.r14.toBitVec x.wi ∧
    RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧ RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ RdOK ConLecheX86.Prove.F10.FrMainC16.preA preB.length ∧ RdOK ConLecheX86.Prove.F10.FrMainC16.preLenA 8 ∧
    RdOK x.inA x.inB.length ∧ OrderAcc x.o ∧ H.acc t.regs.r14.toBitVec x.hi ∧
    RdOK ConLecheX86.Hand.Own.PinConst.pnLenA 8 ∧
    ConLecheX86.F2.Prove.F1.PsLines2.RdMemAcc t.regs.r14.toBitVec ∧ ConLecheX86.F2.Prove.F1.Gap.FarMemAcc t.regs.r14.toBitVec x.sm
  post x t _ := ∃∗ g : Out T F H,
    ⌜runStepsF2 x.bi.bs x.bi.mws x.bi.r0 = some g.rN ∧
      startMF2 g.rN.st = .ok g.p0 ∧ InputM room g.p0 (splitLines (bytesU preB)) g.p1 ∧
      startMF2 g.p1.st = .ok g.p2 ∧ InputM room g.p2 (splitLines (bytesU x.inB)) g.p3 ∧
      prepH g.p3.st g.p1.decls g.p3.decls = .ok (ofOrder (g.p1.decls ++ g.p3.decls) g.ord) ∧
      (∀ c ∈ g.ord, c < (g.p1.decls ++ g.p3.decls).size) ∧
      ConLecheX86.F2.Prove.F1.Gap.GapAt g.p3 g.img g.ids g.gp ∧ (frV T).ok g.p3.st g.img g.vi ∧ (F.view g.p1.decls).ok g.p3 g.wi ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.img ∧ T.V.acc t.regs.r14.toBitVec g.vi ∧
      IdAcc g.ids ∧ (F.view g.p1.decls).acc t.regs.r14.toBitVec g.wi ∧ HRel g.rN.H g.hs ∧
      H.acc t.regs.r14.toBitVec g.hi ∧ F.keep x.wi g.wi ∧
      (∀ r ∈ (g.p1.decls ++ g.p3.decls).toList, (g.p3.st.decD r).isSome) ∧ ConLecheX86.F2.Prove.F10.BiInit.Geom x.bi.img g.img⌝ ∗
    (BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec g.img g.vi g.hs (boolW g.hs 67) (boolW g.hs 68) x.bi.ws x.bi.bs ∗
      (IdCells t.regs.r14.toBitVec g.ids ∗ (DeclCells t.regs.r14.toBitVec (F.d g.wi) ∗ F.cells t.regs.r14.toBitVec g.wi)) ∗
      Fixed preB x t.regs.r14.toBitVec ∗ ((t.regs.r14.toBitVec + 1104#64) ↦₆₄ 5#64) ∗
      (OrderCells t.regs.r14.toBitVec ⟨x.o.ob, g.ord.length, g.ord.map (BitVec.ofNat 32) ++ x.o.cells.drop g.ord.length⟩ ∗
        H.cells t.regs.r14.toBitVec g.hi) ∗
      (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ ConLecheX86.Hand.Own.Weak.pnA) ∗
        ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ BitVec.ofNat 64 ConLecheX86.Hand.Own.PinConst.pnLen) ∗
        ((t.regs.r14.toBitVec + 848#64) ↦₆₄ 0#64) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ 0#64)) ∗
      ConLecheX86.F2.Prove.F1.Gap.GapCells t.regs.r14.toBitVec g.gp ∗ ConLecheX86.F2.Prove.F1.PsLines2.RdMem t.regs.r14.toBitVec ∗
      ConLecheX86.F2.Prove.F1.Gap.FarMem t.regs.r14.toBitVec x.sm g.gp)
  ends _ t a s := GiveUpAt t a s

end ConLecheX86.F2.Prove.F10.FrMainC16
