import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.F2.Prove.F1.Gap.FarOK
import ConLecheX86.F2.Prove.F1.Gap.IdCall
import ConLecheX86.F2.Prove.F10.PartTwinC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.Lines (splitLines enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR)
open ConLecheX86.Prove.Twin (IdKeepW)
open ConLecheX86.Prove.F1.Apply (MaskScr NamAcc)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.FrViewC16 (FrArgs)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)

namespace ConLecheX86.F2.Prove.F1.Gap

/-- What stands beside the parse state's image: the renumbering by numbers and by places, the mark, the input's pieces, the list of far numbers and what it says. -/
structure FarS where
  m : RenMap
  r : RenMap
  g : Bool
  cs : Chunks
  F : FarImg
  fs : Fars

/-- What a call keeps of it: the input's pieces, the list's place and its length. -/
def FarS.keep (a b : FarS) : Prop := b.cs = a.cs ∧ b.F.base = a.F.base ∧ b.F.ws.length = a.F.ws.length

theorem FarS.keep.refl (a : FarS) : a.keep a := ⟨rfl, rfl, rfl⟩

theorem FarS.keep.trans {a b c : FarS} (h : a.keep b) (h' : b.keep c) : a.keep c := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- The parse state's image stands for `p`, the maps by places; the list says which number stands at which place. -/
def POKG (V : Tables2) (W : RestView) (p : PState) (k : FarS) (q : PImg V W) : Prop :=
  GapOK p k.r q.img q.ids k.g ∧ V.ok p.st q.img q.vi ∧ W.ok p q.wi ∧ FarOK k.m k.r q.ids k.g k.cs k.F k.fs

/-- The parse state's cells, the word `S_GAPS`, the two words of a line's masks, the list of far numbers, the input's pieces. -/
def PCellsG (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : SepProp :=
  PCells V W B S q ∗ ((S + 3696#64) ↦₃₂ gapWord k.g) ∗ MaskScr S ∗ FarCells S k.F ∗ chunkCells k.cs

variable [XHost]

/-- Its access facts: the parse state's, each piece of the input may be read, the list's, the names' table's. -/
def PAccG (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : Prop :=
  PAcc V W B S q ∧ (∀ c ∈ k.cs, RdOK c.1 c.2.length) ∧ k.F.acc ∧ NamAcc S

/-- One line's step, the header's when `first`. -/
noncomputable def stepG (room : Room) (first : Bool) : PState × RenMap → List UInt8 → Except Exit (PState × RenMap) :=
  if first then headStepR (applyLineMF2 room) else lineStepR (applyLineMF2 room)

/-- The ghost values of a line reader's call. -/
structure PgArgsG (V : Tables2) (W : RestView) where
  p : PState
  k : FarS
  q : PImg V W
  base : BitVec 64
  L : List (BitVec 8)
  first : Bool

/-- **The contract of `pg_line`.** -/
def pgLineG (V : Tables2) (W : RestView) (room : Room) : Contract (PgArgsG V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.first.toNat ∧ LineAt x.L ∧ POKG V W x.p x.k x.q ∧ LineIn x.k.cs x.base x.L
  post x t _ := ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜stepG room x.first (x.p, x.k.m) (line x.L) = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k

/-- The ghost values of `ps_lines`' call. -/
structure LsArgsG (V : Tables2) (W : RestView) where
  p : PState
  k : FarS
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)

/-- **The contract of `ps_lines`.** -/
def psLinesG (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L ∧ POKG V W x.p x.k x.q ∧ LineIn x.k.cs x.base x.L
  post x t _ := ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜linesR (applyLineMF2 room) (x.p, x.k.m) x.ls = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k

/-- **No slot of the area is taken**: the second word of each is 0. -/
def AreaFree (ws : List (BitVec 64)) : Prop := ∀ s, 2 * s + 1 < ws.length → ws.getD (2 * s + 1) 0#64 = 0#64

/-- The words about the list between two streams, and its area at `W'` + the map's place: `far`. `c` the three counters. -/
def AreaCells (S far : BitVec 64) (c : BitVec 64 × BitVec 64 × BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  memRegion (S + 3720#64) 24 ∗ memRegion (S + 3776#64) 24 ∗ ((S + 3800#64) ↦₆₄ c.1) ∗ ((S + 3808#64) ↦₆₄ c.2.1) ∗ ((S + 3816#64) ↦₆₄ c.2.2) ∗ (far ↦₆₄* ws)

/-- The ghost values of `fr_parse`'s call: the arguments, the renumbering, the area. -/
structure FrArgsG (V : Tables2) (W : RestView) where
  a : FrArgs V W
  m : RenMap
  far : BitVec 64
  ws : List (BitVec 64)
  /-- The state word `S_SMALL`: not 0 on the small map. -/
  sm : BitVec 64

/-- The area's place: the map's, past the state block. -/
def farPlace (S sm : BitVec 64) : BitVec 64 := S + if sm = 0#64 then 180388626432#64 else 8053063680#64

/-- The area's largest log. -/
def farTop (sm : BitVec 64) : Nat := if sm = 0#64 then 28 else 25

/-- The parse state's cells between two streams. -/
def PCellsS (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (g : Bool) : SepProp := PCells V W B S q ∗ ((S + 3696#64) ↦₃₂ gapWord g) ∗ MaskScr S

/-- **The contract of `fr_parse`**: a whole stream, begun without a gap. -/
def frParseG (V : Tables2) (W : RestView) (room : Room) : Contract (FrArgsG V W) where
  pre x t := (x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
    (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q false ∗
    ((t.regs.r14.toBitVec + 2184#64) ↦₆₄ x.sm) ∗ AreaCells t.regs.r14.toBitVec x.far (0#64, 0#64, 0#64) x.ws
  args x t := t.regs.rdi.toBitVec = x.a.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.B.length ∧ x.a.B.length < 2 ^ 64 ∧
    (GapOK x.a.p x.m x.a.q.img x.a.q.ids false ∧ V.ok x.a.p.st x.a.q.img x.a.q.vi ∧ W.ok x.a.p x.a.q.wi) ∧ AreaFree x.ws ∧
    x.far = farPlace t.regs.r14.toBitVec x.sm ∧ x.ws.length = 2 * 2 ^ farTop x.sm
  post x t _ := ∃∗ p' : PState, ∃∗ m' : RenMap, ∃∗ r' : RenMap, ∃∗ q' : PImg V W, ∃∗ g' : Bool, ∃∗ c' : BitVec 64 × BitVec 64 × BitVec 64, ∃∗ ws' : List (BitVec 64),
    ⌜streamR (applyLineMF2 room) (x.a.p, x.m) (splitLines (bytesU x.a.B)) = .ok (p', m') ∧
      (GapOK p' r' q'.img q'.ids g' ∧ V.ok p'.st q'.img q'.vi ∧ W.ok p' q'.wi) ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.a.q.img q'.img ∧ W.keep x.a.q.wi q'.wi ∧ IdKeepW x.a.q.ids q'.ids ∧
      ws'.length = x.ws.length ∧ (g' = false → m' = r' ∧ c' = (0#64, 0#64, 0#64) ∧ AreaFree ws')⌝ ∗
    ((x.a.base ↦ᵣ x.a.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.a.tb) ∗ ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.a.pb) ∗ memRegion x.a.tb x.a.pb ∗
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsS V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' g' ∗
      ((t.regs.r14.toBitVec + 2184#64) ↦₆₄ x.sm) ∗ AreaCells t.regs.r14.toBitVec x.far c' ws')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.a.base x.a.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧ RdOK x.a.tb x.a.pb ∧ WrOK x.a.tb x.a.pb ∧
    RdOK ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.a.q ∧ WrOK t.regs.r14.toBitVec 4096 ∧ WrOK x.far (8 * x.ws.length) ∧
    NamAcc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.F1.Gap
