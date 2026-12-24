import ConLecheX86.F2.Prove.F1.Gap.View
import ConLecheX86.F2.Prove.F1.Gap.Bufs
import ConLecheX86.F2.Prove.F1.Gap.PgCode
import ConLecheX86.F2.Prove.F1.Gap.FarLine
import ConLecheX86.F2.Prove.F1.Gap.IdCall
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W
open_if_ns ConLecheX86.F2.Prove.F1.PgLine

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PgView (LImg LKeepC)
open ConLecheX86.Prove.F1.PsView (LineAt)
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl (W)

/-! ## The package -/

/-- The id maps' image, with the renumbering and the mark that stand beside it. -/
structure GIds extends ConLecheX86.Prove.F1.Apply.IdImg where
  /-- the stream's numbers -/
  m : RenMap
  /-- the same, asked by places -/
  r : RenMap
  g : Bool
  cs : Chunks
  F : ConLecheX86.Hand.Prove.F1.Far.FarImg
  fs : ConLecheX86.Model.Renum.Fars

/-- The reader's image: its cells, and the maps' image, which the line's own number may change (the mark, the list of far numbers). -/
structure GImg extends LImg where
  ids : GIds

instance : CoeOut GImg LImg := ⟨GImg.toLImg⟩

/-- The parse state's image. -/
structure PImg (V : Tables2) (W : RestView) where
  img : StoreImg2
  vi : V.Img
  ids : GIds
  wi : W.Img

/-- The maps' cells and the word `S_GAPS`, the list of far numbers, the read-only pieces of the input. -/
def IdCells (S : BitVec 64) (i : GIds) : SepProp := GCells S i.toIdImg i.g ∗ (ConLecheX86.Hand.Prove.F1.Far.FarCells S i.F ∗ chunkCells i.cs)

/-- The law of the id maps, by places, and the list that says which number stands at which place. -/
def ImgOK (p : PState) (img : StoreImg2) (i : GIds) : Prop := GapOK p i.r img i.toIdImg i.g ∧ FarOK i.m i.r i.toIdImg i.g i.cs i.F i.fs

/-- What a call keeps of the maps' places. -/
def IdKeep (a b : GIds) : Prop :=
  ConLecheX86.Prove.Twin.IdKeep a.toIdImg b.toIdImg ∧ b.cs = a.cs ∧ b.F.base = a.F.base ∧ b.F.ws.length = a.F.ws.length

/-- What a whole line keeps of them: `ps_id` may take the expressions' masks away. -/
def IdKeepW (a b : GIds) : Prop :=
  ConLecheX86.Prove.Twin.IdKeepW a.toIdImg b.toIdImg ∧ b.cs = a.cs ∧ b.F.base = a.F.base ∧ b.F.ws.length = a.F.ws.length

/-- **What the reading of a line keeps of the maps**: all but the mark and the list; at the first gap of a stream without the list the expressions' masks are given up (`offIds`). -/
structure IdSame (a b : GIds) : Prop where
  maps : b.toIdImg = a.toIdImg ∨ (b.g = true ∧ b.toIdImg = ConLecheX86.Prove.F1.Apply.offIds a.toIdImg)
  mark : a.g = true → b.g = true
  m : b.m = a.m
  r : b.r = a.r
  cs : b.cs = a.cs
  base : b.F.base = a.F.base
  len : b.F.ws.length = a.F.ws.length

/-- The parse state's cells. -/
def PCells (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) : SepProp :=
  (StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ IdCells S q.ids)) ∗ W.cells S q.wi

/-- The image stands for the parse state `p` under the renumbering in `q.ids`. -/
def POK (V : Tables2) (W : RestView) (p : PState) (q : PImg V W) : Prop :=
  ImgOK p q.img q.ids ∧ V.ok p.st q.img q.vi ∧ W.ok p q.wi

section
variable [XHost]

/-- The ghost values of a call of `pg_line`. -/
structure RArgs (V : Tables2) (cap : Nat) (pre : Array DeclH) where
  p : PState
  q : PImg V (W cap pre)
  base : BitVec 64
  L : List (BitVec 8)
  first : Bool

/-- The call's flag as `esi` holds it. -/
def RArgs.fl {V : Tables2} {cap : Nat} {pre : Array DeclH} (x : RArgs V cap pre) : Nat := x.first.toNat

theorem RArgs.fl_lt {V : Tables2} {cap : Nat} {pre : Array DeclH} (x : RArgs V cap pre) : x.fl < 4 := by
  unfold RArgs.fl; cases x.first <;> decide

theorem RArgs.fl_zero {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} (h : x.fl = 0) : x.first = false := by
  unfold RArgs.fl at h; revert h; cases x.first <;> decide

/-- The access facts of the maps. -/
def IdAcc (i : GIds) : Prop := ConLecheX86.Prove.F1.Apply.IdAcc i.toIdImg ∧ (∀ c ∈ i.cs, RdOK c.1 c.2.length) ∧ i.F.acc

/-- The access facts of the parse state's cells; the last one is the names' table's, which lies at a fixed place of `S` and which an applier of a level name writes. -/
def PAcc (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) : Prop :=
  StoreAcc2 B S q.img ∧ V.acc S q.vi ∧ IdAcc q.ids ∧ W.acc S q.wi ∧ ConLecheX86.Prove.F1.Apply.NamAcc S

/-! ## The appliers, in the form of the call regions -/

structure Args (V : Tables2) (R : Type) where
  p : PState
  img : StoreImg2
  vi : V.Img
  ids : GIds
  i : Nat
  r : R
  L : LineRec

/-- **What an applier did**: the line `L` renumbered, then the model's step (a binder name, which the step does not read, aside). -/
def RenL {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (p : PState) (m : RenMap) (L : LineRec) (p' : PState) (m' : RenMap) : Prop :=
  ∃ M j r', renLine m L = some (M, m') ∧ EqB M (mk j r') ∧ entry p j r' = .ok p'

/-- `applyG` over `GIds`. -/
def applyCT (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ IdCells t.regs.r14.toBitVec x.ids)
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧ SameLine x.ids.m x.ids.r x.ids.cap x.ids.fs x.L (mk x.i x.r)
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ IdCells t.regs.r14.toBitVec ids'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧ ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec

/-- `applyBG` over `GIds`. -/
def applyBCT (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) : Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧ SameLine x.ids.m x.ids.r x.ids.cap x.ids.fs x.L (mk x.i x.r)
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧
    ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec ∧ bacc x.r t

/-- `applyBIG` over `GIds`. -/
def applyBICT (V : Tables2) {R : Type} (mk : Nat → R → LineRec) (entry : PState → Nat → R → Except Exit PState) (regs : R → MachineData → Prop)
    (B Bout : R → MachineData → SepProp) (bacc : R → MachineData → Prop) (inv : PState → Prop) : Contract (Args V R) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ B x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧ inv x.p ∧ SameLine x.ids.m x.ids.r x.ids.cap x.ids.fs x.L (mk x.i x.r)
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : GIds,
    ⌜RenL mk entry x.p x.ids.m x.L p' ids'.m ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧ inv p' ∧ IdKeep x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ Bout x.r t)))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ IdAcc x.ids ∧
    ConLecheX86.Prove.F1.Apply.NamAcc t.regs.r14.toBitVec ∧ bacc x.r t

omit [XHost] in
/-- **An applier's step, read over the package**: what it did by places is the line's step by numbers, and the package's law holds again. -/
theorem step_pure {V : Tables2} {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {x : Args V R} {p' : PState} {r' : RenMap} {img' : StoreImg2}
    {ids' : ConLecheX86.Prove.F1.Apply.IdImg} {g' : Bool} (h0 : ImgOK x.p x.img x.ids) (hs : SameLine x.ids.m x.ids.r x.ids.cap x.ids.fs x.L (mk x.i x.r))
    (hren : RenE mk entry x.p x.ids.r x.i x.r p' r') (hG : GapOK p' r' img' ids' g') (hk : ConLecheX86.Prove.Twin.IdKeep x.ids.toIdImg ids')
    (hmk : MarkOK x.ids.toIdImg x.ids.g g' (mk x.i x.r)) :
    ∃ m' fs', RenL mk entry x.p x.ids.m x.L p' m' ∧ ImgOK p' img' ⟨ids', m', r', g', x.ids.cs, x.ids.F, fs'⟩ := by
  obtain ⟨j, b, h1, h2⟩ := hren
  obtain ⟨M, m', fs', h3, h4, h5⟩ := h0.2.line h0.1 hs h1 hG hk hmk
  exact ⟨m', fs', ⟨M, j, b, h3, h4, h2⟩, hG, h5⟩

theorem meets_of_g {V : Tables2} {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop} {d : Nat} {e : Int64}
    (h : (applyG V mk entry regs).Meets d e) : (applyCT V mk entry regs).Meets d e :=
  Contract.Meets.refine h fun y t m R hargs hacc _ => by
    obtain ⟨h1, h2, h3, h4, hsame⟩ := hargs
    refine ⟨⟨y.p, y.ids.r, y.img, y.vi, y.ids.toIdImg, y.ids.g, y.i, y.r⟩, ConLecheX86.Hand.Prove.F1.Far.FarCells t.noMem.regs.r14.toBitVec y.ids.F ∗ chunkCells y.ids.cs, ?_,
      ⟨h1.1, h2, h3, h4⟩, ⟨hacc.1, hacc.2.1, hacc.2.2.1.1, hacc.2.2.2⟩, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
    · simp only [applyG, applyCT, IdCells]; xent
    · simp only [applyG, applyCT, sepExists_sepConj]
      refine sepExists_elim fun p' => sepExists_elim fun r' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => sepExists_elim fun g' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ => ?_
      obtain ⟨m', fs', b1, b2⟩ := step_pure h1 hsame a1 a2 a8 a9
      refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ⟨ids', m', r', g', y.ids.cs, y.ids.F, fs'⟩
        (Entails.pure_right ⟨b1, b2, a3, a4, a5, a6, ⟨a7, hacc.2.2.1.2.1, hacc.2.2.1.2.2⟩, ⟨a8, rfl, rfl, rfl⟩⟩ ?_))))
      simp only [IdCells]; xent

theorem meets_of_bg {V : Tables2} {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B Bout : R → MachineData → SepProp} {bacc : R → MachineData → Prop} {d : Nat} {e : Int64}
    (h : (applyBG V mk entry regs B Bout bacc).Meets d e) : (applyBCT V mk entry regs B Bout bacc).Meets d e :=
  Contract.Meets.refine h fun y t m R hargs hacc _ => by
    obtain ⟨h1, h2, h3, h4, hsame⟩ := hargs
    refine ⟨⟨y.p, y.ids.r, y.img, y.vi, y.ids.toIdImg, y.ids.g, y.i, y.r⟩, ConLecheX86.Hand.Prove.F1.Far.FarCells t.noMem.regs.r14.toBitVec y.ids.F ∗ chunkCells y.ids.cs, ?_,
      ⟨h1.1, h2, h3, h4⟩, ⟨hacc.1, hacc.2.1, hacc.2.2.1.1, hacc.2.2.2⟩, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
    · simp only [applyBG, applyBCT, IdCells]; xent
    · simp only [applyBG, applyBCT, sepExists_sepConj]
      refine sepExists_elim fun p' => sepExists_elim fun r' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => sepExists_elim fun g' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ => ?_
      obtain ⟨m', fs', b1, b2⟩ := step_pure h1 hsame a1 a2 a8 a9
      refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ⟨ids', m', r', g', y.ids.cs, y.ids.F, fs'⟩
        (Entails.pure_right ⟨b1, b2, a3, a4, a5, a6, ⟨a7, hacc.2.2.1.2.1, hacc.2.2.1.2.2⟩, ⟨a8, rfl, rfl, rfl⟩⟩ ?_))))
      simp only [IdCells]; xent

theorem meets_of_big {V : Tables2} {R : Type} {mk : Nat → R → LineRec} {entry : PState → Nat → R → Except Exit PState} {regs : R → MachineData → Prop}
    {B Bout : R → MachineData → SepProp} {bacc : R → MachineData → Prop} {inv : PState → Prop} {d : Nat} {e : Int64}
    (h : (applyBIG V mk entry regs B Bout bacc inv).Meets d e) : (applyBICT V mk entry regs B Bout bacc inv).Meets d e :=
  Contract.Meets.refine h fun y t m R hargs hacc _ => by
    obtain ⟨h1, h2, h3, h4, h5, hsame⟩ := hargs
    refine ⟨⟨y.p, y.ids.r, y.img, y.vi, y.ids.toIdImg, y.ids.g, y.i, y.r⟩, ConLecheX86.Hand.Prove.F1.Far.FarCells t.noMem.regs.r14.toBitVec y.ids.F ∗ chunkCells y.ids.cs, ?_,
      ⟨h1.1, h2, h3, h4, h5⟩, ⟨hacc.1, hacc.2.1, hacc.2.2.1.1, hacc.2.2.2⟩, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
    · simp only [applyBIG, applyBICT, IdCells]; xent
    · simp only [applyBIG, applyBICT, sepExists_sepConj]
      refine sepExists_elim fun p' => sepExists_elim fun r' => sepExists_elim fun img' => sepExists_elim fun vi' => sepExists_elim fun ids' => sepExists_elim fun g' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ?_
      obtain ⟨m', fs', b1, b2⟩ := step_pure h1 hsame a1 a2 a9 a10
      refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right ⟨ids', m', r', g', y.ids.cs, y.ids.F, fs'⟩
        (Entails.pure_right ⟨b1, b2, a3, a4, a5, a6, ⟨a7, hacc.2.2.1.2.1, hacc.2.2.1.2.2⟩, a8, ⟨a9, rfl, rfl, rfl⟩⟩ ?_))))
      simp only [IdCells]; xent

end

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-! ## `pg_line`'s contract -/

/-- The line is renumbered and applied, with the state `p'` and the renumbering in `ids'`. -/
def StepR {V : Tables2} {cap : Nat} {pre : Array DeclH} (room : Room) (x : RArgs V cap pre) (p' : PState) (ids' : GIds) : Prop :=
  stepG room x.first (x.p, x.q.ids.m) (line x.L) = .ok (p', ids'.m)

/-- **The contract of `pg_line`** over the package. -/
def pgLineRT (room : Room) : Contract (RArgs V cap pre) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.fl ∧ ConLecheX86.Prove.F1.PsView.LineAt x.L ∧ POK V (W cap pre) x.p x.q ∧
    LineIn x.q.ids.cs x.base x.L
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V (W cap pre),
    ⌜StepR room x p' q'.ids ∧ POK V (W cap pre) p' q' ∧ PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧
      (W cap pre).keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-- The kind of a number behind an index key. -/
def idxFar (i : GIds) : IdxKey → ConLecheX86.Model.Renum.Far
  | .in => i.fs.names
  | .il => i.fs.levels
  | .ie => i.fs.exprs

/-- **The own number by places.** -/
def SameIdx (i : GIds) : Option (IdxKey × Nat) → Option (IdxKey × Nat) → Prop
  | none, none => True
  | some (k, n), some (k', q) => k = k' ∧ (ConLecheX86.Model.Renum.Own (idxFar i k) n q ∨ i.cap ≤ q)
  | _, _ => False

/-- **The payload by places**: the same once its numbers are looked up (a binder name aside). -/
def SamePl (i : GIds) : LinePayload → LinePayload → Prop
  | .absent, .absent => True
  | .header, .header => True
  | .name a, .name b => ConLecheX86.Model.Renum.nameIds i.r.names.word b = ConLecheX86.Model.Renum.nameIds i.m.names.word a
  | .level a, .level b =>
      ConLecheX86.Model.Renum.levelIds i.r.names.word i.r.levels.word b = ConLecheX86.Model.Renum.levelIds i.m.names.word i.m.levels.word a
  | .expr a, .expr b => ConLecheX86.Model.Renum.exprIds i.r.names.word i.r.levels.word i.r.exprs.word (ConLecheX86.Model.Renum.dropB b) =
      ConLecheX86.Model.Renum.exprIds i.m.names.word i.m.levels.word i.m.exprs.word (ConLecheX86.Model.Renum.dropB a)
  | .decl a, .decl b => ConLecheX86.Model.Renum.declIds i.r.names.word i.r.exprs.word b = ConLecheX86.Model.Renum.declIds i.m.names.word i.m.exprs.word a
  | _, _ => False

def DecG (i : GIds) (kvs : List (String × Json)) (idx : Option (IdxKey × Nat)) (pl : LinePayload) : Prop :=
  ∃ idxN plN, decodeLineMembers kvs none .absent = .ok (idxN, plN) ∧ SameIdx i idxN idx ∧ SamePl i plN pl

def drowId (k j : Nat) : Nat := dw (kdesc k / 8 + 2 + 4 * j + 3) / 2 ^ 32

theorem IdSame.refl (i : GIds) : IdSame i i := ⟨.inl rfl, id, rfl, rfl, rfl, rfl, rfl⟩

theorem IdSame.trans {a b c : GIds} (h : IdSame a b) (h' : IdSame b c) : IdSame a c :=
  ⟨by
    rcases h'.maps with e' | ⟨g', e'⟩ <;> rcases h.maps with e | ⟨g, e⟩
    · exact .inl (e'.trans e)
    · exact .inr ⟨h'.mark g, e'.trans e⟩
    · exact .inr ⟨g', by rw [e', e]⟩
    · exact .inr ⟨g', by rw [e', e, offIds_idem]⟩, fun g => h'.mark (h.mark g), h'.m.trans h.m, h'.r.trans h.r, h'.cs.trans h.cs, h'.base.trans h.base, h'.len.trans h.len⟩

/-- The payload by places does not hang on the mark and the list. -/
theorem IdSame.pl {a b : GIds} (h : IdSame a b) {p q : LinePayload} (hp : SamePl a p q) : SamePl b p q := by
  unfold SamePl at hp ⊢; rw [h.m, h.r]; exact hp

theorem IdSame.acc {a b : GIds} (h : IdSame a b) (hA : IdAcc a) : IdAcc b := by
  unfold IdAcc at hA ⊢
  unfold ConLecheX86.Hand.Prove.F1.Far.FarImg.acc at hA ⊢
  rw [h.cs, h.base, h.len]
  refine ⟨?_, hA.2⟩
  rcases h.maps with e | ⟨-, e⟩
  · rw [e]; exact hA.1
  · rw [e]; exact idAcc_offIds hA.1

def keyKind (r : Nat) : Nat := (PgTables.keysW.getD (4 * r + 3) 0#64).toNat / 2 ^ 32

/-- **A number and what stands for it**: itself where the kind is 0, else its place. -/
def SameNum (i : GIds) (κ v q : Nat) : Prop := (κ = 0 → v = q) ∧ (κ ≠ 0 → ConLecheX86.Model.Renum.Stands (renAt i.m κ) (renAt i.r κ) v q)

/-- **A row's value by places.** -/
def SameRV (i : GIds) (κ : Nat) : RV → RV → Prop
  | .nat n, .nat q => if κ = 0 then n = q else ConLecheX86.Model.Renum.Stands (renAt i.m κ) (renAt i.r κ) n q
  | .nats a, .nats b => ConLecheX86.Model.Renum.StandsL (renAt i.m κ) (renAt i.r κ) a b
  | a, b => a = b

def ObjG (i : GIds) (k : Nat) (okvs : List (String × Json)) (seen : Nat) (st : (okind k).σ) : Prop :=
  (∃ stN, decodeMembers (okind k).fields okvs 0 (okind k).init = .ok (UInt32.ofNat seen, stN) ∧
    ∀ j < nrows k, (seen.testBit j = true → SameRV i (drowId k j) ((okind k).get stN j) ((okind k).get st j)) ∧
      (seen.testBit j = false → (okind k).get stN j = (okind k).get st j)) ∧
  ∃ okvsP, decodeMembers (okind k).fields okvsP 0 (okind k).init = .ok (UInt32.ofNat seen, st)

def KeepG (x : RArgs V cap pre) (wi : GImg) : Prop := LKeepCB x.q.wi wi.toLImg ∧ IdSame x.q.ids wi.ids ∧ LineIn x.q.ids.cs x.base x.L

structure LS where
  c : Nat
  kvs : List (String × Json)
  idx : Option (IdxKey × Nat)
  pl : LinePayload
  wi : GImg
  s16 : BitVec 64
  s24 : BitVec 64

/-! ## What holds at the cuts -/

/-- The parse state's image with the reader's image `wi` (the store and the tables of the call). -/
def qw (x : RArgs V cap pre) (wi : GImg) : PImg V (W cap pre) := ⟨x.q.img, x.q.vi, wi.ids, wi.toLImg⟩

/-- The cut table's measure unit (above every rank: `qdig`'s rank is 32 + the digits left). -/
def K (x : RArgs V cap pre) : Nat := x.L.length + 2 ^ 29

/-- The measure at cursor `pos` with rank `rk` (rk < K). -/
def pm (x : RArgs V cap pre) (pos rk : Nat) : Nat := (x.L.length + 1 - pos) * K V cap pre x + rk

/-- **The frame** at every cut but the entry (`rsp` 72 below the entry's: four saved words and 40 bytes of
locals), the call's facts, r14, r15, DF and the machine constants kept. -/
def FRegs (dc : Nat) (x : RArgs V cap pre) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  LineAt x.L ∧ RdOK x.base x.L.length ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64

/-- **The memory at every cut but the entry**, relative to the cut's `rsp` `r`: the return cell, the four saved
words, slot 32 (unused), the slot words `s24`, `s16`, the result pair's 16 bytes, the call's return slot and
the callees' grant `dc`, the line's lend, the read-only data, the parse state's cells with image `q`, the
caller's frame. -/
def FMem (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre))
    (s16 s24 : BitVec 64) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 32#64) 8 ∗ ((r + 24#64) ↦₆₄ s24) ∗
  ((r + 16#64) ↦₆₄ s16) ∗ memRegion r 16 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-- **The line state `g` stands**: the image of the call's parse state with the reader's cells `g.wi`, its
access facts; the members' decoding; LREC word 1 holds the index; the cursor before the LF. -/
def LInv (x : RArgs V cap pre) (B S : BitVec 64) (g : LS) : Prop :=
  POK V (W cap pre) x.p (qw V cap pre x g.wi) ∧ PAcc V (W cap pre) B S (qw V cap pre x g.wi) ∧
  DecG g.wi.ids g.kvs g.idx g.pl ∧
  ((g.idx.isSome → plCode g.pl ≠ 22 → ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd g.wi.lr 1 = 0#64)) ∧
  g.c < x.L.length ∧ 0x0A#8 ∉ x.L.take g.c ∧ KeepG V cap pre x g.wi

/-- r12 holds the index key's code and the call's flags `x.fl` from bit 8 on. -/
def R12 (x : RArgs V cap pre) (g : LS) (s : MachineData) : Prop :=
  s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode g.idx + 256 * x.fl)

/-- Where the line's object stands between members: `LCont` at a key (`member`) or `LContA` after a value. -/
def LAll (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧
  PlAt x.base x.L g.wi g.wi.lr g.pl ∧ R12 V cap pre x g s

def PayPre (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (r cv : Nat) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
  g.pl = .absent ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = keyCode r ∧ (∀ j, 2 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
  r < 27 ∧ LMem x.L g.kvs (keySpell r) cv ∧ g.c < cv ∧ At x.L cv ∧
  s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv ∧
  s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)

def OBase (x : RArgs V cap pre) (g : LS) (o : OS) (s : MachineData) : Prop :=
  g.pl = .absent ∧ o.r < 27 ∧ keyAct o.r = 4 ∧ keyCode o.r = o.k ∧ IsObjKind o.k ∧
  LMem x.L g.kvs (keySpell o.r) o.cv ∧ x.L[o.cv]? = some 0x7B#8 ∧ At x.L o.cv ∧ o.cv < o.c ∧
  o.c < x.L.length ∧ 0x0A#8 ∉ x.L.take o.c ∧
  ConLecheX86.Prove.F1.wn g.wi.lr 0 = o.k ∧ OEnc o.k x.base x.L g.wi g.wi.lr o.st o.seen o.fresh ∧
  ObjG g.wi.ids o.k o.okvs o.seen o.st ∧
  o.seen < 2 ^ nrows o.k ∧
  (∀ j < nrows o.k, o.seen.testBit j = true → drowVk o.k j = 4 →
    ∃ sb str rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ (okind o.k).get o.st j = .str str ∧ sb ≤ x.L.length ∧
      0x0A#8 ∉ x.L.take sb ∧ parseStringRest (line (x.L.drop sb)) = some (str, rest)) ∧
  s.regs.rbp.toBitVec = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k)

def OVal (x : RArgs V cap pre) (g : LS) (o : OS) (j cv' : Nat) (s : MachineData) : Prop :=
  j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧
  At x.L cv' ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv' ∧
  s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (drowOff o.k j) ∧
  g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j)

/-- The record a matched line is, and the next line's first byte in slot 16 (after `pg_line__class`). -/
def LDone (x : RArgs V cap pre) (g : LS) : Prop :=
  (∃ M, lineRecord (line x.L) = some M ∧ SameLine g.wi.ids.m g.wi.ids.r g.wi.ids.cap g.wi.ids.fs M (recOf g.pl g.idx)) ∧
  g.s16 = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧ plCode g.pl ≠ 0 ∧
  idxCode g.idx = clsOf (plCode g.pl)

/-! ## The cut table -/

/-- The cuts of `pg_line`, one per label but `pg_line__payload`'s targets' common entry. `oval vk` is the object
loop's value dispatch target of value kind `vk` (1 onat, 2 obool, 3 olist, 4 ostr, 5 obinfo, 6 ohints);
`acall kc` the applier call of LREC kind `kc`. -/
inductive Cut (V : Tables2) (cap : Nat) (pre : Array DeclH) where
  | entry
  | member (g : LS)
  | payload (g : LS) (r cv : Nat)
  | ind (g : LS) (r cv : Nat)
  | nat (g : LS) (r cv : Nat)
  | pair (g : LS) (r cv : Nat)
  | qnat (g : LS) (r cv : Nat)
  | strv (g : LS) (r cv : Nat)
  /-- a byte array literal's value: a string of hexadecimal digit pairs -/
  | bytev (g : LS) (r cv : Nat)
  | obj (g : LS) (r cv : Nat)
  /-- the digit loop: `s` the string (its `n` bytes at LREC word 2), `e` the value's end, `i` digits checked -/
  | qdig (g : LS) (r cv : Nat) (s : String) (e i : Nat)
  | rdx (g : LS)
  | after (g : LS)
  | omem (g : LS) (o : OS)
  | oval (vk : Nat) (g : LS) (o : OS) (j cv' : Nat)
  | ohobj (g : LS) (o : OS) (j cv' : Nat)
  /-- a NAT / BOOL / BINFO value `v` read to `e`, its row value `rv` in rax -/
  | ostore (g : LS) (o : OS) (j cv' e : Nat) (v : Json) (rv : RV)
  | oafter (g : LS) (o : OS)
  | oend (g : LS) (o : OS) (c2 : Nat)
  /-- `def`'s safety string `str` read again from slot 24 (after a `hints` row) -/
  | redo (g : LS) (str : String)
  | lend (g : LS) (c1 : Nat)
  | cls (g : LS)
  | hdr (g : LS)
  | expr (g : LS)
  | acall (kc : Nat) (g : LS)
  /-- the call of `pa_byteval` (LREC kind 24) -/
  | abyte (g : LS)
  | aind (g : LS)
  | ret (q : PImg V (W cap pre)) (p' : PState) (nx s24 : BitVec 64)
  /-- a plain number at a payload key: `ps_nat` -/
  | num (g : LS) (r cv : Nat)
  /-- behind a payload key's number `v`, `n` bytes long: itself or its place in rax -/
  | numd (g : LS) (r cv n v : Nat)
  /-- a plain number in an object's row: `ps_nat` -/
  | onum (g : LS) (o : OS) (j cv' : Nat)

/-- **The cut table of `pg_line`** under the contract `pgLineRT`, for the view's records before the stream `pre`, the room, the
callees' grant `dc`, the ghost `x`, the caller's frame `R`, the return address `ra` and the entry state `t`. -/
def cutsT (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V cap pre) where
  lab
    | .entry => "pg_line"
    | .member .. => "pg_line__member"
    | .payload .. => "pg_line__payload"
    | .ind .. => "pg_line__ind"
    | .nat .. => "pg_line__nat"
    | .pair .. => "pg_line__pair"
    | .qnat .. => "pg_line__qnat"
    | .strv .. => "pg_line__strv"
    | .bytev .. => "pg_line__bytev"
    | .obj .. => "pg_line__obj"
    | .qdig .. => "pg_line__qdig"
    | .rdx .. => "pg_line__rdx"
    | .after .. => "pg_line__after"
    | .omem .. => "pg_line__omem"
    | .oval vk .. => oLab vk
    | .ohobj .. => "pg_line__ohobj"
    | .ostore .. => "pg_line__ostore"
    | .oafter .. => "pg_line__oafter"
    | .oend .. => "pg_line__oend"
    | .redo .. => "pg_line__redo"
    | .lend .. => "pg_line__end"
    | .cls .. => "pg_line__class"
    | .hdr .. => "pg_line__hdr"
    | .expr .. => "pg_line__expr"
    | .acall kc .. => aLab kc
    | .abyte .. => "pg_line__a_byteval"
    | .aind .. => "pg_line__aind"
    | .ret .. => "pg_line__ret"
    | .num .. => "pg_line__num"
    | .numd .. => "pg_line__numd"
    | .onum .. => "pg_line__onum"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pgLineRT V cap pre room).args x s ∧
        (pgLineRT V cap pre room).acc x s ∧ StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
    | .member g => fun s => LAll V cap pre dc x t g s ∧ LCont x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .payload g r cvF2 => fun s => LAll V cap pre dc x t g s ∧ r < 27 ∧ keyAct r ≠ 1 ∧
        LMem x.L g.kvs (keySpell r) cvF2 ∧ g.c < cvF2 ∧ At x.L cvF2 ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (keyAct r) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (keyCode r) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cvF2 ∧
        s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)
    | .ind g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 7
    | .nat g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 2
    | .pair g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 3
    | .qnat g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 5
    | .strv g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 6
    | .bytev g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 9
    | .obj g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 4
    | .qdig g r cvF2 str e i => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        g.pl = .absent ∧ r < 27 ∧ keyAct r = 5 ∧ LMem x.L g.kvs (keySpell r) cvF2 ∧ g.c < cvF2 ∧ At x.L cvF2 ∧
        ConLecheX86.Prove.F1.wn g.wi.lr 0 = 15 ∧ ConLecheX86.Prove.F1.wn g.wi.lr 3 = str.utf8ByteSize ∧ StrAt x.base x.L g.wi (wd g.wi.lr 2) str ∧
        (∀ j, 4 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
        parseValue (line (x.L.drop cvF2)) = some (.str str, line (x.L.drop e)) ∧ cvF2 < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ i < str.utf8ByteSize ∧
        (∀ b ∈ str.toUTF8.toList.take i, 0x30 ≤ b ∧ b ≤ 0x39) ∧
        s.regs.rcx.toBitVec = wd g.wi.lr 2 + BitVec.ofNat 64 i ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (str.utf8ByteSize - i) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e
    | .rdx g => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .after g => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .omem g o => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OCont x.L o.cv o.okvs o.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oval vk g o j cv' => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ OVal V cap pre x g o j cv' s ∧ drowVk o.k j = vk ∧ 1 ≤ vk ∧ vk ≤ 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j) ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (drowId o.k j)
    | .ohobj g o j cv' => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ OVal V cap pre x g o j cv' s ∧ drowVk o.k j = 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .ostore g o j cv' e v rv => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ j < nrows o.k ∧ o.seen.testBit j = false ∧
        (drowVk o.k j = 1 ∨ drowVk o.k j = 2 ∨ drowVk o.k j = 5) ∧
        OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧ At x.L cv' ∧
        parseValue (line (x.L.drop cv')) = some (v, line (x.L.drop e)) ∧ cv' < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ (∃ rvN, rvOf (drowVk o.k j) v = some rvN ∧ SameRV g.wi.ids (drowId o.k j) rvN rv) ∧ (∀ n, rv = .nat n → n < 2 ^ 64) ∧
        s.regs.rax.toBitVec = rvWord rv ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e ∧
        g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .oafter g o => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OContA x.L o.cv o.okvs o.c ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oend g o c22 => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧ OContA x.L o.cv o.okvs o.c ∧
        skipWs (line (x.L.drop o.c)) = line (x.L.drop c22) ∧ o.c ≤ c22 ∧ c22 < x.L.length ∧
        0x0A#8 ∉ x.L.take c22 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c22
    | .redo g str => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        LContA x.L g.kvs g.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        (∃ cvF2 v h, g.pl = .decl (.defn cvF2 v h str) ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 18 ∧ CVAt g.wi g.wi.lr cvF2 ∧
          ConLecheX86.Prove.F1.wn g.wi.lr 6 = v ∧ ConLecheX86.Prove.F1.wn g.wi.lr 7 = hCode h ∧ ConLecheX86.Prove.F1.wn g.wi.lr 8 = hHeight h) ∧
        ∃ sb rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ sb ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take sb ∧
          parseStringRest (line (x.L.drop sb)) = some (str, rest)
    | .lend g c12 => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        skipWs (line (x.L.drop g.c)) = line (x.L.drop c12) ∧ g.c ≤ c12 ∧ c12 < x.L.length ∧
        0x0A#8 ∉ x.L.take c12 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c12
    | .cls g => fun s => LAll V cap pre dc x t g s ∧ x.L[g.c]? = some 0x7D#8 ∧
        parseValue (skipWs (line x.L)) = some (.obj g.kvs, line (x.L.drop (g.c + 1))) ∧
        ConLecheX86.Prove.F1.wn g.wi.lr 0 ≠ 0 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (clsOf (ConLecheX86.Prove.F1.wn g.wi.lr 0)) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .hdr g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 23
    | .expr g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ (ConLecheX86.Prove.F1.wn g.wi.lr 0 < 17 ∨ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 24) ∧ x.fl = 0 ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        s.regs.rax.toBitVec = wd g.wi.lr 0
    | .acall kc g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = kc ∧ kc < 16 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
        s.regs.rdx.toBitVec = wd g.wi.lr 3 ∧ s.regs.rcx.toBitVec = wd g.wi.lr 4 ∧
        s.regs.r8.toBitVec = wd g.wi.lr 5 ∧ s.regs.r9.toBitVec = wd g.wi.lr 6
    | .abyte g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 24 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
        s.regs.rdx.toBitVec = wd g.wi.lr 3
    | .aind g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 22 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 1280#64
    | .ret q p' nx _ => fun s => FRegs V cap pre dc x t s ∧ nx = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧
        StepR room x p' q.ids ∧ POK V (W cap pre) p' q ∧
        PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ LKeepCB x.q.wi q.wi ∧
        IdKeepW x.q.ids q.ids
    | .num g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 2 ∧ keyKind r = 0
    | .numd g r cvF2 n v => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        g.pl = .absent ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = keyCode r ∧ r < 27 ∧ LMem x.L g.kvs (keySpell r) cvF2 ∧ g.c < cvF2 ∧ keyAct r = 2 ∧
        NumAt x.L cvF2 n v ∧ SameNum g.wi.ids (keyKind r) v s.regs.rax.toBitVec.toNat ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (cvF2 + n)
    | .onum g o j cv' => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ (j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧ At x.L cv' ∧
          s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv' ∧ g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j)) ∧ drowVk o.k j = 1 ∧ drowId o.k j = 0 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
        ((pgLineRT V cap pre room).pre x t.noMem ∗ R))
    | .member g | .payload g .. | .ind g .. | .nat g .. | .pair g .. | .qnat g .. | .strv g .. | .bytev g .. | .obj g ..
    | .qdig g .. | .rdx g | .after g | .omem g _ | .oval _ g .. | .ohobj g .. | .ostore g .. | .oafter g _
    | .oend g .. | .redo g _ | .lend g _ | .cls g | .hdr g | .expr g | .acall _ g | .abyte g | .aind g
    | .num g .. | .numd g .. | .onum g .. =>
        fun s => Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec)
    | .ret q _ nx s24 => fun s => Satisfies (FMem V cap pre dc x R ra t q nx s24 s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => pm V cap pre x 0 (2 * K V cap pre x)
    | .member g => fun _ => pm V cap pre x g.c 60
    | .payload _ _ cvF2 => fun _ => pm V cap pre x cvF2 58
    | .ind _ _ cvF2 | .nat _ _ cvF2 | .pair _ _ cvF2 | .qnat _ _ cvF2 | .strv _ _ cvF2 | .bytev _ _ cvF2 | .obj _ _ cvF2 =>
        fun _ => pm V cap pre x cvF2 56
    | .qdig _ _ _ str e i => fun _ => pm V cap pre x e (32 + (str.utf8ByteSize - i))
    | .rdx g => fun _ => pm V cap pre x g.c 30
    | .after g => fun _ => pm V cap pre x g.c 28
    | .omem _ o => fun _ => pm V cap pre x o.c 50
    | .oval _ _ _ _ cv' => fun _ => pm V cap pre x cv' 48
    | .ohobj _ _ _ cv' => fun _ => pm V cap pre x cv' 47
    | .ostore _ _ _ _ e _ _ => fun _ => pm V cap pre x e 46
    | .oafter _ o => fun _ => pm V cap pre x o.c 44
    | .oend _ _ c22 => fun _ => pm V cap pre x c22 42
    | .redo g _ => fun _ => pm V cap pre x g.c 40
    | .lend _ c12 => fun _ => pm V cap pre x c12 26
    | .cls g => fun _ => pm V cap pre x g.c 24
    | .expr _ => fun _ => 20
    | .hdr _ | .acall .. | .abyte _ | .aind _ => fun _ => 15
    | .ret .. => fun _ => 5
    | .num _ _ cvF2 => fun _ => pm V cap pre x cvF2 55
    | .numd _ _ cvF2 .. => fun _ => pm V cap pre x cvF2 54
    | .onum _ _ _ cv' => fun _ => pm V cap pre x cv' 47

end ConLecheX86.F2.Prove.F1.Gap.PgL
