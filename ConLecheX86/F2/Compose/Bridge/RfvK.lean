import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.ReplaceK
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.Compose.Bridge.Room
import X86WP.Heap.LendContract
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Pilot.NatAdd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftModel
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Bridge.FreshT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT FreshFrom storeStep_of_fresh)

namespace ConLecheX86.F2.Compose.Bridge.RfvK
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.RfvK
export ConLecheX86.Compose.Bridge.RfvK (Lends.ro roPlain_w32 roPlain_hs roPlain_nctx roPlain_holes lends_fvOwn words32_noRO walkCells_noRO post_keep3 uC Ix ddOf live_of_decode perm_pre perm_post uC_meets)

variable [XHost]

/-! ## The view the native is taken at -/

/-- **`V` with the declaration words and the two literal flags of `st0`** in its predicate. -/
def declT (V : Tables2) (st0 : Store) : Tables2 where
  Img := V.Img
  cells := V.cells
  ok st img vi := V.ok st img vi ∧ (st.decl = st0.decl ∧ st.natRes = st0.natRes ∧ st.strRes = st0.strRes)
  acc := V.acc
  noro := V.noro

/-- **The view of `rfvTopC` at a knot call** from the store `st0` with the other tables' image `vi0`. -/
abbrev rfvV (vi0 : StoreTImg) (st0 : Store) : Tables2 := declT (freshT (dwT (wTg vi0)) st0) st0

/-! ## Step 1: the lend -/

omit [XHost] in
theorem units32_noRO (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem storeCells_noRO (B S : BitVec 64) (img : StoreImg2) : SepProp.NoRO (StoreCells2 B S img) := by
  simp only [StoreCells2, HotCellsApp2, HotCells]
  repeat (first | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsToWords64 _ _ |
    exact words32_noRO _ _ | exact units32_noRO _ _ | exact SepProp.NoRO.pointsTo32 _ _ |
    apply SepProp.NoRO.sepConj)

def ownF {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) : SepProp := Rfv.FvOwn t.regs.rdi.toBitVec x.F

/-- What the caller passes besides: the store's cells, `V`'s, the walk words. -/
def qF (V : Tables2) (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws

/-- The native's post's facts. -/
def postP (V : Tables2) (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t s : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (gen' : BitVec 32) (ws' : List (BitVec 64)) : Prop :=
  ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
    StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
    ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F11.Rfv.rfvKind → LiveFrom k x.gen x.ws gen' ws'

def qF' (V : Tables2) (x : ConLecheX86.F2.Prove.F11.Rfv.TA V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ⌜postP V x t s st' img' vi' gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      ConLecheX86.Prove.F11.WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws')

theorem lent_meets {V : Tables2} {dm dd d : Nat} {e : Int64} (h : (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd).Meets d e) :
    (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC V dm dd) ownF (qF V) (qF' V)).Meets d e :=
  meets_lend h ownF (fun x t => Rfv.FvRO t.regs.rdi.toBitVec x.F) (qF V) (qF' V)
    (fun _ _ => lends_fvOwn _ _)
    (fun x t => by
      simp only [ConLecheX86.F2.Prove.F11.Rfv.rfvTopC, qF]
      rw [sepConj_comm]
      simp only [sepConj_assoc]
      exact entails_refl _)
    (fun _ _ _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_keep3)
    (fun _ _ _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.sepConj (storeCells_noRO _ _ _)
        (SepProp.NoRO.sepConj (V.noro _ _) (walkCells_noRO _ _ _ _ _))))

/-! ## Step 3: the union over the entry's view and reservation -/

/-- The native's contract at an index, lent and with the stack area. -/
abbrev natC (dm : Nat) (i : Ix) : Contract (ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64) :=
  withArea (lendC (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV i.1 i.2.1) dm i.2.2) ownF (qF (rfvV i.1 i.2.1)) (qF' (rfvV i.1 i.2.1)))
    (i.2.2 + 32)

theorem natU_meets {dm : Nat}
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")) :
    (uC (natC dm)).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  uC_meets fun i => meets_area (lent_meets (h i.1 i.2.1 i.2.2))

/-! ## Step 4: the knot form -/

/-- The walk words of the kept tables. -/
def walkW (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) : SepProp :=
  ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk)

/-- The new kept image: the walk's generation and area replaced. -/
def keptOf (k : ConLecheX86.F2.Prove.View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : ConLecheX86.F2.Prove.View.KeptW := { k with gen := gen', walk := ws' }

omit [XHost] in
theorem kept_split (S B : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ∃ R : SepProp, ∀ g ws, ConLecheX86.F2.Prove.View.keptCellsW S B (keptOf k g ws) = (R ∗ walkW S (keptOf k g ws)) := by
  first
    | exact ⟨keptRestW S k, fun g ws => keptCellsW_split S B (keptOf k g ws)⟩
    | exact ⟨XCells S k.x ∗ PairCells S k.p ∗ ConLecheX86.Prove.Store.LitCell S k.lr ∗
        DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
        ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
        ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK),
        fun g ws => by simp only [ConLecheX86.F2.Prove.View.keptCellsW, walkW, keptOf]; ac_nf⟩
    | exact ⟨XCells S k.x ∗ PairCells S k.p ∗ ConLecheX86.Prove.Store.LitCell S k.lr ∗
        DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
        ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne),
        fun g ws => by simp only [ConLecheX86.F2.Prove.View.keptCellsW, walkW, keptOf]; ac_nf⟩
    | exact ⟨XCells S k.x ∗ PairCells S k.p ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
        DCells S oLeqvB oLeqvM oLeqvS k.leqv, fun g ws => by simp only [ConLecheX86.F2.Prove.View.keptCellsW, walkW, keptOf]; ac_nf⟩

omit [XHost] in
theorem keptOK_walk {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (h : keptOKW L2 fe img k σ)
    {g : BitVec 32} {ws : List (BitVec 64)} (hl : ws.length = aWords) (hs : StampsLe g ws) :
    keptOKW L2 fe img (keptOf k g ws) σ := by
  first
    | exact ⟨h.krel, h.t89, h.t11, h.side, h.leqvVals, h.inst, hl, hs, h.lrel, h.lbound, h.lbvLen, h.lbvFit, h.lbvOK,
        h.geom⟩
    | exact ⟨⟨h.1.krel, h.1.t89, h.1.t11, h.1.side, h.1.leqvVals, h.1.inst, hl, hs, h.1.lrel, h.1.lbound, h.1.lbvLen, h.1.lbvFit, h.1.lbvOK, h.1.geom⟩, { h.2 with }⟩

omit [XHost] in
theorem kept_walkLen {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (h : keptOKW L2 fe img k σ) :
    k.walk.length = aWords := by
  first | exact h.walkLen | exact h.1.walkLen

omit [XHost] in
theorem kept_stamps {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : ConLecheX86.F2.Prove.View.KeptW} {σ : RState} (h : keptOKW L2 fe img k σ) :
    StampsLe k.gen k.walk := by
  first | exact h.stamps | exact h.1.stamps

omit [XHost] in
theorem decode_of_live {st : Store} (hwf : st.WF2) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv

omit [XHost] in
@[simp] theorem keptOf_wb (k : ConLecheX86.F2.Prove.View.KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).wb = k.wb := rfl
omit [XHost] in
@[simp] theorem keptOf_gen (k : ConLecheX86.F2.Prove.View.KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).gen = g := rfl
omit [XHost] in
@[simp] theorem keptOf_walk (k : ConLecheX86.F2.Prove.View.KeptW) (g : BitVec 32) (ws : List (BitVec 64)) : (keptOf k g ws).walk = ws := rfl

section Knot

variable {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)

end Knot

end ConLecheX86.F2.Compose.Bridge.RfvK
