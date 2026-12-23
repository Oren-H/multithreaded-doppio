import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.M4a.FrontPacked
import ConLecheX86.F2.Prove.F9.ClCheckCapTierViewM
import ConLecheX86.M4a.FrontPacked
import ConLecheX86.M1.LinkInternAux
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Store.TabsZero
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterPins
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.Compose.Outer
import ConLecheX86.F2.Prove.PinsC16.Compose.OuterPins
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.FrontPads2
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR topW RecLiveW fvW)
open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (cellsAt nb)
open ConLecheX86.F2.Flush.Tiers (Args reads inWords outWords scrBase scrMark)
open ConLecheX86.Compose.OuterCap (CapG capCells smallBit_small)
open ConLecheX86.F2.Compose.OuterCap (CapPureM CapTie capOuterM theOuterCM theOuterCM_cells)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## The front keeps the model's capacity -/

def movedImg (M : LMap) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)) :
    F2.Prove.View.WholeImg :=
  { x with img := { x.img with us := x.img.us ++ wt, top := scrBase x.img.top, limit := M.arenaWords } }

/-- `movedImg` as a constructor term (so that its fields reduce without unfolding). -/
theorem movedImg_eq (M : LMap) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)) :
    movedImg M x wt =
      { img := { us := x.img.us ++ wt, top := scrBase x.img.top, limit := M.arenaWords, tapp := x.img.tapp,
                 tlam := x.img.tlam, tpi := x.img.tpi },
        tv := x.tv, env := x.env, kept := x.kept, hs := x.hs } :=
  rfl

/-- The retopped state as a constructor term. -/
theorem retopSt_store {L2 : Lim2} (A : Nat) (σ : St L2) :
    (retopSt A σ).rs.store =
      σ.core.store.restrict (fun h => decide (h < σ.core.store.top)) (scrBase σ.core.store.top) A :=
  rfl

theorem retopSt_cap {L2 : Lim2} (A : Nat) (σ : St L2) : (retopSt A σ).rs.store.cap = A := rfl

section
variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (M : LMap) (Ln : Nat)

def movedGV (g : DG (theOuterCM F11 Front M Ln)) (ws' : List (BitVec 32)) (t' : Nat) (ptF2 pl sb sm : BitVec 64) :
    DG (theOuterCM F11 Front M Ln) where
  w := { img := ({ us := ws', top := t', limit := M.arenaWords, tapp := g.w.img.tapp, tlam := g.w.img.tlam,
                   tpi := g.w.img.tpi } : ConLecheX86.Prove.Store.StoreImg2),
         tv := g.w.tv, env := g.w.env, kept := g.w.kept, hs := g.w.hs }
  lim := g.lim
  phi := g.phi
  o := (g.o.1, ({ scrBase := sb, scrMark := sm, tappMark := g.o.2.tappMark, tlamMark := g.o.2.tlamMark,
                  tpiMark := g.o.2.tpiMark, tgenMark := g.o.2.tgenMark, flushN := g.o.2.flushN, promoTop := ptF2,
                  promoLimit := pl, small := g.o.2.small, arenaEnd := g.o.2.arenaEnd,
                  envScan := g.o.2.envScan, instMask := g.o.2.instMask,
                  instBase := g.o.2.instBase, instN := g.o.2.instN } : CapG))

def movedG (g : DG (theOuterCM F11 Front M Ln)) (wt : List (BitVec 32)) : DG (theOuterCM F11 Front M Ln) :=
  movedGV F11 Front M Ln g (g.w.img.us ++ wt) (scrBase g.w.img.top) (nb g.w.img.top) (nb (scrBase g.w.img.top))
    (nb (scrBase g.w.img.top)) (nb (scrMark g.w.img.top M.arenaWords))

variable {F11 Front M Ln} {g : DG (theOuterCM F11 Front M Ln)} {ws' : List (BitVec 32)} {t' : Nat}
  {ptF2 pl sb sm : BitVec 64}

theorem movedGV_w : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).w =
    { img := ({ us := ws', top := t', limit := M.arenaWords, tapp := g.w.img.tapp, tlam := g.w.img.tlam,
                tpi := g.w.img.tpi } : ConLecheX86.Prove.Store.StoreImg2),
      tv := g.w.tv, env := g.w.env, kept := g.w.kept, hs := g.w.hs } := rfl

theorem movedGV_phi : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).phi = g.phi := rfl

theorem movedGV_o1 : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).o.1 = g.o.1 := rfl

theorem movedGV_ws : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).w.img.us = ws' := rfl

theorem movedGV_arenaEnd : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).o.2.arenaEnd = g.o.2.arenaEnd := rfl

theorem movedGV_tie (hs : g.o.2.small = 1#64) :
    CapTie M Ln (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).o.2 ↔ CapTie M Ln g.o.2 := by
  have hvac : ∀ w : BitVec 64, g.o.2.small = 0#64 → w = BitVec.ofNat 64 ConLecheX86.Model.Layout.C_ARENA_WORDS :=
    fun _ h0 => absurd (hs.symm.trans h0) (by decide)
  constructor
  · exact fun h => ⟨h.1, h.2.1, hvac _⟩
  · exact fun h => ⟨h.1, h.2.1, hvac _⟩

theorem movedGV_lo (lo : BitVec 64) :
    F2.Prove.F9.IfaceWhole.LoOKW (theOuterCM F11 Front M Ln) (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm) lo ↔
      F2.Prove.F9.IfaceWhole.LoOKW (theOuterCM F11 Front M Ln) g lo :=
  Iff.rfl

theorem reads_movedGV (S : BitVec 64) (σ₁ σ₂ : St L2) :
    reads S (twCM F11 Front M Ln σ₁ (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm)) =
      reads S (twCM F11 Front M Ln σ₂ g) :=
  rfl

theorem inWords_movedGV (σ : St L2) :
    inWords (twCM F11 Front M Ln σ (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm)) =
      [(ConLecheX86.Model.Layout.S_ARENA_TOP, nb t'), (ConLecheX86.Model.Layout.S_ARENA_LIMIT, nb M.arenaWords),
        (ConLecheX86.F2.Flush.Tiers.R0CAP16.S_ARENA_LIMIT_APP, nb (M.arenaWords - 3)),
        (ConLecheX86.Model.Layout.S_PROMO_TOP, ptF2), (ConLecheX86.Model.Layout.S_PROMO_LIMIT, pl),
        (ConLecheX86.Model.Layout.S_SCR_BASE, sb), (ConLecheX86.Model.Layout.S_SCR_MARK, sm)] :=
  rfl

end

section
variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (M : LMap) (Ln : Nat)

def restT (S B : BitVec 64) (g : DG (theOuterCM F11 Front M Ln)) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW (theOuterCM F11 Front M Ln) S B g) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi ∗
    F2.Prove.View.wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ g.o.2.tappMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK) ↦₆₄ g.o.2.tlamMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK) ↦₆₄ g.o.2.tpiMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ g.o.2.tgenMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ g.o.2.flushN) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ g.o.2.envScan)

theorem restT_movedGV (S B : BitVec 64) (g : DG (theOuterCM F11 Front M Ln)) (ws' : List (BitVec 32)) (t' : Nat)
    (ptF2 pl sb sm : BitVec 64) :
    restT F11 Front M Ln S B (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm) = restT F11 Front M Ln S B g :=
  rfl

/-- `VTCM`, split: its two pure parts, the arena words, the other outer parts' cells, the rest. -/
theorem vt_split (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front M Ln)) :
    VTCM F11 Front M Ln M S B σ g =
      (⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Ln) M S B σ g⌝ ∗
        (⌜CapPureM M Ln σ g.o.2⌝ ∗ ((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗
          ((F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ g.o.1 ∗ restT F11 Front M Ln S B g)))) := by
  unfold VTCM restT
  ac_rfl

theorem out_eq (σ σ' : St L2) (g : DG (theOuterCM F11 Front M Ln)) (ws' : List (BitVec 32)) (t' : Nat)
    (ptF2 pl sb sm : BitVec 64) (hs : g.o.2.small = 1#64) (hA : g.o.2.arenaEnd.toNat = M.arenaWords)
    (ht : t' = scrBase g.w.img.top) (hpt : ptF2 = nb g.w.img.top) (hpl : pl = nb (scrBase g.w.img.top))
    (hsb : sb = nb (scrBase g.w.img.top)) (hsm : sm = nb (scrMark g.w.img.top M.arenaWords)) :
    outWords (twCM F11 Front M Ln σ g) =
      inWords (twCM F11 Front M Ln σ' (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm)) := by
  have e0 : (twCM F11 Front M Ln σ g).small = g.o.2.small.toNat := rfl
  have h1 : (twCM F11 Front M Ln σ g).small ≠ 0 := by
    rw [e0, hs]; decide
  have eA : (twCM F11 Front M Ln σ g).A = M.arenaWords := hA
  have eP : (twCM F11 Front M Ln σ g).P = g.w.img.top := rfl
  rw [inWords_movedGV, outWords, if_neg h1, eA, eP, ht, hpt, hpl, hsb, hsm]

end

/-! ## The named model facts -/

section
variable [XHost] (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader) (room : ConLecheX86.Model.Parse.Room)
  (cap : Nat) (preB : ByteArray)

structure RetopHyp (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)) : Prop where
  front : ∃ b pb rs, (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).front b pb = .ok (σ, rs)
  rep : F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) x σ.rs
  tier : tierOkSm M.arenaWords σ
  cap : σ.core.store.cap = M.arenaLimit
  room : wt.length = M.arenaWords - M.arenaLimit
  words : M.arenaWords ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS
  limit : M.arenaLimit ≤ M.arenaWords
  zero : ConLecheX86.Prove.Store.TabsZeroOK2 x.img x.tv.gen
  pads : ConLecheX86.Model.Store.FrontPads2 σ.rs.store x.img.us

def GtRSm (F11 Front : Outer L2) (Ln : Nat) (_S _B : BitVec 64) (σ : St L2) (g g' : DG (theOuterCM F11 Front M Ln)) :
    Prop :=
  ∃ wt, g' = movedG F11 Front M Ln g wt ∧ RetopHyp M L2 rd room cap preB σ g.w wt ∧ CapTie M Ln g.o.2

end

/-! ## The law -/

section
variable [XHost] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray}

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
