import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.M4a.FrontPacked
import ConLecheX86.M4a.ModelAt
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-! ## The front keeps the model's capacity, at a generic init -/

theorem front_capAt [XHost] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room}
    {cap : Nat} {preB : ByteArray} {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}
    (hinis : ∀ n st, (ini n st).store = st) {b pb : ByteArray} {σ : St L2}
    {rs : List ConLecheX86.Model.DeclH}
    (h : (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs)) :
    σ.core.store.cap = cap :=
  ConLecheX86.Link.frontH_capMkF2
    (C := ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
    (prep := ConLecheX86.Model.Prep.prepH) (init := ini) hinis h

/-! ## The hypothesis record and the four groups at the twin front -/

section
variable [XHost] (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
  (room : ConLecheX86.Model.Parse.Room)
  (cap : Nat) (preB : ByteArray) (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState)

/-- **What every group may use, at the twin front**: `RetopHyp` with its
`front` field at `theCheckerM3RAt rd room cap preB ini` and the other seven fields as they stand. -/
structure RetopHypAt (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)) : Prop where
  front : ∃ b pb rs, (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs)
  rep : F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) x σ.rs
  tier : ConLecheX86.F2.Prove.F9.ClCheckCap.tierOkSm M.arenaWords σ
  cap : σ.core.store.cap = M.arenaLimit
  room : wt.length = M.arenaWords - M.arenaLimit
  words : M.arenaWords ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS
  limit : M.arenaLimit ≤ M.arenaWords
  zero : ConLecheX86.Prove.Store.TabsZeroOK2 x.img x.tv.gen
  pads : ConLecheX86.Model.Store.FrontPads2 σ.rs.store x.img.us
  /-- The unit at the front's top is 0 (`cap_tiers` wrote it). -/
  zunit : (x.img.us ++ wt).getD x.img.top 0 = 0
  /-- The unit behind it is 0 too. -/
  zunit1 : (x.img.us ++ wt).getD (x.img.top + 1) 0 = 0

/-- **Group (a) at the twin front**: `RetopA`'s conclusion under `RetopHypAt`. -/
def RetopAAt : Prop :=
  ∀ (S B : BitVec 64) (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)),
    RetopHypAt M L2 rd room cap preB ini σ x wt →
    (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → F2.Prove.View.WholeM.WholeAcc M S B x) →
    M.arena + 4 * M.arenaWords ≤ M.endB →
    ConLecheX86.Prove.Store.StoreImgOK2
        (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs.store
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).img ∧
      F2.Prove.View.wT.ok (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs.store
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).img
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).tv ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        F2.Prove.View.WholeM.WholeAcc M S B (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt))

/-- **Group (b) at the twin front**: `RetopB`'s conclusion under `RetopHypAt`. -/
def RetopBAt : Prop :=
  ∀ (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)),
    RetopHypAt M L2 rd room cap preB ini σ x wt →
    F2.Prove.View.wEnvOK (fvW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ))
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs.store
      (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).img
      (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).env

/-- **Group (c) at the twin front**: `RetopC`'s conclusion under `RetopHypAt`. -/
def RetopCAt : Prop :=
  ∀ (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)),
    RetopHypAt M L2 rd room cap preB ini σ x wt →
    ConLecheX86.Prove.View.hOKW (fvW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ))
        (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs.store
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).hs ∧
      F2.Prove.View.KeptOKW L2 (fvW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ))
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).img
        (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).kept
        (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs

/-- **Group (d) at the twin front**: `RetopD`'s conclusion under `RetopHypAt`. -/
def RetopDAt : Prop :=
  ∀ (σ : St L2) (x : F2.Prove.View.WholeImg) (wt : List (BitVec 32)),
    RetopHypAt M L2 rd room cap preB ini σ x wt →
    F2.Prove.View.WholeM.KeptMore M (fvW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ))
      (ConLecheX86.F2.Prove.F9.ClCheckCap.movedImg M x wt).kept
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).rs

/-- **The view's pure part at the retopped state, at the twin front**, in the same four groups as
`PureRetop`. This is the binder `smallLawAt` asks for. -/
def PureRetopAt : Prop :=
  RetopAAt M L2 rd room cap preB ini ∧ RetopBAt M L2 rd room cap preB ini ∧
    RetopCAt M L2 rd room cap preB ini ∧ RetopDAt M L2 rd room cap preB ini

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
