import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.AcceptTAtAt
import ConLecheX86.Hand.Own.FrontF2
import ConLecheX86.Hand.Own.FoldOwn
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeAtR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.AcceptTAtAt (viewsM3RAt linksM3RAt FlushKeepFAt flushKeep_at)
open ConLecheX86.Hand.Own.FoldOwn (acceptT_of_links_own)

namespace ConLecheX86.Hand.Own.OwnF2

/-- **The own front fact at an init**: when the front of the working model at an init returns `(σ₀, rs)`,
con-leche parses `[preB]` into `r1` and `[b]` into `r`, the records' decodes at `σ₀` are
`Frontend.preparePrelude ⟨r1.decls⟩ r.decls`, and `σ₀`'s pins are `pinsOfBuf pb`. -/
theorem ownFrontM3RAt (L2 : Lim2) {rd : ConLecheX86.Model.Parse.LineReader}
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    {b pb : ByteArray} {σ₀ : DS (knotCoreF2 L2 (knotBodiesF2 L2))} {rs : List DeclH}
    (h : (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init).front b pb = .ok (σ₀, rs)) :
    ∃ (r1 r : Frontend.ParseResultD),
      Frontend.parseChunks [preB] = .ok r1 ∧ Frontend.parseChunks [b] = .ok r ∧
        rs.map ((viewsM3RAt L2 rd room cap preB init).declOf σ₀) =
          (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList ∧
        (viewsM3RAt L2 rd room cap preB init).pinsOf σ₀ = ConLecheX86.Model.Pins.pinsOfBuf pb :=
  ConLecheX86.Hand.Own.FrontF2.frontHF2_own hcap1 hcap2 hrd
    (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) hinitS h

section

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray}

/-- **The accept step of the small map at an init, with the own claim**: the front returns `(σ, rs)`, the scratch
base of its top fits the arena, the records are live at the tier state, and the fold with flush steps from there returns;
then `AccOwnB preB b pb` (con-leche's plain checking function accepts `b` at the prelude parsed from `preB` and at the pins
`pinsOfBuf pb`). -/
def AcceptTAtAtOwn (M : LMap) (O : Outer L2) (L : IfaceWholeLawsR L2 rd room cap preB)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS)
    (F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)) : Prop :=
  ∀ (b pb : ByteArray) (σ : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.St)
    (rs : List (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.Rec)
    (g0 : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).G)
    (σn : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.St)
    (gn : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).G),
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.front b pb = .ok (σ, rs) →
    ConLecheX86.F2.Flush.Tiers.scrBase (σ : St L2).core.store.top ≤ M.arenaWords →
    (∀ r ∈ rs, F.LiveF (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) g0 r) →
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init) F.Fl
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) g0 rs σn gn →
    ConLecheX86.Hand.Own.Claim.AccOwnB preB b pb

/-- **The accept step at the identity tier, at an init, with the own claim**: the same from the front's
state itself. -/
def AcceptTAtIdAtOwn (M : LMap) (O : Outer L2) (L : IfaceWholeLawsR L2 rd room cap preB)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS)
    (F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)) : Prop :=
  ∀ (b pb : ByteArray) (σ : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.St)
    (rs : List (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.Rec)
    (g0 : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).G)
    (σn : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.St)
    (gn : (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).G),
    (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init).P.front b pb = .ok (σ, rs) →
    (∀ r ∈ rs, F.LiveF σ g0 r) →
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init) F.Fl σ g0 rs σn gn →
    ConLecheX86.Hand.Own.Claim.AccOwnB preB b pb

variable {M : LMap} {O : Outer L2} {L : IfaceWholeLawsR L2 rd room cap preB}
  {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}

/-- **THE ACCEPT STEP OF THE SMALL MAP AT AN INIT, WITH THE OWN CLAIM.** -/
theorem acceptTAtAt_own_of (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)
    (hW : M.arenaWords ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init)
    (F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init))
    (hK : FlushKeepFAt M O L init F) :
    AcceptTAtAtOwn M O L init F := by
  intro b pb σ rs g0 σn gn hfront hscr hlive hfold
  obtain ⟨r1, r, hpre, hparse, hprep, hpins⟩ := ownFrontM3RAt L2 hrd h1 h2 hinitS hfront
  refine acceptT_of_links_own
    (I := ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)
    (V := viewsM3RAt L2 rd room cap preB init) (Lv := F.LiveF) (Fl := F.Fl)
    (σt := ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ)
    (linksM3RAt L2 hrd h1 h2 hinitS hinit) F.liveF_step (flushKeep_at hK)
    hfront ⟨r1, r, hpre, hparse, hprep⟩ hpins ?_ hfold
  intro hI _
  obtain ⟨hIt, henv, hdec⟩ := ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_keep hW hscr hI
  exact ⟨hIt, henv, fun x hx => ⟨hlive x hx, (F.liveF_live _ g0 x (hlive x hx)).1, hdec x⟩⟩

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- **THE ACCEPT STEP AT THE IDENTITY TIER, AT AN INIT, WITH THE OWN CLAIM.** -/
theorem acceptTAtIdAt_own_of (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap)
    (h2 : cap ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init)
    (F : ConLecheX86.Prove.F9.Flush.FlushI
      (ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init))
    (hK : FlushKeepFAt M O L init F) :
    AcceptTAtIdAtOwn M O L init F := by
  intro b pb σ rs g0 σn gn hfront hlive hfold
  obtain ⟨r1, r, hpre, hparse, hprep, hpins⟩ := ownFrontM3RAt L2 hrd h1 h2 hinitS hfront
  refine acceptT_of_links_own
    (I := ConLecheX86.F2.Prove.F9.IfaceWholeAt.ifaceWholeAtR M O L init)
    (V := viewsM3RAt L2 rd room cap preB init) (Lv := F.LiveF) (Fl := F.Fl)
    (linksM3RAt L2 hrd h1 h2 hinitS hinit) F.liveF_step (flushKeep_at hK)
    hfront ⟨r1, r, hpre, hparse, hprep⟩ hpins ?_ hfold
  intro hI hrs
  exact ⟨hI, rfl, fun x hx => ⟨hlive x hx, hrs x hx, rfl⟩⟩

end

end ConLecheX86.Hand.Own.OwnF2
