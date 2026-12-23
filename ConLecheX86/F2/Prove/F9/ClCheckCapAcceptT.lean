import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F9.FoldFLink
import ConLecheX86.Prove.F9.RetopLink
import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.M5.RenumReader
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.F9.ClCheckCapAcceptT
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.F2.M4a.FrontLinks
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R
import ConLecheX86.Hand.F2.Prove.F9.RetopLinkR
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Decl.Cap16Fold (ViewKeep LvStep FlushKeep acceptT_of_links)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

/-- The working model's boundary invariant at a whole-view state (`theViews`' `Inv`). -/
abbrev InvW {L2 : Lim2} (σ : St L2) : Prop := ∃ P, BInv (knotCoreF2 L2 (knotBodiesF2 L2)) KOKL σ P

/-- The environment a whole-view state's table decodes to (`theViews`' `envOf`). -/
abbrev envW {L2 : Lim2} (σ : St L2) : Env := (σ.env.decode σ.core.store).getD Env.empty

/-- **The semantic part of the flush relation**: from the
boundary invariant, the state after has the boundary invariant, the same environment decode and the same pins. -/
def FlSemW {L2 : Lim2} (σ σ' : St L2) : Prop := InvW σ → InvW σ' ∧ envW σ' = envW σ ∧ σ'.pins = σ.pins

section
variable [XHost] (M : LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **THE KEEP-LAW of a flush interface `F`** at the per-map model: from the boundary invariant, a flush step
keeps the boundary invariant, the environment decode, the pins, and the decode of every record live in the
persistent tier. -/
def FlushKeepF (F : ConLecheX86.Prove.F9.Flush.FlushI (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)) :
    Prop :=
  ∀ (σ : St L2) (g : F2.Prove.F9.IfaceWhole.DG O) (σ' : St L2) (g' : F2.Prove.F9.IfaceWhole.DG O),
    InvW σ → F.Fl σ g σ' g' →
      InvW σ' ∧ envW σ' = envW σ ∧ σ'.pins = σ.pins ∧
        ∀ y, F.LiveF σ g y → (σ'.core.store.decD y).getD dummyDecl = (σ.core.store.decD y).getD dummyDecl

variable {M O L}

theorem retopSt_keep (hW : M.arenaWords ≤ 2 ^ 32) {σ : St L2}
    (hscr : ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top ≤ M.arenaWords) (hI : InvW σ) :
    InvW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) ∧
      envW (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) = envW σ ∧
      ∀ x, ((ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ).core.store.decD x).getD dummyDecl =
        (σ.core.store.decD x).getD dummyDecl := by
  obtain ⟨P, hB⟩ := hI
  have hwf : σ.core.store.WF := hB.kok.wf
  have ht : σ.core.store.top ≤ ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top := Nat.le_add_right _ _
  have hB' : BInv (knotCoreF2 L2 (knotBodiesF2 L2)) KOKL
      (ConLecheX86.F2.Link.Kept.retopDS (ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top) M.arenaWords σ) P :=
    ConLecheX86.F2.Link.Kept.BInv.retop hB ht hscr hW
  refine ⟨⟨P, hB'⟩, ?_, fun x => ?_⟩
  · show (σ.env.decode (σ.core.store.restrict (fun h => decide (h < σ.core.store.top))
        (ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top) M.arenaWords)).getD Env.empty = _
    have hd' : σ.env.decode (σ.core.store.restrict (fun h => decide (h < σ.core.store.top))
        (ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top) M.arenaWords) = some P := hB'.dec
    have hd : σ.env.decode σ.core.store = some P := hB.dec
    show _ = (σ.env.decode σ.core.store).getD Env.empty
    rw [hd', hd]
  · show ((σ.core.store.restrict (fun h => decide (h < σ.core.store.top))
        (ConLecheX86.F2.Flush.Tiers.scrBase σ.core.store.top) M.arenaWords).decD x).getD dummyDecl = _
    rw [ConLecheX86.Link.Kept.retop_decD hwf]

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
