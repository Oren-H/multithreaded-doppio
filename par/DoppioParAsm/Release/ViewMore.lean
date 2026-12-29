import DoppioParAsm.PartsMore
import ConLecheX86.F2.Again.NarrowStart
import ConLecheX86.F2.Again.Twice

/-!
# The release's view of the memory, beside more code

The release's records of the layout (`Outer`, `DG`) take the host as a parameter, though none of their fields depends on it. So the
view of a call in a host with more code is not the view in the release's host by definition. It is the same assertion: a ghost of one
host is a ghost of the other, field by field (`ghost`).
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Compose.PinsM
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Prove.F9.ClCheck
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow
open ConLecheX86.Prove.F9.Top (FrontGhost)

namespace Doppio.Par.Release

/-- The layout ghost of one host, as one of another. -/
noncomputable def layoutTo (X1 X2 : XHost) (a : CallArgs) (g : (@MMi X1 a).I.G) : (@MMi X2 a).I.G :=
  @ConLecheX86.F2.Prove.F9.IfaceWhole.DG.mk X2 _ (@OutAt X2 a)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.w X1 _ (@OutAt X1 a) g)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.lim X1 _ (@OutAt X1 a) g)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.phi X1 _ (@OutAt X1 a) g)
    (@ConLecheX86.F2.Prove.F9.IfaceWhole.DG.o X1 _ (@OutAt X1 a) g)

/-- The front's ghost of one host, as one of another. -/
noncomputable def ghost (X1 X2 : XHost) (a : CallArgs) (q : FrontGhost (@MMi X1 a).I) : FrontGhost (@MMi X2 a).I :=
  ⟨q.σ0, layoutTo X1 X2 a q.g0, q.rs, q.d, q.ob, q.os⟩

variable (h : XHost) (E : Std.Rco Int64 → Prop) (a : CallArgs)

theorem ghost_back (q : FrontGhost (@MMi h a).I) : ghost (moreCode h E) h a (ghost h (moreCode h E) a q) = q := rfl

/-- The junction's fact about the ghost holds in one host where it holds in the other. -/
theorem fact_to {X1 X2 : XHost} (hx : ∀ g, @ERec2 X1 a g → @ERec2 X2 a (layoutTo X1 X2 a g)) (q : FrontGhost (@MMi X1 a).I) (hq : @ERec2Q X1 a q) :
    @ERec2Q X2 a (ghost X1 X2 a q) := by
  obtain ⟨h1, h2, ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, e⟩, h3⟩, h4⟩ := hq
  exact ⟨hx _ h1, h2, ⟨⟨st, img, tv, lsp, lw, hs, wi, cg, congrArg (layoutTo X1 X2 a) e⟩, h3⟩, h4⟩

theorem fact_more : (fun q => @ERec2Q (moreCode h E) a (ghost h (moreCode h E) a q)) = @ERec2Q h a := by
  funext q
  exact propext ⟨fun hq => fact_to a (X1 := moreCode h E) (X2 := h) (fun _ h => h) _ hq, fact_to a (X1 := h) (X2 := moreCode h E) (fun _ h => h) q⟩

set_option maxRecDepth 8192 in
theorem view_at (EQ : FrontGhost (@MMi (moreCode h E) a).I → Prop) (q : FrontGhost (@MMi (moreCode h E) a).I) :
    @ViewAt (moreCode h E) a EQ q = @ViewAt h a (fun q => EQ (ghost h (moreCode h E) a q)) (ghost (moreCode h E) h a q) := by
  unfold ViewAt FrontAtQ
  rfl

/-- **The view that `cl_parse` leaves is the same assertion in both hosts.** -/
theorem view_more : (∃∗ q, @ViewAt (moreCode h E) a (@ERec2Q (moreCode h E) a) q) = ∃∗ q, @ViewAt h a (@ERec2Q h a) q := by
  ext g
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨ghost (moreCode h E) h a q, ?_⟩
    dsimp only at hq ⊢
    rw [view_at, fact_more] at hq
    exact hq
  · rintro ⟨q, hq⟩
    have k := view_at h E a (@ERec2Q (moreCode h E) a) (ghost h (moreCode h E) a q)
    rw [fact_more, ghost_back] at k
    refine ⟨ghost h (moreCode h E) a q, ?_⟩
    dsimp only at hq ⊢
    rw [k]
    exact hq

/-- The view as a fold asks for it, at a ghost. -/
noncomputable def startBody [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) : SepProp :=
  ⌜ConLecheX86.Prove.F9.ClCheckCap.frontPure (MMi a).I a.b a.pb (Wof a) (ELM.B a) (ELM.lo a) q ∧ ERec2 a q.g0⌝ ∗
    ((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) (ELM.B a) q.d q.σ0 q.g0 ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗
      memRegion (ELM.lo a) ((ELM.top a - 8#64).toNat - (ELM.lo a).toNat))

theorem start_body [XHost] : StartAt a = (∃∗ q, startBody a q) ∗ ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M (Wof a) (ELM.B a) := rfl

set_option maxRecDepth 8192 in
theorem body_at (q : FrontGhost (@MMi (moreCode h E) a).I) : @startBody (moreCode h E) a q = @startBody h a (ghost (moreCode h E) h a q) := by
  unfold startBody
  rfl

/-- **And so is the view as a fold asks for it.** -/
theorem start_more : @StartAt (moreCode h E) a = @StartAt h a := by
  rw [@start_body a (moreCode h E), @start_body a h]
  congr 1
  ext g
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨ghost (moreCode h E) h a q, ?_⟩
    dsimp only at hq ⊢
    rw [body_at] at hq
    exact hq
  · rintro ⟨q, hq⟩
    have k := body_at h E a (ghost h (moreCode h E) a q)
    rw [ghost_back] at k
    refine ⟨ghost h (moreCode h E) a q, ?_⟩
    dsimp only at hq ⊢
    rw [k]
    exact hq

/-- **Parts that read as the text's still do beside more code.** -/
theorem reads_more {S : ConLecheX86.F2.Flush.Tiers.SecondRun} {code ro : Program} {k0 k1 : Nat} {P : @PartsF2 S h code ro k0 k1} (H : @Reads h S code ro k0 k1 P a) :
    @Reads (moreCode h E) S code ro k0 k1 (partsMore h E P) a :=
  @Reads.mk (moreCode h E) S code ro k0 k1 (partsMore h E P) a H.top H.B H.el (H.view.trans (view_more h E a).symm) (H.start.trans (start_more h E a).symm)

end Doppio.Par.Release

#print axioms Doppio.Par.Release.view_more
#print axioms Doppio.Par.Release.start_more
#print axioms Doppio.Par.Release.reads_more
