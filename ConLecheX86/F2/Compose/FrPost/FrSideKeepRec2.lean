import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.FrPost.FrSideTJEAt

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost RdOK)
open ConLecheX86.Check (CallArgs Code SliceOk)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc RO3 zbytes)
open ConLecheX86.F2.Prove.F9.ClCheckJoin (FrSideTJE FrSideJ)
open ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5 (xgJ5 xgJ5_ok xgJ5_vi)

namespace ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2

/-- A frame `K` beside the frame of a post goes into the post's `anyHeap`. -/
theorem frame_keep {P F K X : SepProp} (h : P ∗ F ⊢ X ∗ anyHeap) : P ∗ (F ∗ K) ⊢ X ∗ anyHeap := by
  rw [← sepConj_assoc]
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- **A side with `K a` added to its frame**: `fr_pre` is `hpre` (the pre with `S`'s frame and `K a`), the posts
are `S`'s with `K a` in their `anyHeap`; everything else is `S`'s. -/
def withKeep [XHost] {code ro : Program} {M : CallArgs → TopModel} {E : ∀ a, (M a).I.G → Prop} {k0 k1 : Nat}
    {TI : CallArgs → SepProp} (S : FrSideTJE code ro M E k0 k1 TI) (K : CallArgs → SepProp)
    (hpre : ∀ a (e : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.work a.wlen →
      ConLecheX86.Hand.Own.PinCells.PinsAt a →
      ((Wof a + 1216#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) ∗
        ((Wof a + 2144#64) ↦₆₄ ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        ConLecheX86.F2.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093016 ∗ ConLecheX86.F2.Prove.F9.ClCheck.ELM.Hole a ∗ RO3 code ro k0 k1 a ⊢
        S.side.frC.pre (S.side.frx a) e ∗ (S.side.FrF a ∗ K a)) :
    FrSideTJE code ro M E k0 k1 TI where
  side :=
    { FA := S.side.FA
      frC := S.side.frC
      fr := S.side.fr
      frx := S.side.frx
      FrF := fun a => S.side.FrF a ∗ K a
      fr_pre := hpre
      fr_args := S.side.fr_args
      fr_acc := S.side.fr_acc
      fr_ends := S.side.fr_ends
      fr_post := fun a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA =>
        frame_keep (S.side.fr_post a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA) }
  fr_postT := fun a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA =>
    frame_keep (S.fr_postT a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hr hPA)

/-- **The host of a checked call, its witnesses with the host eliminated**: `HostOf.out` with `h` the
instance's own host. -/
theorem hostWit [inst : XHost] [hh : HostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata] :
    ∃ w : Nat × Nat × CallArgs × MachineData × (Nat → Prop), Code ConLecheX86.Text.Version37.rodata w.2.1 ∧
      inst = (ConLecheX86.Engine.xhostOf ConLecheX86.Text.Version37.code ConLecheX86.Text.Version37.rodata w.1 w.2.1 w.2.2.1
        w.2.2.2.1).narrow w.2.2.2.2 := by
  obtain ⟨h, k0, k1, a, t, _hc, hr, Q, e⟩ := hh.out
  subst e
  exact ⟨(k0, k1, a, t, Q), hr, rfl⟩

end ConLecheX86.F2.Compose.FrPost.FrSideKeepRec2
