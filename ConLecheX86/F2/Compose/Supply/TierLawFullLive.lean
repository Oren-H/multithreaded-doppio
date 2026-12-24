import ConLecheX86.F2.Compose.Supply.CapTiersFam
import ConLecheX86.F2.Prove.F9.FlushInstCapM
import ConLecheX86.Prove.F9.TierLawFullBnd

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG Outer RecLiveW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Compose.OuterCap (smallBit_full)

namespace ConLecheX86.F2.Prove.F9.ClCheckJoin

section

variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (Ln : Nat)

def QFull (M : LMap) (σ : St L2) (g : DG (theOuterCM F11 Front M Ln)) : Prop :=
  ConLecheX86.F2.Model.Layout.C_ARENA_WORDS ≤
      (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln).pt g.o ∧
    σ.rs.store.WF

theorem vw_QFull (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front M Ln))
    (hLn : ConLecheX86.F2.Model.Layout.W_END ≤ Ln) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front M Ln) M S B σ g ⊢
      ⌜QFull F11 Front Ln M σ g⌝ ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front M Ln) M S B σ g := by
  intro hh h
  rw [pure_sepConj]
  refine ⟨⟨?_, ?_⟩, h⟩
  · have hc := vw_capPureM F11 Front M Ln M S B σ g hh h
    rw [pure_sepConj] at hc
    have hsm : g.o.2.small = 0#64 := hc.1.2.1.trans (smallBit_full hLn)
    have hpt : g.o.2.promoTop = BitVec.ofNat 64 ConLecheX86.Model.Layout.C_ARENA_WORDS := hc.1.2.2.2 hsm
    show ConLecheX86.F2.Model.Layout.C_ARENA_WORDS ≤ g.o.2.promoTop.toNat
    rw [hpt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : ConLecheX86.Model.Layout.C_ARENA_WORDS < 2 ^ 64)]
    exact Nat.le_of_eq rfl
  · have e : ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (theOuterCM F11 Front M Ln) M S B σ g =
        (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Ln) M S B σ g⌝ ∗
          (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
            ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
              (theOuterCM F11 Front M Ln).cells S B σ g.o)) := by
      rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
      simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW]
      ac_rfl
    have hp := h
    rw [e, pure_sepConj] at hp
    exact hp.1.1.1.wf

theorem liveFW_of_QFull (M : LMap) (σ : St L2) (g : DG (theOuterCM F11 Front M Ln))
    {r : ConLecheX86.Model.DeclH} (hl : ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW (theOuterCM F11 Front M Ln) σ g r) (hq : QFull F11 Front Ln M σ g) :
    ConLecheX86.F2.Prove.F9.FlushInst.LiveFW
      (ConLecheX86.F2.Prove.F9.FlushInst.capViewCM F11 Front M Ln) σ g r := by
  refine ⟨hl, fun x hx => ?_⟩
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hl.1
  have h3 : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 2 ^ 32 := rfl
  have hc := Nat.lt_of_lt_of_le (ConLecheX86.Prove.F9.ClCheckCap.decl_lt_cap hq.2 hD x hx) hq.2.cap_le
  rw [← h3] at hc
  exact Nat.lt_of_lt_of_le hc hq.1

end

end ConLecheX86.F2.Prove.F9.ClCheckJoin
