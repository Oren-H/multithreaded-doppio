import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAt
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.M4a.ModelAt

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Flush.Tiers (scrBase)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
  {cap : Nat} {preB : ByteArray} {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}

theorem pureW_retopAt {F11 Front : Outer L2} {M : LMap} {Ln : Nat} (hPR : PureRetopAt M L2 rd room cap preB ini)
    {S B : BitVec 64} {σ : St L2} {g : DG (theOuterCM F11 Front M Ln)} {wt ws' : List (BitVec 32)} {t' : Nat}
    {ptF2 pl sb sm : BitVec 64}
    (hR : RetopHypAt M L2 rd room cap preB ini σ g.w wt)
    (hW : F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Ln) M S B σ g)
    (hend : M.arena + 4 * M.arenaWords ≤ M.endB) (hws : ws' = g.w.img.us ++ wt) (ht : t' = scrBase g.w.img.top) :
    F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Ln) M S B (retopSt M.arenaWords σ)
      (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm) := by
  have ew : (movedGV F11 Front M Ln g ws' t' ptF2 pl sb sm).w = movedImg M g.w wt := by
    rw [movedGV_w, movedImg_eq, hws, ht]
  have ehs : (movedImg M g.w wt).hs = g.w.hs := by rw [movedImg_eq]
  unfold F2.Prove.F9.IfaceWholeM.PureW
  rw [ew, movedGV_phi, ehs]
  obtain ⟨ha1, ha2, ha3⟩ := hPR.1 S B σ g.w wt hR hW.2.1 hend
  obtain ⟨hc1, hc2⟩ := hPR.2.2.1 σ g.w wt hR
  exact ⟨⟨ha1, ha2, hPR.2.1 σ g.w wt hR, hc1, hc2, hPR.2.2.2 σ g.w wt hR⟩, ha3, hW.2.2.1, hW.2.2.2.1,
    ConLecheX86.Prove.Store.TabsZeroOK2.of_tabs hR.zero rfl rfl rfl⟩

end

end ConLecheX86.F2.Prove.F9.ClCheckCap
