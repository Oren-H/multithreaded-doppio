import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.F2.Prove.F9.Sg.DeclGateLaws
import ConLecheX86.Hand.F2.Compose.Values.ArmsGeoR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer DG St topW GrowsW IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F9.Arms (ArmsIR)
open ConLecheX86.F2.Prove.F9.Sg (TopKeep)

namespace ConLecheX86.F2.Compose.Values.SgTopKeep

variable [XHost]

/-- **A grown layout of a state with the same environment table has the same ENV_TOP word.** -/
theorem topW_keep {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64)
    {σ σ' : St L2} {g g' : DG O} (hg : GrowsW O σ g σ' g') (he : σ'.env = σ.env)
    (hI : ConLecheX86.F2.Prove.F9.IfaceWholeM.InvW O M σ g)
    (hI' : ConLecheX86.F2.Prove.F9.IfaceWholeM.InvW O M σ' g') : topW O S B g' = topW O S B g := by
  have h1 : g.w.env.off.length = σ.env.consts.size := hI.1.2.2.1.rep.off_len
  have h2 : g'.w.env.off.length = σ'.env.consts.size := hI'.1.2.2.1.rep.off_len
  have hgeo := hg.2.2.2.2.1
  have hnew := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold ConLecheX86.F2.Prove.F9.IfaceWhole.NewAtW at hnew
  rw [List.getElem?_eq_none (by rw [h2, he, h1]; exact Nat.le_refl _), Option.getD_none] at hnew
  unfold topW
  rw [hgeo.1, hnew]

/-- **`TopKeep` at the whole view over the map**, for any outer areas. -/
theorem topKeep_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
    {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) :
    TopKeep (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) :=
  fun S B _ _ _ _ hg he hI hI' => topW_keep O M S B hg he hI hI'

end ConLecheX86.F2.Compose.Values.SgTopKeep
