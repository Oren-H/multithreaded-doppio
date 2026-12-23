import ConLecheX86.FlushCone.Cap16.PromoArgsCM
import ConLecheX86.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.FlushCone.Prove.Cap16.PartRehashLawsCM
import ConLecheX86.FlushCone.Cap16.PartEnvFacts
import ConLecheX86.FlushCone.Cap16.PartFireLive
import ConLecheX86.FlushCone.Cap16.PartEnvGate

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvRep EnvImg kindOf u32At)
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.FlushInst (TiledW capViewCM theFlushCM)
open ConLecheX86.Prove.Cap16 (RehashView)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)
open ConLecheX86.Prove.Cap16.Part119 (PromoData M2Pure ghost PV vimg)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Link.Kept (TiledTo.restrict_packed)
open ConLecheX86.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.Prove.Cap16.RehashLawsCM (rvCM)
open ConLecheX86.Prove.Cap16 (PromoTopCell)

namespace ConLecheX86.Prove.Cap16.PromoArgsInst

open ConLecheX86.Prove.Cap16

/-! ## The open entry facts -/

theorem low_of_node {st : Store} {P sb : Nat}
    (hz : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none) {h : Handle}
    (hn : (st.node? h).isSome) (hsb : h < sb) : h < P := by
  refine Nat.lt_of_not_le fun hP => ?_
  have h0 : st.node? h = none := by
    show st.nodes[h]?.map _ = none
    rw [hz h hP hsb]; rfl
  rw [h0] at hn
  simp at hn

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

/-! ## What `Inv` gives -/

/-! ## The arguments -/

end

end ConLecheX86.Prove.Cap16.PromoArgsInst
