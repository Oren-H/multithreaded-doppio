import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.CtxK

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Compose.F7Edges08M

open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Compose (Views)

/-- **`ctx_open` at a larger need**: a caller that leaves more stack may call it. -/
theorem ctxOpenC_need [XHost] {V : KView} {nd nd' : Nat} (hnd : nd ≤ nd') {entry : Int64} (h : (ctxOpenC V nd).Meets 0 entry) :
    (ctxOpenC V nd').Meets 0 entry := by
  refine h.refine ?_
  intro y t _ _ hargs hacc _
  refine ⟨y, emp, ?_, ?_, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · obtain ⟨⟨⟨h14, h15, hr, hrep, hφ, hφ2, hlim, hlo⟩, hxi⟩, hxf⟩ := hargs
    refine ⟨⟨⟨h14, h15, hr, hrep, hφ, hφ2, hlim, ?_⟩, hxi⟩, hxf⟩
    dsimp only at hlo ⊢
    omega
  · intro s
    rw [sepConj_emp]; exact entails_refl _

end ConLecheX86.F2.Compose.F7Edges08M
