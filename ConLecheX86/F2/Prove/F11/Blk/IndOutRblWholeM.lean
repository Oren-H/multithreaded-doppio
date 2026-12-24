import ConLecheX86.F2.Prove.F11.Blk.IndOutRblWhole
import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F11.Blk

variable [XHost]

theorem rbl_wholeM (M : LMap) {L2 : Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    {T : ConLecheX86.F2.Prove.F11.TierI} {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
    (br : ArmBridgeR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) T EL)
    (x : ConLecheX86.Prove.F9.Decl.KArgs (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface)
    (b : List CInfoH) (nP : Nat) (hr : x.r = .indDecl b nP)
    (hl : (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Live x.σ x.g x.r)
    (hinv : (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Inv x.σ x.g) :
    RbLive (br.toR x.σ.core).store
      ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP, br.toR x.σ.core⟩ := by
  rw [← br.store_toR]
  have hd : (x.σ.core.store.decD x.r).isSome := hl.1
  rw [hr] at hd
  have hwf : x.σ.core.store.WF := hinv.1.1.wf
  exact rbLive_of_decD hwf _ hd

end ConLecheX86.F2.Prove.F11.Blk

namespace ConLecheX86.F2.Prove.F11.Blk.RblWholeMCallee

abbrev FieldType : Prop :=
  ∀ [XHost] (M : LMap) {L2 : Lim2} (O : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2)
    {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)
    {T : ConLecheX86.F2.Prove.F11.TierI} {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
    (br : ConLecheX86.F2.Prove.F11.Blk.ArmBridgeR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) T EL)
    (x : ConLecheX86.Prove.F9.Decl.KArgs (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface)
    (b : List CInfoH) (nP : Nat), x.r = .indDecl b nP →
    (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Live x.σ x.g x.r →
    (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).toIface.Inv x.σ x.g →
    ConLecheX86.F2.Prove.F11.Blk.RbLive (br.toR x.σ.core).store
      ⟨x.S, ⟨x.d.bb, x.d.bw, x.d.top⟩, (x.d.dw.getD (4 * x.k + 3) 0#64).toNat, b, nP, br.toR x.σ.core⟩

/-- **The field is paid** by `rbl_wholeM` (no hypothesis). -/
theorem rbl_wholeM_callee : FieldType :=
  fun M _ O _ _ _ _ L _ _ br x b nP hr hl hinv =>
    ConLecheX86.F2.Prove.F11.Blk.rbl_wholeM M O L br x b nP hr hl hinv

end ConLecheX86.F2.Prove.F11.Blk.RblWholeMCallee
