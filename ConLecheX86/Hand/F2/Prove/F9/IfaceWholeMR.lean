import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open X86WP X86WP.Heap SepProp

open X86WP (XHost)

open ConLecheX86.Model

open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2)

open ConLecheX86.F2.Prove.View (WholeImg wT)

open ConLecheX86.Prove.F0.LayoutMap

open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG topW RecLiveW GrowsW LoOKW lo_growsW IfaceWholeLawsR)

open ConLecheX86.Prove.F9.IfaceWhole (fuelTop_lt)

open ConLecheX86.Prove.F9.IfaceWhole (EnvCellsR sat_pure_ofW)

open ConLecheX86.Prove.F1.Decl (RecAt declTag)

namespace ConLecheX86.F2.Prove.F9.IfaceWholeM

open_if_ns ConLecheX86.Prove.F9.IfaceWholeM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- R copy of `ifaceWhole` (the marking resolve step). -/
noncomputable def ifaceWholeR [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface where
  P := ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB
  G := DG O
  V := VW O M
  top := topW O
  VR := VRW O M
  v_top _ _ _ _ := rfl
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap
  Live := ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW O
  Grows := GrowsW O
  live_kind σ _ σ' _ r hl hg := (L.live_kind σ σ' r (ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec O hl) hg.1).withStretch O (ConLecheX86.F2.Prove.F9.IfaceWhole.StretchW.grows O hg hl.2.2.2)
  Own σ r := ConLecheX86.F2.Prove.F1.Masks.OwnRec σ.core.store r
  own_grows _ _ _ _ _ hl ho hg := ho.grows hl.1 hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r (ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec O hl) hg.1 hk hb
  cur σ := σ.cur
  CurOK := ConLecheX86.F2.Prove.F9.IfaceWhole.CurW O
  cur_lt _ _ h := h.1
  cur_grows _ _ _ _ h hg he := ConLecheX86.F2.Prove.F9.IfaceWhole.CurW.grows O h hg he
  cur_gate _ _ _ h := ConLecheX86.Model.Arms.pinC_cur h
  LoOK := LoOKW O
  lo_grows := lo_growsW O
  Inv := InvW O M
  inv_of := inv_ofW O M

end ConLecheX86.F2.Prove.F9.IfaceWholeM
