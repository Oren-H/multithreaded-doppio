import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.FlushInstWF
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Flush.Below.HkU5
import ConLecheX86.F2.Prove.F11.BelowKeep.NatPins.Tier
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.DeclStepNamesRF2
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Prove.F9.FlushInst

theorem gateQuotOK_U5 (L2 : Lim2) : ConLecheX86.Prove.Cap16.Names.GateQuotOK
    (theColdF2 (knotCoreF2 L2 (knotBodiesF2 L2)) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2)))) :=
  ConLecheX86.Prove.Cap16.Names.gateQuotOK_theColdF2 rfl fun pins pst p inl V s s' hwf h =>
    ((ConLecheX86.Prove.F11.BelowKeep.NatPinsX.cext_strCertPinHF2
      (ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX.coreExt_knotCore_m3
        (ConLecheX86.F2.Compose.BelowTop.DeclStep.hk_U5 L2)) pins pst inl V s s' p h)
      (ConLecheX86.Prove.F11.BelowKeep.StOK.of_WF hwf)).2.1

theorem declStep_names_bodies {L2 : Lim2} {mkB : EnvV → Bodies} {rd : ConLecheX86.Model.Parse.LineReader}
    {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
    {r : DeclH} {s s' : ConLecheX86.Model.DS (knotCoreF2 L2 mkB)}
    (hG : ConLecheX86.Prove.Cap16.Names.GateQuotOK (theColdF2 (knotCoreF2 L2 mkB) (thePinArmsF2 (knotCoreF2 L2 mkB))))
    (hwf : s.core.store.WF2)
    (h : declStep (theModelRF2 L2 mkB (thePinArmsF2 (knotCoreF2 L2 mkB)) rd room cap preB Prep.prepH) r s =
      .ok ((), s')) :
    ∀ (k : Nat) (c : CInfoH), s'.env.consts[k]? = some c → s.env.consts[k]? = some c ∨ c.cv.name ∈ r.names :=
  ConLecheX86.Prove.Cap16.Names.declStep_theParts_namesRF2
    (ConLecheX86.Prove.Cap16.Names.quotNamesOK_theColdF2 _) hG (Store.WF2.toWF hwf) h

theorem declFacts2_names (L2 : Lim2) {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
    {cap : Nat} {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec}
    {s s' : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2}
    (hwf : s.rs.store.WF2)
    (h : declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s = .ok ((), s')) :
    ∀ (k : Nat) (c : CInfoH), s'.env.consts[k]? = some c → s.env.consts[k]? = some c ∨ c.cv.name ∈ r.names :=
  declStep_names_bodies (gateQuotOK_U5 L2) hwf h

/-- **`DeclFacts2` from its one open field**: `below_stOK` given, `names` by `declFacts2_names`. -/
theorem declFacts2_of_below {L2 : Lim2}
    (hb : ∀ {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
      {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec}
      {s s' : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2},
      ConLecheX86.Prove.F11.BelowKeep.StOK s.rs.store →
      declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s = .ok ((), s') →
      ConLecheX86.Prove.F11.BelowKeep.StOK s'.rs.store ∧
        (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
        s.rs.store.top ≤ s'.rs.store.top) :
    DeclFacts2 L2 :=
  ⟨hb, fun hwf h => declFacts2_names L2 hwf h⟩

end ConLecheX86.F2.Prove.F9.FlushInst
