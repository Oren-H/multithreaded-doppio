import ConLecheX86.F2.Prove.F11.Blk.TailZExit2
import ConLecheX86.F2.Prove.F11.Blk.TailZModel2
import ConLecheX86.F2.Prove.F11.Blk.TailZStands2
import ConLecheX86.F2.Prove.F11.Blk.TailSmall2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo mSort mElim mRecs ipOf)

section ZRun

variable [XHost] (T : TierI) (nd : Nat)

/-- The low half of header word 2 after `halves lo hi` was stored there is `lo`. -/
theorem lo32_set2 (hdr : List (BitVec 64)) (lo hi : Nat) (h2 : 2 < hdr.length) (h : lo < 2 ^ 32) :
    (lo32 (hdr.set 2 (halves lo hi)) 2).toNat = lo := by
  have hgs : (hdr.set 2 (halves lo hi)).getD 2 0#64 = halves lo hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h2]; rfl
  simp only [lo32, hgs]
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The high half of header word 2 after `halves lo hi` was stored there is `hi`. -/
theorem hi32_set2 (hdr : List (BitVec 64)) (lo hi : Nat) (h2 : 2 < hdr.length) (h : hi < 2 ^ 32) :
    (hi32 (hdr.set 2 (halves lo hi)) 2).toNat = hi := by
  have hgs : (hdr.set 2 (halves lo hi)).getD 2 0#64 = halves lo hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h2]; rfl
  simp only [hi32, hgs]
  simp only [halves, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

theorem atRec0 {a : IArgs T RbA} {r0 : CValH × Nat × Nat × Bool × List RecRuleH}
    {P : (CValH × Nat × Nat × Bool × List RecRuleH) → Prop}
    (hr0 : (recs a)[0]? = some r0) (h : P r0) : ∀ r, (recs a)[0]? = some r → P r := by
  intro r hr
  have he : r0 = r := Option.some.inj (hr0.symm.trans hr)
  exact he ▸ h

end ZRun

section ZStandsSet

variable [XHost] (T : TierI) (nd : Nat)

/-- `zStands` at the header the exits write: `g.hdr.set 2 (halves e sv)`, for every handle `e`. -/
theorem zStandsSet {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    {sv lvls : Handle} {cw : List (BitVec 64)}
    {groups : List (List (CValH × Nat))} {recsL : List RecShape}
    (hsvlt : sv < 2 ^ 32)
    (hgroups : (@blockGroups RState T.I (names a) lvls a.a.nPd a.a.nT
      ((ctors a).map fun c => (c.1, c.2.2))) g.σ = .ok (groups, g.σ))
    (hrecsL : (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ))
    (X : CGArgs RState) (hXbw : X.bw = a.a.b.bw) (hXbb : X.bb = a.a.b.bb) (hXo : X.o = a.a.o)
    (hXblock : X.block = a.a.block) (hXk : X.k = a.a.nT)
    (hmw : g.mw = @cgMs RState T.I X) (hcw : cw = @cgCsWords RState T.I X)
    (hgr : groups = @cgGroups RState T.I X) (hnc : g.nc = @CGArgs.total RState T.I X)
    (hrt : g.rt.toNat = a.rt.toNat + 72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR
      + round8 (4 * a.a.nT) + round8 (4 * a.a.nC))
    (hsvl : Leaf.LiveL g.σ.store sv)
    (hplv : G4T.ParamLvlsAt g.σ.store (lps0 a) lvls) (hlvlw : (hi32 g.hdr 3).toNat = lvls) (large ip : Bool) :
    ∀ e : Handle,
      Stands T a g.σ.store (zShapeAt T a groups recsL e sv large ip g.ns)
        (hdrFin (g.hdr.set 2 (halves e sv)) (bitsOf large ip (presUpTo a.a.block a.a.nT)))
        g.mw cw g.rw g.rt := by
  have h2 : 2 < g.hdr.length := by rw [hfx.hdr.len]; omega
  have hhdr : ∀ e : Handle, HdrN a (g.hdr.set 2 (halves e sv)) g.nc := fun e =>
    hdrN_set_free T (j := 2) (halves e sv) hfx.hdr (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  intro e
  have hlvlw' : (hi32 (g.hdr.set 2 (halves e sv)) 3).toNat = lvls := by
    rw [hi32, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact hlvlw
  exact zStands T hfx (hhdr e) (hi32_set2 g.hdr e sv h2 hsvlt) hgroups hrecsL X hXbw hXbb hXo hXblock
    hXk hmw hcw hgr hnc hrt hsvl hplv hlvlw'

end ZStandsSet

end ConLecheX86.F2.Prove.F11.Blk.RbTail
