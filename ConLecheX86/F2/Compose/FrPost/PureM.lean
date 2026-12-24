import ConLecheX86.F2.Compose.FrPost.Pure
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Prove.F1.Decl (DeclImg DeclsOK DeclAcc RecAt)
open ConLecheX86.Prove.F9.Decl (DeclShape RecsV AccD)
open ConLecheX86.Prove.F10.Prep (ofOrder)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full)

namespace ConLecheX86.F2.Compose.FrPost.PureM
open_if_ns ConLecheX86.Compose.FrPost.PureM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

open ConLecheX86.F2.Prove.F9.IfaceWhole

variable {L2 : ConLecheX86.Model.Lim2}
variable [XHost]

theorem front_pureM (M : LMap) (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (S B : BitVec 64) (σ : St L2)
    {g : DG O} (hlaid : ConLecheX86.Model.Store.Laid σ.rs.store g.w.img.us)
    {all : Array DeclH} {ord : List Nat} {d : DeclImg} {ob : BitVec 64}
    (hwf : σ.rs.store.WF) (hctx : σ.rs.store.ctx = [])
    (hdecls : DeclsOK all d) (hown : ConLecheX86.F2.Prove.F1.Masks.OwnW σ.rs.store d)
    (hbb : d.bb.toNat + 8 * d.bw.length < 2 ^ 64)
    (hdb : d.db.toNat + 8 * d.dw.length < 2 ^ 64)
    (hdecD : ∀ r ∈ all.toList, (σ.rs.store.decD r).isSome)
    (hord : ∀ c ∈ ord, c < all.size)
    (hord32 : ∀ c ∈ ord, c < 2 ^ 32)
    (hlen32 : ord.length < 2 ^ 32)
    (hacc : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B) (hdacc : DeclAcc S d)
    (hob : RdOK ob (4 * ord.length)) :
    DeclShape d ∧ (ord.map (BitVec.ofNat 32)).length < 2 ^ 32 ∧
      RecsV (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) d (ord.map (BitVec.ofNat 32))
          (ofOrder all ord).toList σ ∧
      (∀ r ∈ (ofOrder all ord).toList,
        (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L).Live σ g r) ∧
      AccD (F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L) S B d ∧
      RdOK ob (4 * (ord.map (BitVec.ofNat 32)).length) := by
  have hlen : (ofOrder all ord).toList.length = ord.length := ConLecheX86.Compose.FrPost.ofOrder_length hord
  refine ⟨ConLecheX86.Compose.FrPost.declShape_of_declsOK hdecls hbb hdb, by simpa using hlen32,
    ⟨by rw [List.length_map]; exact hlen, fun i hi _ => ?_, fun i hi hk hb => hown.rec hk ?_ hb⟩,
    fun r hr => (fun h : RecLiveW σ r => h.withStretch O (stretchW_all O h.2.1 hlaid)) (recLiveW_of_decD hwf hctx (hdecD r (ConLecheX86.Compose.FrPost.mem_ofOrder hord hr))), ⟨hacc, hdacc.rd⟩,
    by simpa using hob⟩
  all_goals
  have hi' : i < ord.length := by rw [← hlen]; exact hi
  have hc : ord.getD i 0 < all.size := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ord[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some c => exact hord c (List.mem_of_getElem? h)
  have h32 : ord.getD i 0 < 2 ^ 32 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : ord[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some c => exact hord32 c (List.mem_of_getElem? h)
  have hget : (ord.map (BitVec.ofNat 32)).getD i 0#32 = BitVec.ofNat 32 (ord.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : ord[i]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some c => simp
  have htoNat : ((ord.map (BitVec.ofNat 32)).getD i 0#32).toNat = ord.getD i 0 := by
    rw [hget]; simpa using Nat.mod_eq_of_lt h32
  have key : ∀ r : DeclH, (ofOrder all ord).toList[i]? = some r →
      RecAt d.dw d.bw d.top (ord.getD i 0) r := by
    intro r hr
    have h1 := ConLecheX86.Compose.FrPost.ofOrder_getElem? hord hi'
    rw [hr, Array.getElem?_eq_getElem hc] at h1
    exact Option.some.inj h1 ▸ hdecls.recs (ord.getD i 0) hc
  show RecAt d.dw d.bw d.top ((ord.map (BitVec.ofNat 32)).getD i 0#32).toNat _
  rw [htoNat]
  exact key _ (List.getElem?_eq_getElem hi)

end ConLecheX86.F2.Compose.FrPost.PureM
