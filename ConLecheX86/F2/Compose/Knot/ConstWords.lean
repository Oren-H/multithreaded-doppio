import ConLecheX86.F2.Prove.F7.Infer.HeadCuts
import ConLecheX86.Hand.Compose.Bridge.T1Inline
import ConLecheX86.F2.Compose.LinkF8.Ct
import ConLecheX86.F2.Prove.F7.PartKnotWcM
import ConLecheX86.Hand.Lx.LiftCtyMX

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.View (WholeLaws)
open ConLecheX86.F2.Prove.F5c.Lift.Facts
open ConLecheX86.Prove.F5c.Lift.Facts (BvarOK.res entry_of_node)
open ConLecheX86.F2.Prove.F7.KnotWcM (WcM)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (ConstWords markX)

namespace ConLecheX86.F2.Compose.Knot

variable [XHost]

omit [XHost] in
/-- A constant's node is none of 12 bytes. -/
theorem const_big {st : Store} {hd nm us : Handle} (hv : st.viewE? hd = some (.const nm us)) : st.smallAt hd = false := by
  have hn : st.node? hd = some (.e (.const nm us)) := ConLecheX86.Link.node?_of_viewE hv
  rw [ConLecheX86.F2.Roots.t12_smallAt_of hn]; rfl

omit [XHost] in
/-- **The mark is the put `put3 0` at the value 1.** -/
theorem mark_put3 (us : List (BitVec 32)) (hd : Nat) : us.set (hd + 6) 1#32 = ConLecheX86.F2.Prove.Kept.CtPut.put3 0 us hd 1 := by
  rw [ConLecheX86.F2.Prove.Kept.CtPut.put3_def]

theorem constWords_whole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) :
    ConstWords (WcM M L) (fun fe e h => probeU fe e .infer h) where
  kept := by
    intro fe x σ hd nm us hrep hv
    obtain ⟨hok, htok, henvW, hh, hk⟩ := hrep
    replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe x.img x.kept σ := hk
    have hE : ConLecheX86.Prove.Kept.IsE σ.store hd := (ConLecheX86.Prove.Kept.IsE_def _ _).mpr ⟨_, ConLecheX86.Link.node?_of_viewE hv⟩
    have hg : ConLecheX86.Prove.Kept.dec32 (x.img.us.getD (hd + 4) 0#32).toNat = σ.getU false .infer hd :=
      ConLecheX86.F2.Roots.Prove.Kept.T12Rel.type_getU hk.1.krel.t12 hE (const_big hv)
    have hkt : keptTypeH false hd σ = .ok (σ.getU false .infer hd, σ) := rfl
    have hrun : probeU fe false .infer hd σ = .ok ((σ.getU false .infer hd).or
        (if !fe.ovl.isEmpty then σ.getL (Slot.infer.sid false) hd else none), σ) := by
      rw [ConLecheX86.Compose.Bridge.Kept.probeU_run]
      cases σ.getU false .infer hd <;> rfl
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have hs : σ.getU false .infer hd = some (x.img.us.getD (hd + 4) 0#32).toNat := by
        rw [← hg, ConLecheX86.Prove.Kept.dec32_def, ite_eq_right h0]
      exact ⟨by rw [hkt, hs], by show probeU fe false .infer hd σ = _; rw [hrun, hs]; rfl, hk.2.live.1 false .infer hd _ hs⟩
    · rw [hkt, ← hg, ConLecheX86.Prove.Kept.dec32_def, ite_eq_left h0]
  cty := by
    intro fe x σ hd nm us hrep hv
    obtain ⟨-, -, -, -, hk⟩ := hrep
    replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe x.img x.kept σ := hk
    have hC : ConLecheX86.Prove.View.IsConstN σ.store hd := ⟨nm, us, ConLecheX86.Link.node?_of_viewE hv⟩
    have hty := (ConLecheX86.F2.Compose.LinkF8.Ct.t89_iff.mp hk.1.t89).ty hd hC
    rw [hty, ConLecheX86.F2.Compose.LinkF8.Ct.ctyRead_fld, ConLecheX86.Prove.Kept.dec32_def]
    constructor
    · intro h0; rw [ite_eq_left h0]
    · intro hn
      by_cases h0 : (x.img.us.getD (hd + 6) 0#32).toNat = 0
      · exact h0
      · rw [ite_eq_right h0] at hn; cases hn
  mark := by
    intro fe x σ hd nm us hrep hv _
    obtain ⟨hok, htok, henvW, hh, hk⟩ := hrep
    replace hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe x.img x.kept σ := hk
    replace htok : storeT2.ok σ.store x.img x.tv := htok
    have hnode : σ.store.node? hd = some (.e (.const nm us)) := ConLecheX86.Link.node?_of_viewE hv
    obtain ⟨ek, hek, hekn⟩ := entry_of_node hnode
    have hws : WStep σ.store hd x.img.us (ConLecheX86.F2.Prove.Kept.CtPut.put3 0 x.img.us hd 1) :=
      WStep.put3 hok.wf2 hek (by rw [hekn]; rfl) (WStep.refl _ _ _) (by decide) 1
    have hr := ConLecheX86.F2.Compose.LinkF8.Ct.t89_iff.mpr ((ConLecheX86.F2.Compose.LinkF8.Ct.t89_iff.mp hk.1.t89).putTy (v := 1)
      ⟨nm, us, hnode⟩ (ConLecheX86.F2.Prove.F5c.Lift.Facts.k3_lt hok hnode) (by decide) (by decide) hok.wf2)
    have hx : σ.store.Ext { σ.store with res := σ.store.res } := Store.Ext.refl _
    have e : markX (WcM M L) x hd = { x with img := { x.img with us := ConLecheX86.F2.Prove.Kept.CtPut.put3 0 x.img.us hd 1 } } := by
      unfold markX; rw [mark_put3]
    rw [e]
    refine ⟨StoreImgOK2.put3 hok hnode (by decide) 1,
      ⟨BvarOK.res htok.1 σ.store.res, ConLecheX86.F2.Prove.F5c.Lift.Facts.GenOKx.res htok.2.1 σ.store.res, PayloadOK2.step htok.2.2 hnode hws σ.store.res⟩,
      ConLecheX86.F2.Prove.F5c.Lift.Facts.envOKW_put henvW hok.wf2 hws σ.store.res, hh, ?_⟩
    refine ⟨keptOKW_put (σ := σ) σ.store.res (σ.constTy.put hd 1) hk.1 hws hr rfl rfl rfl rfl hk.1.walkLen hk.1.stamps hok.wf2,
      ConLecheX86.F2.Prove.F5c.Lift.CvalM.keptMore_stepM M hk.2 (fun _ => rfl) hx rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl ?_ rfl ⟨rfl, rfl, rfl⟩ hk.2.res hok.wf⟩
    intro h w hw
    left
    rcases hw with ⟨hw, h1⟩ | hw
    · left
      change (σ.constTy.put hd 1).get? h = some w at hw
      rw [ConLecheX86.Prove.Kept.M.get?_put] at hw
      by_cases hh' : hd = h
      · rw [ite_eq_left hh'] at hw; exact absurd (Option.some.inj hw).symm h1
      · rw [ite_eq_right hh'] at hw; exact ⟨hw, h1⟩
    · exact .inr hw

end ConLecheX86.F2.Compose.Knot
