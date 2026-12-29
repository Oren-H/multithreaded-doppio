import DoppioParAsm.Gates
import ConLecheX86.F2.Compose.Supply.DeclStepOf
import ConLecheX86.F2.Compose.Supply.PayHstepB
import ConLecheX86.F2.Compose.Supply.PinListX
import ConLecheX86.F2.Compose.Supply.BelowAll
import ConLecheX86.F2.Compose.Supply.HpadsClosed
import ConLecheX86.Hand.F2.Compose.FrPost.TwinCarryR
import ConLecheX86.F2.Compose.Supply.TwinApply
import ConLecheX86.F2.Compose.Values.KeepsDeclClosedA
import ConLecheX86.F2.FlushCone.Cap16.FlushAllDF

/-!
# The loop of a worker, at the release's own view

`drvFold_beside` proves `rg_drv_fold` from the contracts of the release's routines. Here they are discharged, at a host whose release
part is the whole text of the release (`HostOf Version37.code`), and at the interface that the release's top theorem uses (`MMi`,
`LAt`). One thing is left as a hypothesis: `Given`, what the release's checker proper (`whnf`, `infer`, `defeq`, the inductive
types) has to meet. `Release/Knot.lean` takes that from the release too; it needs many more of the release's files.
-/

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt outerAt IM IMc)
open ConLecheX86.F2.Compose.Supply
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2At)
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Compose.Values
open ConLecheX86.F2.Compose.Values.SgGatesOf
open ConLecheX86.Prove.F9.ArmX (withTbl)

namespace Doppio.Par.Release

abbrev C : Program := ConLecheX86.Text.Version37.code
abbrev R : Program := ConLecheX86.Text.Version37.rodata

/-- What a declaration's check keeps, at every call (the release's `dfaAt` of `belowHyps2_all`). -/
theorem dfa [XHost] : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size) :=
  ConLecheX86.F2.Compose.ValueM.dfaAt BelowAll.belowHyps2_all

section
variable [h : XHost] [HostOf C R]

/-- **The routine of every kind of declaration**, at a call. -/
theorem armsX_at (g : ∀ a : CallArgs, RestIMc.Given (mapAtOf a) a.b.size) (a : CallArgs) :
    ConLecheX86.Prove.F9.Decl.Kind.ArmsX (IM a) 0 := by
  refine CalleesMapC16.armsX_IM_rest (ro := R) (fun V => KeepsDeclClosedA.keepsDecl_AW_closed_binder V)
    (fun a => SuppliedC16.supplied (ro := R) a) (fun a' => ?_) a
  exact RestPlacedC16.rest_IMc_placed0 (ro := R)
    (fun h_zero hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC =>
      RestIMc.rest_IMc InferBridgeAt.infer_bridge_top RestIMcDefeq.defeq_bridge_closedH h_zero
        (fun hk0 => F2C3.st_mk_lzero_c3 (ro := R) hk0) MkLZeroAt.mkLZero_bridge
        (RestIMcB.lvl_equiv_wTg_f2_closed (ro := R)) LvlEquivBridge.lvlEquiv_bridge_at_map NatOpAt.natOp_at_top
        (fun P n hD => ByteOpAt.byteOp_at_host (ro := R) P n hD)
        (fun P n hI hD => SgGatesAt.ofListCR_at (ro := R) P n hI hD) ReducePinAt.reducePin_at_binder
        hk hkG hkS hkS0 hkSA hkTG hkDTG hkDCG hkDTC hkDCC
        (fun hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10 =>
          DivModAtE.divMod_at_e (ro := R) hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10)
        (fun a => g a) a')

/-- **The loop of a worker beside the release's text**, at the release's interface of a call. The hypotheses: the places of the four
texts, and `g`, the contracts of the release's checker proper. -/
theorem rangeFold_at (E : Std.Rco Int64 → Prop) (g : ∀ a : CallArgs, RestIMc.Given (mapAtOf a) a.b.size) (a : CallArgs)
    {k1 k2 k3 k4 : Nat} (hk1 : @XInfixAt (moreCode h E) kindCode k1) (hk2 : @XInfixAt (moreCode h E) GateR.code k2)
    (hk3 : @XInfixAt (moreCode h E) StepR.code k3) (hk4 : @XInfixAt (moreCode h E) FoldR.codeR k4) :
    @Contract.Meets _ (moreCode h E) (@withTbl _ (moreCode h E)
      (@rangeFoldC (moreCode h E) (MMi a).I (recordM3R ((mapAtOf a).M.lim2 a.b.size)) (LAt dfa a))) 0
      (Kraken.Labels.label! "rg_drv_fold") := by
  have s := SuppliedC16.supplied (ro := R) a
  have hPl := SgGatesAt.loopPlaces_at (ro := R)
  have hG := SgGatesAt.gatePlaces_at (ro := R)
  have hCa := SgGatesAt.loopCallees_at (ro := R) (mapAtOf a) a.b.size (g a).hI (g a).hD
  have hE := SgGatesAt.gateTests_at (ro := R)
  obtain ⟨_, hStores⟩ := hG.declStores
  obtain ⟨_, hb⟩ := HostOf.placed (ro := R) Hbasis.f2_basis_names_ok_infix
  obtain ⟨_, hf⟩ := HostOf.placed (ro := R) f2_env_facts_ok_infix
  exact drvFold_beside E (mapAtOf a).M _ _ (mapAtOf a).Lw (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (dfa a)
    (BelowAll.belowHyps2_all a).hGb (F9PinsGeoMClosed.keep_viewsAt (mapAtOf a).M (mapAtOf a).is a.b.size)
    (ConLecheX86.F2.Prove.F9.FlushInst.outerWords_cap (mapAtOf a).M (mapAtOf a).Lw (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl))
    hk1 hk2 hk3 hk4 (armsX_at g a) s.install2 s.install3 s.install4
    (F9PinsCapM.areaCap ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
    (fun i0 => F9PinsCapM.areaCap_keep ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR i0)
    (fun i0 W => PinsVICapM.pinsCI_cap ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR i0 W)
    (fun _ _ => declStoresString_meets hStores)
    (fun i0 W => strCertPin_AAM hPl hG hCa hE _ _
      (fun i0 W => PinsVICapM.pinsCI_cap ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw
        (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR i0 W)
      (fun i0 W => PinsVICapM.pinsVI_cap ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw
        (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (mapAtOf a).is i0 W) i0 W)
    hE.strTable hCa.envFind
    (PayHstepB.basisX_at_family_b PinListX.hP_closed PayHstepB.hpins_closed PayHstepB.hdecD_closed hb a)
    (ConLecheX86.F2.Prove.Env.FactsOk.env_facts_ok_meets hf)
    (ConLecheX86.F2.Compose.FrPost.TwinCarry.flushC_meets_twinR (mapAtOf a).M
      (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
      (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (Kraken.Labels.label! "cap_flush") _ _ rfl rfl rfl
      (ConLecheX86.F2.Prove.Cap16.FlushAll.flushC_meets_capFlush_DF
        (ConLecheX86.F2.Compose.ValueM.dfAt BelowAll.belowHyps2_all) (HpadsClosed.hpads_closed _) a))

end

end Doppio.Par.Release

#print axioms Doppio.Par.Release.armsX_at
#print axioms Doppio.Par.Release.rangeFold_at
