import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinCuts
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-- **The composition**: the regions of every cut give `(divModC A).Meets`. -/
theorem divModPin_meets_of_regions (T : Tables2) (W : BitVec 64)
    (hR : ∀ (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (R : SepProp) (ra : Int64)
      (t : MachineData), x.a.r = .defnDecl cv v hh → (divModCR A).args x t → (divModCR A).acc x t →
      t.regs.rsp.toBitVec.toNat % 16 = 8 →
      ∀ c, (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t) c) :
    (divModCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨cv, v, hh, hrec, -⟩ := hargs.2.2.1.2
  exact (cuts A T W x cv v hh R ra t).runs_label (hR x cv v hh R ra t hrec hargs hacc hal) .entry rfl
    ⟨rfl, hdf, hal⟩ hmem

omit [XHost] in
/-- A region is monotone in the function's end. -/
theorem region_mono [XHost] {ι : Type} {C : X86WP.Loop.Cuts ι} {post post' : MachineState → Prop} {i : ι}
    (h : C.Region post i) (hp : ∀ st, post st → post' st) : C.Region post' i :=
  fun s hs m hm => Runs.mono (h s hs m hm) (fun st hst => Or.imp (hp st) id hst)

/-- **The composition with the table lent** (route B): the regions of every cut, at a frame that holds the caller's
`nat_op_tbl` and with its access fact, ending at `divModXC`'s outcomes, give `(divModXC A).Meets`. -/
theorem divModPinX_meets_of_regions (T : Tables2) (W : BitVec 64)
    (hR : ∀ (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (R : SepProp) (ra : Int64)
      (t : MachineData), x.a.r = .defnDecl cv v hh → (divModCR A).args x t → (divModCR A).acc x t →
      RdOK tblAddr (4 * natOpWords.length) → t.regs.rsp.toBitVec.toNat % 16 = 8 →
      ∀ c, (cuts A T W x cv v hh (NatOpTblCells ∗ R) ra t).Region ((divModXCR A).Outcome 0 x R ra t) c) :
    (divModXCR A).Meets 0 (Kraken.Labels.label! "div_mod_pin") := by
  refine amXC_meets_ofR A (fun x R ra t hcall hargs hacc htr _ => ?_)
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨cv, v, hh, hrec, -⟩ := hargs.2.2.1.2
  exact (cuts A T W x cv v hh (NatOpTblCells ∗ R) ra t).runs_label
    (hR x cv v hh R ra t hrec hargs hacc htr hal) .entry rfl ⟨rfl, hdf, hal⟩ hmem

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
