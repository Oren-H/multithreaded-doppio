import ConLecheX86.F2.Prove.F11.Nest.Frame
import ConLecheX86.F2.Prove.F11.Nest.FrameNames
import ConLecheX86.F2.Prove.F11.Nest.FrameHoles80
import ConLecheX86.F2.Prove.F11.Nest.FrameFrl80
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Nest.Frame

set_option maxHeartbeats 1000000 in
theorem ib_nest_frame_meets_of_frl_holes [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (nd c f : Nat) (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hc : c + 240 ≤ cStackSlack)
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T c).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hpb : (@ConLecheX86.F2.Prove.F11.G0.piBindersC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_binders"))
    (hgc : (ConLecheX86.F2.Prove.F11.Nest.groupCtorsC T EL c).Meets 0
      (Kraken.Labels.label! "ib_nest_group_ctors"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hcs : (ConLecheX86.F2.Prove.F11.Nest.ncsCf T EL c f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (hfs : ∀ mode, (ConLecheX86.F2.Prove.F11.Nest.frameSortsKC T mode c).Meets 0
      (Kraken.Labels.label! "ib_nest_frame_sorts")) :
    (ConLecheX86.F2.Prove.F11.Nest.nfCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_frame") := by
  obtain ⟨k2, hk2⟩ := ConLecheX86.F2.Prove.F11.Nest.PosFileCode.at_ib_nest_frame hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal16, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (Frame.cuts T EL nd f x R ra t).runs_label (fun
    | .entry => Frame.r_entry T c nd f EL hk2 hc hal x R ra t
    | .names i ws rtj w => Frame.I.r_names T c nd f EL hk2 hc hal hfkc x R ra t i ws rtj w
    | .copy j σj xj φj rtj w pw => Frame.I.r_copy T nd f EL hk2 x R ra t j σj xj φj rtj w pw
    | .frl i σj xj φj rtj w nhs =>
        Frame.r_frl80 T c nd f EL hk2 hc hal hpb hgc x R ra t i σj xj φj rtj w nhs
    | .holes i σj xj φj rtj w fvs nhs cs =>
        Frame.r_holes80_of T c nd f EL hk2 hc hal hfv hcs hfs x R ra t i σj xj φj rtj w fvs nhs cs) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal16, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Nest
