import ConLecheX86.F2.Prove.F9.Sg.LoopRegsTry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws GrowsExt)

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

/-- **`sg_loop` meets its contract.** -/
theorem sg_loop_meets {k : Nat} (hk : XInfixAt Loop.code k) (T : Tables2) (W S : BitVec 64)
    (hP : PinsCIR A T) (hV : PinsVIR A T W) (hL : CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hGE : GrowsExt A)
    (dPV : Nat) (hdPV : dPV ≤ 1024)
    (hPV : F2.Prove.PinsC16.pnVariantEC.Meets dPV (Kraken.Labels.label! "pn_variant"))
    (hWW : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all"))
    (hT : (tryA A W S).Meets 0 (Kraken.Labels.label! "sg_try")) :
    (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  obtain rfl : x.S = S := hargs.2.2.1.1
  refine (Loop.cuts A T W x R ra t).runs_label (fun c => ?_) .entry rfl ⟨rfl, hdf, hal⟩ hmem
  cases c with
  | entry => exact Loop.r_entry hk x R ra t hargs hacc
  | variant σ g v spw => exact Loop.r_variant hk x R ra t hargs hacc hal hP hV hL hPV hdPV hWW σ g v spw
  | subst σ g v cv q x0 xq recs F i sps spw =>
    exact Loop.r_subst hk x R ra t hargs hacc hal hP hL hSA σ g v cv q x0 xq recs F i sps spw
  | att σ g v q sps own spw => exact Loop.r_att hk x R ra t hargs hacc hal hGE hFL hT σ g v q sps own spw

end

end ConLecheX86.F2.Prove.F9.Sg
