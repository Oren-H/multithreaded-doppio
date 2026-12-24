import ConLecheX86Text.Version26
import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.F2.Prove.F7.UnitLikeStructE
import ConLecheX86.F2.Prove.F7.UnitLikeStructOpen
import ConLecheX86.F2.Prove.F7.UnitLikeStructFields
import ConLecheX86.F2.Prove.F7.UnitLikeStructPeel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Lx.UlsCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.UnitLikeStruct

section Final

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem unit_like_struct_meets_code {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (ndX : Nat) (hndX : ndX ≤ 65536)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (hX : ULExtraOK W)
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hilp : (LxK.instLPXK W ndX).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type"))
    (hul : (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (unitLikeStructC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_struct") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n f x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n f nd hnd ndX hndX hX hef heft hilp hsl x R ra t
      | .peel c cur σ1 x1 φ1 ty args sl => r_peel W K hk n f nd hnd hirr hsf x R ra t c cur σ1 x1 φ1 ty args sl
      | .fields j dc cur σc xc φc => r_fields W K hk n f hV hip hul x R ra t j dc cur σc xc φc
      | .opn j dc cur dom body σc xc φc => r_open W K hk n f nd hnd hV hfv hin x R ra t j dc cur dom body σc xc φc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem unit_like_struct_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.unit_like_loop k) (n f nd : Nat)
    (hnd : nd ≤ 65536) (ndX : Nat) (hndX : ndX ≤ 65536)
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hV : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "ctx_open"))
    (hin : (inst1K (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hilp : (LxK.instLPXK W ndX).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (hirr : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hip : (isPropC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "is_prop_type"))
    (hul : (unitLikeLoopC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_loop")) :
    (unitLikeStructC W K n f).Meets 0 (Kraken.Labels.label! "unit_like_struct") :=
  unit_like_struct_meets_code W K
    (X86WP.infix_append_right (ConLecheX86.F2.Prove.F7.UnitLikeLoop.codeX_eq_text ▸ hk)) n f nd hnd ndX hndX hK
    (ULExtraOK.of_envOKW W) hef heft hV hfv hin hilp hirr hsl hsf hip hul

end Final

end ConLecheX86.F2.Prove.F7.UnitLikeStruct
