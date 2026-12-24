import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.UwL.Cuts
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.Head.KForm
import ConLecheX86.Hand.Lx.KEnvP
import ConLecheX86.Prove.F7.WhnfCoreBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

noncomputable section

variable [XHost] (W : KView) (E : Env)

/-- What the view and the machine's functions say besides the knot's form. -/
structure Laws : Prop where
  cv : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W
  num : ∀ {fe : EnvV} {x : KImg (KView.withEnv W)} {σ : RState}, KRep (KView.withEnv W) fe x σ → ∀ (nm : Handle) (v : NodeN), σ.store.node? nm = some (.n v) →
    (8 ≤ (x.img.us.getD (nm + 5) 0#32).toNat % 32 ↔ codedH fe nm = true)
  ask : ∀ (fe : EnvV) (e : Bool) (k : KnotH) (c : Handle), (E.C fe e k).askRaw c = askRawM c

def appNK (nm : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.MA) :=
  rmC (KView.withEnv W) { regs := ConLecheX86.Prove.F7.WhnfCore.MA.regs, res := ConLecheX86.Prove.F7.resH, xcells := ConLecheX86.Prove.F7.WhnfCore.MA.xcells,
                          xacc := ConLecheX86.Prove.F7.WhnfCore.MA.xacc, need := nm }
    (fun x _ _ => Red.mkAppRangeF2 x.f x.args x.i x.j) fuelTop

/-- What the routine calls; `nc`, `nd`, `nm`: the bytes below `rsp` that `wm_core`, `inst_rev_range_m` and `inst_rev_range_c`, `mk_app_n` use before they read a guard. -/
structure Callees (nc nd nm : Nat) : Prop where
  find : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find")
  cval : (ConLecheX86.F2.Prove.F5c.constValAtK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "const_val_at")
  fill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")
  appn : (appNK W nm).Meets 0 (Kraken.Labels.label! "mk_app_n")
  range : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m")
  rangeC : (instRevRangeCK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_c")
  lr : (ConLecheX86.F2.Prove.F7.InstLr.instLrK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "inst_lr")
  lr_ : E.lr = ConLecheX86.F2.Prove.F7.InstLr.lrH
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  keep : ConLecheX86.Prove.Store.TablesKeep2 (KView.withEnv W).T
  core : (ConLecheX86.F2.Prove.Head.wmCoreC E.L W E.K E.C nc E.n E.n).Meets 0 (Kraken.Labels.label! "wm_core")
  wc : (whnfCoreC (KView.withEnv W) E.K E.n).Meets 0 (Kraken.Labels.label! "whnf_core")
  nc : nc + 8 ≤ 2952
  nd : nd + 8 ≤ 2952
  nm : nm + 8 ≤ 2952

/-- **A region**: from the cut `c` every run reaches a cut further on or an end of the contract, at every entry. -/
def Reg (c : Cut (KView.withEnv W)) : Prop :=
  ∀ (x : KArgs (KView.withEnv W) HDL) (R : SepProp) (ra : Int64) (t : MachineData), Ent E x t →
    M3c.unfoldableHeadH x.fe x.a.i x.σ = .ok (true, x.σ) → (cuts W E x R ra t).Region ((Ct W E).Outcome 0 x R ra t) c

end

end ConLecheX86.F2.Prove.UwL
