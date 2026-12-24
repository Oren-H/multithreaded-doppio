import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.LrDEnds
import ConLecheX86.F2.Prove.Walk.LrDKid
import ConLecheX86.F2.Prove.Walk.LrDMiss
import ConLecheX86.F2.Prove.Walk.LrDNotapp
import ConLecheX86.F2.Prove.Walk.LrDApp
import ConLecheX86.F2.Prove.Walk.LrDLet
import ConLecheX86.F2.Prove.Walk.LrDProj
import ConLecheX86.F2.Prove.Walk.LrDKnA
import ConLecheX86.F2.Prove.Walk.LrDKnB
import ConLecheX86.F2.Prove.Walk.LrDJoinF
import ConLecheX86.F2.Prove.Walk.LrDJoinT
import ConLecheX86.F2.Prove.Walk.LrDJoinU
import ConLecheX86.F2.Prove.Walk.LrDJoinV
import ConLecheX86.F2.Prove.Walk.LrDMkBin
import ConLecheX86.F2.Prove.Walk.LrDMkLet
import ConLecheX86.F2.Prove.Walk.LrDMkProj
import ConLecheX86.F2.Prove.Walk.LrDNtab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.D
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem lrGoD_regions {k : Nat} (hk : XInfixAt WkDeepCode.code_inst_lr_go_d k) {dm dd : Nat} (cal : CalleesL V Λ dm) (hpt : PointAt) (ih : LrBelow V Λ dm dd)
    (x : LrArgs V Λ) (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : Cut V Λ) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) c :=
  match c with
  | .entry => fun _ h => h.elim
  | .miss => r_miss hk ih x R ra t G
  | .notapp => r_notapp hk ih x R ra t G
  | .proj sn i e w0 w1 => r_proj hk ih x R ra t G sn i e w0 w1
  | .letE u v b w0 w1 => r_let hk ih x R ra t G u v b w0 w1
  | .ntab c f' a' => r_ntab hk cal x R ra t G c f' a'
  | .out c r => r_out hk hpt x R ra t G c r
  | .kl σ κ c => r_kl hk cal x R ra t G σ κ c
  | .kn .f κ c => r_kn_f hk cal x R ra t G κ c (done_depth G)
  | .kn .a κ c => r_kn_a hk cal x R ra t G κ c (done_depth G)
  | .kn .t κ c => r_kn_t hk cal x R ra t G κ c (done_depth G)
  | .kn .b κ c => r_kn_b hk cal x R ra t G κ c (done_depth G)
  | .kn .u κ c => r_kn_u hk cal x R ra t G κ c (done_depth G)
  | .kn .v κ c => r_kn_v hk cal x R ra t G κ c (done_depth G)
  | .kn .w κ c => r_kn_w hk cal x R ra t G κ c (done_depth G)
  | .kn .x κ c => r_kn_x hk cal x R ra t G κ c (done_depth G)
  | .kw .f κ st c r => r_kwf hk ih x R ra t G κ st c r
  | .kw .a κ st c r => r_kwa hk cal hpt x R ra t G κ st c r
  | .kw .t κ st c r => r_kwt hk ih x R ra t G κ st c r
  | .kw .b κ st c r => r_kwb hk cal x R ra t G κ st c r
  | .kw .u κ st c r => r_kwu hk ih x R ra t G κ st c r
  | .kw .v κ st c r => r_kwv hk ih x R ra t G κ st c r
  | .kw .w κ st c r => r_kww hk cal x R ra t G κ st c r
  | .kw .x κ st c r => r_kwx hk cal x R ra t G κ st c r

theorem missD {k : Nat} (hk : XInfixAt WkDeepCode.code_inst_lr_go_d k) (ask : Wn.Look.LookRunsAt "wk_ask") (hpt : PointAt) {dm : Nat} (cal : CalleesL V Λ dm) : MissD V Λ dm :=
  fun dd ih x R ra t G s hpre hm => by
    have h24 : 24 ≤ dd := by have h1 := G.args.2.2.2.2.2.2.2.2; have h2 := G.slack; unfold ConLecheX86.Prove.F7.cStackSlack at h2; lia
    exact head_d hk ask G h24 (fun w i G' s' hp hm' => GoN.runs_below (cuts V Λ dd (x.far w i) R ra t) (N := 60)
      (fun j s hp _ m hm => lrGoD_regions hk cal hpt ih (x.far w i) R ra t G' j s hp m hm) (i := .miss) rfl hp (by show 59 < 60; decide) hm') s hpre hm

end ConLecheX86.F2.Prove.Walk.Lr.D
