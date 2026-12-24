import ConLecheX86.F2.Prove.Head.KnotLinkIn
import ConLecheX86.F2.Prove.Head.RawOK
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Models.Head.LinkSmall
import ConLecheX86.M3k.PhaseBase
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7.InstLr (lrH lrRuns_lrH)

namespace ConLecheX86.F2.Prove.Head

variable {P env : Env} {fe : EnvV}

/-- **The routines are the models that the link is stated for.** -/
theorem recForm_wmF (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) : RecFormF2 (lrH fe) (wmPm wmF fe eager k d) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

/-- **What the link of the head machine asks of its routines**, at an environment with a state that the invariant holds in. -/
theorem fnsLink_wmF {σ : RState} (henv : EnvWF env) (hs : KOKL P env fe σ) (eager : Bool) (k : KnotH) (hk : KnotSpec P env fe eager k) (d : Nat) :
    FnsLink P env (wmPm wmF fe eager k d) :=
  fnsLink_walkF2 (recForm_wmF fe eager k d) (lrAt_lrH fun hs h => link_of_kok hs h) (lrRuns_lrH fun hs h => link_of_kok hs h) hk henv
    (fun hs h => link_of_kok hs h) (fun hs hg hd hf => cvLen_link hs hg hd hf)
    (fun g i hs => askSeenByH_ok hs g i) (fun g hs => askRawM_ok g hs) (fun hs => enterM_ok hs) (fun hs => leaveM_ok hs) (fun hs hd h => num_link rfl hs hd h) hs.tabP
    hs.tabC.recs (fun h h' => numOp_link rfl h h')

/-- **What the link of the knot asks for, for the routines and the walk that the knot has.** -/
theorem knotLinkIn_wmF (L2 : Lim2) : KnotLinkInF2 L2 wmF lrH rawF :=
  ⟨fun henv hs eager k hk d => fnsLink_wmF henv hs eager k hk d, fun henv hs eager k hk => coreOK_ofF2 L2 fun d => fnsLink_wmF henv hs eager k hk d,
    fun _ _ => lrRuns_lrH fun hs h => link_of_kok hs h, fun _ _ => askRawM_ok, fun hs h => link_of_kok hs h, fun _ _ => rawOK_rawF⟩

/-- **The bodies of the checker's knot are con-leche's functions.** -/
theorem knotBodies_ok (L2 : Lim2) : ConLecheX86.Link.ArmsOK (knotBodiesF2 L2) := headBodies_armsOKF2 L2 (knotLinkIn_wmF L2)

end ConLecheX86.F2.Prove.Head
