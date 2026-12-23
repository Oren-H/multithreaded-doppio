import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.Head.Fns

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **The two are one function.** -/
theorem wmIotaH_tie (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI : Nat) (isK : Bool) (rules : List RecRuleH) (m : Handle) :
    ConLecheX86.Link.Head.wmIotaHF2 fe eager k d c us cv mI isK rules m = (WmIota.wmIotaHF2 fe eager k d c us cv mI isK rules m >>= fun v => pure (iotaAns v)) := by
  unfold ConLecheX86.Link.Head.wmIotaHF2 WmIota.wmIotaHF2
  rw [bind_assoc]
  refine bind_congr fun s => ?_
  by_cases h : (Red.peelPisS s.store (mI + 1) cv.type).isSome = true
  · rw [ite_eq_left h, ite_eq_left h, bind_assoc]
    refine bind_congr fun pm => ?_
    cases pm with
    | stuck _ => simp only [pure_bind]; rfl
    | ctor major cj _ cvj cnP _ induct =>
      dsimp only
      cases rules.find? (fun r' => r'.ctor == cj) with
      | none => simp only [pure_bind]; rfl
      | some rl =>
        dsimp only
        rw [bind_assoc]
        refine bind_congr fun margs => ?_
        by_cases h2 : margs.size = cnP + rl.nfields
        · rw [ite_eq_left h2, ite_eq_left h2, bind_assoc]
          refine bind_congr fun b => ?_
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
          | true => simp only [↓reduceIte, bind_assoc, pure_bind]; rfl
        · rw [ite_eq_right h2, ite_eq_right h2, pure_bind]; rfl
  · rw [ite_eq_right h, ite_eq_right h, pure_bind]; rfl

end ConLecheX86.F2.Prove.Head
