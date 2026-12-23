import ConLecheX86.Prove.F11.BelowKeep.IndRoute2

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Prove.F11.BelowKeep.IndRoute

variable (T : TierI)

/-- **The block's constants extend the store**: two reads and the recursors' firing modes. -/
theorem dkx_blockConstants (p : BlockShape) : DKX (@blockConstants RState T.I p) := by
  unfold blockConstants
  refine DKX.bind (Drv.DeclKeep.dkx_blockIsRec T p) (fun isRec => ?_)
  refine DKX.bind (dkx_blockFormers T p isRec) (fun fs => ?_)
  exact DKX.bind (dkx_blockRecs T p p.recs) (fun _ => DKX.pure _)

/-- **`checkBlockDelta` extends the store and keeps every node below the old top**, given the four `Drv` callees
of `checkBlockQ`. -/
theorem dkx_checkBlockDelta_of
    (h_rm : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape),
      DKX (@reduceMembers RState T.I mode fe nP ms))
    (h_pass : ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool),
      DKX (@checkBlockPass RState T.I mode fe p isRec))
    (h_bt : ∀ (p : BlockShape) (ms : List MemberShape), DKX (@blockTables RState T.I p ms))
    (h_tl : ∀ (mode : ConLeche.CheckMode) (block : List CInfoH) (q : BlockPass) (Q : List ProjTableH),
      DKX (@checkBlockTail RState T.I mode block q Q))
    (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p₀ : BlockShape) :
    DKX (@checkBlockDelta RState T.I mode fe block p₀) := by
  rw [@Drv.checkBlockDelta_eq RState T.I]
  refine DKX.bind (Drv.DeclKeep.dkx_checkBlockQ T mode fe block p₀ (h_rm mode fe p₀.nP) (h_pass mode fe)
    h_bt (h_tl mode block) (dkx_bumpLGenN T)) (fun Q => ?_)
  exact DKX.bind (dkx_blockConstants T p₀) (fun _ => DKX.pure _)

end ConLecheX86.Prove.F11.BelowKeep.IndRoute
