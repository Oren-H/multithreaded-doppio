import ConLecheX86.Prove.F11.BelowKeep.QuotAt
import ConLecheX86.Prove.F11.BelowKeep.QuotAtWalk

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Prove.F11.BelowKeep.QuotAtX

/-- **The walks bundle, filled** from `PinnedX`. -/
theorem walks : Walks :=
  ⟨fun _ N _ _ h => PinnedX.internNameT_extTop N h,
   fun _ u _ _ h => PinnedX.internLevelT_extTop u h,
   fun _ e _ _ h => PinnedX.internExprT_extTop e h,
   fun _ hf _ as _ _ h => PinnedX.internListT_extTop (fun hj => hf _ _ _ _ hj) as h⟩

/-- **`quotAtH` of the checker's cold checks extends the store**, premise-free. -/
theorem quotAtH_extTop : ∀ (st : Store) (k : QuotKind) (cv : CValH) (c : CInfoH) (st' : Store),
    ConLecheX86.Compose.Tier.theColdM3.quotAtH st k cv = some (c, st') →
      ConLecheX86.Prove.F11.BelowKeep.ExtTop st st' :=
  quotAtH_extTop_at walks

end ConLecheX86.Prove.F11.BelowKeep.QuotAtX
