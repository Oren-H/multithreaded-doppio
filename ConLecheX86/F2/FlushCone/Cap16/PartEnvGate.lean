import ConLecheX86.FlushCone.Cap16.PartEnvGate
import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.Prove.Env.Fit
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg CRecOK crecSize kindOf u32At installImg AgreeBelow)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Cap16.EnvFrame (TailsIn TileAgree WAgree)

namespace ConLecheX86.F2.Prove.Cap16.EnvGate
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.EnvGate

/-! ## An old record lies below the old top -/

section
variable {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}

/-- A record of the view has a constant. -/
theorem const_of_off (hR : EnvRep st (EnvV.ofT E wk) img e) {k o : Nat} (ho : e.off[k]? = some o) :
    ∃ c, E.consts[k]? = some c := by
  have hk : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  have hl : e.off.length = E.consts.size := hR.off_len
  exact ⟨E.consts[k]'(by omega), Array.getElem?_eq_getElem (by omega)⟩

end

end ConLecheX86.F2.Prove.Cap16.EnvGate
