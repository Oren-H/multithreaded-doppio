import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.M4a.WalksLink
import ConLecheX86.M4a.NamesLink
import ConLecheX86.Prove.F9.PinsC.Iface

open Kraken.X64

namespace ConLecheX86.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-! ## The monad, step by step -/

section WMSteps

variable {σ α β : Type}

end WMSteps

/-! ## The literal flags: `litFlagsH` is `(natLitH, strLitH, byteLitH)`, the store unchanged -/

section Flags

variable (C : CoreI) (hsw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st)
include hsw

end Flags

/-! ## Both walks never give up on a decoding handle -/

section Total

variable {st : Store} {V : EnvV}

end Total

/-! ## Both models are `resolves env` -/

section Values

variable {st : Store} {V : EnvV} {env : Env}

end Values

/-! ## The glue -/

section Glue

variable {V : EnvV} {env : Env}

variable {T : ConLecheX86.Prove.Store.Tables}

end Glue

end ConLecheX86.Prove.F9.PinsC
