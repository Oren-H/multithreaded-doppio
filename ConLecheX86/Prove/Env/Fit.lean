import ConLecheX86.Prove.Env.View

open Kraken.X64

namespace ConLecheX86.Prove.Env

/-- **ENV fits strictly below `2 ^ 64`**: the address one past its last word is a word address. -/
def EnvFit (e : EnvImg) : Prop := e.eb.toNat + 8 * e.ews.length < 2 ^ 64

end ConLecheX86.Prove.Env
