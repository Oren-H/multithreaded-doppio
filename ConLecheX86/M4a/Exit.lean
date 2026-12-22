module

public import ConLecheX86.M3k.Stop

@[expose] public section

namespace ConLecheX86.Model

/-- How a function of the working model leaves without a result: the three non-local exits of the
design. It IS the core's
`Stop`, so that the declaration level's monad `WM RState` and the core's
`RM` are one type; `Exit.reject`, `Exit.decline`, `Exit.exhausted` are its constructors under this name. -/
abbrev Exit := Stop

@[match_pattern, reducible] def Exit.reject : Exit := Stop.reject
@[match_pattern, reducible] def Exit.decline : Exit := Stop.decline
@[match_pattern, reducible] def Exit.exhausted : Exit := Stop.exhausted

end ConLecheX86.Model
