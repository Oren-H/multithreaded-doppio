import ConLecheX86.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.FlushCone.Cap16.TopIndCells

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16

def curAll (ρ : Handle → Handle) : CInfoH → CInfoH
  | .indInfo v c => .indInfo (v.mapH ρ) { c with all := c.all.map ρ }
  | c => mapCv ρ c

/-- The handles the map has seen after the `all` list. -/
def hsAll : CInfoH → List Handle
  | .indInfo v c => v.hs ++ c.all
  | c => c.cv.hs

variable [X86WP.XHost]

def curCtors (ρ : Handle → Handle) : CInfoH → CInfoH
  | .indInfo v c => .indInfo (v.mapH ρ) (c.mapH ρ)
  | c => mapCv ρ c

theorem curAll_ind_arm (ρ : Handle → Handle) (v : CValH) (c : IndCapsH) :
    mapCv ρ (.indInfo v c) = .indInfo (v.mapH ρ) c := rfl

theorem mapH_ind (ρ : Handle → Handle) (v : CValH) (c : IndCapsH) :
    CInfoH.mapH ρ (.indInfo v c) = .indInfo (v.mapH ρ) { c with all := c.all.map ρ, ctors := c.ctors.map ρ } :=
  rfl

end ConLecheX86.Prove.Cap16.Top
