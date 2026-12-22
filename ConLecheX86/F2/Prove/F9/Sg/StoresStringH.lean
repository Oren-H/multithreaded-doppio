module

public import ConLecheX86.M4a.Names

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- **The record stores a constant named `String`**, by handles. -/
def storesStringH (wk : Wk) : DeclH → Bool
  | .indDecl block _ => block.any fun ci => nameIs wk ci.cv.name .stringName
  | .quotDecl _ _ => false
  | .axiomDecl cv => nameIs wk cv.name .stringName
  | .defnDecl cv _ _ => nameIs wk cv.name .stringName
  | .thmDecl cv _ => nameIs wk cv.name .stringName
  | .opaqueDecl cv _ => nameIs wk cv.name .stringName

end ConLecheX86.Model
