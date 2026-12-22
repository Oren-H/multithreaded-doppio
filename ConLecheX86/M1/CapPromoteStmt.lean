import ConLecheX86.M1.LinkInternAux

namespace ConLecheX86.Cap16

open ConLecheX86.Model

/-- The two stores agree on what they denote: at `r` in `sigma` and at `r'` in `sigma'`, in EVERY reading.
Stating all the decoders rather than picking one avoids claiming which kind a root is: for a node of one kind
the readings of the other kinds are `none` on both sides, so the conjunction says exactly "the same term". A STRING
node has two readings, its string (`none` where its bytes are the encoding of no string) and its bytes. -/
def denoteAgree (sigma sigma' : Store) (r r' : Handle) : Prop :=
  sigma'.decodeE r' = sigma.decodeE r
  ∧ sigma'.decodeL r' = sigma.decodeL r
  ∧ sigma'.decodeLs r' = sigma.decodeLs r
  ∧ sigma'.decodeN r' = sigma.decodeN r
  ∧ sigma'.decodeS r' = sigma.decodeS r
  ∧ sigma'.decodeB r' = sigma.decodeB r

def capPromote_denote (sigma sigma' : Store) (Z P' : Handle) (rho : Handle → Handle)
    (roots : Handle → Prop) : Prop :=
  ∀ (r : Handle), roots r →
    (Z ≤ r → rho r < P' ∧ denoteAgree sigma sigma' r (rho r))
    ∧ (r < Z → rho r = r)

end ConLecheX86.Cap16
