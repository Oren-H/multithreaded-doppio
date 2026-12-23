module

public import ConLecheX86.F2.Models.Head.LinkIota
public import ConLecheX86.F2.Models.Head.NumLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

variable {P env : Env} {w : WmP}

/-- **A kept value stands at a constant with its definition's number of levels.** -/
theorem cvLen_link {σ : RState} {k i : Handle} {K : Name} {us : List Level} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hs : KOKL P env w.fe σ) (hk : σ.constVal.get? k = some i) (hd : σ.store.decodeE k = some (.const K us))
    (hf : env.find? K = some (.defnInfo cv v hint)) : us.length = cv.levelParams.length :=
  hs.toKOK.constVal_len hk hd hf

/-- **A name without an operation's number is no operation.** -/
theorem num_link (hC : w.C.num = numH w.fe) {σ : RState} {n : Handle} {N : Name} (hs : KOKL P env w.fe σ) (hd : σ.store.decodeN n = some N)
    (h : w.C.num n ≤ 8 ∨ 24 < w.C.num n) : N ≠ byteArraySizeName ∧ N ∉ natBinNames := by
  rw [hC] at h
  exact numH_names hs.wf hs.view.wk hd h

/-- **The numbers 9 to 22 are the operations on numbers.** -/
theorem numOp_link (hC : w.C.num = numH w.fe) {n : Handle} (h : 8 < w.C.num n) (h' : w.C.num n ≤ 22) : (natBinOpOfH? w.fe n).isSome = true := by
  rw [hC] at h h'
  exact numH_op h h'

end ConLecheX86.Link.Head
