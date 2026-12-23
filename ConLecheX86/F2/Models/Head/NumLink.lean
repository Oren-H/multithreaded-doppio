module

public import ConLecheX86.F2.Models.Head.Num
public import ConLecheX86.F2.Models.Head.Ends
public import ConLecheX86.M4a.NamesLink

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

/-- The names of the operations on two numbers answer in `natBinOpOfH?`. -/
theorem natBin_some {st : Store} {fe : EnvV} {n : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st fe.wk) (hd : st.decodeN n = some N)
    (hN : N ∈ natBinNames) (hg : N ≠ byteArrayGetAsNatName) : natBinOpOfH? fe n ≠ none := by
  unfold natBinOpOfH?
  simp only [wkIs, nameIs_iff hwf hwk hd]
  have : ∀ N ∈ natBinNames, N ≠ byteArrayGetAsNatName → (if N == WkN.natAddName.name then some NatBinOp.add else if N == WkN.natSubName.name then some .sub
      else if N == WkN.natMulName.name then some .mul else if N == WkN.natPowName.name then some .pow else if N == WkN.natBeqName.name then some .beq
      else if N == WkN.natBleName.name then some .ble else if N == WkN.natDivName.name then some .div else if N == WkN.natModName.name then some .mod
      else if N == WkN.natGcdName.name then some .gcd else if N == WkN.natLandName.name then some .land else if N == WkN.natLorName.name then some .lor
      else if N == WkN.natXorName.name then some .xor else if N == WkN.natShiftLeftName.name then some .shiftLeft
      else if N == WkN.natShiftRightName.name then some .shiftRight else none) ≠ none := by
    decide
  exact this N hN hg

/-- **A name without an operation's number is no operation.** -/
theorem numH_names {st : Store} {fe : EnvV} {n : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st fe.wk) (hd : st.decodeN n = some N)
    (h : numH fe n ≤ 8 ∨ 24 < numH fe n) : N ≠ byteArraySizeName ∧ N ∉ natBinNames := by
  obtain ⟨h1, h2, h3⟩ := numH_none h
  rw [nameIs_iff hwf hwk hd] at h2 h3
  have hg : N ≠ byteArrayGetAsNatName := by rintro rfl; exact absurd h3 (by decide)
  exact ⟨by rintro rfl; exact absurd h2 (by decide), fun hN => natBin_some hwf hwk hd hN hg h1⟩

end ConLecheX86.Link.Head
