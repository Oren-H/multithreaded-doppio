import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86Text.F2
import ConLecheX86.F2.Gen.OpenIf

namespace ConLecheX86.F2.Prove.F7

theorem ProofIrrel.code_eq_text : ProofIrrel.code = ConLecheX86.Text.F2.fn.proof_irrel := by rfl
set_option maxRecDepth 100000 in
theorem DefeqStuck.code_eq_text : DefeqStuck.code = ConLecheX86.Text.Version9.fn.defeq_stuck := by rfl
set_option maxRecDepth 100000 in
theorem Defeq.code_eq_text :
    Defeq.code ++ DefeqE.code ++ DefeqBody.code ++ DefeqLazy.code ++ DefeqCtorTarget.code ++ DefeqCtorAgainst.code =
      ConLecheX86.Text.Version9.fn.defeq := by rfl

end ConLecheX86.F2.Prove.F7
