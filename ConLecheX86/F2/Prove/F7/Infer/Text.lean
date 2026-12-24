import ConLecheX86Text.Version30
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86Text.F2
import X86WP.Compose
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F7.Infer.Text
open_if_ns ConLecheX86.Prove.F7.Infer.Text ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7

set_option maxRecDepth 100000 in
/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text :
    InferE.code ++ InferNio.code ++ InferNioM.code ++ InferBody.code ++ InferDarg.code ++ InferGuard.code =
      ConLecheX86.Text.Version30.fn.infer := by
  rfl

variable [XHost]

/-- `infer`'s blocks sit at the text's place. -/
theorem hk_entry {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) : XInfixAt InferE.code k :=
  X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (code_eq_text ▸ hk)))))

/-- `infer_nio`'s blocks sit after `infer`'s. -/
theorem hk_nio {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) :
    XInfixAt InferNio.code (k + InferE.code.length) :=
  X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (X86WP.infix_append_left (code_eq_text ▸ hk)))))

/-- `infer_nio_m`'s blocks sit after `infer_nio`'s. -/
theorem hk_niom {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) :
    XInfixAt InferNioM.code (k + (InferE.code ++ InferNio.code).length) :=
  X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left
    (X86WP.infix_append_left (code_eq_text ▸ hk))))

/-- `infer_body`'s blocks sit after `infer_nio_m`'s. -/
theorem hk_body {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) :
    XInfixAt InferBody.code (k + (InferE.code ++ InferNio.code ++ InferNioM.code).length) :=
  X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (code_eq_text ▸ hk)))

/-- `infer_darg`'s blocks sit after `infer_body`'s. -/
theorem hk_darg {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) :
    XInfixAt InferDarg.code (k + (InferE.code ++ InferNio.code ++ InferNioM.code ++ InferBody.code).length) :=
  X86WP.infix_append_right (X86WP.infix_append_left (code_eq_text ▸ hk))

/-- `infer_guard`'s blocks sit last. -/
theorem hk_guard {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.infer k) :
    XInfixAt InferGuard.code (k + (InferE.code ++ InferNio.code ++ InferNioM.code ++ InferBody.code ++ InferDarg.code).length) :=
  X86WP.infix_append_right (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F7.Infer.Text
