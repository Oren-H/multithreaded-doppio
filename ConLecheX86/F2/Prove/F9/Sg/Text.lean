import ConLecheX86.F2.Prove.F9.Sg.CertCode
import ConLecheX86.F2.Prove.F9.Sg.StrEnvCode
import ConLecheX86.F2.Prove.F9.Sg.TryCode
import ConLecheX86.F2.Prove.F9.Sg.LoopCode
import ConLecheX86.F2.Prove.F9.Sg.GatesCode
import ConLecheX86.F2.Prove.F9.Sg.DeclGate
import ConLecheX86Text.Version37

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Sg.Text

set_option maxRecDepth 8192 in
/-- The blocks of the certificate's three functions are the text of `sg_cert.s`. -/
theorem cert_eq_text : Cert.code = ConLecheX86.Text.Version37.fn.sg_cert := by rfl

set_option maxRecDepth 8192 in
/-- The blocks of `sg_str_env` are the text of `sg_env.s`. -/
theorem env_eq_text : StrEnv.code = ConLecheX86.Text.Version37.fn.sg_env := by rfl

set_option maxRecDepth 8192 in
/-- The blocks of `sg_try`, `sg_loop` and the two gates are the text of `sg_gates.s`. -/
theorem gates_eq_text :
    ((Try.code ++ Loop.code) ++ StrPin.code) ++ OfList.code = ConLecheX86.Text.Version37.fn.sg_gates := by rfl

set_option maxRecDepth 8192 in
/-- The blocks of `decl_stores_string` and `decl_gate` are the text of `decl_gate.s`. -/
theorem decl_eq_text : DeclStores.code ++ DeclGate.code = ConLecheX86.Text.Version37.fn.decl_gate := by rfl

variable [XHost]

/-! ## The places of the functions -/

theorem subst_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_cert k) : ∃ k, XInfixAt Cert.codeSubst k :=
  ⟨_, Cert.at_subst (cert_eq_text ▸ h)⟩

theorem guard_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_cert k) : ∃ k, XInfixAt Cert.codeGuard k :=
  ⟨_, Cert.at_guard (cert_eq_text ▸ h)⟩

theorem check_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_cert k) : ∃ k, XInfixAt Cert.codeCheck k :=
  ⟨_, Cert.at_check (cert_eq_text ▸ h)⟩

theorem strEnv_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_env k) : ∃ k, XInfixAt StrEnv.code k :=
  ⟨_, env_eq_text ▸ h⟩

theorem try_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_gates k) : ∃ k, XInfixAt Try.code k :=
  ⟨_, infix_append_left (infix_append_left (infix_append_left (gates_eq_text ▸ h)))⟩

theorem loop_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_gates k) : ∃ k, XInfixAt Loop.code k :=
  ⟨_, infix_append_right (infix_append_left (infix_append_left (gates_eq_text ▸ h)))⟩

theorem strCertPin_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_gates k) : ∃ k, XInfixAt StrPin.code k :=
  ⟨_, infix_append_right (infix_append_left (gates_eq_text ▸ h))⟩

theorem ofListGate_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.sg_gates k) : ∃ k, XInfixAt OfList.code k :=
  ⟨_, infix_append_right (gates_eq_text ▸ h)⟩

theorem declStores_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.decl_gate k) :
    ∃ k, XInfixAt DeclStores.code k :=
  ⟨_, infix_append_left (decl_eq_text ▸ h)⟩

theorem declGate_at {k : Nat} (h : XInfixAt ConLecheX86.Text.Version37.fn.decl_gate k) : ∃ k, XInfixAt DeclGate.code k :=
  ⟨_, infix_append_right (decl_eq_text ▸ h)⟩

end ConLecheX86.F2.Prove.F9.Sg.Text
