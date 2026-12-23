import ConLecheX86.Isa.LinkV2

open Kraken.X64

namespace ConLecheX86.Check.Final

open ConLecheX86.Check X86WP

theorem xinfix_append_left [XHost] {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) : XInfixAt a k :=
  ⟨(List.IsInfixAt.append h.1).1, XFrag.append_left h.2⟩

theorem xinfix_append_right [XHost] {a b : Program} {k : Nat} (h : XInfixAt (a ++ b) k) :
    XInfixAt b (k + a.length) :=
  ⟨(List.IsInfixAt.append h.1).2, XFrag.append_right h.2⟩

end ConLecheX86.Check.Final
