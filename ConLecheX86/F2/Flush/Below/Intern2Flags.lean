import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Store.Link2

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Prove.F11.EnvKeepRead

theorem internC2_declFlags {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    DeclFlags st st' := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

end ConLecheX86.F2.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Prove.F11.EnvKeepRead

theorem intern_flags2 {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    DeclFlags st st' := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

end ConLecheX86.F2.Prove.F11.EnvKeepRead
