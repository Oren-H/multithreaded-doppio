import ConLecheX86.F2.Prove.Store.GenChunkMkStr2
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

open_if_ns ConLecheX86.Prove.Store.GenChunkMk ConLecheX86.Prove.Store ConLecheX86.Prove
set_option linter.unusedSectionVars false
variable [XHost]

namespace Str

open_if_ns ConLecheX86.Prove.Store.GenChunkMk.Str

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.st_intern_str := by rfl

end Str

theorem st_intern_bytes_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.internBytesRC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  Str.intern_str_room_code (Str.code_eq_text ▸ hk) hgv

/-- `internBytesC` from the second contract. -/
theorem st_intern_bytes_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  meets_weaken (st_intern_bytes_room_f2 hk hgv) fun _ _ _ => sepConj_mono_left GenMadeRPost2.weaken

/-- **`st_intern_str` meets `internStrC`** (a string): `internBytesC` at the string's UTF-8 bytes. -/
theorem st_intern_str_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") :=
  ConLecheX86.F2.Prove.Store.InternBytes.internStrC_of_bytes (st_intern_bytes_meets_f2 hk hgv)

/-- **`st_intern_str` meets `internStrRC`** (a string): `internStrC` with T_APP's limit and count kept. -/
theorem st_intern_str_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.st_intern_str k)
    (hgv : ConLecheX86.F2.Prove.Store.GenVar.genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var")) :
    ConLecheX86.F2.Prove.Store.internStrRC.Meets 0 (Kraken.Labels.label! "st_intern_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hp : ∀ t s, internBytesRC.post ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ t s = internStrRC.post x t s := by
    intro t s
    show GenMadeRPost2 (x.st.internC2 (bytesNode x.x.toUTF8)) _ _ _ (placeU _ (bytesNode x.x.toUTF8)) _ _ ∗ _ = _
    rw [ConLecheX86.Link.bytesNode_toUTF8]
    rfl
  refine eventually_weaken _ _ _ _ (fun st hs => ?_)
    (st_intern_bytes_room_f2 hk hgv ⟨x.st, x.img, x.g, x.x.toUTF8, x.bs⟩ R ra t hcall hargs hacc hstk)
  unfold Contract.Outcome at hs ⊢
  rw [hp] at hs
  exact hs

end ConLecheX86.F2.Prove.Store.GenChunkMk
