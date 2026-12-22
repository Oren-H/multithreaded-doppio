import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.Prove.F1.PsLinesPi

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Prove.F1.PsLines
variable {V : Tables} {W : RestView} [XHost]

/-- `,"body":`: `kBody` without its first byte (the closing quote of the binder info, which `piPre` holds). -/
def kB_pb : List UInt8 := [0x2C, 0x22, 0x62, 0x6F, 0x64, 0x79, 0x22, 0x3A]

omit [XHost] in
/-- A callee's give-up: the caller's frame `F` holds `R` (and more, absorbed into `anyHeap`). -/
theorem any_drop_pb {F R G : SepProp} {m : Mem 64} (hF : F ⊢ R ∗ G) (hm : m ⊨ anyHeap ∗ F) :
    m ⊨ anyHeap ∗ R := by
  have h := Satisfies.mono (sepConj_mono_right (entails_trans hF (by rw [sepConj_comm]; exact entails_refl _))) hm
  exact any_absorb h

omit [XHost] in
/-- The line `piLine` with its LF, cut where the code reads it: the head through the binder info's quote,
`,"body":`, `B`, `,"name":`, `N`, `,"type":`, `T`, `},"ie":`, `I`, `}` and the LF. -/
theorem piLine_split_pb (bi : BinderInfoRec) (sB sN sT sI : List UInt8) :
    piLine bi sB sN sT sI ++ [10] =
      piPre bi ++ kB_pb ++ sB ++ kName ++ sN ++ kType ++ sT ++ kIe ++ sI ++ (kEnd1 ++ [10]) := by
  simp [piLine, piPre, kBody, kB_pb]

omit [XHost] in
theorem piLine_nlf_pb {bi : BinderInfoRec} {sB sN sT sI : List UInt8} (hB : (10 : UInt8) ∉ sB)
    (hN : (10 : UInt8) ∉ sN) (hT : (10 : UInt8) ∉ sT) (hI : (10 : UInt8) ∉ sI) :
    (10 : UInt8) ∉ piLine bi sB sN sT sI := by
  have hbt : (10 : UInt8) ∉ biText bi := by cases bi <;> decide
  simp only [piLine, List.mem_append, not_or]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hbt⟩, ?_⟩, hB⟩, ?_⟩, hN⟩, ?_⟩, hT⟩, ?_⟩, hI⟩, ?_⟩ <;> decide

end ConLecheX86.Prove.F1.PsLines
