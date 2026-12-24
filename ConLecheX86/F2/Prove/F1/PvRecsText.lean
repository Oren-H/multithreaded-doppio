import ConLecheX86.F2.Prove.F1.PvRecs
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PvRecs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PvRecs (D)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pv_recs := by rfl
