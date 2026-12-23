import ConLecheX86.F2.Prove.F9.FrPreLokM
import ConLecheX86.F2.Prove.F9.FrPreLitFlags
import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Values.FrArgsM

variable [XHost]

theorem lineFc_ok_of_run {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (d : DeclImg)
    (hW : W.toNat + M.endB ≤ 2 ^ 64)
    (hbb : d.bb.toNat + 8 * d.bcap < 2 ^ 64) (hdb : d.db.toNat + 32 * d.cap < 2 ^ 64)
    (hdcap : d.cap < 2 ^ 32)
    (strs : List UInt8) (ws : List Nat) (r0 : BiSt)
    (hn : r0.st.natRes = false) (hs : r0.st.strRes = (false, false)) :
    ∀ rN p, runStepsF2 strs ws r0 = some rN → startMF2 rN.st = .ok p →
      (ConLecheX86.F2.Prove.F1.PgView.lineFc M.cStrbuf).ok #[] p
        (ConLecheX86.F2.Prove.F9.FrPreLCellsM.wiOf M W d) := by
  intro rN p hr hp
  have hk := ConLecheX86.F2.Prove.F9.FrPreLitFlags.runSteps_litFlags hr
  have hf := ConLecheX86.F2.Prove.F1.PgView.startM_litFlags hp
  exact ConLecheX86.F2.Prove.F9.FrPreLokM.lok_wiOfC hM W d hW hbb hdb hdcap hp
    (ConLecheX86.Prove.F9.FrPreLitFlags.litResOK_zero (hf.1.trans (hk.1.trans hn)) (hf.2.trans (hk.2.trans hs)))

end ConLecheX86.F2.Compose.Values.FrArgsM
