import ConLecheX86.Prove.F9.PinCrecOk
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinCrec ConLecheX86.Prove.F9.PinsB.CrecV

namespace ConLecheX86.Prove.F9.PinCrecV

/-- The arguments as `PinCrec.CrecA`, the constant being `.axiomInfo pin` (its value is `pin`). -/
def toA (a : CrecVA) : CrecA := ⟨a.n, a.N, a.b, .axiomInfo a.pin, a.k, a.nP, a.nF⟩

theorem crecModelV_eq (st : Store) (V : EnvV) (a : CrecVA) : crecModelV st V a = crecModel st V (toA a) := by
  obtain ⟨n, N, b, pin, k, nP, nF⟩ := a
  cases k <;> rfl

theorem pin_boundV {st : Store} {hs : List (BitVec 32)} {b : Nat} {pin : ConstantVal} (hp : PinsOK st hs)
    (hr : cvG gH b = some pin) : b + 4 + (hs.getD (b + 3) 0#32).toNat ≤ hs.length := by
  have hlen : hs.length = 4096 := hp.1
  have hc : (hs.getD (b + 3) 0#32).toNat = pin.levelParams.length := by
    simp only [cvG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨nm, hnm, ty, hty, p, h3, hr⟩ := hr
    by_cases hp2 : p ≤ 2
    case neg => simp [hp2] at hr
    simp only [hp2, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨lps, hlps, rfl⟩ := hr
    rw [hp.raw h3]
    exact (by simpa using mapM_some_length hlps : lps.length = p).symm
  rw [hc, hlen]
  simp only [cvG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
  obtain ⟨nm, hnm, ty, hty, p, h3, hr⟩ := hr
  by_cases hp2 : p ≤ 2
  case neg => simp [hp2] at hr
  simp only [hp2, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at hr
  obtain ⟨lps, hlps, rfl⟩ := hr
  have hl : lps.length = p := by simpa using mapM_some_length hlps
  show b + 4 + lps.length ≤ 4096
  have hb3 : b + 3 < 4096 := by
    rw [gR_eq, rdS_eq] at h3
    by_cases hlt : b + 3 < ConLecheX86.Model.Builtin.cBIH
    · exact hlt
    · rw [if_neg hlt] at h3; cases h3
  rcases hz : p with _ | n
  · omega
  · have hg := ConLecheX86.Prove.F9.PinsB.mapM_getElem? hlps n
    have hn : n < lps.length := by omega
    have hg' : gN gH (b + 4 + n) = some lps[n] := by
      rw [← List.getElem?_eq_getElem hn, ← hg, List.getElem?_range (by omega)]; rfl
    rw [gN_eq, rdS_eq] at hg'
    by_cases hlt : b + 4 + n < ConLecheX86.Model.Builtin.cBIH
    · have : ConLecheX86.Model.Builtin.cBIH = 4096 := rfl
      omega
    · rw [if_neg hlt] at hg'; cases hg'

section Region
variable [XHost]

/-! ## The region -/

inductive CutV | entry

end Region

end ConLecheX86.Prove.F9.PinCrecV
