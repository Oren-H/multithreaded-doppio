import ConLecheX86.F2.Prove.F7.UnfoldDef
import ConLecheX86.F2.Prove.F7.UnfoldCode2Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt kindOf ckOf u32At ListAt
  listWords)

namespace ConLecheX86.F2.Prove.F7.UnfoldDef

open_if_ns ConLecheX86.Prove
variable [XHost] (W : KView)

/-- The block `unfold_def`'s blocks inside the text of `unfold_def.s` (`code_eq_text`; `codeUD` is the leftmost part). -/
theorem codeUD_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.unfold_def k) :
    XInfixAt ConLecheX86.F2.Prove.F7.UnfoldCode.codeUD k := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  exact X86WP.infix_append_left (X86WP.infix_append_left hk)

/-- The regions of the four cuts are the whole run of the function: every entry the System V convention
admits reaches an outcome of `udC`. -/
theorem meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.unfold_def k) (nd nu : Nat) (hnd : nd ≤ 65536)
    (hnu : 128 ≤ nu)
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hCV : (ConLecheX86.F2.Prove.F5c.constValAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0
      (Kraken.Labels.label! "const_val_at"))
    (hV : TablesKeep2 (ConLecheX86.F2.Prove.F7.KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets nd (Kraken.Labels.label! "st_mk_app"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W) :
    (ConLecheX86.F2.Prove.F7.Whnf.udC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nu).Meets 0 (Kraken.Labels.label! "unfold_def") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hk' := codeUD_eq79 ▸ codeUD_infix hk
  exact (cuts5 W nu x R ra t).runs_label
    (fun | .entry => r_entry W hk' nu hnu x R ra t
         | .loop s0 cur n => r_loop W hk' nu x R ra t s0 cur n
         | .done s0 kk hd => r_done W hk' nd nu hnd hnu hEF hCV hV hmk x R ra t s0 kk hd
         | .efk s0 kk hd nm lsu c φc => r_efk W hk' nd nu hnd hnu hCV hV hmk hW x R ra t s0 kk hd nm lsu c φc)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.UnfoldDef
