import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX
open ConLecheX86.F2.Prove.Kept.PutRoom
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.XPut

variable [XHost]

theorem kr_x_put_meets_N {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    xPutNC.Meets 72 (Kraken.Labels.label! "kr_x_put") :=
  xPut_meets_code (code_eq_text ▸ hk) hfar hf hl

/-- `kr_x_put` at the memos of the towers. -/
theorem xPut_of_N {k : Nat} {l : Int64} (h : xPutNC.Meets k l) : xPutC.Meets k l := by
  refine Contract.Meets.refine h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hargs
  refine ⟨x, SepProp.emp, by rw [sepConj_emp]; exact SepProp.entails_refl _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  intro s
  rw [sepConj_emp]
  simp only [xPutNC, xPutC, postN_eq h12, xAfterN_eq h12, lAfterN_eq h12]
  exact SepProp.entails_refl _

theorem kr_x_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_put k) (hfar : farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hl : LmPut.lmPutC.Meets 48 (Kraken.Labels.label! "lm_put")) :
    xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put") :=
  xPut_of_N (kr_x_put_meets_N hk hfar hf hl)

end ConLecheX86.F2.Prove.Kept.XPut
