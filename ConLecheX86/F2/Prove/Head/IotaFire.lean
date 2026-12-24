import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.M3c.Link.PropPW

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Red
open ConLecheX86.Prove.F7 (LiveE)

namespace ConLecheX86.F2.Prove.Head

/-- **A live term with the arguments `L` is an application to as many.** -/
theorem app_of_args {st : Store} (hwf : st.WF) {m : Handle} (hl : LiveE st m) {L : List Handle} (hL : appArgsAccS st m [] = some L) {nf : Nat} (hn : nf ≤ L.length) :
    ∃ (H : ConLeche.Expr) (fs : List ConLeche.Expr), st.decodeE m = some (ConLeche.Expr.mkAppN H fs) ∧ nf ≤ fs.length := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hw)
  obtain ⟨l, hl1, hl2⟩ := ConLecheX86.Link.M3c.PropRdL.appArgsAccS_spec hwf hE (acc := []) (As := []) rfl
  rw [hL] at hl1
  cases hl1
  rw [List.append_nil] at hl2
  have hlen := ConLecheX86.Link.M3c.PropRdL.decodeList_length hl2
  exact ⟨E.getAppFn, E.getAppArgs, by rw [ConLeche.Expr.mkAppN_getApp]; exact hE, by omega⟩

end ConLecheX86.F2.Prove.Head
