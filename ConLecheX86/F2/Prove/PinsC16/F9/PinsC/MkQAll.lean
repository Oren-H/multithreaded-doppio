import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DmCertCheckModel
import ConLecheX86.F2.Prove.F9.PinsC.QStepAll

open Kraken.X64

open ConLeche ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck

variable [X86WP.XHost]

/-- **`MkQ T` at every tables view `T`**. -/
theorem mkQ_all (T : ConLecheX86.Prove.Store.Tables2) : MkQ T := by
  intro x f a h st' img' hq hmk hok hg htab
  obtain ⟨hq', hss⟩ := ConLecheX86.F2.Prove.F9.PinsC.SCA.qStep_all T x (.app f a) st' img' x.tv h rfl hq hmk hok
    htab hg (fun w hw => by
      simp [ConLecheX86.F2.Prove.F9.PinsC.cacheWordsQ2, ConLecheX86.Model.Node.small] at hw)
    (ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.app f a)) hq.img rfl (fun _ h => by cases h) hmk hg)
  exact ⟨hq', rfl, rfl, hss, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, id, rfl⟩

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmCertCheck
