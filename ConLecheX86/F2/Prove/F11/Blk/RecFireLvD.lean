import ConLecheX86.M4b.Install
import ConLecheX86.F2.Prove.F11.Blk.RecFireLv
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.RecFireLvD

namespace ConLecheX86.F2.Prove.F11.Blk.RecFireLvD
open_if_ns ConLecheX86.Prove.F11.Blk.RecFireLvD
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Blk.RecFireLv (amBind_ok_inv)
variable {σ : Type} [IndCtx σ]

/-- **The levels of a `.nested` fire are a level-list node of the call's store.** -/
theorem recFire_nested_lvls {p : BlockShape} {rc : RecShape} {s s' : σ} {lv ps : List Handle}
    (h : @recFireF2 σ _ p rc s = .ok (.nested lv ps, s')) : ∃ us, (IndCtx.store s).viewLs? us = some lv := by
  unfold recFireF2 at h
  split at h
  all_goals first | (cases h; done) | skip
  obtain ⟨q, s1, h1, hA⟩ := amBind_ok_inv h
  clear h
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.stripPis_keep _ h1
  try dsimp only at hA
  split at hA
  all_goals first | (cases hA; done) | skip
  obtain ⟨t, s2, h2, hB⟩ := amBind_ok_inv hA
  clear hA
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.tagOf_keep h2
  try dsimp only at hB
  split at hB
  all_goals first | (cases hB; done) | skip
  obtain ⟨o, s3, h3, hC⟩ := amBind_ok_inv hB
  clear hB
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.viewBind_keep h3
  try dsimp only at hC
  split at hC
  all_goals first | (cases hC; done) | skip
  obtain ⟨hd, s4, h4, hD⟩ := amBind_ok_inv hC
  clear hC
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.getAppFn_keep _ h4
  try dsimp only at hD
  obtain ⟨t2, s5, h5, hE⟩ := amBind_ok_inv hD
  clear hD
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.tagOf_keep h5
  try dsimp only at hE
  split at hE
  all_goals first | (cases hE; done) | skip
  obtain ⟨o2, s6, h6, hF⟩ := amBind_ok_inv hE
  clear hE
  obtain rfl := ConLecheX86.Prove.F11.Blk.RecFireLvD.viewConst_keep h6
  try dsimp only at hF
  split at hF
  all_goals first | (cases hF; done) | skip
  obtain ⟨lvls, s7, h7, hG⟩ := amBind_ok_inv hF
  clear hF
  obtain ⟨hv, rfl⟩ := ConLecheX86.Prove.F11.Blk.RecFireLvD.viewLs_run h7
  try dsimp only at hG
  obtain ⟨args, s8, -, hH⟩ := amBind_ok_inv hG
  clear hG
  try dsimp only at hH
  obtain ⟨pss, s9, -, hI⟩ := amBind_ok_inv hH
  clear hH
  obtain ⟨he, -⟩ := ConLecheX86.Prove.F11.Blk.RecFireLvD.pure_keep hI
  cases he
  exact ⟨_, hv⟩

end ConLecheX86.F2.Prove.F11.Blk.RecFireLvD
