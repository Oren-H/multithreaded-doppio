import ConLecheX86.Prove.F11.BelowKeep.Levels
import ConLecheX86.F2.Flush.Below.IndRouteMk
import ConLecheX86.F2.Models.AliasSites

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.Levels

namespace ConLecheX86.Prove.F11.BelowKeep.LevelsMk

theorem substLsNodeWMk_extD {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Store}
    (hr : substLsNodeWMk st ks us ush = some (r, st')) (hD : ExtTop D st) : ExtTop D st' := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsW ks us st l = some (r, st') → ExtTop D st →
      ExtTop D st' :=
    fun hr hD => substLsW_extD ks us _ _ _ _ _ hr hD
  have hLl : ∀ {st st' : Store} {l : List Handle} {h : Handle} {D : Store}, st.internLsMk l = some (h, st') →
      ExtTop D st → ExtTop D st' :=
    fun hr hD => hD.trans (IndRouteMk.internMk_extTop hr)
  unfold substLsNodeWMk at hr
  dkX_walk

end ConLecheX86.Prove.F11.BelowKeep.LevelsMk
