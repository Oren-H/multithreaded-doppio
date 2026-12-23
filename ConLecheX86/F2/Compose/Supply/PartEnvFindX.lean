import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F9.CrAll
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrCompound
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrFinal
import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Prove.F9.CrGo
import ConLecheX86.F2.Prove.F9.CrGoCompose
import ConLecheX86.F2.Prove.F9.CrMark
import ConLecheX86.F2.Prove.F9.CrMarkB
import ConLecheX86.F2.Prove.F9.CrMiss
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrSecond
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrTop
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.EnvFindXCall
open_if_ns ConLecheX86.Compose

open X86WP (XHost XInfixAt)
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)

variable {code ro : Program}

theorem envFindX_at_call [XHost] [HostOf code ro]
    (hf : ConLecheX86.Text.F2.fn.env_find <:+: code) :
    F2.Prove.F9.Cr.envFindXL.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) hf
  exact F2.Prove.F9.Cr.envFindXL_eq ▸ F2.Prove.Env.EnvFindX.env_find_meetsX hk

end ConLecheX86.F2.Compose.EnvFindXCall
