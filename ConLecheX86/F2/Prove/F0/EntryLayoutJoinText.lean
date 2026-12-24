import ConLecheX86.F2.Prove.F0.EntryLayoutJoin
import ConLecheX86.F2.Prove.F0.EntryLayoutJoinCodeText
import ConLecheX86.F2.Prove.F0.LayoutJoinMText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit Args clamp_eq cellsAt_perm cellsAt_append)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

variable [XHost]

theorem entry_layout_join_meets : EntryLayoutJoinMeets := fun hk =>
  entryLayoutJoin_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.F0.LayoutJoin
