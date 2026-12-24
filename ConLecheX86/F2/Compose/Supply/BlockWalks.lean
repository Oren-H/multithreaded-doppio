import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Compose.Supply.ZeroWords
import ConLecheX86.F2.Prove.Walk.WkClear
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.Hand.Memo.WkLook

open Kraken.X64

open X86WP (XHost)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost] [ZeroOK]

theorem look_ok : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns :=
  let ⟨_, hw⟩ := ZeroOK.keep
  let ⟨_, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WkCode.placed hw
  ⟨ConLecheX86.F2.Prove.Walk.Wn.Look.look_runsK q.look, let ⟨_, hf⟩ := q.full; ⟨_, hf.append_left⟩⟩

theorem clear_ok : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear") :=
  let ⟨_, hw⟩ := ZeroOK.keep
  let ⟨_, _, _, _, _, _, q⟩ := ConLecheX86.F2.Prove.Walk.WkCode.placed hw
  let ⟨_, hz⟩ := ZeroOK.nclear
  ConLecheX86.F2.Prove.Walk.Wn.turn_meets q.clear (ConLecheX86.F2.Prove.Walk.Wn.clear_meets hz ZeroOK.out)

theorem leaf_ok : ∃ k, X86WP.XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode k := look_ok.2

theorem bw_ok : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear") :=
  let ⟨_, hb⟩ := ZeroOK.bw
  ConLecheX86.F2.Prove.Walk.Wn.Key.bw_clear_meets hb clear_ok

end ConLecheX86.F2.Compose.Supply.ZeroWords
