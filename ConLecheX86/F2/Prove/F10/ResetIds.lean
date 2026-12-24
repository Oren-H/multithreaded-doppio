import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F10.ResetIds (IdsRoom grantPad sat_open3 wpS_open3 mapOK_one mapOK_empty)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.ResetIds

variable [XHost]

/-- `st_mk_nanon()` over the other tables: M1's `mkNAnon` (no arguments). -/
abbrev mkNAnonVC (V : Tables2) : Contract (MkArgs2 V) := mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkNAnon2)

/-- `st_mk_lzero()` over the other tables: M1's `mkLZero` (no arguments). -/
abbrev mkLZeroVC (V : Tables2) : Contract (MkArgs2 V) := mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2)

omit [XHost] in
/-- An interned node's handle is a u32. -/
theorem intern_lt {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v)
    (hw : 0 < v.words) (hi : st.intern2 v = some (h, st')) : h < 2 ^ 32 := by
  obtain ⟨hwf', -, hN, -⟩ := ConLecheX86.Link.intern2_spec hwf hk hi
  unfold Store.node? at hN
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.1 hN
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw)
    (Nat.le_trans (Nat.le_trans (hwf'.span h ent he).2 hwf'.top_le) hwf'.cap_le)

end ConLecheX86.F2.Prove.F10.ResetIds
