import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.LitKnot
import ConLecheX86.Prove.F7.LitOkModel
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge.LitKnot

variable [XHost]

omit [XHost] in
theorem findNameF2_hit
    (hnameH : ∀ {s : RState} {n : ConLeche.Name} {h : Handle}, s.store.WF → s.store.decodeN h = some n →
      (Red.nameHF2 n).run s = .ok (h, s))
    {s : RState} (hwf : s.store.WF) {V : EnvV} {n : ConLeche.Name} {h : Handle}
    (hd : s.store.decodeN h = some n) : (Red.findNameF2 V n).run s = .ok (V.findV s.store h, s) := by
  unfold Red.findNameF2 Red.findC
  refine ConLecheX86.Prove.F7.Slc.run_bind_eq (hnameH hwf hd) ?_
  simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind]

omit [XHost] in
theorem natLitHF2_run
    (hnameH : ∀ {s : RState} {n : ConLeche.Name} {h : Handle}, s.store.WF → s.store.decodeN h = some n →
      (Red.nameHF2 n).run s = .ok (h, s))
    {s : RState} (hwf : s.store.WF) {V : EnvV} {hs : List (BitVec 32)}
    (hn : ConLecheX86.Prove.F7.LitOk.NamesAt s.store hs ConLecheX86.Prove.F7.LitOk.natSlots) :
    (Red.natLitHF2 V).run s =
      .ok (ConLecheX86.Prove.F7.LitOk.found s.store V hs ConLecheX86.Prove.F7.LitOk.natSlots, s) := by
  have h3 := hn (3, ConLeche.natName) (by simp [ConLecheX86.Prove.F7.LitOk.natSlots])
  have h4 := hn (4, ConLeche.natZeroName) (by simp [ConLecheX86.Prove.F7.LitOk.natSlots])
  have h5 := hn (5, ConLeche.natSuccName) (by simp [ConLecheX86.Prove.F7.LitOk.natSlots])
  unfold Red.natLitHF2
  refine ConLecheX86.Prove.F7.Slc.run_bind_eq (findNameF2_hit hnameH hwf h3) ?_
  refine ConLecheX86.Prove.F7.Slc.run_bind_eq (findNameF2_hit hnameH hwf h4) ?_
  refine ConLecheX86.Prove.F7.Slc.run_bind_eq (findNameF2_hit hnameH hwf h5) ?_
  simp [ConLecheX86.Prove.F7.LitOk.found, ConLecheX86.Prove.F7.LitOk.natSlots, StateT.run, Pure.pure, StateT.pure,
    Except.pure, Bool.and_assoc]

/-! ## The kept cells with `S_LIT_RES` split off -/

/-! ## The lift -/

end ConLecheX86.F2.Compose.Bridge.LitKnot
