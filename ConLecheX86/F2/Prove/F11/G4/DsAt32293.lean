import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.Prove.F11.DgenLaws110
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Prove.F11.G4.DsAt32293
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4

variable [XHost] (T : TierI)

def DsAt32 (y : IArgs T FireArgs32) (b : BitVec 64) (k : Nat) : Prop :=
  ∃ tm, InRO y.a.R y.a.m tm ∧ TmOK y.a.M tm ∧ Dgen.U32In y.a.R32 (tmDs tm) y.a.M.ds ∧
    b = tmDs tm + BitVec.ofNat 64 (4 * k)

/-- The four bytes of the `i`-th u32 of the `ds` list may be read, from the u32 chunks' own permission. -/
theorem ds_rd32 (y : IArgs T FireArgs32) (b : BitVec 64) (i : Nat) (h : DsAt32 T y b i)
    (hacc : Dgen.ROAcc32 y.a.R32) (hi : i < y.a.M.ds.length) : RdOK b 4 := by
  obtain ⟨tm, -, htm, ⟨ws, hin, hmap⟩, hb⟩ := h
  have hlen : ws.length = y.a.M.ds.length := by
    have e := congrArg List.length hmap; simpa using e
  have hn32 : y.a.M.ds.length < 2 ^ 32 := by
    rw [htm.nds, ← htm.npc]; exact (lo32 tm 1).isLt
  have hr := Dgen.gl_inRO32_rd hin hacc
  refine hr.within ?_
  rw [hb]
  have e : (tmDs tm + BitVec.ofNat 64 (4 * i) - tmDs tm).toNat = (4 * i) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (tmDs tm).isLt
    omega
  rw [e, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- A handle of the `ds` list is below `2 ^ 32`: it is a u32 cell of a chunk. -/
theorem ds_handle_lt32 (y : IArgs T FireArgs32) (b : BitVec 64) (i : Nat) (h : DsAt32 T y b i)
    (hi : i < y.a.M.ds.length) : y.a.M.ds.getD i 0 < 2 ^ 32 := by
  obtain ⟨tm, -, -, ⟨ws, -, hmap⟩, -⟩ := h
  have hlen : ws.length = y.a.M.ds.length := by
    have e := congrArg List.length hmap; simpa using e
  have hiw : i < ws.length := by omega
  have e : y.a.M.ds.getD i 0 = (ws[i]'hiw).toNat := by
    rw [← hmap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hiw),
      Option.getD_some, List.getElem_map]
  rw [e]
  exact (ws[i]'hiw).isLt

end ConLecheX86.F2.Prove.F11.G4.DsAt32293
