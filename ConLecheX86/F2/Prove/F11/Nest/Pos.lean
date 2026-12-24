import ConLecheX86.F2.Prove.F11.Nest.PosOwn
import ConLecheX86.F2.Prove.F11.Nest.PosEntry80
import ConLecheX86.F2.Prove.F11.Nest.PosOcc80
import ConLecheX86.F2.Prove.F11.Nest.PosApp80
import ConLecheX86.F2.Prove.F11.Nest.PosCont
import ConLecheX86.F2.Prove.F11.Nest.PosHole
import ConLecheX86.F2.Prove.F11.Nest.PosHocc80
import ConLecheX86.F2.Prove.F11.Nest.PosHlen
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos

open_if_ns ConLecheX86.F2.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode

variable (T : TierI) [XHost]

/-- **The entry region.** -/
theorem r_entry {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) .entry :=
  ConLecheX86.F2.Prove.F11.Nest.Pos.r_entry80 T hk c nd f hnd hc hwh hno x R ra t

/-- **`ib_nest_pos__occ`: the `Π` arm and the branch to the spine.** The recursive call is at `fuel - 1`, so
`hself` is used at a strictly smaller fuel index. -/
theorem r_occ {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack) (hns : nd + 112 ≤ cStackSlack)
    (hself : ∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.occ u fw) :=
  ConLecheX86.F2.Prove.F11.Nest.Pos.r_occ80 T hk c nd f hnd hc hns hself hno hfv hi1 hab hpi x R ra t u fw

/-- **`ib_nest_pos__app`: the spine, its buffer, and the head's tag.** -/
theorem r_app {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.app u q fw) :=
  ConLecheX86.F2.Prove.F11.Nest.Pos.r_app80 T hk c nd f hnd hc hsl hsf x R ra t u q fw

/-- **`ib_nest_pos__cont`: the args descriptor and `ib_nest_cont`.** The call is at `fuel - 1`, so `hcont` is
used at a strictly smaller fuel index. -/
theorem r_cont {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack) (hns : nd + 112 ≤ cStackSlack)
    (hcont : ∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (x : IArgs T NPA) (hnw : nestW T (fun y : NPA => y.ns) x)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (n us : Handle) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.cont u q n us fw) :=
  ConLecheX86.F2.Prove.F11.Nest.PosCont.r_cont' T hk c nd f hnd hc hns hcont x hnw R ra t u q n us fw

/-- **`ib_nest_pos__hole`: the hole index and the root frame's holes.** -/
theorem r_hole {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hole u q i fw) :=
  ConLecheX86.F2.Prove.F11.Nest.PosHole.r_hole' T hk c nd f hnd hc x R ra t u q i fw

/-- **`ib_nest_pos__phole`: the PROG's holes.** -/
theorem r_phole {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.phole u q i fw) :=
  ConLecheX86.F2.Prove.F11.Nest.PosHole.r_phole' T hk c nd f hnd hc x R ra t u q i fw

/-- **`ib_nest_pos__hocc`: one round of the occurrence scan over the arguments.** -/
theorem r_hocc {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx j : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hocc u q i nIdx j fw) :=
  ConLecheX86.F2.Prove.F11.Nest.Pos.r_hocc80 T hk c nd f hnd hc hno x R ra t u q i nIdx j fw

/-- **`ib_nest_pos__hlen`: the argument count and the field kind.** -/
theorem r_hlen {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack)
    (x : IArgs T NPA) (R : SepProp) (ra : Int64) (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (i nIdx : Nat) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.hlen u q i nIdx fw) :=
  ConLecheX86.F2.Prove.F11.Nest.PosHlen.r_hlen' T hk c nd f hnd hc x R ra t u q i nIdx fw

/-! ## The composition -/

/-- **`ib_nest_pos` meets `npCf T nd f` at every placement of its blocks**, from the eleven regions: the cut
table's fixpoint (`Cuts.runs_label`) at the entry cut, whose registers are the entry state's and whose memory
is what System V hands a callee (`sysv_call_heap`). -/
theorem pos_meets_code {k : Nat} (hk : XInfixAt fnIbNestPos k) (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ cStackSlack) (hns : nd + 112 ≤ cStackSlack)
    (hself : ∀ g, g < f → (npCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_pos"))
    (hcont : ∀ g, g < f → (ncCf T nd g).Meets 0 (Kraken.Labels.label! "ib_nest_cont"))
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (cuts T c nd f x R ra t).runs_label
    (fun
      | .entry => r_entry T hk c nd f hnd hc hwh hno x R ra t
      | .occ u fw => r_occ T hk c nd f hnd hc hns hself hno hfv hi1 hab hpi x R ra t u fw
      | .app u q fw => r_app T hk c nd f hnd hc hsl hsf x R ra t u q fw
      | .mem u q n us i np fw => r_mem T hk c nd f hnd hc x R ra t u q n us i np fw
      | .cont u q n us fw => r_cont T hk c nd f hnd hc hns hcont x hargs.1.2 R ra t u q n us fw
      | .hole u q i fw => r_hole T hk c nd f hnd hc x R ra t u q i fw
      | .phole u q i fw => r_phole T hk c nd f hnd hc x R ra t u q i fw
      | .hargs u q i nIdx fw => r_hargs T hk c nd f hnd hc x R ra t u q i nIdx fw
      | .hocc u q i nIdx j fw => r_hocc T hk c nd f hnd hc hno x R ra t u q i nIdx j fw
      | .hlen u q i nIdx fw => r_hlen T hk c nd f hnd hc x R ra t u q i nIdx fw
      | .ret v σ' x' φ' rt' => r_ret T hk c nd f hnd hc x R ra t v σ' x' φ' rt')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem ib_nest_pos_meets_fuel' {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (c nd f : Nat) (hnd : 112 + c ≤ nd) (hc : c + 128 ≤ cStackSlack)
    (hns : nd + 112 ≤ cStackSlack)
    (hself : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd g).Meets 0
      (Kraken.Labels.label! "ib_nest_pos"))
    (hcont : ∀ g, g < f → (ConLecheX86.F2.Prove.F11.Nest.Pos.ncCf T nd g).Meets 0
      (Kraken.Labels.label! "ib_nest_cont"))
    (hwh : (ConLecheX86.F2.Prove.F7.whnfC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "whnf"))
    (hno : (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T c).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hi1 : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T c).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hab : (ConLecheX86.F2.Prove.F11.Nest.Pos.abs1IK T c).Meets 0 (Kraken.Labels.label! "abs1"))
    (hpi : (ConLecheX86.F2.Prove.F11.G4.mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (ConLecheX86.F2.Prove.F11.Nest.Pos.npCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_pos") := by
  obtain ⟨k2, hk2⟩ := at_ib_nest_pos hk
  exact pos_meets_code T hk2 c nd f hnd hc hns hself hcont hwh hno hfv hi1 hab hpi hsl hsf

end ConLecheX86.F2.Prove.F11.Nest.Pos
