import ConLecheX86.F2.Prove.F11.NestN.Pos
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.NestN.PosText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc OutsCells nkCode)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive AlA shCtors ShapeHdr AbsA)
open ConLecheX86.F2.Prove.F11.G2 (allocIC absC)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)

variable [XHost] (T : TierI)

theorem pos_meets_of_entry {k : Nat} (hk : XInfixAt PosCode.code k) (nd : Nat)
    (huni : (uniC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (hR1 : ∀ (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData),
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T nd a R ra t).Region ((posC T nd).Outcome 0 a R ra t) .entry) :
    (posC T nd).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T nd x R ra t).runs_label
    (fun
      | .entry => hR1 x R ra t
      | .ctor g A B => r_ctor T hk nd x R ra t g A B
      | .kind g A e B w0 => r_kind T hk nd huni x R ra t g A e B w0)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- **`ib_check_positivity` meets `posC`, at `NctxStated.ib_check_positivity_meets`' statement**, given the entry
region (`hR1`) at that statement's reservation: the placement at the pinned text (`PosCode.code_eq_text`), the six
callees' contracts and the stack bounds exactly as there (only `ib_nest_uniform`'s is used here; the others are
the entry region's). -/
theorem ib_check_positivity_meets_of_entry {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_positivity k)
    (n0 n1 n2 n3 : Nat) (_hn1 : n1 + 64 ≤ cStackSlack) (_hn2 : n2 + 64 ≤ cStackSlack)
    (huni : (uniC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform"))
    (_hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hroot : (rootC T).Meets 0 (Kraken.Labels.label! "ib_nest_root"))
    (_hz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T n1).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (_hle : (lvlEquivK T n2).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (_hab : (absC T n3).Meets 0 (Kraken.Labels.label! "ib_abs_ctor_sorts"))
    (hR1 : ∀ (a : IArgs T PsA) (R : SepProp) (ra : Int64) (t : MachineData),
      (ConLecheX86.F2.Prove.F11.NestN.Nctx.cuts T (max n0 (max n1 (max n2 (64 + n3)))) a R ra t).Region
        ((posC T (max n0 (max n1 (max n2 (64 + n3))))).Outcome 0 a R ra t) .entry) :
    (posC T (max n0 (max n1 (max n2 (64 + n3))))).Meets 0 (Kraken.Labels.label! "ib_check_positivity") := by
  have hk' : XInfixAt PosCode.code k := by rw [code_eq_text_f2]; exact hk
  exact pos_meets_of_entry T hk' _ huni hR1

end ConLecheX86.F2.Prove.F11.NestN.Nctx
