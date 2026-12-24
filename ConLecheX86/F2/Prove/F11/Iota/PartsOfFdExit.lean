import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfFdExit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G0 (cells32)

variable (T : TierI)

/-- **The `.idx` cut's run at `k = 0`**: after the field domains, the telescope and the arguments, every run of
`liftIdxArgs` on `args.take nIdx` gives the whole call's answer. -/
theorem doneAll_start {a : IArgs T PO} {tys : List Handle} {inner : Handle}
    (hst : StripOK T a tys inner) {fds : List Handle} {σj : RState}
    (hfd : DoneFd T (amtOf a) tys a.σ (nFOf a) fds σj)
    {tt : Nat × Handle} {σ2 : RState}
    (hpt : @piTele RState T.I coreWalkFuel inner σj = .ok (tt, σ2))
    {args : List Handle} {σ3 : RState}
    (hga : @getAppArgs RState T.I coreWalkFuel tt.2 σ2 = .ok (args, σ3)) :
    DoneAll T a fds tt args 0 [] σ3 := by
  obtain ⟨hi, hq, hs, hlen, -, -⟩ := hst
  have eq : a.a.rr.minors.getD a.a.i 0 = a.a.rr.minors[a.a.i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hq' : a.a.rr.minors[a.a.i] < a.a.rr.pre.length := by rw [← eq]; exact hq
  have hs' : @stripPis RState T.I a.a.rl.nfields (a.a.rr.pre[a.a.rr.minors[a.a.i]]) a.σ
      = .ok (some (tys, inner), a.σ) := by
    have e2 : a.a.rr.pre.getD (a.a.rr.minors.getD a.a.i 0) 0 = a.a.rr.pre[a.a.rr.minors[a.a.i]] := by
      rw [eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some]
    rw [← e2]; exact hs
  have hiota : @iotaPartsOfAtF2 RState T.I a.a.rr a.a.rP a.a.nIdx a.a.i a.a.rl a.σ =
      (@liftFieldDomsF2 RState T.I (amtOf a) tys 0 >>= fun fds =>
        kFd T a.a.rr (amtOf a) a.a.nIdx (nFOf a) inner fds) a.σ := by
    have e : amtOf a = a.a.rP - a.a.rr.minors[a.a.i] := by
      show a.a.rP - a.a.rr.minors.getD a.a.i 0 = _
      rw [eq]
    rw [e]
    exact po_some T hi hq' hs'
  intro r σ' h
  rw [List.drop_zero] at h
  rw [List.nil_append, hiota, RM.bind_ok (DoneFd.fin T hfd (Nat.le_of_eq hlen)), kFd_run T hpt hga h]

section Room

theorem roomIdx_start (a : IArgs T PO) (tys fds args : List Handle) (hf : fds.length = nFOf a) :
    RoomIdx T a tys fds args [] 0 =
      (IbRoom a.S a.rb (rtI a args.length) a.rl ∗ (RoomS T a tys ∗
        (((P0 a) ↦₆₄ FD0 a) ∗ ((P0 a + 8#64) ↦₆₄ BitVec.ofNat 64 (nFOf a)) ∗
          (((P0 a + 16#64) ↦₆₄ rtF a) ∗
            ((P0 a + 24#64) ↦₆₄ BitVec.ofNat 64 (min args.length a.a.nIdx)) ∗
            memRegion (P0 a + 32#64) 40)) ∗
        ((IbList (FD0 a) (cells32 fds) ∗
            memRegion (FD0 a + BitVec.ofNat 64 (4 * fds.length)) (round8 (4 * nFOf a) - 4 * fds.length)) ∗
          (IbList (rtF a) (cells32 args) ∗
            memRegion (rtF a + BitVec.ofNat 64 (4 * args.length))
              (round8 (4 * args.length) - 4 * args.length))))) := by
  have hr8 : round8 (4 * fds.length) = round8 (4 * nFOf a) := by rw [hf]
  have hz : rtF a + BitVec.ofNat 64 (4 * 0) = rtF a := by
    show rtF a + BitVec.ofNat 64 0 = rtF a
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold RoomIdx
  rw [hr8, List.drop_zero, hz]
  simp only [cells32, List.map_nil, IbList, X86WP.Heap.pointsToWords32_nil, emp_sepConj]

end Room

end ConLecheX86.F2.Prove.F11.Iota.PartsOf
