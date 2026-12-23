import ConLecheX86.F2.Prove.F11.Iota.RecOfRecBytes
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Iota.RecOfModel

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Iota.RecBytes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open X86WP X86WP.Heap X86WP.Heap.SepProp
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G2.AbsSorts (memRegion_join)

/-- **The second list's base as a BitVec equation**, from the `toNat` one the callee's `out` fact gives. The
area's pure fact reads `rt2.toNat = (rt + 56).toNat + round8 (4 * |vs|)`;
`rec_two_lists` asks for `rt2 = rt + 56 + ofNat (round8 (4 * |vs|))`. The two differ by a wrap, which the room's
own bound rules out: everything here lies under `a.rl < 2 ^ 64`. -/
theorem rt2_of_toNat {rt rt2 : BitVec 64} {n : Nat}
    (h : rt2.toNat = (rt + 56#64).toNat + n) (h56 : (rt + 56#64).toNat = rt.toNat + 56)
    (hfit : rt.toNat + 56 + n < 2 ^ 64) :
    rt2 = rt + 56#64 + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h56, h, h56]
  omega

theorem region_split_two {rt rt2 rt' : BitVec 64} {n m : Nat}
    (h2 : rt2 = rt + 56#64 + BitVec.ofNat 64 n)
    (hlen : rt'.toNat - rt.toNat = 56 + n + m) (hfit : 56 + n + m ≤ 2 ^ 64) :
    memRegion rt (rt'.toNat - rt.toNat)
      = memRegion rt 56 ∗ memRegion (rt + 56#64) n ∗ memRegion rt2 m := by
  have e1 : memRegion (rt + 56#64) n ∗ memRegion rt2 m = memRegion (rt + 56#64) (n + m) :=
    memRegion_join (rt + 56#64) n m rt2 h2 (by omega)
  have e2 : memRegion rt 56 ∗ memRegion (rt + 56#64) (n + m) = memRegion rt (56 + (n + m)) :=
    memRegion_join rt 56 (n + m) (rt + 56#64) (by first | rfl | bv_omega) (by omega)
  rw [hlen, e1, e2, Nat.add_assoc]

/-- `region_split_two` taking the context as it stands, as `rec_span_two_toNat` does: the two callees' `out`
facts in their `toNat` form and the room's bound, with no arithmetic at the call site. -/
theorem region_split_two_toNat {rt rt2 rt' : BitVec 64} {vs ws : List (BitVec 32)}
    (h56 : (rt + 56#64).toNat = rt.toNat + 56)
    (h2 : rt2.toNat = (rt + 56#64).toNat + round8 (4 * vs.length))
    (h3 : rt'.toNat = rt2.toNat + round8 (4 * ws.length))
    (hfit : rt'.toNat < 2 ^ 64) :
    memRegion rt (rt'.toNat - rt.toNat)
      = memRegion rt 56 ∗ memRegion (rt + 56#64) (round8 (4 * vs.length)) ∗
        memRegion rt2 (round8 (4 * ws.length)) :=
  region_split_two (rt2_of_toNat h2 h56 (by omega)) (by omega) (by omega)

theorem tag_ne_one_of_byte_ne {n : Nat} {w : BitVec n} {v : ConLecheX86.Model.NodeE}
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 w)
      = BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e v)))
    (hz : (BitVec.setWidth 8 w == 1#8) = false) :
    ConLecheX86.Prove.Store.tagOf (.e v) ≠ 1 := by
  intro h
  rw [h] at htag
  have h8 : BitVec.setWidth 8 w = 1#8 := by
    apply BitVec.eq_of_toNat_eq
    have hc := congrArg BitVec.toNat htag
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hc ⊢
    omega
  rw [h8] at hz
  exact absurd hz (by decide)

section Model

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

theorem iro_none3_of_byte [I : IndCtx RState] (hI : F2.Prove.F11.Iota.ILaw I)
    {cv : CValH} {mI rP : Nat} {σ0 σ1 σ2 : RState} {pre doms : List Handle}
    {rest body hd : Handle} {v : NodeE} {n : Nat} {w : BitVec n}
    (hs1 : (stripPis rP cv.type : AM RState _) σ0 = .ok (some (pre, rest), σ1))
    (hw : mI - rP + 1 < 2 ^ 64)
    (hs2 : (stripPis (mI - rP + 1) rest : AM RState _) σ1 = .ok (some (doms, body), σ2))
    (hfn : (getAppFn coreWalkFuel body : AM RState Handle) σ2 = .ok (hd, σ2))
    (hv : σ2.store.viewE? hd = some v)
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 (tagOf (.e v)))
    (hz : (BitVec.setWidth 8 w == 1#8) = false) :
    (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ0 = .ok (none, σ2) :=
  RecOf.iro_none3 hI hs1 hw hs2 hfn hv
    (not_bvar_of_tag_ne_one (tag_ne_one_of_byte_ne htag hz))

end Model

end ConLecheX86.F2.Prove.F11.Iota.RecBytes
