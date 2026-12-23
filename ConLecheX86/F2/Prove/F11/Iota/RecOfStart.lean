import ConLecheX86.F2.Prove.F11.Iota.RecOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfStart
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.F2.Prove.F11.Iota.RecOfC

/-! ## The record at `j = 0` -/

/-- **The loop invariant on the first turn**: nothing is dropped yet, so the cells `[0, |args|)` all still hold
what `spine_fill` wrote and the family about `ps` is vacuous. -/
theorem loop_start_rec {rt : BitVec 64} {ws : List (BitVec 64)} {R : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args : List Handle} {nIdx : Nat}
    (hrec : SegRec rt ws R 7)
    (hnpre : segW rt ws (R + 8) = pre.length) (hpre : SegList rt ws (segW rt ws R) pre)
    (hnmin : segW rt ws (R + 24) = minors.length) (hmin : SegList rt ws (segW rt ws (R + 16)) minors)
    (hus : segW rt ws (R + 32) = us) (hnpar : segW rt ws (R + 48) = args.length - nIdx)
    (hle : rt.toNat ≤ segW rt ws (R + 40)) (hal : segW rt ws (R + 40) % 4 = 0)
    (hfit : segW rt ws (R + 40) + 4 * args.length ≤ rt.toNat + 8 * ws.length)
    (hfill : ∀ i (hi : i < args.length), segU32 ws ((segW rt ws (R + 40) - rt.toNat) / 4 + i) = args[i]) :
    LoopRec rt ws R pre minors us args [] nIdx 0 :=
  ⟨hrec, hnpre, hpre, hnmin, hmin, hus, hnpar, hle, hal, hfit,
    fun _ hi => absurd hi (by simp), fun i hi _ => hfill i hi⟩

theorem loop_start_disj {rt : BitVec 64} {ws : List (BitVec 64)} {R : Nat} {pre : List Handle}
    {minors : List Nat}
    (hhdr : R + 56 ≤ segW rt ws (R + 40))
    (hpre : segW rt ws R + 4 * pre.length ≤ segW rt ws (R + 40))
    (hmin : segW rt ws (R + 16) + 4 * minors.length ≤ segW rt ws (R + 40)) :
    Disj rt ws R pre minors := ⟨hhdr, hpre, hmin⟩

/-! ## The model at `j = 0` -/

variable (T : TierI)

theorem loop_start_done (hI : ILaw T.I) {a : IArgs T IR} {g : G T}
    {doms : List Handle} {rest body hd dom dh n : Handle} {k : Nat} {σ1 σ2 : RState}
    (hs1 : (@stripPis RState T.I (IR.rP a.a.ci) a.a.ci.cv.type : AM RState _) a.σ
      = .ok (some (g.pre, rest), σ1))
    (hw : IR.mI a.a.ci - IR.rP a.a.ci + 1 < 2 ^ 64)
    (hs2 : (@stripPis RState T.I (IR.mI a.a.ci - IR.rP a.a.ci + 1) rest : AM RState _) σ1
      = .ok (some (doms, body), σ2))
    (hfn : (@getAppFn RState T.I coreWalkFuel body : AM RState Handle) σ2 = .ok (hd, σ2))
    (hv : σ2.store.viewE? hd = some (.bvar k))
    (hnIdx : IR.mI a.a.ci - IR.rP a.a.ci = g.nIdx)
    (hmf : (@minorsFromF2 RState T.I g.pre (IR.rP a.a.ci + g.nIdx - k) 0 : AM RState (List Nat)) σ2
      = .ok (g.minors, a.σ))
    (hdom : doms[g.nIdx]? = some dom)
    (hfn2 : (@getAppFn RState T.I coreWalkFuel dom : AM RState Handle) a.σ = .ok (dh, a.σ))
    (hv2 : a.σ.store.viewE? dh = some (.const n g.us))
    (hga : (@getAppArgs RState T.I coreWalkFuel dom : AM RState (List Handle)) a.σ = .ok (g.args, a.σ)) :
    Done T a g := by
  intro qs σf hmapM
  rw [iro_major (I := T.I) (cv := a.a.ci.cv) (mI := IR.mI a.a.ci) (rP := IR.rP a.a.ci)
      (pre := g.pre) (doms := doms) (rest := rest) (body := body) (hd := hd) (k := k)
      hI hs1 hw hs2 hfn hv,
    hnIdx,
    irm_some (I := T.I) (pre := g.pre) (doms := doms) (nIdx := g.nIdx) (rP := IR.rP a.a.ci) (k := k)
      (mins := g.minors) (dom := dom) (dh := dh) (n := n) (us := g.us) (args := g.args)
      hI hmf hdom hfn2 hv2 hga]
  rm_simp [hmapM]

end ConLecheX86.F2.Prove.F11.Iota.RecOfStart
