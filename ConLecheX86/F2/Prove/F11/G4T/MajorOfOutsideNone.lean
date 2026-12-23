import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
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
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf

/-- The TMAJ's 12 written cells are its 8 words. -/
theorem mn_tmaj_close (r : BitVec 64) (x0 y0 x1 y1 x2 y2 : BitVec 32) (w3 w4 w5 w6 : BitVec 64) (x7 y7 : BitVec 32) :
    (r ↦₆₄* [y0 ++ x0, y1 ++ x1, y2 ++ x2, w3, w4, w5, w6, y7 ++ x7]) =
      ((r ↦₃₂ x0) ∗ ((r + 4#64) ↦₃₂ y0) ∗ ((r + 8#64) ↦₃₂ x1) ∗ ((r + 12#64) ↦₃₂ y1) ∗
        ((r + 16#64) ↦₃₂ x2) ∗ ((r + 20#64) ↦₃₂ y2) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 32#64) ↦₆₄ w4) ∗
        ((r + 40#64) ↦₆₄ w5) ∗ ((r + 48#64) ↦₆₄ w6) ∗ ((r + 56#64) ↦₃₂ x7) ∗ ((r + 60#64) ↦₃₂ y7)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← cat32 r x0 y0, ← cat32 (r + 8#64) x1 y1, ← cat32 (r + 16#64) x2 y2, ← cat32 (r + 56#64) x7 y7]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- `a + (b - a) = b` when `a ≤ b` (no wrap). -/
theorem mn_add_diff {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64),
    Nat.add_sub_cancel' h]
  exact Nat.mod_eq_of_lt this

/-- The arguments read back from their u32 cells (each below `2^32`). -/
theorem mn_map_toNat : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 32) → (l.map (BitVec.ofNat 32)).map BitVec.toNat = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, List.cons.injEq]
    exact ⟨Nat.mod_eq_of_lt (h x (by simp)), mn_map_toNat l (fun y hy => h y (by simp [hy]))⟩

/-- A CTS record widened in the room: the bytes `[r0, r1)` before its leading bytes and `[q1, q2)` after its
trailing bytes join them. -/
theorem mn_cts_widen [XHost] (Loc : BitVec 64 → List Handle → Prop) (r0 r1 q1 q2 c : BitVec 64)
    (cs : List (CValH × Nat)) (cw : List (BitVec 64)) (hrep : CsRep cs cw)
    (hloc : ∀ j (hj : j < cs.length), Loc (cw.getD (3 * j + 2) 0#64) (cs[j]).1.lps)
    (h01 : r0.toNat ≤ r1.toNat) (h1c : r1.toNat ≤ c.toNat) (hcq : c.toNat + 8 + 8 * cw.length ≤ q1.toNat)
    (h12 : q1.toNat ≤ q2.toNat) :
    (memRegion r0 (r1.toNat - r0.toNat) ∗ memRegion r1 (c.toNat - r1.toNat) ∗
      (c ↦₆₄* (BitVec.ofNat 64 cs.length :: cw)) ∗
      memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length)) (q1.toNat - (c.toNat + 8 + 8 * cw.length)) ∗
      memRegion q1 (q2.toNat - q1.toNat)) ⊢ ConLecheX86.F2.Prove.F11.Nest.CtsOut Loc r0 q2 c cs := by
  unfold ConLecheX86.F2.Prove.F11.Nest.CtsOut
  refine Entails.sepExists_right cw ?_
  rw [pure_sepConj_of_true ⟨hrep, hloc, by omega, by omega⟩]
  have hc := c.isLt
  have hq := q2.isLt
  have he : (c + BitVec.ofNat 64 (8 + 8 * cw.length)).toNat = c.toNat + 8 + 8 * cw.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 + 8 * cw.length < 2 ^ 64)]
    omega
  have e1 : memRegion r0 (c.toNat - r0.toNat) =
      memRegion r0 (r1.toNat - r0.toNat) ∗ memRegion r1 (c.toNat - r1.toNat) :=
    region_cut _ _ _ _ _ (mn_add_diff h01) (by omega) (by omega)
  have e2 : memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length)) (q2.toNat - (c.toNat + 8 + 8 * cw.length)) =
      memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length)) (q1.toNat - (c.toNat + 8 + 8 * cw.length)) ∗
        memRegion q1 (q2.toNat - q1.toNat) := by
    refine region_cut _ _ _ _ _ ?_ (by omega) (by omega)
    have := mn_add_diff (a := c + BitVec.ofNat 64 (8 + 8 * cw.length)) (b := q1) (by rw [he]; omega)
    rw [he] at this
    exact this
  rw [e1, e2]
  exact Entails.of_eq (by ac_rfl)

/-- **The outside arm's `out`** (the none arm of `MajRest`): the TMAJ's 12 written cells at `rt`, the list `A` of
all the arguments at `rt + 64`, its pad, and the CTS record of `ib_nest_container` at `cA` widened to the room's top
`rt2` (its leading bytes from `topA`, its trailing bytes to `rt1`, then `ib_target_outside_inst`'s bytes
`[rt1, rt2)`). -/
theorem out_none [XHost] (a : Args) (st : MachineData) (rt cA rt1 rt2 : BitVec 64) (args : List Handle)
    (n nIdx I us : Nat) (cs : List (CValH × Nat)) (cw : List (BitVec 64))
    (x0 y0 x1 y1 x2 y2 x7 y7 : BitVec 32) (w5 : BitVec 64)
    (hx0 : x0.toNat = I) (hy0 : y0.toNat = us) (hx1 : x1.toNat = n) (hy1 : y1.toNat = nIdx)
    (hx2 : x2 = 0xFFFFFFFF#32) (hy2 : y2.toNat = a.pfvs.length) (hx7 : x7.toNat = cs.length) (hy7 : y7 = 0#32)
    (hw5 : w5 = 0#64) (hrax : st.regs.rax.toBitVec = rt)
    (hn : n ≤ args.length) (h32 : ∀ x ∈ args, x < 2 ^ 32)
    (hrep : CsRep cs cw)
    (hloc : ∀ j (hj : j < cs.length), ConLecheX86.F2.Prove.F11.Nest.LpsEnv a.E (cw.getD (3 * j + 2) 0#64) (cs[j]).1.lps)
    (htopA : (topA rt args.length).toNat = rt.toNat + 64 + round8 (4 * args.length))
    (hc1 : (topA rt args.length).toNat ≤ cA.toNat) (hc2 : cA.toNat + 8 + 8 * cw.length ≤ rt1.toNat)
    (h12 : rt1.toNat ≤ rt2.toNat) :
    (((rt ↦₃₂ x0) ∗ ((rt + 4#64) ↦₃₂ y0) ∗ ((rt + 8#64) ↦₃₂ x1) ∗ ((rt + 12#64) ↦₃₂ y1) ∗
      ((rt + 16#64) ↦₃₂ x2) ∗ ((rt + 20#64) ↦₃₂ y2) ∗ ((rt + 24#64) ↦₆₄ (rt + 64#64)) ∗
      ((rt + 32#64) ↦₆₄ (cA + 8#64)) ∗ ((rt + 40#64) ↦₆₄ w5) ∗ ((rt + 48#64) ↦₆₄ a.pfA) ∗
      ((rt + 56#64) ↦₃₂ x7) ∗ ((rt + 60#64) ↦₃₂ y7)) ∗
    IbList (rt + 64#64) (args.map (BitVec.ofNat 32)) ∗
    memRegion (rt + 64#64 + BitVec.ofNat 64 (4 * args.length)) (round8 (4 * args.length) - 4 * args.length) ∗
    memRegion (topA rt args.length) (cA.toNat - (topA rt args.length).toNat) ∗
    (cA ↦₆₄* (BitVec.ofNat 64 cs.length :: cw)) ∗
    memRegion (cA + BitVec.ofNat 64 (8 + 8 * cw.length)) (rt1.toNat - (cA.toNat + 8 + 8 * cw.length)) ∗
    memRegion rt1 (rt2.toNat - rt1.toNat)) ⊢
    out a { ind := I, lvls := us, ds := args.take n, nPc := n, nIdx := nIdx, ctors := cs, member := none,
            nfs := [], pfvs := a.pfvs } st rt rt2 := by
  have hr8 : 4 * args.length ≤ round8 (4 * args.length) := by unfold round8; omega
  have htA := (topA rt args.length).isLt
  have hr64 : (rt + 64#64).toNat = rt.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64).toNat = 64 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hr4 : (rt + 64#64 + BitVec.ofNat 64 (4 * args.length)).toNat = rt.toNat + 64 + 4 * args.length := by
    rw [BitVec.toNat_add, hr64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * args.length < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hpad : round8 (4 * args.length) - 4 * args.length =
      (topA rt args.length).toNat - (rt + 64#64 + BitVec.ofNat 64 (4 * args.length)).toNat := by
    rw [htopA, hr4]; omega
  have hlen : (args.map (BitVec.ofNat 32)).length = args.length := List.length_map _
  have htm : TmOK
      { ind := I, lvls := us, ds := args.take n, nPc := n, nIdx := nIdx, ctors := cs, member := none,
        nfs := [], pfvs := a.pfvs }
      [y0 ++ x0, y1 ++ x1, y2 ++ x2, rt + 64#64, cA + 8#64, w5, a.pfA, y7 ++ x7] := by
    refine { len := rfl, ind := ?_, lvls := ?_, npc := ?_, nidx := ?_, member := ?_, npfvs := ?_, nctors := ?_,
             nnfs := ?_, nds := ?_ }
    · show (BitVec.setWidth 32 (y0 ++ x0)).toNat = I
      rw [lo32_cat]; exact hx0
    · show (BitVec.setWidth 32 ((y0 ++ x0) >>> 32)).toNat = us
      rw [hi32_cat]; exact hy0
    · show (BitVec.setWidth 32 (y1 ++ x1)).toNat = n
      rw [lo32_cat]; exact hx1
    · show (BitVec.setWidth 32 ((y1 ++ x1) >>> 32)).toNat = nIdx
      rw [hi32_cat]; exact hy1
    · show BitVec.setWidth 32 (y2 ++ x2) = 0xFFFFFFFF#32
      rw [lo32_cat]; exact hx2
    · show (BitVec.setWidth 32 ((y2 ++ x2) >>> 32)).toNat = a.pfvs.length
      rw [hi32_cat]; exact hy2
    · show (BitVec.setWidth 32 (y7 ++ x7)).toNat = cs.length
      rw [lo32_cat]; exact hx7
    · show (BitVec.setWidth 32 ((y7 ++ x7) >>> 32)).toNat = ([] : List NestCtorNf).length
      rw [hi32_cat, hy7]; rfl
    · show (args.take n).length = n
      rw [List.length_take]; exact Nat.min_eq_left hn
  unfold out
  refine Entails.sepExists_right [y0 ++ x0, y1 ++ x1, y2 ++ x2, rt + 64#64, cA + 8#64, w5, a.pfA, y7 ++ x7] ?_
  rw [pure_sepConj_of_true ⟨htm, hrax, rfl, hw5, rfl, rfl, by omega⟩, mn_tmaj_close]
  refine sepConj_mono_right ?_
  unfold MajRest
  dsimp only
  refine Entails.sepExists_right (args.map (BitVec.ofNat 32)) (Entails.sepExists_right cA ?_)
  rw [pure_sepConj_of_true ⟨by rw [mn_map_toNat args h32], rfl, rfl, by rw [hr64, hlen]; omega⟩]
  refine sepConj_mono_right ?_
  rw [hlen, hpad]
  exact mn_cts_widen (ConLecheX86.F2.Prove.F11.Nest.LpsEnv a.E) (rt + 64#64 + BitVec.ofNat 64 (4 * args.length)) (topA rt args.length) rt1
    rt2 cA cs cw hrep hloc (by rw [hr4, htopA]; omega) hc1 hc2 h12

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
