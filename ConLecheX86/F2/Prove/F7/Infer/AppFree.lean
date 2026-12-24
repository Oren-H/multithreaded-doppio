import ConLecheX86.F2.Prove.F7.Infer.AppCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- An owned region is its first `i` bytes beside the rest, at the address `b` the rest starts at. -/
theorem mr_cons (a b : BitVec 64) (i n : Nat) (hab : b.toNat = a.toNat + i) (hn : i ≤ n)
    (htop : a.toNat + n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b (n - i) := by
  have := memRegion_split a i (n - i) (by omega)
  rw [show i + (n - i) = n by omega] at this
  rw [this]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The arm's buffer given back**: the stack area below `sp`, the six words of the frame at `sp .. sp + 40`, the `k` argument cells at `bp` (ending at
`sp + nd`) and the `nd - 48 - 4 k` bytes at `sp + 48` are the stack area below `sp + nd`. -/
theorem frame_free2 {lo sp bp : BitVec 64} {nd k : Nat} (L : List (BitVec 32)) (hL : L.length = k)
    (hbp : bp.toNat + 4 * k = sp.toNat + nd) (hk : 4 * k + 48 ≤ nd) (hlo : lo.toNat ≤ sp.toNat)
    (htop : sp.toNat + nd < 2 ^ 64) :
    memRegion lo (sp.toNat - lo.toNat) ∗ (memRegion sp 8 ∗ memRegion (sp + 8#64) 8 ∗
        memRegion (sp + 16#64) 8 ∗ memRegion (sp + 24#64) 8 ∗ memRegion (sp + 32#64) 8 ∗
        memRegion (sp + 40#64) 8 ∗ X86WP.Heap.pointsToWords32 bp L ∗
        memRegion (sp + 48#64) (nd - 48 - 4 * k)) ⊢
      memRegion lo (sp.toNat + nd - lo.toNat) := by
  have t8 : (sp + 8#64).toNat = sp.toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t16 : (sp + 16#64).toNat = (sp + 8#64).toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t24 : (sp + 24#64).toNat = (sp + 16#64).toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t32 : (sp + 32#64).toNat = (sp + 24#64).toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t40 : (sp + 40#64).toNat = (sp + 32#64).toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t48 : (sp + 48#64).toNat = (sp + 40#64).toNat + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [mr_cons lo sp (sp.toNat - lo.toNat) (sp.toNat + nd - lo.toNat) (by omega) (by omega) (by omega),
    show sp.toNat + nd - lo.toNat - (sp.toNat - lo.toNat) = 48 + (nd - 48) by omega,
    mr_cons sp (sp + 8#64) 8 (48 + (nd - 48)) t8 (by omega) (by omega),
    mr_cons (sp + 8#64) (sp + 16#64) 8 (48 + (nd - 48) - 8) t16 (by omega) (by omega),
    mr_cons (sp + 16#64) (sp + 24#64) 8 (48 + (nd - 48) - 8 - 8) t24 (by omega) (by omega),
    mr_cons (sp + 24#64) (sp + 32#64) 8 (48 + (nd - 48) - 8 - 8 - 8) t32 (by omega) (by omega),
    mr_cons (sp + 32#64) (sp + 40#64) 8 (48 + (nd - 48) - 8 - 8 - 8 - 8) t40 (by omega) (by omega),
    mr_cons (sp + 40#64) (sp + 48#64) 8 (48 + (nd - 48) - 8 - 8 - 8 - 8 - 8) t48 (by omega) (by omega),
    mr_cons (sp + 48#64) bp (nd - 48 - 4 * k) (48 + (nd - 48) - 8 - 8 - 8 - 8 - 8 - 8) (by omega) (by omega) (by omega),
    show 48 + (nd - 48) - 8 - 8 - 8 - 8 - 8 - 8 - (nd - 48 - 4 * k) = 4 * k by omega]
  have hw : X86WP.Heap.pointsToWords32 bp L ⊢ memRegion bp (4 * k) := by
    rw [← hL]; exact words32_region L bp (by omega)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw)))))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-- **A new stretch**: the first `i` arguments are given to the free bytes in front of them; the rest is the new stretch's. -/
theorem stretch {sp bp r : BitVec 64} {nd k i : Nat} (L : List (BitVec 32)) (hL : L.length = k)
    (hbp : bp.toNat + 4 * k = sp.toNat + nd) (hk : 4 * k + 48 ≤ nd) (htop : sp.toNat + nd < 2 ^ 64) (hi : i ≤ k) (hr : r.toNat = i) :
    X86WP.Heap.pointsToWords32 bp L ∗ memRegion (sp + 48#64) (nd - 48 - 4 * k) ⊢
      X86WP.Heap.pointsToWords32 (bp + r * 4#64) (L.drop i) ∗ memRegion (sp + 48#64) (nd - 48 - 4 * (k - i)) := by
  have t48 : (sp + 48#64).toNat = sp.toNat + 48 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : bp + r * 4#64 = bp + BitVec.ofNat 64 (4 * i) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr]; omega
  conv => lhs; rw [← List.take_append_drop i L]
  have hl : (L.take i).length = i := by rw [List.length_take]; omega
  rw [WordList.words32_append, hl, ← hb,
    mr_cons (sp + 48#64) bp (nd - 48 - 4 * k) (nd - 48 - 4 * (k - i)) (by omega) (by omega) (by omega),
    show nd - 48 - 4 * (k - i) - (nd - 48 - 4 * k) = 4 * i by omega]
  have hw : X86WP.Heap.pointsToWords32 bp (L.take i) ⊢ memRegion bp (4 * i) := by
    have := words32_region (L.take i) bp (by omega)
    rwa [hl] at this
  refine entails_trans (sepConj_mono_left (sepConj_mono_left hw)) ?_
  exact Entails.of_eq (by ac_rfl)

/-- The new stretch's cells, its first one apart. -/
theorem stretch_cons (p : BitVec 64) {args : List Handle} {i : Nat} (hi : i < args.length) :
    X86WP.Heap.pointsToWords32 p ((args.drop i).map (BitVec.ofNat 32)) =
      ((p ↦₃₂ BitVec.ofNat 32 (args.getD i 0)) ∗ X86WP.Heap.pointsToWords32 (p + 4#64) ((args.map (BitVec.ofNat 32)).drop (i + 1))) := by
  have hl : i < (args.map (BitVec.ofNat 32)).length := by simpa using hi
  rw [List.map_drop, List.drop_eq_getElem_cons hl, X86WP.Heap.pointsToWords32_cons, List.getElem_map, getD_eq hi]

/-- The new stretch's first argument alone. -/
theorem accOf_drop1 {args : List Handle} {i : Nat} (hi : i < args.length) : (accOf (args.drop i) 0 1).toArray = #[args.getD i 0] := by
  unfold accOf
  rw [List.drop_zero, Nat.sub_zero, List.drop_eq_getElem_cons hi, getD_eq hi]
  rfl

/-- The new stretch's first argument, from the frame. -/
theorem stretch_bp {sp bp r : BitVec 64} {nd i : Nat} {args : List Handle} (hbp : bp = sp + BitVec.ofNat 64 (nd - 4 * args.length)) (hk : 4 * args.length + 48 ≤ nd)
    (htop : sp.toNat + nd < 2 ^ 64) (hi : i ≤ args.length) (hr : r.toNat = i) :
    bp + r * 4#64 = sp + BitVec.ofNat 64 (nd - 4 * (args.drop i).length) := by
  rw [hbp, List.length_drop]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

/-- The new stretch's number of arguments, as the text takes it. -/
theorem stretch_len {r : BitVec 64} {i : Nat} {args : List Handle} (hk : args.length < 2 ^ 64) (hi : i ≤ args.length) (hr : r.toNat = i) :
    BitVec.ofNat 64 args.length - r = BitVec.ofNat 64 (args.length - i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hr]
  omega

end ConLecheX86.F2.Prove.F7.Infer.Body.App
