import ConLecheX86.F2.Prove.F11.G4T.MajorOfCmp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11

/-- Two lists with the same first `n` entries (pointwise, `getD`) have the same `take n`. -/
theorem take_eq_of_getD {l1 l2 : List Nat} {n : Nat} (h1 : n ≤ l1.length) (h2 : n ≤ l2.length)
    (h : ∀ i, i < n → l1.getD i 0 = l2.getD i 0) : l1.take n = l2.take n := by
  apply List.ext_getElem
  · simp only [List.length_take]; omega
  · intro i hi1 hi2
    simp only [List.length_take] at hi1
    have hi : i < n := by omega
    have := h i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l1.length by omega),
      List.getElem?_eq_getElem (show i < l2.length by omega), Option.getD_some] at this
    simp only [List.getElem_take]
    exact this

section Model

variable (T : TierI)

theorem memok_model {a : Args} {fe : EnvV} {σ : RState} {g : Sp} {j : Nat} (hwf : σ.store.WF)
    (hm32 : a.mty < 2 ^ 32) (hsp : SpOK σ.store a.mty g) (hfi : a.p.memberNames.findIdx? (· == g.I) = some j)
    (hpl : ParamLvlsAt σ.store a.p.lps a.lv) (hus : g.us = a.lv) (hnpa : a.p.nP ≤ g.args.length)
    (hnp : a.p.nP ≤ a.fvs.length) (hpre : ∀ i, i < a.p.nP → g.args.getD i 0 = a.fvs.getD i 0) :
    ∃ ms : MemberShape, a.p.members[j]? = some ms ∧ model T a fe σ = .ok (memberM a g.I g.us j ms, σ) := by
  obtain ⟨hA, hF, -⟩ := spine_model T hwf hm32 hsp.1 hsp.2.1 hsp.2.2.1
  obtain ⟨hjl, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
  have hj : j < a.p.members.length := by simpa [BlockShape.memberNames] using hjl
  exact ⟨a.p.members[j], List.getElem?_eq_getElem hj,
    model_member T hwf hA hF hsp.2.2.2 hfi (List.getElem?_eq_getElem hj) hpl hus (take_eq_of_getD hnpa hnp hpre)⟩

end Model

/-! ## The TMAJ the text writes -/

def memokTm (a : Args) (rcx r8 r9 rdx r10 : BitVec 64) (j : Nat) : List (BitVec 64) :=
  let ms5 := (a.mw.drop (5 * j)).take 5
  [BitVec.setWidth 32 r8 ++ BitVec.setWidth 32 rcx,
   BitVec.setWidth 32 (ms5.getD 1 0#64 >>> 32) ++ BitVec.setWidth 32 r9,
   BitVec.setWidth 32 (BitVec.ofNat 64 a.pfvs.length) ++ BitVec.setWidth 32 rdx,
   r10,
   a.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (ms5.getD 2 0#64 >>> 0)) * 24#64,
   0#64,
   a.pfA,
   0#32 ++ BitVec.setWidth 32 (ms5.getD 2 0#64 >>> 32)]

theorem cat_lo (x y : BitVec 32) : (BitVec.setWidth 32 (y ++ x)).toNat = x.toNat := by
  rw [lo32_cat]

theorem cat_hi (x y : BitVec 32) : (BitVec.setWidth 32 ((y ++ x) >>> 32)).toNat = y.toNat := by
  rw [hi32_cat]

theorem sw32_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 r).toNat = n := by
  rw [BitVec.toNat_setWidth, hr]; exact Nat.mod_eq_of_lt hn

theorem memok_tmok {a : Args} {I us j : Nat} {ms : MemberShape} {rcx r8 r9 rdx r10 : BitVec 64}
    (hI : rcx.toNat = I) (hI32 : I < 2 ^ 32) (hus : r8.toNat = us) (hus32 : us < 2 ^ 32)
    (hr9 : r9.toNat = a.p.nP) (hnP32 : a.p.nP < 2 ^ 32) (hdx : rdx.toNat = j) (hjk : j < a.p.k)
    (hk32 : a.p.k < 2 ^ 32) (hr10 : r10 = a.fvA) (hms : a.p.members[j]? = some ms) (hmsi : MsNIdx a.p a.mw)
    (hmsc : MsNCtors a.p a.mw) (hpf : a.pfvs.length < 2 ^ 32) (hnp : a.p.nP ≤ a.fvs.length) :
    TmOK (memberM a I us j ms) (memokTm a rcx r8 r9 rdx r10 j) ∧
      tmPfvs (memokTm a rcx r8 r9 rdx r10 j) = a.pfA ∧ tmNfs (memokTm a rcx r8 r9 rdx r10 j) = 0#64 ∧
      (memberM a I us j ms).pfvs = a.pfvs ∧ (memberM a I us j ms).nfs = [] ∧
      (∃ ms' : MemberShape, a.p.members[j]? = some ms' ∧ (memberM a I us j ms).ctors = ms'.ctors ∧
        (memberM a I us j ms).ds = a.fvs.take a.p.nP ∧ tmDs (memokTm a rcx r8 r9 rdx r10 j) = a.fvA ∧
        tmCtors (memokTm a rcx r8 r9 rdx r10 j) =
          shCtors a.hdr + BitVec.ofNat 64 (24 * (msCtor0 a.mw j).toNat)) := by
  have hjl : j < a.p.members.length := hjk
  have hmsj : a.p.members[j] = ms := by
    rw [List.getElem?_eq_getElem hjl] at hms; exact Option.some.inj hms
  have hwl : a.mw.length = 5 * a.p.k := hmsi.1
  have hw1 := ms_word a.mw j 1 (by omega) (by omega)
  have hw2 := ms_word a.mw j 2 (by omega) (by omega)
  have hni := hmsi.2 j hjl
  have hnc := hmsc.2 j hjl
  rw [hmsj] at hni hnc
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, ⟨ms, hms, rfl, rfl, hr10, ?_⟩⟩
  ·
    show (BitVec.setWidth 32 (BitVec.setWidth 32 r8 ++ BitVec.setWidth 32 rcx)).toNat = I
    rw [cat_lo]; exact sw32_toNat hI hI32
  ·
    show (BitVec.setWidth 32 ((BitVec.setWidth 32 r8 ++ BitVec.setWidth 32 rcx) >>> 32)).toNat = us
    rw [cat_hi]; exact sw32_toNat hus hus32
  ·
    show (BitVec.setWidth 32 (BitVec.setWidth 32 (((a.mw.drop (5 * j)).take 5).getD 1 0#64 >>> 32) ++
      BitVec.setWidth 32 r9)).toNat = a.p.nP
    rw [cat_lo]; exact sw32_toNat hr9 hnP32
  ·
    show (BitVec.setWidth 32 ((BitVec.setWidth 32 (((a.mw.drop (5 * j)).take 5).getD 1 0#64 >>> 32) ++
      BitVec.setWidth 32 r9) >>> 32)).toNat = ms.nIdx
    rw [cat_hi, hw1]; exact hni
  ·
    show BitVec.setWidth 32 (BitVec.setWidth 32 (BitVec.ofNat 64 a.pfvs.length) ++ BitVec.setWidth 32 rdx) ≠
        0xFFFFFFFF#32 ∧
      (BitVec.setWidth 32 (BitVec.setWidth 32 (BitVec.ofNat 64 a.pfvs.length) ++ BitVec.setWidth 32 rdx)).toNat = j
    rw [lo32_cat]
    have h1 : (BitVec.setWidth 32 rdx).toNat = j := sw32_toNat hdx (by omega)
    refine ⟨fun h => ?_, h1⟩
    have := congrArg BitVec.toNat h
    rw [h1] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  ·
    show (BitVec.setWidth 32 ((BitVec.setWidth 32 (BitVec.ofNat 64 a.pfvs.length) ++ BitVec.setWidth 32 rdx) >>>
      32)).toNat = a.pfvs.length
    rw [cat_hi]
    exact sw32_toNat (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hpf
  ·
    show (BitVec.setWidth 32 (0#32 ++ BitVec.setWidth 32 (((a.mw.drop (5 * j)).take 5).getD 2 0#64 >>> 32))).toNat =
      ms.ctors.length
    rw [cat_lo, hw2]; exact hnc
  ·
    show (BitVec.setWidth 32 ((0#32 ++ BitVec.setWidth 32 (((a.mw.drop (5 * j)).take 5).getD 2 0#64 >>> 32)) >>>
      32)).toNat = ([] : List NestCtorNf).length
    rw [cat_hi]; rfl
  ·
    show (a.fvs.take a.p.nP).length = a.p.nP
    rw [List.length_take]; omega
  ·
    show a.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (((a.mw.drop (5 * j)).take 5).getD 2 0#64 >>> 0)) *
        24#64 = a.hdr.getD 7 0#64 + BitVec.ofNat 64 (24 * (BitVec.setWidth 32 (a.mw.getD (5 * j + 2) 0#64)).toNat)
    rw [BitVec.ushiftRight_zero, hw2]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hlt := (BitVec.setWidth 32 (a.mw.getD (5 * j + 2) 0#64)).isLt
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hlt ⊢
    omega

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
