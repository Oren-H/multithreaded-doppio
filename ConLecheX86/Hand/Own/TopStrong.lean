import ConLecheX86.Hand.Own.PinCells
import ConLecheX86.Hand.Own.WeakLemmas
import ConLecheX86.Hand.Own.Strong
import ConLecheX86.Isa.StrongBridgeSteps
import ConLecheX86.Isa.Statement2Bridge
import X86WP.Heap.Laws
import X86WP.Heap.Lend

open Kraken.X64

open X86WP.Heap X86WP.Heap.SepProp
open Kraken.X64.SysV Kraken.X64.Stack

namespace ConLecheX86.Hand.Own.TopStrong

open ConLecheX86.Check ConLecheX86.Hand.Own.Claim ConLecheX86.Hand.Own.Weak ConLecheX86.Hand.Own.PinCells
open ConLecheX86.Hand.Own.PinConst

/-- The record with a pin buffer of a call without one, at a text whose pin bytes `P` sit at `pn_data__bytes`. -/
def toOld [Kraken.Labels] (P : ByteArray) (a : Strong.CallArgs) : CallArgs :=
  ⟨a.inp, a.b, pnA, P, a.work, a.wlen⟩

/-- **The pin bytes `P` in the text's image**: `P` has `pnLen` bytes, at every placement its cells at `pnA` are a
read-only part of the image that may be taken without spending it, and they lie inside the image's addresses. -/
structure PinImage (P : ByteArray) (code ro : Program) : Prop where
  size : P.size = pnLen
  dup : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf P) ∗ textImage code ro k0 k1
  inImg : ∀ [Host] (k0 k1 : Nat), Code code k0 → Code ro k1 →
    ∀ x, V2.InBlock pnA P.size x → V2.ImageSet code ro k0 k1 x

/-! ## 1. The call and the return -/

theorem call_mono {d : Nat} {P Q : SepProp} {ra : Int64} {t : MachineData} (hPQ : P ⊢ Q)
    (h : Call d (Satisfies P) ra t) : Call d (Satisfies Q) ra t := by
  obtain ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, hsat0⟩ := h
  exact ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, Satisfies.mono hPQ hsat0⟩

theorem ret_mono {d : Nat} {P Q : SepProp} {ra : Int64} {t s : MachineData}
    (hPQ : ∀ m : Mem 64, m ⊨ P → m ⊨ Q) (h : Ret d (Satisfies P) ra t s) : Ret d (Satisfies Q) ra t s := by
  obtain ⟨hrsp, hdf, hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1, hsat1⟩ := h
  exact ⟨hrsp, hdf, hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1, hPQ _ hsat1⟩

section Placed

variable [Host] {P : ByteArray} {code ro : Program} {k0 k1 : Nat}

theorem pre_dup (hI : textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf P) ∗ textImage code ro k0 k1)
    (a : Strong.CallArgs) (R : SepProp) :
    Strong.callPre code ro k0 k1 a ∗ R ⊢ ConLecheX86.Check.callPre code ro k0 k1 (toOld P a) ∗ R := by
  refine sepConj_mono_left ?_
  simp only [Strong.callPre, ConLecheX86.Check.callPre, toOld]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right hI)) (Entails.of_eq ?_)
  simp only [sepConj_left_comm, sepConj_comm]

theorem preFold_dup (hI : textImage code ro k0 k1 ⊢ pointsToBytesRO pnA (bytesOf P) ∗ textImage code ro k0 k1)
    (a : Strong.CallArgs) (w : List (BitVec 8)) (R : SepProp) :
    Strong.callPreFold code ro k0 k1 a w ∗ R ⊢ V2.callPreFold code ro k0 k1 (toOld P a) w ∗ R := by
  refine sepConj_mono_left ?_
  simp only [Strong.callPreFold, V2.callPreFold, toOld]
  refine entails_trans (sepConj_mono_right hI) (Entails.of_eq ?_)
  simp only [sepConj_left_comm, sepConj_comm]

theorem postParse_drop (a : Strong.CallArgs) (w : List (BitVec 8)) (R : SepProp) (m : Mem 64)
    (h : m ⊨ V2.callPostParse code ro k0 k1 (toOld P a) w ∗ R) :
    m ⊨ Strong.callPostParse code ro k0 k1 a w ∗ R := by
  have e : V2.callPostParse code ro k0 k1 (toOld P a) w ∗ R
      = pointsToBytesRO pnA (bytesOf P) ∗ (Strong.callPostParse code ro k0 k1 a w ∗ R) := by
    simp only [V2.callPostParse, Strong.callPostParse, toOld, sepConj_left_comm, sepConj_comm]
  rw [e] at h
  exact Satisfies.drop_left h

theorem postFold_drop (a : Strong.CallArgs) (R : SepProp) (m : Mem 64)
    (h : m ⊨ V2.callPostFold code ro k0 k1 (toOld P a) ∗ R) : m ⊨ Strong.callPostFold code ro k0 k1 a ∗ R := by
  have e : V2.callPostFold code ro k0 k1 (toOld P a) ∗ R
      = pointsToBytesRO pnA (bytesOf P) ∗ (Strong.callPostFold code ro k0 k1 a ∗ R) := by
    simp only [V2.callPostFold, Strong.callPostFold, toOld, sepConj_left_comm, sepConj_comm]
  rw [e] at h
  exact Satisfies.drop_left h

/-! ## 2. The registers and the checked steps -/

theorem callInE_toOld (hsize : P.size = pnLen) {a : Strong.CallArgs}
    {t : MachineData} (h : Strong.CallIn a t) : CallInE (toOld P a) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, rfl, hsize, h3, h4, h5, hsize ▸ ConLecheX86.Hand.Own.PinConst.pnLen_lt, h6, h7⟩

theorem readSet_sub (hI : ∀ x, V2.InBlock pnA P.size x → V2.ImageSet code ro k0 k1 x) {a : Strong.CallArgs}
    {t : MachineData} {x : Nat} (h : V2.ReadSet code ro k0 k1 (toOld P a) t x) :
    Strong.ReadSet code ro k0 k1 a t x := by
  rcases h with hw | hi | hp | hg
  · exact Or.inl hw
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (hI x hp))
  · exact Or.inr (Or.inr hg)

theorem readSetFold_sub (hI : ∀ x, V2.InBlock pnA P.size x → V2.ImageSet code ro k0 k1 x) {a : Strong.CallArgs}
    {t : MachineData} {x : Nat} (h : V2.ReadSetFold code ro k0 k1 (toOld P a) t x) :
    Strong.ReadSetFold code ro k0 k1 a t x := by
  rcases h with hw | hp | hg
  · exact Or.inl hw
  · exact Or.inr (hI x hp)
  · exact Or.inr hg

theorem callStep_to (hI : ∀ x, V2.InBlock pnA P.size x → V2.ImageSet code ro k0 k1 x) {a : Strong.CallArgs}
    {t : MachineData} {s : MachineState} {p : MachineState → Prop}
    (h : V2.callStep code ro k0 k1 (toOld P a) t s p) : Strong.callStep code ro k0 k1 a t s p :=
  ConLecheX86.Check.StrongBridge.step1P_rd_mono (fun _ hx => readSet_sub hI hx) h

theorem foldStep_to (hI : ∀ x, V2.InBlock pnA P.size x → V2.ImageSet code ro k0 k1 x) {a : Strong.CallArgs}
    {t : MachineData} {s : MachineState} {p : MachineState → Prop}
    (h : V2.foldStep code ro k0 k1 (toOld P a) t s p) : Strong.foldStep code ro k0 k1 a t s p :=
  ConLecheX86.Check.StrongBridge.step1P_rd_mono (fun _ hx => readSetFold_sub hI hx) h

/-! ## 3. The returns -/

theorem returnedParse_to {Q : CallArgs → List (BitVec 8) → Prop} {a : Strong.CallArgs} {R : SepProp}
    {ra : Int64} {t : MachineData} {st : MachineState}
    (h : V2.ReturnedParse Q code ro k0 k1 (toOld P a) R ra t st) :
    Strong.ReturnedParse (fun a w => Q (toOld P a) w) code ro k0 k1 a R ra t st := by
  obtain ⟨h1, ⟨w, hw, hret, hp⟩, h3, h4, h5⟩ := h
  exact ⟨h1, ⟨w, hw, ret_mono (postParse_drop a w R) hret, hp⟩, h3, h4, h5⟩

theorem returnedFold_to (hpins : PinsOwn P) {a : Strong.CallArgs}
    {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : V2.ReturnedFold ClaimOwn code ro k0 k1 (toOld P a) R ra t st) :
    Strong.ReturnedFold Strong.ClaimAcc code ro k0 k1 a R ra t st := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, ret_mono (postFold_drop a R) h2, h3, h4,
    ConLecheX86.Hand.Own.Strong.claimAcc_of_claimOwnT hpins h5⟩

end Placed

/-! ## 4. The statement -/

/-- **The two-call form at `CallInE` gives the statement of the two calls at con-leche's own prelude and pin list**, at a
text that holds the pin bytes `P` whose pins are con-leche's pin list. -/
theorem twoStepStatementOf_of_W {P : ByteArray} {code ro : Program} (hP : PinImage P code ro)
    (hpins : PinsOwn P) (h : TwoStepOwnW CallInE code ro) :
    Strong.TwoStepStatementOf code ro := by
  obtain ⟨hcl, hp, hf, hG, hF⟩ := h
  refine ⟨hcl, hp, hf, fun h64 => ?_, fun h64 => ?_⟩
  · intro _ k0 k1 hc0 hc1
    obtain ⟨Q, hpar, hfold⟩ := hG h64 k0 k1 hc0 hc1
    refine ⟨fun a w => Q (toOld P a) w, ?_, ?_⟩
    · intro a R ra t hcall hin hap
      have hs := hpar (toOld P a) R ra t
        (call_mono (pre_dup (hP.dup k0 k1 hc0 hc1) a R) hcall)
        (callInE_toOld hP.size hin) hap
      exact ConLecheX86.Check.StrongBridge.eventually_trans_mono
        (fun _ _ hq => callStep_to (hP.inImg k0 k1 hc0 hc1) hq)
        (V2.eventually_post_mono (fun _ hst => returnedParse_to hst) hs)
    · intro a w R ra t hQ hw hcall hin hap
      have hs := hfold (toOld P a) w R ra t hQ hw
        (call_mono (preFold_dup (hP.dup k0 k1 hc0 hc1) a w R) hcall)
        (callInE_toOld hP.size hin) hap
      exact ConLecheX86.Check.StrongBridge.eventually_trans_mono
        (fun _ _ hq => foldStep_to (hP.inImg k0 k1 hc0 hc1) hq)
        (V2.eventually_post_mono (fun _ hst => returnedFold_to hpins hst) hs)
  · intro _ k0 k1 hc0 hc1
    obtain ⟨Q, hpar, hfold⟩ := hF h64 k0 k1 hc0 hc1
    refine ⟨fun a w => Q (toOld P a) w, ?_, ?_⟩
    · intro a R ra t hcall hin hap hout
      have hs := hpar (toOld P a) R ra t
        (call_mono (pre_dup (hP.dup k0 k1 hc0 hc1) a R) hcall)
        (callInE_toOld hP.size hin) hap hout
      exact ConLecheX86.Check.StrongBridge.firstReach_trans_mono
        (fun _ _ hq => callStep_to (hP.inImg k0 k1 hc0 hc1) hq)
        (V2.firstReach_post_mono (fun _ hst => returnedParse_to hst) hs)
    · intro a w R ra t hQ hw hcall hin hap hout
      have hs := hfold (toOld P a) w R ra t hQ hw
        (call_mono (preFold_dup (hP.dup k0 k1 hc0 hc1) a w R) hcall)
        (callInE_toOld hP.size hin) hap hout
      exact ConLecheX86.Check.StrongBridge.firstReach_trans_mono
        (fun _ _ hq => foldStep_to (hP.inImg k0 k1 hc0 hc1) hq)
        (V2.firstReach_post_mono (fun _ hst => returnedFold_to hpins hst) hs)

end ConLecheX86.Hand.Own.TopStrong
