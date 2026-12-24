import ConLecheX86.Hand.Memo.RangeCuts
import ConLecheX86.F2.Models.Head.ForceLink
import ConLecheX86.F2.Prove.Walk.ClassRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumIn ShutAt Shut0)

/-- Everything but the caller's frame may be any memory: what a give-up leaves. -/
theorem af_base {P R : SepProp} : P ∗ R ⊢ anyHeap ∗ R := sepConj_mono_left (SepProp.entails_anyHeap _)

theorem af_cons {P Q R : SepProp} (h : Q ⊢ anyHeap ∗ R) : P ∗ Q ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (SepProp.entails_anyHeap _)

/-- **A stored range below the saturation is the term's own.** -/
theorem bounded_lbr {st : Store} (hwf : st.WF) {e : Handle} {E : Expr} (hd : st.decodeE e = some E) (hs : st.lbr e < satLbr) {m : Nat} :
    E.looseBVarsBounded m = true ↔ st.lbr e ≤ m := by
  rw [(ConLecheX86.Link.lbr_spec hwf hd).2 hs]; exact ConLecheX86.Link.Head.bounded_iff

/-- The shut values of the call as those of an array that holds others in front. -/
theorem shut_whole {V : Tables2} {x : Args V} {b : Nat} (lows : List (BitVec 32)) (h : Shut0 x.st x.args x.vs.length b) (hb : b ≤ x.vs.length) :
    Shut0 x.st (arrOf (lows ++ x.vs)) (lows ++ x.vs).length b := by
  intro i hi w hw
  refine h i hi w ?_
  rw [← hw]
  have e : (lows ++ x.vs).length - 1 - i = lows.length + (x.vs.length - 1 - i) := by rw [List.length_append]; omega
  rw [e]
  simp only [arrOf, Args.args, List.map_append, List.getElem?_toArray]
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left]

/-- A header's range field as the text loads it. -/
theorem range_load (u : BitVec 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (u >>> 16)))).toNat = u.toNat / 2 ^ 16 % 2 ^ 16 := by
  have := u.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- What the text loads is the term's stored range. -/
theorem range_lbr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr} (hd : st.decodeE c = some E) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD c 0#32 >>> 16)))).toNat = st.lbr c := by
  rw [range_load]; exact hdr_lbr hok hd

/-- `cmpl $65535, range; je` not taken: the range is a number. -/
theorem range_known {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr} (hd : st.decodeE c = some E)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD c 0#32 >>> 16)) == 65535#32) = false) : st.lbr c < satLbr := by
  have h1 := hdr_lbr hok hd
  have h2 : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD c 0#32 >>> 16))).toNat = st.lbr c := by
    rw [← range_lbr hok hd]
    simp only [BitVec.toNat_setWidth]; omega
  have h3 : st.lbr c ≠ 65535 := fun e => by
    have : BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD c 0#32 >>> 16)) = 65535#32 := BitVec.eq_of_toNat_eq (by rw [h2, e]; rfl)
    rw [this] at h; exact absurd h (by decide)
  unfold satLbr; omega

/-- A node that is not cut has a stored range above the depth. -/
theorem lbr_above {st : Store} {e d : Nat} (hd : d < satLbr) (hc : lbrCut st e d = false) : d < st.lbr e := by
  refine Nat.lt_of_not_le fun h => ?_
  have : lbrCut st e d = true := by
    simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.lt_of_le_of_lt h hd, h⟩
  rw [this] at hc; exact absurd hc (by decide)

/-- **The text's test of the root**: `subq depth, range; cmpq count, range; ja` not taken. -/
theorem rootIn_test {V : Tables2} {x : Args V} {t : MachineData} (hd : t.regs.rcx.toBitVec.toNat < satLbr)
    (hc : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false) (hs : x.st.lbr t.regs.rdi.toBitVec.toNat < satLbr) {dx rg cx : BitVec 64}
    (hdx : dx.toNat = x.vs.length) (hcx : cx.toNat = t.regs.rcx.toBitVec.toNat) (hrg : rg.toNat = x.st.lbr t.regs.rdi.toBitVec.toNat) (h : dx.ult (rg - cx) = false) :
    RootIn x t := by
  refine ⟨hs, ?_⟩
  have h1 := lbr_above hd hc
  have h2 : (rg - cx).toNat = x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat := by
    rw [← hrg, ← hcx] at h1 ⊢
    have := rg.isLt
    rw [BitVec.toNat_sub]; omega
  simp only [BitVec.ult, decide_eq_false_iff_not, h2, hdx] at h
  omega

/-- With at most 32 values a root that passes the test has a range below the saturation: from the caller's word on the depth. -/
theorem rootIn_kept {V : Tables2} {x : Args V} {t : MachineData} (hwf : x.st.WF) {E : Expr} (hdec : x.st.decodeE t.regs.rdi.toBitVec.toNat = some E)
    (hd : t.regs.rcx.toBitVec.toNat < satLbr) (hc : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false) (h0 : x.vs.length ≠ 0)
    (h32 : x.vs.length ≤ 32) (hsh : ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat) {dx rg cx : BitVec 64}
    (hdx : dx.toNat = x.vs.length) (hcx : cx.toNat = t.regs.rcx.toBitVec.toNat) (hrg : rg.toNat = x.st.lbr t.regs.rdi.toBitVec.toNat) (h : dx.ult (rg - cx) = false) :
    RootIn x t := by
  refine rootIn_test hd hc ?_ hdx hcx hrg h
  rcases hsh.2 h0 hd with hz | hs
  · have h1 := lbr_above hd hc
    have h2 : (rg - cx).toNat = x.st.lbr t.regs.rdi.toBitVec.toNat := by
      rw [← hrg] at h1 ⊢
      have := rg.isLt
      rw [BitVec.toNat_sub, hcx, hz]; omega
    simp only [BitVec.ult, decide_eq_false_iff_not, h2, hdx] at h
    unfold satLbr; omega
  · exact hs

/-- The size mark below 240 is a height class below 15. -/
theorem cls_of_mark {us : List (BitVec 32)} {e : Nat} (h : (markOf us e).toNat < 240) : cls us e < 15 :=
  ConLecheX86.F2.Prove.Walk.cls_of_byte (by simp only [BitVec.ult, decide_eq_true_eq]; exact h)

variable [XHost]

/-- **What the walks ask, at `b` = the root's stored range less the depth.** -/
theorem RootIn.bound {V : Tables2} {dm dd : Nat} {g : Gh} {x : Args V} {t : MachineData} (hF : FactsN V dm dd g x t) (h : RootIn x t) :
    x.E.looseBVarsBounded (t.regs.rcx.toBitVec.toNat + (x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat)) = true ∧
      x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat ≤ g.B ∧
      Shut0 x.st x.args x.vs.length (x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat) := by
  obtain ⟨-, ⟨hok, -, -, -, -, -, hdec, -, -, ⟨-, hnin, -, -, hsh⟩, -, -, -, -⟩, -⟩ := hF
  obtain ⟨hs, hk⟩ := h
  refine ⟨(bounded_lbr hok.wf hdec hs).mpr (by omega), ?_, ?_⟩
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := hnin
    have h3 := (bounded_lbr hok.wf hdec hs).mp h1
    simp only [Gh.args] at h2 h3
    omega
  · have h1 : Shut0 x.st x.args x.vs.length (min _ _) := hsh.1
    rwa [Nat.min_eq_left hk] at h1

end ConLecheX86.F2.Prove.Kept.RangeMF3
