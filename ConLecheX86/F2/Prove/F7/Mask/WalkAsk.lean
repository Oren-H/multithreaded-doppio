import ConLecheX86.F2.Prove.F7.Mask.WalkRow
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Link ConLecheX86.Link.Head
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Mask
open_if_ns ConLecheX86.Prove

attribute [local xside] rdA rdAhi rdAlo wrA

section
variable [XHost] {V : KView} {np lv : Nat} {x : KArgs V WA} {t s : MachineData} {g : St V} {R : SepProp} {ra : Int64}

/-- The stack area below `b + 24` from the frame at `b`. -/
theorem frame_back {b : BitVec 64} {mm : DataMem} (hlo : x.lo.toNat ≤ b.toNat) (hb : b.toNat + 24 < 2 ^ 64) (hm : mm ⊨ MemF V x R ra t g b) :
    mm ⊨ memRegion (b + 24#64) 8 ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗ (x.a.A ↦₆₄* g.ws) ∗
      memRegion x.lo ((b + 24#64).toNat - x.lo.toNat)) ∗ R) := by
  have e : (b + 24#64).toNat = b.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e16 : (b + 16#64).toNat = b.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e8 : (b + 8#64).toNat = b.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) (by lia), show b + 24#64 - BitVec.ofNat 64 8 = b + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (b + 24#64).toNat - 8 = (b + 16#64).toNat by lia,
    memRegion_split_below (n := 8) (by lia), show b + 16#64 - BitVec.ofNat 64 8 = b + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (b + 16#64).toNat - 8 = (b + 8#64).toNat by lia,
    memRegion_split_below (n := 8) (by lia), show b + 8#64 - BitVec.ofNat 64 8 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (b + 8#64).toNat - 8 = b.toNat by lia]
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))) ?_
  xent

end

section Regions

variable [XHost] (W : KView) {k : Nat} (hk : XInfixAt code k) (np lv : Nat) (x : KArgs (KView.withEnv W) WA) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

/-- Refused. -/
theorem r_no (g : St (KView.withEnv W)) (w : MW) : (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.no g w) := by
  xenter hk
  obtain ⟨hP, hw, hE⟩ := hpre
  xrun hk
  xcut (.ret g false w)
  · exact ⟨hP.same, rfl, ⟨hP.len, fun h => absurd h (by decide), fun _ => hw⟩, hE⟩
  · exact hm
  · show 1 < 2; decide

/-- Walked. -/
theorem r_yes (g : St (KView.withEnv W)) (w : MW) : (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.yes g w) := by
  xenter hk
  obtain ⟨hP, hw, hE⟩ := hpre
  xrun hk
  xcut (.ret g true w)
  · exact ⟨hP.same, rfl, ⟨hP.len, fun _ => ⟨hw.area, hw.nx, hw.kept⟩, fun h => absurd h (by decide)⟩, hE⟩
  · exact hm
  · show 1 < 2; decide

/-- Refused for want of a kept answer. -/
theorem r_wait (g : St (KView.withEnv W)) (w : MW) : (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.wait g w) := by
  xenter hk
  obtain ⟨hP, hE⟩ := hpre
  have hl := hP.len
  have ha : AtW x.a.A (s.regs.rbp.toBitVec + 24#64) 3 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have hwr : WrOK (s.regs.rbp.toBitVec + 24#64) 8 := ha.wr hP.wr (by decide)
  simp only [Cut.mem, MemF]
  xrun hk
  xcut (.no { g with ws := g.ws.set 3 1#64 } { w with wait := true })
  · refine ⟨(hP.store (List.length_set ..)).same, ?_, hE⟩
    show (g.ws.set 3 1#64).getD 3 0#64 ≠ 0#64 ↔ true = true
    rw [getD_set_self _ (by lia)]
    exact ⟨fun _ => rfl, fun _ => by decide⟩
  · simp only [Cut.mem, MemF]; xsep hm
  · show 2 < 3; decide

/-- The end: the frame given back. -/
theorem r_ret (g : St (KView.withEnv W)) (b : Bool) (w : MW) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.ret g b w) := by
  xenter hk
  obtain ⟨hP, hax, hend, hE⟩ := hpre
  have hrsp := hP.rsp
  have hneed := hP.area.1
  have htl := t.regs.rsp.toBitVec.isLt
  have hfr := hP.frd
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hlo : x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by have := hP.need; unfold walkNeed at this; lia
  have hmem' : ∀ m, m ⊨ MemF _ x R ra t g s.regs.rsp.toBitVec → m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells (KView.withEnv W) x.S x.B g.xi ∗
      KnotWords x.S x.lim g.φ x.e ∗ (x.a.A ↦₆₄* g.ws) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m h
    rw [ht]; exact frame_back hlo (by lia) h
  simp only [Cut.mem, MemF]
  xrun hk
  xend
  exact walkC.out_ret b w g.ws g.σ g.xi g.φ (by rw [ht]; show s.regs.rsp.toBitVec + 32#64 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hP.df ⟨rfl, hP.bp, rfl, rfl, hP.e14, hP.e15⟩ hP.kept
    ⟨hE, hax, hend, hP.rep, hP.geom, hP.ext, hP.fuelx, hP.pads⟩ (hmem' _ hm)

/-- A proof behind a new comparison's start: walked; behind a field: refused. -/
theorem r_proof (g : St (KView.withEnv W)) (w : MW) (L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.proof g w L p) := by
  xenter hk
  obtain ⟨hP, hS, hn, hf, hl⟩ := hpre
  have hlen := hP.len
  have h4 : AtW x.a.A (s.regs.rbp.toBitVec + 32#64) 4 0 := ⟨by rw [hP.rbp], by decide, by decide⟩
  have h31 : AtW x.a.A (g.ws.getD 4 0#64 + 248#64) (frameAt lv + 31) 0 := by rw [hS.frame]; exact frame_at _ hS.area.lv (i := 31) (by decide)
  have hr4 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := h4.rd hP.rd (by decide)
  have hr31 : RdOK (g.ws.getD 4 0#64 + 248#64) 8 := h31.rd hP.rd (by decide)
  have hlt := h31.lt
  have hpl := hS.place
  simp only [Cut.mem, MemF]
  xrun hk
  · rename_i he
    xcut (.no g w)
    · refine ⟨hP.same, ?_, hf ?_⟩
      · rw [hS.area.wait.1, hS.area.wait.2]; simp
      · cases p with
        | loop => exact absurd rfl hl
        | field => rfl
        | new => exact absurd he hpl.2
    · simp only [Cut.mem, MemF]; exact hm
    · show 2 < 3; decide
  · rename_i he
    xcut (.yes g w)
    · refine ⟨hP.same, hS.toWalkS, hn ?_⟩
      cases p with
      | loop => exact absurd rfl hl
      | new => rfl
      | field => rw [show g.ws.getD (frameAt lv + 31) 0#64 = 32#64 from hpl] at he; exact absurd he (by decide)
    · simp only [Cut.mem, MemF]; exact hm
    · show 2 < 3; decide

/-- The arguments as questions from the first one on. -/
theorem r_q (g : St (KView.withEnv W)) (w : MW) (L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.q g w L p) := by
  xenter hk
  obtain ⟨hP, hS, hE⟩ := hpre
  xrun hk
  xcut (.ql g w L false 0)
  · refine ⟨hP.same, hS.toWalkS, hS.r13, hS.args, ?_, rfl, hE⟩
    show s.regs.r13.toBitVec - 1#64 = BitVec.ofNat 64 L.length - 1#64
    rw [← hS.r13, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact hm
  · show 8 + 2 * L.length < 100
    have := hS.args.1; lia

/-- The arguments as questions from the last one on. -/
theorem r_qlast (g : St (KView.withEnv W)) (w : MW) (L : List MV) (p : MF) :
    (cuts W np lv x R ra t).Region ((walkC (KView.withEnv W) walkM np lv).Outcome 0 x R ra t) (.qlast g w L p) := by
  xenter hk
  obtain ⟨hP, hS, hE⟩ := hpre
  have hL := hS.args.1
  xrun hk
  xcut (.ql g w L.reverse true 0)
  · refine ⟨hP.same, hS.toWalkS, by rw [List.length_reverse]; exact hS.r13, ?_, rfl, rfl, hE⟩
    refine ⟨by rw [List.length_reverse]; lia, fun i hi => ?_⟩
    rw [List.length_reverse] at hi
    have h := hS.args.2 (L.length - 1 - i) (by lia)
    rw [show L.length - 1 - (L.length - 1 - i) = 0 + i by lia] at h
    rw [List.getElem_reverse]
    exact h
  · exact hm
  · show 8 + 2 * L.reverse.length < 100
    rw [List.length_reverse]; lia

end Regions

end ConLecheX86.F2.Prove.F7.Mask
