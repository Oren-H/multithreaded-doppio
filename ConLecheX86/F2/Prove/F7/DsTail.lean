import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The frame of `defeq_stuck` with the return cell named from `rsp` at the cut (`t.rsp = sp + 40`): the form
the stepping tactic meets at the five pops and the `retq`. -/
def DsFrame (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (xi : KImg V) (φ : Nat) (w0 : BitVec 64) : SepProp :=
  (sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 40#64) ↦₆₄ ra.toBitVec) ∗
    (KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗
      memRegion x.lo (sp.toNat - x.lo.toNat)) ∗ R

theorem r_ret {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Bool) (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.ret v σ xi φ) := by
  have hb : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b12
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b9 ++
        (ConLecheX86.F2.Prove.F7.DefeqStuck.b10 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b10o) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b11).length) := X86WP.infix_append_right hk
  intro s hpre m hmem
  obtain ⟨hregs, hst, hM, hrax⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hra : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have harea : StackArea x.lo t.regs.rsp.toBitVec := hst.2.1.2.2
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hroom; unfold cStackSlack at h; lia
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have hm1 : m ⊨ DsFrame V x R ra t s.regs.rsp.toBitVec xi φ w0 := by
    simp only [DsFrame, DsMem] at hm0 ⊢
    rw [← hra]
    exact hm0
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b12) (l := "defeq_stuck__ret")
    (M := SepProp.Satisfies (DsFrame V x R ra t s.regs.rsp.toBitVec xi φ w0))
    hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key _ _) hm1 ?_
  simp only [DsFrame]
  xrun hk
  xend
  refine ds_ret V K (w0 := w0) hregs hst hM hrax ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_
  · rw [hra]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [DsMem]
    rw [hra]
    exact hm

theorem r_tr {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.tr σ xi φ) := by
  have hb11 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b11
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b9 ++
        (ConLecheX86.F2.Prove.F7.DefeqStuck.b10 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b10o)).length) := X86WP.infix_append_right (X86WP.infix_append_left hk)
  have hb12 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b12
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b9 ++
        (ConLecheX86.F2.Prove.F7.DefeqStuck.b10 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b10o)).length + ConLecheX86.F2.Prove.F7.DefeqStuck.b11.length) :=
    X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])
  intro s hpre m hmem
  obtain ⟨hregs, hst, hMt⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b11) (l := "defeq_stuck__true")
    (M := SepProp.Satisfies (DsMem V x R ra t s.regs.rsp.toBitVec xi φ w0))
    hb11 (X86WP.Loop.label_head hb11 rfl) (X86WP.Loop.fall_key _ _) hm0 ?_
  xrun hk
  refine X86WP.Loop.nil_exit (X86WP.Loop.label_head hb12 rfl) ?_
  xcut (Cut.ret true σ xi φ)
  case pre => exact ⟨hregs, hst, hMt, by decide⟩
  case mem => exact ⟨w0, hm⟩
  case meas => exact (by decide : (1 : Nat) < 5)

set_option maxHeartbeats 1000000 in
theorem r_irrel {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (hsi : (armC V K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (xi : KImg V) (φ : Nat) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) (.irrel σ xi φ) := by
  have hb10 : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.b10
      (k + (ConLecheX86.F2.Prove.F7.DefeqStuck.b0 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b1 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b4a ++
        ConLecheX86.F2.Prove.F7.DefeqStuck.b5 ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b6o ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6p ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6a ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6k ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6b ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b6m) ++ (ConLecheX86.F2.Prove.F7.DefeqStuck.b7 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7f ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7g ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7h ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7i ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b7j) ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b8 ++ ConLecheX86.F2.Prove.F7.DefeqStuck.b9).length) :=
    X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left hk)))
  intro s hpre m hmem
  obtain ⟨hregs, hst, htail⟩ := hpre
  obtain ⟨w0, hm0⟩ := hmem
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := hregs.1
  have hbx : s.regs.rbx.toBitVec.toNat = x.a.a := hregs.2.1
  have hbp : s.regs.rbp.toBitVec.toNat = x.a.b := hregs.2.2.1
  have hr12 : s.regs.r12.toBitVec.toNat = x.a.d := hregs.2.2.2.1
  have h14 : s.regs.r14 = t.regs.r14 := hregs.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hregs.2.2.2.2.2.1
  have hdf : s.df = false := hregs.2.2.2.2.2.2.1
  have hkept : Kept t s := hregs.2.2.2.2.2.2.2.1
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := hregs.2.2.2.2.2.2.2.2
  have hrlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hS, hB, ⟨-, -, -, hla, hlb⟩, hrep0, hφn, hφt, hlim, -⟩ := hst.1
  obtain ⟨hacc0, -, harea⟩ := hst.2.1
  have hrepσ : KRep V x.fe xi σ := hst.2.2.1
  have hgeo : KGeom V x.x xi := hst.2.2.2.1
  have hext : x.σ.store.Ext σ.store := hst.2.2.2.2.1
  have hφ : φ ≤ x.φ := hst.2.2.2.2.2.1
  have hpk : KPadsKept x.σ.store σ.store x.x.img xi.img := hst.2.2.2.2.2.2.1
  have hroom : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat := hst.2.2.2.2.2.2.2
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hroom; unfold cStackSlack at h; lia
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep0.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep0.1.wf
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hra : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr0, hsw0⟩ := harea.guard (slack := 40) (by lia)
  have hsr : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsw0
  have hm1 : m ⊨ DsFrame V x R ra t s.regs.rsp.toBitVec xi φ w0 := by
    simp only [DsFrame, DsMem] at hm0 ⊢
    rw [← hra]
    exact hm0
  refine X86WP.Loop.region_enter_at (b := ConLecheX86.F2.Prove.F7.DefeqStuck.b10) (l := "defeq_stuck__irrel")
    (M := SepProp.Satisfies (DsFrame V x R ra t s.regs.rsp.toBitVec xi φ w0))
    hb10 (X86WP.Loop.label_head hb10 rfl) (X86WP.Loop.fall_key _ _) hm1 ?_
  simp only [DsFrame]
  xrun hk
  xcallK2 hsi with { x with x := xi, σ := σ, φ := φ } (frame := F1)
  case hmem =>
    simp only [KAt, emp_sepConj]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨zx32 hbx ha32, zx32 hbp hb32, hr12, hla.ext hext, hlb.ext hext⟩
  case hrep => exact hrepσ
  case hn => exact Nat.le_trans hφ hφn
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
    lia
  case hacc => exact hacc0.of_geom hgeo
  case hxacc => trivial
  case harea =>
    have hbel := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hbel
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hG : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX : x.σ.store.Ext σ1.store := hext.trans hext1
    have hΦ : φ1 ≤ x.φ := Nat.le_trans hφ1 hφ
    have hRet : RetTail V K n x v1 σ1 := htail v1 σ1 hrun1
    simp only [KAt, emp_sepConj]
    xrun hk
    xend
    refine ds_ret V K (w0 := w0) hregs
      ⟨hst.1, hst.2.1, hrep1, hG, hX, hΦ, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hpk hext1_pk, hroom⟩
      hRet hres1 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_
    · rw [hra]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [DsMem]
      rw [hra]
      xsep hm

end ConLecheX86.F2.Prove.F7.DefeqStuck
