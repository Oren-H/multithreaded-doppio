import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepHeadBWalk
import ConLecheX86.F2.Prove.F7.StepHeadBDone
import ConLecheX86.F2.Prove.F7.StepHeadBFind
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
import ConLecheX86.Hand.Prove.F7.LazyRec
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop
open ConLecheX86.F2.Prove.F7.Step hiding contS b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code Callees Cut cuts CutMem FrameS r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsV

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- The dispatch with neither side unfoldable: the cut sits at `lazy_delta__stop`, where the step's result
cut `.out .. .unknown` sits too; the region reaches it without an instruction (`Runs.done`): the model's step is
`.unknown` (`step_ff`), the pair is still in `rbx`, `rbp`, the state, image and fuel are kept, the memory is the same
assertion. -/
theorem s_disp_ff (n : Nat) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (post : MachineState → Prop) (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64))
    (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K UW n xL R ra t).Region post (.s y g w u (.disp sl false hintA hA false hintB hB φc)) := by
  intro s hpre m hmem
  obtain ⟨hctx, h13, hcom, hlen, hbx, hbp, hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  refine Runs.done (Or.inr ⟨.s y g w u (.out sl y.σ y.x φc .unknown), rfl, ⟨?_, hmem⟩, ?_⟩)
  · exact ⟨hctx, h13, hcom, hlen, ls_ff hHA.2.2.1 hHB.2.2.1,
      ⟨hbx, hbp, ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩⟩, hrep,
      ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩
  · show _ < _
    dsimp only [cuts, sMeas]
    lia

set_option maxHeartbeats 4000000 in
theorem s_disp_ft {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl false hintA hA true hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hSA0 := hSA
  obtain ⟨e0, e3, e4, e5⟩ := hSA
  have hSB0 := hSB
  obtain ⟨e1, e6, e7, e8⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlhA
  have hwf := hrep.1.wf
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨nx, hnx, hsox⟩ := hc.stepc.sox
  xrun hk
  scallK hsox with
    (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨y.a.a, y.a.b⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F1)
  case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB15
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbx, hbp, hla, hlb⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hacc1 := hacc.of_geom hgeo1
    have hva1 := hext1.viewE? hva
    have hsp1 := span_of_viewE hrep1.1 hva1
    have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happA
    have hlX1 := hla.ext hext1
    obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
    have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact hwB
    have hi0 : (sl.getD 0 0#64).toNat = hA := by
      rw [e0]; simp only [BitVec.toNat_ofNat]; lia
    have hiL : (sl.getD 0 0#64).toNat < x1.img.us.length := by rw [hi0]; lia
    have ht1 := tag8 hrep1.1.arena hva1
    simp only [KAt, KCells, StoreCells2]
    rw [← h15s]
    xrun hk
    ·
      obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
      subst ho
      xcut (.s y g w u (.quick (sl.set 0 0#64) σ1 x1 φ1 r' y.a.b 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩,
          (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hr1, hbp, hrl, hlb.ext hext1,
          ls_ft_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          headZ_cleared (by lia),
              (by rw [X86WP.Heap.getD_set_ne sl (i := 0) (j := 1) 0#64 0#64 (by decide)]; exact SlHeads.headZ1 V hslh hext1 hrep1), (Nat.le_trans hφ1 hφ)⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      have htag : BitVec.setWidth 8 (x1.img.us.getD (sl.getD 0 0#64).toNat 0#32) = 11#8 := by assumption
      rw [hi0, ht1, tag8_eq_iff _ _ (by decide : 11 < 32)] at htag
      have hp : headIsProjH y.a.a σ1 = .ok (true, σ1) := by
        rw [headIsProj_tag happ1 hva1, htag]; rfl
      scallK hc.stepc.knot with
        (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.a, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
      case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbx, rfl, h12, hlX1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have h2_32 := hres2.2.lt32 hrep2.1.wf
        xrun hk
        all_goals first
        |
          have heq : BitVec.setWidth 32 s.regs.rbx.toBitVec = BitVec.setWidth 32 s2.regs.rax.toBitVec := by assumption
          have hr' : r' = y.a.a := ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mp heq).symm
          subst hr'
          xcut (.s y g w u (.limB sl σ2 x2 φ2 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              (by first | rfl | decide | simp), (by decide), ls_ft_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        |
          have hne : (BitVec.setWidth 32 s.regs.rbx.toBitVec == BitVec.setWidth 32 s2.regs.rax.toBitVec) = false := by assumption
          have hne' : r' ≠ y.a.a := fun h => by
            rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mpr h.symm)
          xcut (.s y g w u (.quick (sl.set 0 0#64) σ2 x2 φ2 r' y.a.b 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩,
              (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hres2.1, hbp, hres2.2, hlb.ext (hext1.trans hext2),
              ls_ft_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              headZ_cleared (by lia),
                  (by rw [X86WP.Heap.getD_set_ne sl (i := 0) (j := 1) 0#64 0#64 (by decide)]; exact SlHeads.headZ1 V hslh (hext1.trans hext2) hrep2), (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      have hne : (BitVec.setWidth 8 (x1.img.us.getD (sl.getD 0 0#64).toNat 0#32) == 11#8) = false := by assumption
      rw [hi0, ht1] at hne
      have hnp : headIsProjH y.a.a σ1 = .ok (false, σ1) := by
        rw [headIsProj_tag happ1 hva1]
        have : tagOf (.e va) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
        rw [beq_eq_false_iff_ne.mpr this]
      xcut (.s y g w u (.limB sl σ1 x1 φ1 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by first | rfl | decide | simp), (by decide), ls_ft_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huB⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_disp_tf {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K UW n xL R ra t).Region ((lazyLC V K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl true hintA hA false hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hSA0 := hSA
  obtain ⟨e0, e3, e4, e5⟩ := hSA
  have hSB0 := hSB
  obtain ⟨e1, e6, e7, e8⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhB
  have hwf := hrep.1.wf
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  obtain ⟨nx, hnx, hsox⟩ := hc.stepc.sox
  xrun hk
  scallK hsox with
    (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, ⟨y.a.b, y.a.a⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F1)
  case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB15
  case hregs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hbp, hbx, hlb, hla⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlo
  case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hacc1 := hacc.of_geom hgeo1
    have hvb1 := hext1.viewE? hvb
    have hsp1 := span_of_viewE hrep1.1 hvb1
    have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happB
    have hlX1 := hlb.ext hext1
    obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
    have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact hwB
    have hi0 : (sl.getD 1 0#64).toNat = hB := by
      rw [e1]; simp only [BitVec.toNat_ofNat]; lia
    have hiL : (sl.getD 1 0#64).toNat < x1.img.us.length := by rw [hi0]; lia
    have ht1 := tag8 hrep1.1.arena hvb1
    simp only [KAt, KCells, StoreCells2]
    rw [← h15s]
    xrun hk
    ·
      obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
      subst ho
      xcut (.s y g w u (.quick (sl.set 1 0#64) σ1 x1 φ1 y.a.a r' 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩,
          (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hbx, hr1, hla.ext hext1, hrl,
          ls_tf_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          (by rw [X86WP.Heap.getD_set_ne sl (i := 1) (j := 0) 0#64 0#64 (by decide)]; exact SlHeads.headZ0 V hslh hext1 hrep1),
              headZ_cleared (by lia), (Nat.le_trans hφ1 hφ)⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      have htag : BitVec.setWidth 8 (x1.img.us.getD (sl.getD 1 0#64).toNat 0#32) = 11#8 := by assumption
      rw [hi0, ht1, tag8_eq_iff _ _ (by decide : 11 < 32)] at htag
      have hp : headIsProjH y.a.b σ1 = .ok (true, σ1) := by
        rw [headIsProj_tag happ1 hvb1, htag]; rfl
      scallK hc.stepc.knot with
        (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim, ⟨y.a.b, false, y.a.d⟩⟩ : KArgs V HFD) (frame := F2)
      case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbp, rfl, h12, hlX1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφn)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have h2_32 := hres2.2.lt32 hrep2.1.wf
        xrun hk
        all_goals first
        |
          have heq : BitVec.setWidth 32 s.regs.rbp.toBitVec = BitVec.setWidth 32 s2.regs.rax.toBitVec := by assumption
          have hr' : r' = y.a.b := ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mp heq).symm
          subst hr'
          xcut (.s y g w u (.limA sl σ2 x2 φ2 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              (by first | rfl | decide | simp), (by decide), ls_tf_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huA⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        |
          have hne : (BitVec.setWidth 32 s.regs.rbp.toBitVec == BitVec.setWidth 32 s2.regs.rax.toBitVec) = false := by assumption
          have hne' : r' ≠ y.a.b := fun h => by
            rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mpr h.symm)
          xcut (.s y g w u (.quick (sl.set 1 0#64) σ2 x2 φ2 y.a.a r' 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩,
              (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hbx, hres2.1, hla.ext (hext1.trans hext2), hres2.2,
              ls_tf_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              (by rw [X86WP.Heap.getD_set_ne sl (i := 1) (j := 0) 0#64 0#64 (by decide)]; exact SlHeads.headZ0 V hslh (hext1.trans hext2) hrep2),
                  headZ_cleared (by lia), (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      have hne : (BitVec.setWidth 8 (x1.img.us.getD (sl.getD 1 0#64).toNat 0#32) == 11#8) = false := by assumption
      rw [hi0, ht1] at hne
      have hnp : headIsProjH y.a.b σ1 = .ok (false, σ1) := by
        rw [headIsProj_tag happ1 hvb1]
        have : tagOf (.e vb) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
        rw [beq_eq_false_iff_ne.mpr this]
      xcut (.s y g w u (.limA sl σ1 x1 φ1 0)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩, hlen, hbx, hbp,
          (by first | rfl | decide | simp), (by decide), ls_tf_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huA⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm

set_option maxHeartbeats 8000000 in
theorem s_disp_tt (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (hfv : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl true hintA hA true hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 331776 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hSA0 := hSA
  obtain ⟨e0, e3, e4, e5⟩ := hSA
  have hSB0 := hSB
  obtain ⟨e1, e6, e7, e8⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  have e3 := e3 rfl
  have e6 := e6 rfl
  have hwf := hrep.1.wf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlhA
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhB
  obtain ⟨n₁, us₁, rfl⟩ := head_const_of_unf happA hva huA
  obtain ⟨n₂, us₂, rfl⟩ := head_const_of_unf happB hvb huB
  obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨wb, hwb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := span_of_viewE hrep.1 hva
  have hspb := span_of_viewE hrep.1 hvb
  have hspa' := span_of_viewE hrep.1 hwa
  have hspb' := span_of_viewE hrep.1 hwb
  have hn₁ := const_name_lt hwf hva
  have hn₂ := const_name_lt hwf hvb
  obtain ⟨hfa, hc1, hea⟩ := const_name_unit hrep.1 hva
  obtain ⟨hfb, hc2, heb⟩ := const_name_unit hrep.1 hvb
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have hia0 : (sl.getD 0 0#64).toNat = hA := by
    rw [e0]; simp only [BitVec.toNat_ofNat]; lia
  have hib0 : (sl.getD 1 0#64).toNat = hB := by
    rw [e1]; simp only [BitVec.toNat_ofNat]; lia
  have htWa := tag8 hrep.1.arena hwa
  have htWb := tag8 hrep.1.arena hwb
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hcA := hcode_le hintA
  have hcB := hcode_le hintB
  have hrkA := hcode_rank hintA
  have hrkB := hcode_rank hintB
  have hb8A := kb8 e3 hcA
  have hb8B := kb8 e6 hcB
  have hiAL : s.regs.rbx.toBitVec.toNat < y.x.img.us.length := by rw [hbx]; lia
  have hiBL : s.regs.rbp.toBitVec.toNat < y.x.img.us.length := by rw [hbp]; lia
  have hiN0 : (sl.getD 0 0#64).toNat + 2 < y.x.img.us.length := by rw [hia0]; lia
  have hiN1 : (sl.getD 1 0#64).toNat + 2 < y.x.img.us.length := by rw [hib0]; lia
  have hs := sch_run hwf hwa hwb happA happB hva hvb
  have hWE : RdOK y.x.env.eb (8 * y.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hWR : RdOK y.x.env.rb (8 * y.x.env.rws.length) := RdOK.of_wr hacc.2.2.1.2.2.2
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  simp only [Env.EnvCells]
  have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  rw [← h14s]
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hwB' (fun hU => ?_)
  obtain ⟨rta, ata⟩ := hU.tag s.regs.rbx.toBitVec hiAL
  obtain ⟨rtb, atb⟩ := hU.tag s.regs.rbp.toBitVec hiBL
  obtain ⟨rna, ana⟩ := hU.unit (sl.getD 0 0#64) 8 2 rfl hiN0
  obtain ⟨rnb, anb⟩ := hU.unit (sl.getD 1 0#64) 8 2 rfl hiN1
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 49#64) (w := .W8) (v := BitVec.setWidth 8 (sl.getD 6 0#64 >>> 8))
    (X86WP.Heap.MemRd.of_words64_in_at (w := .W8) (off := 49) (by xent) (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)
      (by rw [hlen]; decide)) (fun rb49 => ?_)
  have ab49 : RdOK (s.regs.rsp.toBitVec + 49#64) 1 := hsr.sub 49 1 (by decide)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rsp.toBitVec + 25#64) (w := .W8) (v := BitVec.setWidth 8 (sl.getD 3 0#64 >>> 8))
    (X86WP.Heap.MemRd.of_words64_in_at (w := .W8) (off := 25) (by xent) (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by decide)
      (by rw [hlen]; decide)) (fun rb25 => ?_)
  have ab25 : RdOK (s.regs.rsp.toBitVec + 25#64) 1 := hsr.sub 25 1 (by decide)
  xstep 9
  rotate_left
  ·
    rename_i h0 h1
    have hcc : hcode hintB = hcode hintA := (kh_iff hcB hcA).mp (e6.symm.trans (h0.trans e3))
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hsr : ReducibilityHint.sameRegular hintA hintB = false :=
      Bool.eq_false_iff.mpr (fun h => by have := (sameRegular_char _ _).mp h; lia)
    xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hintA, by rw [hia0]; exact e5 rfl⟩, ls_tt_nosp huA huB hhA hhB hlt hgt hs (by rw [hsr]; rfl), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1
    have hcc : hcode hintB = hcode hintA := (kh_iff hcB hcA).mp (e6.symm.trans (h0.trans e3))
    have hB2 : hcode hintB = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h1)
    have hA2 : hcode hintA = 2 := hcc.symm.trans hB2
    have hrA : hrank hintA = 1 := by lia
    have hrB : hrank hintB = 1 := by lia
    have hpB := PlaceAt.get (e7 rfl hB2)
    have hpA := PlaceAt.get (e4 rfl hA2)
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpB (by xent)) (ht_acc hpB hWE hWR))) WrM.reg64 ?_
    xstep 1
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (ht_read hpA (by xent)) (ht_acc hpA hWE hWR))) WrM.reg64 ?_
    xrun hk
    ·
      rename_i h4
      simp only [ult_ofNat hhtB hhtA, decide_eq_true_eq] at h4
      have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inr ⟨hrB, hrA, h4⟩)
      xcut (.s y g w u (.rkA sl hintB φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hib0]; exact hSB0), hhtB, (fun h => by rw [h, lt_abbrev_l] at hlt; cases hlt), ls_tt_lt huA huB hhA hhB hlt, hφ, hrep, hacc, huA⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inr ⟨hrA, hrB, h5⟩)
      xcut (.s y g w u (.rkB sl hintA φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hia0]; exact hSA0), hhtA, (fun h => by rw [h, lt_abbrev_l] at hgt; cases hgt), ls_tt_gt huA huB hhA hhB hlt hgt, hφ, hrep, hacc, huB⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbx, htWa] at h6
      have ht : tagOf (.e wa) ≠ 5 := fun h => by rw [h] at h6; exact absurd h6 (by decide)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hintA, by rw [hia0]; exact e5 rfl⟩, ls_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbp, htWb] at h7
      have ht : tagOf (.e wb) ≠ 5 := fun h => by rw [h] at h7; exact absurd h7 (by decide)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hintA, by rw [hia0]; exact e5 rfl⟩, ls_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7 h8
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hia0, hib0, hfa, hfb] at h8
      have hn : n₁ ≠ n₂ := fun h => by rw [h] at h8; exact absurd h8 (by simp)
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
      · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hintA, by rw [hia0]; exact e5 rfl⟩, ls_tt_nosp huA huB hhA hhB hlt hgt hs (by simp only [beq_eq_false_iff_ne.mpr hn, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
    ·
      rename_i h4 h5 h6 h7 h8
      simp only [ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
      rw [hbx, htWa, tag8_eq_iff _ _ (by decide : 5 < 32)] at h6
      rw [hbp, htWb, tag8_eq_iff _ _ (by decide : 5 < 32)] at h7
      rw [hia0, hib0, hfa, hfb, ConLecheX86.F2.Prove.F7.Step.ofNat32_inj hc1 hc2] at h8
      have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
      have hsr : ReducibilityHint.sameRegular hintA hintB = true :=
        (sameRegular_char _ _).mpr ⟨hrA, hrB, by lia⟩
      have hs' : sameConstHeadsH y.a.a y.a.b y.σ = .ok (true, y.σ) := by
        rw [hs, h6, h7, h8]; simp only [beq_self_eq_true, Bool.and_self]
      scallK hc.stepc.spine with (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, y.a⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (frame := F2)
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hregs =>
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hbx, hbp, h12, hla, hlb⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφn
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlo
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (lazyLC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r σ2 x2 φ2 hsp2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have hM := ls_tt_sp (eager := y.e) (UW := UW y.e (K y.fe n y.e) y.fe) (coded := codedH y.fe) huA huB hhA hhB hlt hgt hs' hsr hsp2
        have hr : s2.regs.rax.toBitVec.toNat = r.toNat := hres2
        have hr32 : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 r.toNat :=
          lo32_of_toNat hr (by cases r <;> decide)
        xrun hk
        all_goals first
        |
          rename_i h0
          rw [hr32] at h0
          cases r
          · xcut (.s y g w u (.same sl σ2 x2 φ2)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
            · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, ⟨hintA, by rw [hia0]; exact ValOf.ext _ hext2 (hfv hrep.2.2.1 hrep2.2.2.1) (e5 rfl)⟩, hM, ⟨hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huA, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
            · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
          · exact absurd h0 (by decide)
        |
          rename_i h0
          rw [hr32] at h0
          cases r
          · exact absurd h0 (by decide)
          · xcut (.s y g w u (.out sl σ2 x2 φ2 (.done true 0))) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
            · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hM, (Nat.le_succ_of_le (Nat.le_trans hφ2 hφ)), hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩
            · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
  xrun hk
  ·
    rename_i h0 h1
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have hB1 : hcode hintB = 1 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h1)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.s y g w u (.rkB sl hintA φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hia0]; exact hSA0), hhtA, (fun h => by rw [h, lt_abbrev_l] at hgt; cases hgt), ls_tt_gt huA huB hhA hhB hlt hgt, hφ, hrep, hacc, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have hA1 : hcode hintA = 1 := (ofNat8_iff hcA (by decide)).mp (hb8A.symm.trans h2)
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.s y g w u (.rkA sl hintB φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hib0]; exact hSB0), hhtB, (fun h => by rw [h, lt_abbrev_l] at hlt; cases hlt), ls_tt_lt huA huB hhA hhB hlt, hφ, hrep, hacc, huA⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have hB2 : hcode hintB = 2 := (ofNat8_iff hcB (by decide)).mp (hb8B.symm.trans h3)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; lia)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.s y g w u (.rkB sl hintA φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hia0]; exact hSA0), hhtA, (fun h => by rw [h, lt_abbrev_l] at hgt; cases hgt), ls_tt_gt huA huB hhA hhB hlt hgt, hφ, hrep, hacc, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3 h4
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h3; exact absurd h3 (by decide)
    have hA2 : hcode hintA = 2 := (ofNat8_iff hcA (by decide)).mp (hb8A.symm.trans h4)
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inl (by lia))
    xcut (.s y g w u (.rkA sl hintB φc)) <;> try (show (_ : Nat) < _; simp only [sMeas]; lia)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, (by rw [hib0]; exact hSB0), hhtB, (fun h => by rw [h, lt_abbrev_l] at hlt; cases hlt), ls_tt_lt huA huB hhA hhB hlt, hφ, hrep, hacc, huA⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]
      rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14s]
      xsep hm
  ·
    rename_i h0 h1 h2 h3 h4
    have hne : hcode hintB ≠ hcode hintA := fun h => by rw [e6, e3, h] at h0; simp at h0
    have nB1 : hcode hintB ≠ 1 := fun h => by rw [hb8B, h] at h1; exact absurd h1 (by decide)
    have nA1 : hcode hintA ≠ 1 := fun h => by rw [hb8A, h] at h2; exact absurd h2 (by decide)
    have nB2 : hcode hintB ≠ 2 := fun h => by rw [hb8B, h] at h3; exact absurd h3 (by decide)
    have nA2 : hcode hintA ≠ 2 := fun h => by rw [hb8A, h] at h4; exact absurd h4 (by decide)
    exfalso; lia

theorem s_disp (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (hfv : ViewFindStable (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA : Nat) (ub : Bool) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t).Region ((lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl ua hintA hA ub hintB hB φc)) := by
  cases ua <;> cases ub
  · exact s_disp_ff (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n xL R ra t _ y g w u sl hintA hA hintB hB φc
  · exact s_disp_ft (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc
  · exact s_disp_tf (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc
  · exact s_disp_tt K UW W hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc

end RegionsV

end ConLecheX86.F2.Prove.F7.Lazy
