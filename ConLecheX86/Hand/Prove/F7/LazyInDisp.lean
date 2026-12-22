import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2
import ConLecheX86.F2.Prove.F7.StepHeadB2
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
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
open ConLecheX86.F2.Prove.F7.Step hiding b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code code_eq_text Callees Cut cuts CutMem FrameS r_entry r_ha r_haDone r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsV

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The dispatch with neither side unfoldable: the cut sits at `lazy_delta__stop`, where the step's result
cut `.out .. .unknown` sits too; the region reaches it without an instruction (`Runs.done`): the model's step is
`.unknown` (`step_ff`), the pair is still in `rbx`, `rbp`, the state, image and fuel are kept, the memory is the same
assertion. -/
theorem s_disp_ff (n : Nat) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (post : MachineState → Prop) (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64))
    (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K n xL R ra t).Region post (.s y g w u (.disp sl false hintA hA false hintB hB φc)) := by
  intro s hpre m hmem
  obtain ⟨hctx, h13, hcom, hlen, hbx, hbp, hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  refine Runs.done (Or.inr ⟨.s y g w u (.out sl y.σ y.x φc .unknown), rfl, ⟨?_, hmem⟩, ?_⟩)
  · exact ⟨hctx, h13, hcom, hlen, step_ff hHA.2.2.1 hHB.2.2.1,
      ⟨hbx, hbp, ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩⟩, hrep,
      ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩
  · show _ < _
    dsimp only [cuts, ConLecheX86.F2.Prove.F7.Step.cuts]
    omega

set_option maxHeartbeats 4000000 in
theorem s_disp_ft {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K n xL R ra t).Region ((lazyC V K n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl false hintA hA true hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  obtain ⟨e0, e3, e4⟩ := hSA
  obtain ⟨e1, e6, e7⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlhA
  have hwf := hrep.1.wf
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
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
  case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hacc1 := hacc.of_geom hgeo1
    have hva1 := hext1.viewE? hva
    have hsp1 := span_of_viewE hrep1.1 hva1
    have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happA
    have hlX1 := hla.ext hext1
    obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
    have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
    have hi0 : (sl.getD 0 0#64).toNat = hA := by
      rw [e0]; simp only [BitVec.toNat_ofNat]; omega
    have hiL : (sl.getD 0 0#64).toNat < x1.img.us.length := by rw [hi0]; omega
    have ht1 := tag8 hrep1.1.arena hva1
    simp only [KAt, KCells, StoreCells2]
    rw [← h15s]
    xrun hk
    ·
      obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
      subst ho
      xcut (.s y g w u (.quick (sl.set 0 0#64) σ1 x1 φ1 r' y.a.b)) <;> try (show (_ : Nat) < _; omega)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩,
          (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hr1, hbp, hrl, hlb.ext hext1,
          step_ft_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          headZ_cleared (by omega),
              (by rw [X86WP.Heap.getD_set_ne sl (i := 0) (j := 1) 0#64 0#64 (by decide)]; exact SlHeads.headZ1 V hslh hext1 hrep1)⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      rename_i hne
      rw [hi0, ht1] at hne
      have hnp : headIsProjH y.a.a σ1 = .ok (false, σ1) := by
        rw [headIsProj_tag happ1 hva1]
        have : tagOf (.e va) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
        rw [beq_eq_false_iff_ne.mpr this]
      xcut (.s y g w u (.unfB sl σ1 x1 φ1)) <;> try (show (_ : Nat) < _; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩, hlen, hbx, hbp,
          step_ft_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huB⟩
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
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have h2_32 := hres2.2.lt32 hrep2.1.wf
        xrun hk
        ·
          rename_i heq
          have hr' : r' = y.a.a := ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mp heq).symm
          subst hr'
          xcut (.s y g w u (.unfB sl σ2 x2 φ2)) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              step_ft_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        ·
          rename_i hne
          have hne' : r' ≠ y.a.a := fun h => by
            rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbx hres2.1 ha32 h2_32).mpr h.symm)
          xcut (.s y g w u (.quick (sl.set 0 0#64) σ2 x2 φ2 r' y.a.b)) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩,
              (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hres2.1, hbp, hres2.2, hlb.ext (hext1.trans hext2),
              step_ft_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              headZ_cleared (by omega),
                  (by rw [X86WP.Heap.getD_set_ne sl (i := 0) (j := 1) 0#64 0#64 (by decide)]; exact SlHeads.headZ1 V hslh (hext1.trans hext2) hrep2)⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_disp_tf {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K n xL R ra t).Region ((lazyC V K n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl true hintA hA false hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  obtain ⟨e0, e3, e4⟩ := hSA
  obtain ⟨e1, e6, e7⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨happA, hlhA, huA, hhA, hhtA⟩ := hHA
  obtain ⟨happB, hlhB, huB, hhB, hhtB⟩ := hHB
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhB
  have hwf := hrep.1.wf
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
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
  case hneed => show y.lo.toNat + nx + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
  case hret =>
    intro s1 o σ1 x1 φ1 hx1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hacc1 := hacc.of_geom hgeo1
    have hvb1 := hext1.viewE? hvb
    have hsp1 := span_of_viewE hrep1.1 hvb1
    have happ1 := ConLecheX86.F2.Prove.F7.Arm.appFnS_extH hext1 _ happB
    have hlX1 := hlb.ext hext1
    obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc1
    have hwB' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
    have hi0 : (sl.getD 1 0#64).toNat = hB := by
      rw [e1]; simp only [BitVec.toNat_ofNat]; omega
    have hiL : (sl.getD 1 0#64).toNat < x1.img.us.length := by rw [hi0]; omega
    have ht1 := tag8 hrep1.1.arena hvb1
    simp only [KAt, KCells, StoreCells2]
    rw [← h15s]
    xrun hk
    ·
      obtain ⟨r', ho, hr1, hrl⟩ := resOHs_ne32 hres1 (by assumption)
      subst ho
      xcut (.s y g w u (.quick (sl.set 1 0#64) σ1 x1 φ1 y.a.a r')) <;> try (show (_ : Nat) < _; omega)
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩,
          (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hbx, hr1, hla.ext hext1, hrl,
          step_tf_lit huA huB hx1, hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          (by rw [X86WP.Heap.getD_set_ne sl (i := 1) (j := 0) 0#64 0#64 (by decide)]; exact SlHeads.headZ0 V hslh hext1 hrep1),
              headZ_cleared (by omega)⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    ·
      have ho : o = none := resOHs_zero32 hrep1.1 hres1 (by assumption)
      subst ho
      rename_i hne
      rw [hi0, ht1] at hne
      have hnp : headIsProjH y.a.b σ1 = .ok (false, σ1) := by
        rw [headIsProj_tag happ1 hvb1]
        have : tagOf (.e vb) ≠ 11 := fun h => by rw [h] at hne; exact absurd hne (by decide)
        rw [beq_eq_false_iff_ne.mpr this]
      xcut (.s y g w u (.unfA sl σ1 x1 φ1)) <;> try (show (_ : Nat) < _; omega)
      · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
              hφt, hla, hlb⟩, hlen, hbx, hbp,
          step_tf_np huA huB hx1 hnp, ⟨hrep1, hgeo1, hext1, Nat.le_trans hφ1 hφ, hext1_pk, hacc1⟩,
          ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext1 (hfv hrep.2.2.1 hrep1.2.2.1) huA⟩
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
      case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc1
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
      case hret =>
        intro s2 r' σ2 x2 φ2 hw hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt]
        have h2_32 := hres2.2.lt32 hrep2.1.wf
        xrun hk
        ·
          rename_i heq
          have hr' : r' = y.a.b := ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mp heq).symm
          subst hr'
          xcut (.s y g w u (.unfA sl σ2 x2 φ2)) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩, hlen, hbx, hbp,
              step_tf_same huA huB hx1 hp hw, ⟨hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext (hext1.trans hext2) (hfv hrep.2.2.1 hrep2.2.2.1) huA⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        ·
          rename_i hne
          have hne' : r' ≠ y.a.b := fun h => by
            rw [beq_eq_false_iff_ne] at hne; exact hne ((lo32_eq_iff hbp hres2.1 hb32 h2_32).mpr h.symm)
          xcut (.s y g w u (.quick (sl.set 1 0#64) σ2 x2 φ2 y.a.a r')) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn,
                  hφt, hla, hlb⟩,
              (by first | exact hlen | (rw [List.length_set]; exact hlen) | simpa using hlen), hbx, hres2.1, hla.ext (hext1.trans hext2), hres2.2,
              step_tf_proj huA huB hx1 hp hw hne', hrep2, hgeo1.trans hgeo2, hext1.trans hext2,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk, hacc1.of_geom hgeo2⟩,
              (by rw [X86WP.Heap.getD_set_ne sl (i := 1) (j := 0) 0#64 0#64 (by decide)]; exact SlHeads.headZ0 V hslh (hext1.trans hext2) hrep2),
                  headZ_cleared (by omega)⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

set_option maxHeartbeats 4000000 in
theorem s_disp_tt {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (hintA : ReducibilityHint) (hA : Nat) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K n xL R ra t).Region ((lazyC V K n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl true hintA hA true hintB hB φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hHA, hSA, hHB, hSB, hφ, hrep, hacc⟩ := hpre
  have hslh : SlHeads y.σ y.a.a y.a.b sl := ⟨hA, hB, hHA.1, hHA.2.1, hSA.1, hHB.1, hHB.2.1, hSB.1⟩
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  obtain ⟨e0, e3, e4⟩ := hSA
  obtain ⟨e1, e6, e7⟩ := hSB
  rw [show 3 + 3 * 0 = 3 from rfl] at e3
  rw [show 4 + 3 * 0 = 4 from rfl] at e4
  rw [show 3 + 3 * 1 = 6 from rfl] at e6
  rw [show 4 + 3 * 1 = 7 from rfl] at e7
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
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
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact RdOK.of_wr hwB
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14, hS]; exact hwS
  have hia0 : (sl.getD 0 0#64).toNat = hA := by
    rw [e0]; simp only [BitVec.toNat_ofNat]; omega
  have hib0 : (sl.getD 1 0#64).toNat = hB := by
    rw [e1]; simp only [BitVec.toNat_ofNat]; omega
  have htWa := tag8 hrep.1.arena hwa
  have htWb := tag8 hrep.1.arena hwb
  have ha32 := hla.lt32 hwf
  have hb32 := hlb.lt32 hwf
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hrA := hrank_le hintA
  have hrB := hrank_le hintB
  have hiAL : s.regs.rbx.toBitVec.toNat < y.x.img.us.length := by rw [hbx]; omega
  have hiBL : s.regs.rbp.toBitVec.toNat < y.x.img.us.length := by rw [hbp]; omega
  have hiN0 : (sl.getD 0 0#64).toNat + 2 < y.x.img.us.length := by rw [hia0]; omega
  have hiN1 : (sl.getD 1 0#64).toNat + 2 < y.x.img.us.length := by rw [hib0]; omega
  have hs := sch_run hwf hwa hwb happA happB hva hvb
  xrun hk
  ·
    rename_i h
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_true_eq] at h
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inl h)
    xcut (.s y g w u (.unfA sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_lt huA huB hhA hhB hlt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inl h2)
    xcut (.s y g w u (.unfB sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_gt huA huB hhA hhB hlt hgt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl,
        hacc⟩, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB ≠ 1 := fun h => by rw [h] at h3; exact absurd h3 (by decide)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hsr : ReducibilityHint.sameRegular hintA hintB = false :=
      Bool.eq_false_iff.mpr (fun h => by have := (sameRegular_char _ _).mp h; omega)
    xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs (by rw [hsr]; rfl), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_true_eq] at h4
    have hlt : ReducibilityHint.lt hintB hintA = true := (lt_char _ _).mpr (Or.inr ⟨hr1, by omega, h4⟩)
    xcut (.s y g w u (.unfA sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_lt huA huB hhA hhB hlt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4 h5
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = true := (lt_char _ _).mpr (Or.inr ⟨by omega, hr1, h5⟩)
    xcut (.s y g w u (.unfB sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_gt huA huB hhA hhB hlt hgt, ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ, fun _ _ _ => rfl,
        hacc⟩, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4 h5 h6
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
    rw [hbx, htWa] at h6
    have ht : tagOf (.e wa) ≠ 5 := fun h => by rw [h] at h6; exact absurd h6 (by decide)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs
        (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4 h5 h6 h7
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
    rw [hbp, htWb] at h7
    have ht : tagOf (.e wb) ≠ 5 := fun h => by rw [h] at h7; exact absurd h7 (by decide)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs
        (by simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_and, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4 h5 h6 h7 h8
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
    rw [hia0, hib0, hfa, hfb] at h8
    have hn : n₁ ≠ n₂ := fun h => by rw [h] at h8; exact absurd h8 (by simp)
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    xcut (.s y g w u (.same sl y.σ y.x φc)) <;> try (show (_ : Nat) < _; omega)
    · exact ⟨hctx, h13, hslh, ⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, step_tt_nosp huA huB hhA hhB hlt hgt hs
        (by simp only [beq_eq_false_iff_ne.mpr hn, Bool.and_false]), ⟨hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
        Store.Ext.refl _, hφ, fun _ _ _ => rfl, hacc⟩, huA, huB⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
  ·
    rename_i h1 h2 h3 h4 h5 h6 h7 h8
    simp only [e6, e3, ult_ofNat (by omega : hrank hintB < 2 ^ 64) (by omega : hrank hintA < 2 ^ 64), ult_ofNat (by omega : hrank hintA < 2 ^ 64) (by omega : hrank hintB < 2 ^ 64), decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [e6] at h3
    have hr1 : hrank hintB = 1 := (ofNat64_inj (by omega) (by decide)).mp h3
    have hr1a : hrank hintA = 1 := by omega
    have e4 := e4 rfl hr1a
    have e7 := e7 rfl hr1
    simp only [e7, e4, ult_ofNat hhtB hhtA, ult_ofNat hhtA hhtB, decide_eq_false_iff_not, Nat.not_lt] at h4 h5
    rw [hbx, htWa, tag8_eq_iff _ _ (by decide : 5 < 32)] at h6
    rw [hbp, htWb, tag8_eq_iff _ _ (by decide : 5 < 32)] at h7
    rw [hia0, hib0, hfa, hfb, ConLecheX86.F2.Prove.F7.Step.ofNat32_inj hc1 hc2] at h8
    have hlt : ReducibilityHint.lt hintB hintA = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hgt : ReducibilityHint.lt hintA hintB = false := Bool.eq_false_iff.mpr (fun h => by have := (lt_char _ _).mp h; omega)
    have hsr : ReducibilityHint.sameRegular hintA hintB = true :=
      (sameRegular_char _ _).mpr ⟨by omega, hr1, by omega⟩
    have hs' : sameConstHeadsH y.a.a y.a.b y.σ = .ok (true, y.σ) := by
      rw [hs, h6, h7, h8]; simp only [beq_self_eq_true, Bool.and_self]
    scallK hc.stepc.spine with (⟨y.S, y.B, y.fe, y.x, y.σ, φc, y.e, y.lo, y.lim, y.a⟩ : KArgs V HHD) (frame := F2)
    case hmem => simp only [KAt, KCells, StoreCells2]; rw [← h15s]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB15
    case hregs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hbx, hbp, h12, hla, hlb⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlo
    case hneed => show y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (any_absorb hm')))
    case hret =>
      intro s2 r σ2 x2 φ2 hsp2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt]
      have hM := step_tt_sp (eager := y.e) huA huB hhA hhB hlt hgt hs' hsr hsp2
      have hr : s2.regs.rax.toBitVec.toNat = r.toNat := hres2
      have hr32 : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 r.toNat :=
        lo32_of_toNat hr (by cases r <;> decide)
      xrun hk
      all_goals first
      |
        rename_i h0
        rw [hr32] at h0
        cases r
        · xcut (.s y g w u (.same sl σ2 x2 φ2)) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, hslh, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp, hM, ⟨hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huA, ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.unfoldable_ext hext2 (hfv hrep.2.2.1 hrep2.2.2.1) huB⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm
        · exact absurd h0 (by decide)
      |
        rename_i h0
        rw [hr32] at h0
        cases r
        · exact absurd h0 (by decide)
        · xcut (.s y g w u (.out sl σ2 x2 φ2 .eq)) <;> try (show (_ : Nat) < _; omega)
          · exact ⟨hctx, h13, ⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hM, trivial, hrep2, hgeo2, hext2, Nat.le_trans hφ2 hφ, hext2_pk, hacc.of_geom hgeo2⟩
          · simp only [CutMemL, FrameL]; rw [← hsp]; xsep hm

theorem s_disp {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K nu n) (hfv : ViewFindStable V) (xL : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs V HHD) (g : G V) (w u : BitVec 64) (sl : List (BitVec 64)) (ua : Bool) (hintA : ReducibilityHint) (hA : Nat) (ub : Bool) (hintB : ReducibilityHint) (hB φc : Nat) :
    (cuts V K n xL R ra t).Region ((lazyC V K n).Outcome 0 xL R ra t)
      (.s y g w u (.disp sl ua hintA hA ub hintB hB φc)) := by
  cases ua <;> cases ub
  · exact s_disp_ff V K n xL R ra t _ y g w u sl hintA hA hintB hB φc
  · exact s_disp_ft V K hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc
  · exact s_disp_tf V K hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc
  · exact s_disp_tt V K hk hnu hc hfv xL R ra t y g w u sl hintA hA hintB hB φc

end RegionsV

end ConLecheX86.F2.Prove.F7.Lazy
