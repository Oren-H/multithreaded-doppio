import ConLecheX86.F2.Prove.F11.DreadMinorE
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code)
open ConLecheX86.Prove.F11.ClassOfMotiveVar (comvC optReg Untouched)

variable (T : TierI) [XHost]

/-! ## Helpers -/

/-- An `fvar` node's index is below `2^32` (`Node.fits`). -/
theorem fvar_lt {st : Store} (hwf : st.WF2) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hf := hwf.fits h ent he
  rw [hnode] at hf
  simpa [Node.fits] using hf

theorem comv_lt {nP p c : Nat} {mp : List Nat} (h : classOfMotiveVar nP mp p = some c) : c < mp.length := by
  unfold classOfMotiveVar at h
  split at h
  · exact (List.findIdx?_eq_some_iff_findIdx_eq.1 h).1
  · cases h

/-- The opened binders' list and its pad are the room's bytes `[rt, rt1)`. -/
theorem ibl_pad_le {rt rt1 : BitVec 64} {fvs : List Handle}
    (hrt : rt1.toNat = rt.toNat + round8 (4 * fvs.length)) :
    IbList rt (u32s fvs) ∗ memRegion (rt + BitVec.ofNat 64 (4 * fvs.length))
      (round8 (4 * fvs.length) - 4 * fvs.length) ⊢ memRegion rt (rt1.toNat - rt.toNat) := by
  have hl : (u32s fvs).length = fvs.length := by simp [u32s]
  have h1 := words32_region rt (u32s fvs) (by have := rt1.isLt; rw [hl]; unfold round8 at hrt; lia)
  rw [hl] at h1
  have hr8 : 4 * fvs.length ≤ round8 (4 * fvs.length) := by unfold round8; lia
  rw [show rt1.toNat - rt.toNat = 4 * fvs.length + (round8 (4 * fvs.length) - 4 * fvs.length) by lia,
    memRegion_split _ _ _ (by have := rt1.isLt; lia)]
  exact sepConj_mono_left h1

/-- The model's `none` after the opener, at the opener's state. -/
theorem fin_none {a : IArgs T MinorArgs} {g : G1 T} (hP : Post T a g)
    (hn : minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl = none) :
    Fin T a none g.σ1 g.x1 g.φ1 g.rt1 := by
  obtain ⟨hcrm, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, -⟩ := hP
  exact ⟨by rw [hcrm (fun sl h => by rw [hn] at h; cases h), hn], hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩

theorem fvarHeadP_none {st : Store} {c h : Nat} {e : NodeE} (hfn : appFnP st c = h) (hv : st.viewE? h = some e)
    (hn : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 2) : fvarHeadP st c = none := by
  unfold fvarHeadP; rw [hfn, hv]
  cases e <;> first | rfl | exact absurd rfl hn

theorem fvarHeadP_some {st : Store} {c h i ty : Nat} (hfn : appFnP st c = h)
    (hv : st.viewE? h = some (.fvar i ty)) : fvarHeadP st c = some i := by
  unfold fvarHeadP; rw [hfn, hv]

theorem lastArgP_none {st : Store} {c : Nat} {e : NodeE} (hv : st.viewE? c = some e)
    (hn : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 5) : lastArgP st c = none := by
  unfold lastArgP; rw [hv]
  cases e <;> first | rfl | exact absurd rfl hn

theorem lastArgP_some {st : Store} {c f x : Nat} (hv : st.viewE? c = some (.app f x)) :
    lastArgP st c = some x := by
  unfold lastArgP; rw [hv]

theorem frame_split {r lo : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hrl := r.isLt
  have hsub : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, hsub]

/-- After the opener: the list and its pad are given back as the room's bytes `[rt, rt1)` (the `none` cut). -/
theorem memB_N_le {a : IArgs T MinorArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G1 T}
    (hBs : s.regs.r15.toBitVec = a.B) (hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length)) :
    MemB T a R ra t s g ⊢ MemN T a R ra t s g.x1 g.φ1 g.rt1 := by
  delta MemB MemN
  rw [KCells_at T.V g.x1 hBs]
  apply sepConj_mono_right; apply sepConj_mono_right
  rw [sepConj_assoc]
  apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
  rw [← sepConj_assoc]
  exact sepConj_mono_left (ibl_pad_le hrt1)

/-! ## Region `hd1`: the head of the conclusion -/

set_option maxHeartbeats 1600000 in
theorem r_hd1 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (h : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.hd1 g h) := by
  have hcomv := F2.Prove.F11.ClassOfMotiveVar.comv_meets_code hk
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, hcx, h12, hbp, hbx, hlh, hhc, hfn⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, -, -, -, -, -, -, hms⟩, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, -, ⟨hmpr, -⟩, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  have hok := hP.2.1.1
  have hlc := hP.2.2.2.2.2.2.2.2.2.1
  have hka1 := hP.2.2.2.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  obtain ⟨ec, hvc⟩ := Option.isSome_iff_exists.1 hlc
  obtain ⟨hc0, hc3, -, hchl, hc32⟩ := live_facts hok hlc
  have htag := tag_val hok hv
  have htagc := tag_val hok hvc
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by show a.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat; lia)
    rwa [show t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = _; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length) := hP.2.2.2.2.2.2.2.1
  delta MemB Frm
  xrun hk
  ·
    rename_i h5
    rw [hcx, htag] at h5
    obtain ⟨f, x, rfl⟩ := tag5 h5
    obtain ⟨⟨hf, hf3⟩, ⟨hx, hx3⟩⟩ := WalkPureAux.kids hok.wf hv
    have hfh := WalkPureAux.lt3 hf3
    have hw := kids_app hok hv
    have hf32 := (live_facts hok hf).2.2.2.2
    have hx32 := (live_facts hok hx).2.2.2.2
    xcut (.hd1 g f)
    · refine ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, ?_, h12, hbp, hbx, hf, by lia, ?_⟩
      · rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
      · rw [← hfn, appFnP_app hv hfh]
    · delta MemB Frm; xnormt; xsep hm
    · show Rk T (.hd1 g f) < Rk T (.hd1 g h)
      simp only [Rk]; lia
  ·
    rename_i h5 h2
    rw [hcx, htag] at h5 h2
    have hn5 := tag_ne h5
    have hn2 := tag_ne h2
    have hfh : appFnP g.σ1.store g.concl = h := by rw [← hfn, appFnP_not (not_app hv hn5)]
    have hfz := fvarHeadP_none hfh hv hn2
    xcut (.none g.σ1 g.x1 g.φ1 g.rt1)
    · exact ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, fin_none T hP (by unfold minorTailP; rw [hfz])⟩
    · exact Satisfies.mono (memB_N_le T hBs hrt1) hm
    · show Rk T (.none g.σ1 g.x1 g.φ1 g.rt1) < Rk T (.hd1 g h)
      simp only [Rk]; lia
  ·
    rename_i h5 h2
    rw [hcx, htag] at h5 h2
    obtain ⟨i, ty, rfl⟩ := tag2 h2
    have hn5 := tag_ne h5
    have hfh : appFnP g.σ1.store g.concl = h := by rw [← hfn, appFnP_not (not_app hv hn5)]
    have hfs := fvarHeadP_some hfh hv
    have hi32 := fvar_lt hok.wf2 hv
    have hty := WalkPureAux.kids hok.wf hv
    have hty32 := (live_facts hok hty.1).2.2.2.2
    have hw := flds_fvar hok hv hi32 hty32
    rw [frame_split hlo8]
    refine wpS_callR' (by xtgt) hcomv (x := (⟨a.a.mp, a.a.ms⟩ : ConLecheX86.Prove.F11.ClassOfMotiveVar.Args))
      (F := ?F2) (D := 8) (by decide) (by decide) ?hm2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
    case hm2 =>
      dsimp only [comvC, Reg64s.get64]
      xent
    case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf2 => exact hdf
    case hargs2 => exact ⟨hsi, hdx, by show a.a.ms.length < 2 ^ 60; lia⟩
    case hacc2 => exact hmpr
    case hstk2 =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
    case hend2 => intro _ _ _ hf _; exact hf.elim
    case hret2 =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      have hrax2' : s2.regs.rax.toBitVec = optReg (classOfMotiveVar a.a.nP (posOf a.a.ms) i) := by
        have ercx : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = i := by
          rw [hcx]; exact ConLecheX86.Prove.Store.unit_val hw.1 hi32
        refine hrax2.trans ?_
        congr 2
        all_goals first | exact hdi | exact ercx
      clear hrax2
      dsimp only [comvC]
      cases hcv : classOfMotiveVar a.a.nP (posOf a.a.ms) i with
      | none =>
        rw [hcv] at hrax2'
        simp only [optReg] at hrax2'
        have hn : minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl = none := by
          unfold minorTailP; rw [hfs]; simp only []; rw [hcv]
        xrun hk
        · xcut (.none g.σ1 g.x1 g.φ1 g.rt1)
          · exact ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, fin_none T hP hn⟩
          · have hB : m ⊨ MemB T a R ra t s g := by
              delta MemB Frm; rw [frame_split hlo8]; xsep hm
            exact Satisfies.mono (memB_N_le T hBs hrt1) hB
          · show Rk T (.none g.σ1 g.x1 g.φ1 g.rt1) < Rk T (.hd1 g h)
            simp only [Rk]; lia
        all_goals
          rename_i hz _
          rw [hrax2'] at hz
          exact absurd hz (by decide)
      | some c =>
        rw [hcv] at hrax2'
        simp only [optReg] at hrax2'
        have hcl := comv_lt hcv
        have hpk : (s2.regs.rax.toBitVec = BitVec.ofNat 64 c ∧ c < (posOf a.a.ms).length) ∧
          classOfMotiveVar a.a.nP (posOf a.a.ms) i = some c := ⟨⟨hrax2', hcl⟩, hcv⟩
        clear hrax2' hcl hcv
        xrun hk
        all_goals obtain ⟨⟨hrax2', hcl⟩, hcv⟩ := hpk
        all_goals have hc32 : c < 2 ^ 32 := by simp only [posOf, List.length_map] at hcl; lia
        · rename_i hz
          have hmsb : (BitVec.ofNat 64 c).msb = false := by
            rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; lia
          rw [hrax2', hmsb] at hz; cases hz
        ·
          rename_i _ h5c
          rw [h12, htagc] at h5c
          have hla := lastArgP_none hvc (tag_ne h5c)
          have hn : minorTailP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d g.fvs g.concl = none := by
            unfold minorTailP; rw [hfs]; simp only []; rw [hcv]; simp only []; rw [hla]
          xcut (.none g.σ1 g.x1 g.φ1 g.rt1)
          · exact ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, fin_none T hP hn⟩
          · have hB : m ⊨ MemB T a R ra t s g := by
              delta MemB Frm; rw [frame_split hlo8]; xsep hm
            exact Satisfies.mono (memB_N_le T hBs hrt1) hB
          · show Rk T (.none g.σ1 g.x1 g.φ1 g.rt1) < Rk T (.hd1 g h)
            simp only [Rk]; lia
        ·
          rename_i _ h5c
          rw [h12, htagc] at h5c
          obtain ⟨f', x', rfl⟩ := tag5 h5c
          obtain ⟨⟨hf', -⟩, ⟨hx', -⟩⟩ := WalkPureAux.kids hok.wf hvc
          have hf'32 := (live_facts hok hf').2.2.2.2
          have hx'32 := (live_facts hok hx').2.2.2.2
          have hwc := kids_app hok hvc
          xcut (.hd2 g c x')
          · refine ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, hP, ?_, ?_, hc32, hbp, hbx, hx',
              ⟨i, x', hfs, hcv, lastArgP_some hvc, Nat.le_refl _, rfl⟩⟩
            · rw [h12]; exact ConLecheX86.Prove.Store.unit_val hwc.2 hx'32
            · show s2.regs.rax.toBitVec.toNat = c
              rw [hrax2', BitVec.toNat_ofNat]; lia
          · delta MemB Frm; xnormt; rw [frame_split hlo8]; xsep hm
          · show Rk T (.hd2 g c x') < Rk T (.hd1 g h)
            simp only [Rk]; lia

end ConLecheX86.F2.Prove.F11.Dread.MinorP
