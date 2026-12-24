import ConLecheX86.F2.Prove.F11.DreadMinorJ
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

theorem lowDone_next {a : IArgs T MinorArgs} {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length)
    (h : LowDone T a g kk) (hl : IhLow g.σ1.store a.a.nP (posOf a.a.ms) (xOf T g kk)) : LowDone T a g (kk - 1) := by
  unfold LowDone at h ⊢
  rw [show g.fvs.length - (kk - 1) = (g.fvs.length - kk) + 1 by lia, List.take_succ,
    List.getElem?_eq_getElem (xOf_lt T hk0 hkn), ← xOf_eq T hk0 hkn]
  intro f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact h f hf
  · simp only [Option.toList, List.mem_singleton] at hf
    rw [hf]; exact hl

/-- The ih loop's registers after `ih_next`: one binder fewer, the list pointer 4 bytes on. -/
theorem ihregs_step {nd : Nat} {a : IArgs T MinorArgs} {t s s' : MachineData} {g : G1 T} {c cn kk : Nat}
    (hI : IhRegs T nd a t s g c cn kk) (hk0 : 0 < kk) (hB : Body T nd a t s')
    (hbx' : s'.regs.rbx.toBitVec = s.regs.rbx.toBitVec - 1#64)
    (hbp' : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec + 4#64) (h12' : s'.regs.r12 = s.regs.r12)
    (h8' : s'.regs.r8.toBitVec.toNat = (doneL T a g (kk - 1)).length) (h13' : s'.regs.r13 = s.regs.r13)
    (edi' : s'.regs.rdi = s.regs.rdi) (esi' : s'.regs.rsi = s.regs.rsi) (edx' : s'.regs.rdx = s.regs.rdx)
    (hl : IhLow g.σ1.store a.a.nP (posOf a.a.ms) (xOf T g kk)) :
    IhRegs T nd a t s' g c cn (kk - 1) := by
  obtain ⟨-, hP, hmt, hc32, hcn32, hkn, h8n, hbx, hbp, h12, -, h13, edi, esi, edx, hlow⟩ := hI
  have hn32 : g.fvs.length < 2 ^ 32 := hP.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hB, hP, hmt, hc32, hcn32, by lia, h8n, ?_, ?_, by rw [h12']; exact h12, h8', by rw [h13']; exact h13,
    by rw [edi']; exact edi, by rw [esi']; exact esi, by rw [edx']; exact edx, lowDone_next T hk0 hkn hlow hl⟩
  · rw [hbx', BitVec.toNat_sub, hbx]; simp only [BitVec.toNat_ofNat]; lia
  · rw [hbp', hbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The ih loop's registers through a stretch that moves none of them. -/
theorem ihregs_same {nd : Nat} {a : IArgs T MinorArgs} {t s s' : MachineData} {g : G1 T} {c cn kk : Nat}
    (hI : IhRegs T nd a t s g c cn kk) (hB : Body T nd a t s')
    (hbx' : s'.regs.rbx = s.regs.rbx) (hbp' : s'.regs.rbp = s.regs.rbp) (h12' : s'.regs.r12 = s.regs.r12)
    (h8' : s'.regs.r8 = s.regs.r8) (h13' : s'.regs.r13 = s.regs.r13)
    (edi' : s'.regs.rdi = s.regs.rdi) (esi' : s'.regs.rsi = s.regs.rsi) (edx' : s'.regs.rdx = s.regs.rdx) :
    IhRegs T nd a t s' g c cn kk := by
  obtain ⟨-, hP, hmt, hc32, hcn32, hkn, h8n, hbx, hbp, h12, h8, h13, edi, esi, edx, hlow⟩ := hI
  exact ⟨hB, hP, hmt, hc32, hcn32, hkn, h8n, by rw [hbx']; exact hbx, by rw [hbp']; exact hbp,
    by rw [h12']; exact h12, by rw [h8']; exact h8, by rw [h13']; exact h13, by rw [edi']; exact edi,
    by rw [esi']; exact esi, by rw [edx']; exact edx, hlow⟩

/-! ## Region `h3`: the head of the binder's telescope body -/

set_option maxHeartbeats 3200000 in
theorem r_h3 {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (c cn kk h : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.h3 g c cn kk h) := by
  have hcomv := F2.Prove.F11.ClassOfMotiveVar.comv_meets_code hk
  xenter hk
  obtain ⟨hI, hk0, hax, h9r, hlr, hlh, hfn⟩ := hpre
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, -, -, -, hkn, -, hbx, -, -, h8, -, edi, esi, edx, -⟩ := id hI
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, -, -, -, -, -, -, hms⟩, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, -, ⟨hmpr, -⟩, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  have hok := hP.2.1.1
  have hka1 := hP.2.2.2.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  obtain ⟨er, hvr⟩ := Option.isSome_iff_exists.1 hlr
  obtain ⟨-, hr3, -, hrl, hr32⟩ := live_facts hok hlr
  have htag := tag_val hok hv
  have htagr := tag_val hok hvr
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by show a.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat; lia)
    rwa [show t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = _; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  delta MemC Frm
  xrun hk
  ·
    rename_i h5
    rw [hax, htag] at h5
    obtain ⟨f, x, rfl⟩ := tag5 h5
    obtain ⟨⟨hf, hf3⟩, ⟨hx, -⟩⟩ := WalkPureAux.kids hok.wf hv
    have hfh := WalkPureAux.lt3 hf3
    have hw := kids_app hok hv
    have hf32 := (live_facts hok hf).2.2.2.2
    have hx32 := (live_facts hok hx).2.2.2.2
    xcut (.h3 g c cn kk f)
    · refine ⟨hI, hk0, ?_, h9r, hlr, hf, ?_⟩
      · rw [hax]; exact ConLecheX86.Prove.Store.unit_val hw.1 hf32
      · rw [← hfn, appFnP_app hv hfh]
    · delta MemC Frm; xnormt; xsep hm
    · show Rk T (.h3 g c cn kk f) < Rk T (.h3 g c cn kk h)
      simp only [Rk]; lia
  ·
    rename_i h5 h2
    rw [hax, htag] at h5 h2
    obtain ⟨p2, ty2, rfl⟩ := tag2 h2
    have hfh : appFnP g.σ1.store (rOf T g kk) = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hfs := fvarHeadP_some hfh hv
    have hp32 := fvar_lt hok.wf2 hv
    have hty := WalkPureAux.kids hok.wf hv
    have hty32 := (live_facts hok hty.1).2.2.2.2
    have hw := flds_fvar hok hv hp32 hty32
    rw [frame_split hlo8]
    refine wpS_callR' (by xtgt) hcomv (x := (⟨a.a.mp, a.a.ms⟩ : ConLecheX86.Prove.F11.ClassOfMotiveVar.Args))
      (F := ?F2) (D := 8) (by decide) (by decide) ?hm2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
    case hm2 =>
      dsimp only [comvC, Reg64s.get64]
      xent
    case hal2 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf2 => exact hdf
    case hargs2 =>
      refine ⟨?_, ?_, by show a.a.ms.length < 2 ^ 60; lia⟩
      · show s.regs.rsi.toBitVec = a.a.mp
        rw [esi]; exact hsi
      · show s.regs.rdx.toBitVec = _
        rw [edx]; exact hdx
    case hacc2 => exact hmpr
    case hstk2 =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) harea' (by have := harea'.1; lia)
    case hend2 => intro _ _ _ hf _; exact hf.elim
    case hret2 =>
      intro s2 hres2
      obtain ⟨hrax2, u1, u2, u3, -, u5, u6⟩ := hres2
      have ercx : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = p2 := by
        rw [hax]; exact ConLecheX86.Prove.Store.unit_val hw.1 hp32
      have erdi : s.regs.rdi.toBitVec.toNat = a.a.nP := by rw [edi]; exact hdi
      have hrax2' : s2.regs.rax.toBitVec = optReg (classOfMotiveVar a.a.nP (posOf a.a.ms) p2) := by
        refine hrax2.trans ?_
        congr 2
        all_goals first | exact erdi | exact ercx
      clear hrax2
      have u1' : s2.regs.rdi = s.regs.rdi := u1
      have u2' : s2.regs.rsi = s.regs.rsi := u2
      have u3' : s2.regs.rdx = s.regs.rdx := u3
      have u5' : s2.regs.r8 = s.regs.r8 := u5
      have u6' : s2.regs.r9 = s.regs.r9 := u6
      clear u1 u2 u3 u5 u6
      have h9' : s2.regs.r9.toBitVec.toNat = rOf T g kk := by rw [u6']; exact h9r
      dsimp only [comvC]
      cases hcv : classOfMotiveVar a.a.nP (posOf a.a.ms) p2 with
      | none =>
        rw [hcv] at hrax2'
        simp only [optReg] at hrax2'
        have hn := ihP_none_cls (d := a.a.d) hfs hcv
        xrun hk
        · rename_i hz _
          rw [hrax2'] at hz; exact absurd hz (by decide)
        · xcut (.ih g c cn (kk - 1))
          · refine ihregs_step T hI hk0 ⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl u1' u2' u3' (IhLow.of_class hfs hcv)
            show s2.regs.r8.toBitVec.toNat = _
            rw [u5', doneL_next T hk0 hkn, hn]; simp only [Option.toList, List.append_nil]; exact h8
          · refine Satisfies.mono (memC_next T hk0 hkn hn) ?_
            delta MemC Frm; xnormt; rw [frame_split hlo8]; xsep hm
          · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h3 g c cn kk h)
            simp only [Rk]; lia
        · rename_i hz _
          rw [hrax2'] at hz; exact absurd hz (by decide)
      | some tc =>
        rw [hcv] at hrax2'
        simp only [optReg] at hrax2'
        have hpk : (s2.regs.rax.toBitVec = BitVec.ofNat 64 tc ∧ tc < (posOf a.a.ms).length) ∧
          classOfMotiveVar a.a.nP (posOf a.a.ms) p2 = some tc := ⟨⟨hrax2', comv_lt hcv⟩, hcv⟩
        clear hrax2' hcv
        xrun hk
        all_goals obtain ⟨⟨hrax2', hcl⟩, hcv⟩ := hpk
        all_goals have hc32 : tc < 2 ^ 32 := by simp only [posOf, List.length_map] at hcl; lia
        all_goals have hmsb : (BitVec.ofNat 64 tc).msb = false := (by
          rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; lia)
        ·
          rename_i _ h5r
          rw [h9', htagr] at h5r
          obtain ⟨f', x', rfl⟩ := tag5 h5r
          obtain ⟨⟨hf', -⟩, ⟨hx', -⟩⟩ := WalkPureAux.kids hok.wf hvr
          have hf'32 := (live_facts hok hf').2.2.2.2
          have hx'32 := (live_facts hok hx').2.2.2.2
          have hwr := kids_app hok hvr
          xcut (.h4 g c cn kk x')
          · refine ⟨ihregs_same T hI ⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl u5' rfl u1' u2' u3',
              hk0, ?_, h9', hx', p2, tc, x', hfs, hcv, hc32, hrax2', lastArgP_some hvr, rfl⟩
            rw [h9']; exact ConLecheX86.Prove.Store.unit_val hwr.2 hx'32
          · delta MemC Frm; xnormt; rw [frame_split hlo8]; xsep hm
          · show Rk T (.h4 g c cn kk x') < Rk T (.h3 g c cn kk h)
            simp only [Rk]; lia
        · rename_i hz
          rw [hrax2', hmsb] at hz; cases hz
        ·
          rename_i _ h5r
          rw [h9', htagr] at h5r
          have hn := ihP_none_last (d := a.a.d) hfs hcv (lastArgP_none hvr (tag_ne h5r))
          xcut (.ih g c cn (kk - 1))
          · refine ihregs_step T hI hk0 ⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl u1' u2' u3'
              (IhLow.of_last (lastArgP_none hvr (tag_ne h5r)))
            show s2.regs.r8.toBitVec.toNat = _
            rw [u5', doneL_next T hk0 hkn, hn]; simp only [Option.toList, List.append_nil]; exact h8
          · refine Satisfies.mono (memC_next T hk0 hkn hn) ?_
            delta MemC Frm; xnormt; rw [frame_split hlo8]; xsep hm
          · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h3 g c cn kk h)
            simp only [Rk]; lia
  ·
    rename_i h5 h2
    rw [hax, htag] at h5 h2
    have hfh : appFnP g.σ1.store (rOf T g kk) = h := by rw [← hfn, appFnP_not (not_app hv (tag_ne h5))]
    have hn := ihP_none_head (nP := a.a.nP) (mp := posOf a.a.ms) (d := a.a.d)
      (fvarHeadP_none hfh hv (tag_ne h2))
    xcut (.ih g c cn (kk - 1))
    · refine ihregs_step T hI hk0 ⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩ rfl rfl rfl ?_ rfl rfl rfl rfl
        (IhLow.of_head (fvarHeadP_none hfh hv (tag_ne h2)))
      show s.regs.r8.toBitVec.toNat = _
      rw [doneL_next T hk0 hkn, hn]; simp only [Option.toList, List.append_nil]; exact h8
    · refine Satisfies.mono (memC_next T hk0 hkn hn) ?_
      delta MemC Frm; xnormt; xsep hm
    · show Rk T (.ih g c cn (kk - 1)) < Rk T (.h3 g c cn kk h)
      simp only [Rk]; lia

end ConLecheX86.F2.Prove.F11.Dread.MinorP
