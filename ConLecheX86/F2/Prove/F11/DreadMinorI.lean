import ConLecheX86.F2.Prove.F11.DreadMinorH2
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

variable (T : TierI) [XHost]

/-! ## Helpers -/

theorem split_eq' (a : BitVec 64) (L : List (BitVec 32)) {j : Nat} (hj : j ≤ L.length) (X : SepProp) :
    (a ↦₃₂* L.take j) ∗ (((a + BitVec.ofNat 64 (4 * j)) ↦₃₂* L.drop j) ∗ X) = (a ↦₃₂* L) ∗ X := by
  have h := WordList.words32_append a (L.take j) (L.drop j)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hj] at h
  rw [← sepConj_assoc, ← h]

theorem xOf_lt {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length) :
    g.fvs.length - kk < g.fvs.length := by lia

theorem xOf_eq {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length) :
    xOf T g kk = g.fvs[g.fvs.length - kk]'(xOf_lt T hk0 hkn) := by
  unfold xOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (xOf_lt T hk0 hkn), Option.getD_some]

theorem xOf_mem {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length) : xOf T g kk ∈ g.fvs := by
  rw [xOf_eq T hk0 hkn]; exact List.getElem_mem _

theorem drop_cons_x {g : G1 T} {kk : Nat} (hk0 : 0 < kk) (hkn : kk ≤ g.fvs.length) :
    (u32s g.fvs).drop (g.fvs.length - kk) =
      BitVec.ofNat 32 (xOf T g kk) :: (u32s g.fvs).drop (g.fvs.length - kk + 1) := by
  have hj : g.fvs.length - kk < (u32s g.fvs).length := by simp only [u32s, List.length_map]; lia
  rw [List.drop_eq_getElem_cons hj, xOf_eq T hk0 hkn]
  simp [u32s]

theorem fvarHead_lt {st : Store} (hwf : st.WF2) {h f : Nat} (hf : fvarHeadP st h = some f) : f < 2 ^ 32 := by
  unfold fvarHeadP at hf
  cases hv : st.viewE? (appFnP st h) with
  | none => simp [hv] at hf
  | some e =>
    rw [hv] at hf
    cases e <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact fvar_lt hwf hv

theorem ihP_fit {st : Store} (hwf : st.WF2) {nP : Nat} {mp : List Nat} {d x : Nat} {q : Nat × Nat}
    (h : ihP st nP mp d x = some q) (hmp : mp.length < 2 ^ 32) : q.1 < 2 ^ 32 ∧ q.2 < 2 ^ 32 := by
  unfold ihP at h
  cases hp : fvarHeadP st (piResP st (fvarTyP st x)) with
  | none => simp [hp] at h
  | some p2 =>
    simp only [hp] at h
    cases htc : classOfMotiveVar nP mp p2 with
    | none => simp [htc] at h
    | some tc =>
      simp only [htc] at h
      cases hla : lastArgP st (piResP st (fvarTyP st x)) with
      | none => simp [hla] at h
      | some la =>
        simp only [hla] at h
        cases hf : fvarHeadP st la with
        | none => simp [hf] at h
        | some f =>
          simp only [hf] at h
          split at h
          · cases h
            exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fvarHead_lt hwf hf),
              Nat.lt_trans (comv_lt htc) hmp⟩
          · cases h

theorem room_add {b t l : BitVec 64} {n : Nat} (hr : IbRoomOK b t l) (h : 8 * n ≤ l.toNat - t.toNat) :
    (t + BitVec.ofNat 64 (8 * n)).toNat = t.toNat + 8 * n ∧ IbRoomOK b (t + BitVec.ofNat 64 (8 * n)) l := by
  have hl := l.isLt
  have e : (t + BitVec.ofNat 64 (8 * n)).toNat = t.toNat + 8 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hr.le2; lia
  refine ⟨e, ⟨?_, ?_, ?_, hr.al_lim⟩⟩
  · rw [e]; have := hr.le1; lia
  · rw [e]; have := hr.le2; lia
  · rw [e]; have := hr.al_top; lia

/-- The memory at the SLOT's return, in pieces. -/
def MemRS (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G1 T) (c cn : Nat)
    (ihs : List (Nat × Nat)) (rtop : BitVec 64) : SepProp :=
  Frm ra t a.rt s.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec + 48#64) 8 ∗
    KCells T.V a.S a.B g.x1 ∗ KnotWords a.S a.lim g.φ1 false ∗ IbRoom a.S a.rb rtop a.rl ∗
    (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗
    (SlotCells a.a.out 1#32 (BitVec.ofNat 32 ihs.length) (BitVec.ofNat 32 cn) (BitVec.ofNat 32 c) g.rt1 ∗
      ((IbList a.rt (u32s g.fvs) ∗ memRegion (a.rt + BitVec.ofNat 64 (4 * g.fvs.length))
          (round8 (4 * g.fvs.length) - 4 * g.fvs.length)) ∗
        (IhCells g.rt1 ihs ∗ memRegion (g.rt1 + BitVec.ofNat 64 (8 * ihs.length))
          (rtop.toNat - g.rt1.toNat - 8 * ihs.length)))) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

theorem memRS_le {a : IArgs T MinorArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G1 T}
    {c cn : Nat} {ihs : List (Nat × Nat)} {rtop : BitVec 64}
    (hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length))
    (hle : g.rt1.toNat + 8 * ihs.length ≤ rtop.toNat) (hfit : SlotFits (.minor c cn ihs)) :
    MemRS T a R ra t s g c cn ihs rtop ⊢ MemR T a R ra t s (some (.minor c cn ihs)) g.x1 g.φ1 rtop := by
  delta MemRS MemR
  apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
  apply sepConj_mono_right; apply sepConj_mono_right
  apply sepConj_mono_left
  simp only [minorOut]
  refine Entails.sepExists_right g.rt1 ?_
  simp only [slotCells, chunk, payloadCells, payloadBytes]
  apply sepConj_mono_right
  refine SepProp.entails_trans ?_ (SepProp.pure_intro ⟨by lia, hle, hfit⟩)
  exact sepConj_mono_left (ibl_pad_le hrt1)

/-! ## Region `ih` -/

set_option maxHeartbeats 1600000 in
theorem r_ih {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : G1 T) (c cn kk : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.ih g c cn kk) := by
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, hmt, hc32, hcn32, hkn, h8n, hbx, hbp, h12, h8, h13,
    edi, esi, edx, hlow⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨-, -, -, -, -, h9, -, -, -, hms⟩, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, hra, ⟨-, hout⟩, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  have hok := hP.2.1.1
  have hka1 := hP.2.2.2.1
  have hroom1 : IbRoomOK a.rb g.rt1 a.rl := hP.2.2.2.2.2.2.2.2.1
  have hn32 : g.fvs.length < 2 ^ 32 := hP.2.2.2.2.2.2.2.2.2.2.2
  have hrt1 : g.rt1.toNat = a.rt.toNat + round8 (4 * g.fvs.length) := hP.2.2.2.2.2.2.2.1
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [hBs]; exact hka1.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have h9' : t.regs.r9.toBitVec = a.a.out := h9
  rcases Nat.eq_zero_or_pos kk with rfl | hk0
  ·
    have hout' : WrOK t.regs.r9.toBitVec 24 := by rw [h9']; exact hout
    delta MemC Frm
    rw [← h9']
    xrun hk
    · rename_i hz
      exfalso
      exact beq_eq_false_iff_ne.1 hz (BitVec.eq_of_toNat_eq (by rw [hbx]; rfl))
    · have hd0 : doneL T a g 0 = g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d) := by
        simp [doneL]
      have hil : (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d)).length ≤ g.fvs.length :=
        List.length_filterMap_le _ _
      have hfit : SlotFits (.minor c cn (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d))) :=
        ⟨hc32, hcn32, by lia, fun q hq => by
          obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hq
          exact ihP_fit hok.wf2 hx (by simp only [posOf, List.length_map]; lia)⟩
      obtain ⟨hrtN, hroomN⟩ := room_add hroom1 h8n
      xcut (.ret (some (.minor c cn (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d))))
        g.σ1 g.x1 g.φ1 (g.rt1 + BitVec.ofNat 64 (8 * g.fvs.length)))
      · refine ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, rfl, ?_, hP.2.1, hP.2.2.1, hka1, hP.2.2.2.2.1,
          hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, ?_, hroomN⟩
        · rw [hP.1 (fun _ _ f hf => hlow f (by rw [Nat.sub_zero, List.take_length]; exact hf)), hmt]
        · rw [hrtN]; lia
      · refine Satisfies.mono (memRS_le T hrt1 (by rw [hrtN]; lia) hfit) ?_
        delta MemRS Frm SlotCells IhCells
        xnormt
        have ev1 : BitVec.setWidth 32 s.regs.r8.toBitVec =
            BitVec.ofNat 32 (g.fvs.filterMap (ihP g.σ1.store a.a.nP (posOf a.a.ms) a.a.d)).length := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h8, hd0]
        have ev2 : BitVec.setWidth 32 (BitVec.ofNat 64 cn) = BitVec.ofNat 32 cn := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
        have ev3 : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 c := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h13]
        have htk : List.take g.fvs.length (u32s g.fvs) = u32s g.fvs :=
          List.take_of_length_le (by simp [u32s])
        have hdr : List.drop g.fvs.length (u32s g.fvs) = [] :=
          List.drop_of_length_le (by simp [u32s])
        rw [ev1, ev2, ev3, h12, hd0, Nat.sub_zero, htk, hdr, pointsToWords32_nil] at hm
        rw [← h9', hrtN, Nat.add_sub_cancel_left, KCells_at T.V g.x1 hBs]
        xsep hm
      · show Rk T (.ret _ g.σ1 g.x1 g.φ1 _) < Rk T (.ih g c cn 0)
        simp only [Rk]; lia
  ·
    have hdc := drop_cons_x T hk0 hkn
    obtain ⟨hxfv, hx32⟩ := hP.2.2.2.2.2.2.2.2.2.2.1 (xOf T g kk) (xOf_mem T hk0 hkn)
    obtain ⟨i, ty, hvx⟩ := hxfv
    obtain ⟨hty, -⟩ := WalkPureAux.kids hok.wf hvx
    have hlx : LiveE g.σ1.store (xOf T g kk) := by rw [LiveE, hvx]; rfl
    obtain ⟨-, hx3, -, hxl, -⟩ := live_facts hok hlx
    have hi32 := fvar_lt hok.wf2 hvx
    have hty32 := (live_facts hok hty).2.2.2.2
    have hwx := flds_fvar hok hvx hi32 hty32
    have hx4 : xOf T g kk + 4 ≤ g.x1.img.us.length := by
      have hu := (ConLecheX86.Prove.Store.live_facts2 hok hvx).2.2.2.1
      have h2u : (Node.e (NodeE.fvar i ty)).units = 2 * (Node.e (NodeE.fvar i ty)).words :=
        ConLecheX86.Prove.Store.units_big rfl
      have h2w := words_e_ge (NodeE.fvar i ty)
      exact Nat.le_trans (Nat.add_le_add_left (by rw [h2u]; lia) _) hu
    delta MemC Frm
    have hrd : RdOK s.regs.rbp.toBitVec 4 := by
      refine RdOK.within_wr hra.2.2.2 ?_
      rw [hbp, show a.rt + BitVec.ofNat 64 (4 * (g.fvs.length - kk)) - a.rt =
        BitVec.ofNat 64 (4 * (g.fvs.length - kk)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
      unfold round8 at hrt1; have := hroom1.le2; lia
    rw [hdc, pointsToWords32_cons, ← hbp]
    xrun hk
    · have hXn : (BitVec.setWidth 64 (BitVec.ofNat 32 (xOf T g kk))).toNat = xOf T g kk := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx32,
          Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))]
      generalize BitVec.setWidth 64 (BitVec.ofNat 32 (xOf T g kk)) = X at hXn ⊢
      have hX3 : X.toNat + 3 < g.x1.img.us.length := by
        rw [hXn]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hx4
      xrun hk
      xcut (.pr g c cn kk ty)
      · refine ⟨⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hP, hmt, hc32, hcn32, hkn, h8n, hbx, hbp, h12, h8, h13,
          edi, esi, edx, hlow⟩, hk0, ?_, hty, ?_⟩
        · rw [hXn]; exact ConLecheX86.Prove.Store.unit_val hwx.2 hty32
        · unfold rOf fvarTyP; rw [hvx]
      · delta MemC Frm; xnormt
        rw [hdc, pointsToWords32_cons, ← hbp]
        xsep hm
      · show Rk T (.pr g c cn kk ty) < Rk T (.ih g c cn kk)
        simp only [Rk]
        lia
    · rename_i hz
      exfalso
      have : s.regs.rbx.toBitVec.toNat = 0 := by rw [hz]; rfl
      lia

end ConLecheX86.F2.Prove.F11.Dread.MinorP
