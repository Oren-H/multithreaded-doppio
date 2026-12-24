import ConLecheX86.F2.Prove.F9.Sg.LoopRegsVar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws GrowsExt SplitR splitR_of)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV (words_cut prf_dec dec_nodes scaList_DM_succ qacc_make rd_prf)

namespace ConLecheX86.F2.Prove.F9.Sg.Loop

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

/-- One more word written after a prefix. -/
theorem take_set_succ {α : Type} {l : List α} {i : Nat} (hi : i < l.length) (w : α) :
    (l.set i w).take (i + 1) = l.take i ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self hi, Option.toList_some, List.take_set_of_le (Nat.le_refl i)]

/-- A handle's word after `movl`. -/
theorem zext_nat {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

variable [XHost] {A : ArmsIR}

set_option maxHeartbeats 4000000 in
theorem r_subst {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k) (x : AArgsR A LoopA) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : (loopA A x.S).args x t.noMem) (hacc : (loopA A x.S).acc x t.noMem)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hP : PinsCIR A T) (hL : CoreLaws A.C)
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all"))
    (σ : DS A.C) (g : A.G) (v : Nat) (cv : Handle × Handle) (q : Pins.PinSetH) (x0 xq : QX T)
    (recs : List (BitVec 64)) (F : SepProp) (i : Nat) (sps : List Handle) (spw : List (BitVec 64)) :
    (cuts A T W x R ra t).Region ((loopA A x.S).Outcome 0 x R ra t) (.subst σ g v cv q x0 xq recs F i sps spw) := by
  xenter hk
  obtain ⟨hR, hK, hv8, h13, hcv, hpq, hbp, hspw, hnp8, hr12, hi, hsl, htk, hSR, hMS, hrep, hqacc, hmemo, hsca, hW,
    hdec, hds⟩ := hpre
  obtain ⟨e14, e15, hal16, hspn, hroom, hsa, hwr⟩ := call_facts A hargs hacc hal hR
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := hR
  obtain ⟨-, -, ⟨-, -, htask, hfld, hfl⟩, -, -⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hT96, -⟩ := hacc
  have hSR' := hSR
  obtain ⟨hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep0, hqacc0, hclC, hclM⟩ := hSR'
  have hTw : WrOK s.regs.rbx.toBitVec 96 := by rw [hbx]; exact hT96
  have hsn := s.regs.rsp.toBitVec.isLt
  have hf11 := f11 htask.2.2.2.1
  have hob := blk_ok (A := A) (σ := σ) hRok ⟨hbp, hv8, htask.2.2.2.1, hpq⟩
  have hlen : recs.length = 2048 := hRok.1
  have hE : s.regs.rbp.toBitVec = W + BitVec.ofNat 64 (8 * (256 * v + 16 + 16 * x.a.k.f)) := by
    rw [hbp]; unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr; congr 2; lia
  have hWa : WrOK W (8 * 2048) := hWacc hA
  have hrdP : RdOK s.regs.rbp.toBitVec 128 := by
    refine RdOK.within_wr hWa ?_
    rw [hE]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr12n : s.regs.r12.toBitVec.toNat = i := by rw [hr12, BitVec.toNat_ofNat]; lia
  have hr12le : s.regs.r12.toBitVec.toNat ≤ 8 := by lia
  have hlB : 16 ≤ (recs.drop (256 * v + 16 + 16 * x.a.k.f)).length := by rw [List.length_drop]; lia
  have hnpw : (recs.drop (256 * v + 16 + 16 * x.a.k.f)).getD 1 0#64 = BitVec.ofNat 64 (prfOf q x.a.k.f).length := by
    have h := hob.2.1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h ⊢
    exact h
  have hsT := (TaskOK.grows hK.grows htask).1
  rw [hcv] at hsT
  obtain ⟨-, hnL, hvL⟩ := hsT
  have hn32 := A.live_lt hnL.1
  have hv32 := A.live_lt hvL.1
  have hwfσ : (stOR A σ).WF := hds.2.2.2.toWF
  obtain ⟨Nn, hdN⟩ := Option.isSome_iff_exists.mp
    (ConLecheX86.Link.decodeN_isSome_of_view hwfσ (ConLecheX86.Link.viewN_of_node hnL.2.choose_spec))
  obtain ⟨Rr, hdV⟩ := Option.isSome_iff_exists.mp hvL.2
  simp only [MemO, Stk, TX, TaskCells, hcv, sbC, sbV]
  rw [← hbx, words_cut W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE]
  xrun hk
  ·
    rename_i hlt0
    have hlt : i < (prfOf q x.a.k.f).length := by
      rw [hnpw] at hlt0
      have h1 : s.regs.r12.toBitVec.toNat < (BitVec.ofNat 64 (prfOf q x.a.k.f).length).toNat := by
        simpa [BitVec.ult] using hlt0
      rw [BitVec.toNat_ofNat, hr12n] at h1
      lia
    have hr12lt : s.regs.r12.toBitVec.toNat < 8 := by lia
    obtain ⟨Ee, hEe⟩ := prf_dec hds hpq x.a.k.f _ (List.getElem_mem hlt)
    change (stOR A σ).decodeE (prfOf q x.a.k.f)[i] = some Ee at hEe
    obtain ⟨⟨ent, hent⟩, -⟩ := dec_nodes hEe
    have he32 : (prfOf q x.a.k.f)[i] < 2 ^ 32 := ConLecheX86.Prove.F9.PinsC.lt_2_32_of_node hwfσ hent
    have hext : (stOR A σ).Ext xq.st := by rw [← hxst]; exact hMS.2.2.1.1
    have hdNq := ConLecheX86.Link.decodeN_ext hext hdN
    have hdVq := ConLecheX86.Link.decodeE_ext hext hdV
    have hdEq := ConLecheX86.Link.decodeE_ext hext hEe
    have hloq : xq.lo = x.lo := by rw [hMS.2.2.2.2.2.2.2.2.2.2.1, hxlo]
    have hSq : xq.S = x.S := by rw [hMS.1, hxS]
    have hBq : xq.B = x.B := by rw [hMS.2.1, hxB]
    have hsa8 := hsa.below (n := 8) (by lia)
    rw [area_call (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
    xcallHe hSA with (⟨xq, ⟨cv.1, cv.2, (prfOf q x.a.k.f)[i]⟩⟩ :
      QArgs T ConLecheX86.Prove.F9.PinsC.SC0Args) (frame := Fw)
    case hmem =>
      simp only [substConstAllC, sC, sigSCA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj]
      rw [hloq]
      xent
    case hd => lia
    case hal => exact hal16
    case hdf => exact hdf
    case hargs =>
      simp only [substConstAllC, sC, sigSCA, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [e14, hSq], by rw [e15, hBq], ⟨⟨zext_nat hn32, zext_nat hv32,
        rd_prf recs (256 * v + 16 + 16 * x.a.k.f) i _ s.regs.r12.toBitVec hr12 (by lia)
          (hob.2.2.2.2.2.1 i hlt) he32,
        hn32, hv32, (dec_nodes hdEq).1, (dec_nodes hdVq).2⟩, by rw [hdNq]; rfl, by rw [hdVq]; rfl, hmemo⟩,
        hrep, ?_⟩
      rw [hloq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hacc =>
      simp only [substConstAllC, sC, sigSCA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hqacc hA, trivial, ?_⟩
      rw [hloq]
      exact hsa8
    case hstk => exact hsa8.guard (slack := 0) (by have := hsa8.1; lia)
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
      exact hg.trans h14 h15 hkept
    case hret =>
      intro s2 _
      simp only [substConstAllC, sC, sigSCA, memRegion_zero, emp_sepConj]
      refine ConLecheX86.Prove.F9.Decl.wpS_open1r (fun x' hx' => ?_)
      obtain ⟨hMS', hrep', hgen', hmemo', hsca'⟩ := hx'
      have hrax : scaM cv.1 cv.2 xq.st (prfOf q x.a.k.f)[i] = some (s2.regs.rax.toBitVec.toNat, x'.st) := hsca'
      have hwfq : xq.st.WF := hrep.img.wf
      have hwf' : x'.st.WF := hrep'.img.wf
      have hF : substAllF cv.1 cv.2 xq.st (prfOf q x.a.k.f)[i] = some (s2.regs.rax.toBitVec.toNat, x'.st) := by
        rw [← scaM'_eq_F hwfq hdNq hdVq]; exact hrax
      obtain ⟨-, hd'⟩ := substAllF_spec hwfq hdNq hdVq hdEq hF
      obtain ⟨⟨ent', hent'⟩, -⟩ := dec_nodes hd'
      have hrax32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := ConLecheX86.Prove.F9.PinsC.lt_2_32_of_node hwf' hent'
      have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec) =
          BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have hix : (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 32#64 - (s.regs.rbx.toBitVec + 32#64)).toNat / 8 =
          i := by
        rw [hr12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      xrun hk
      xcut (.subst σ g v cv q x0 x' recs F (i + 1) (sps ++ [s2.regs.rax.toBitVec.toNat])
        (spw.set i (BitVec.ofNat 64 s2.regs.rax.toBitVec.toNat)))
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hK, hv8, h13, hcv, hpq, hbp, by simp [hspw], hnp8, ?_, hlt,
          by simp [hsl], ?_, hSR, DivModPinVar.makeStep_trans hMS hrep.img hMS', hrep',
          fun hA => qacc_make hMS' (hqacc hA), hmemo', scaList_DM_succ hlt hsca hrax, hW, ?_, hds⟩
        · rw [hr12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [take_set_succ (by lia), htk]
          simp only [prfWords, List.map_append, List.map_cons, List.map_nil]
        · intro h hh
          rcases List.mem_append.mp hh with hh | hh
          · obtain ⟨E, hE'⟩ := hdec h hh
            exact ⟨E, ConLecheX86.Link.decodeE_ext hMS'.2.2.1.1 hE'⟩
          · rw [List.mem_singleton.mp hh]; exact ⟨_, hd'⟩
      · simp only [MemO, Stk, TX, TaskCells, hcv, sbC, sbV]
        rw [← hbx, words_cut W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE,
          area_call (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
        rw [hix, hz, hloq] at hm
        xsep hm
      · lia
  ·
    rename_i hge0
    have hge : (prfOf q x.a.k.f).length ≤ i := by
      rw [hnpw] at hge0
      have h1 : ¬ s.regs.r12.toBitVec.toNat < (BitVec.ofNat 64 (prfOf q x.a.k.f).length).toNat := by
        simpa [BitVec.ult] using hge0
      rw [BitVec.toNat_ofNat, hr12n] at h1
      lia
    have hieq : i = (prfOf q x.a.k.f).length := by lia
    obtain ⟨g', hV2, hgr, hfv, hlo'⟩ := hclM xq hMS hrep
    rw [List.take_of_length_le hge] at hsca
    have hWh := hW.trans (hits_some (ldOf A x) _ hcv hwfσ hdN hdV hsca)
    have hst' : stOR A (withStR A σ xq.st) = xq.st := hL.sw _ _
    xcut (.att (withStR A σ xq.st) g' v q sps true spw)
    · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hK.step rfl hgr hlo' hfv, hv8, h13, hpq, hbp, hspw,
        fun h hh => ?_, by lia, by lia, ?_, fun _ => by rw [hsl]; exact htk, fun h => absurd h (by decide), hWh⟩
      · obtain ⟨E, hE'⟩ := hdec h hh
        exact live_of_dec hP (by rw [hst']; exact hrep.img.wf2) (by rw [hst']; exact hE')
      · show s.regs.rbx.toBitVec + 32#64 = _
        rw [hbx]; rfl
    · simp only [MemC, ACellsR]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hV2))) ?_
      simp only [Stk, TX, TaskCells, hcv, sbC, sbV]
      rw [← hbx, words_cut W recs (256 * v + 16 + 16 * x.a.k.f) (by lia) _ hE]
      xsep hm
    · lia

end

end ConLecheX86.F2.Prove.F9.Sg.Loop
