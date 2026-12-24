import ConLecheX86.F2.Prove.F10.BiInit.StepMk
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F10.BiInit.Code
import ConLecheX86.F2.Prove.F10.BiInit.Common
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.BiInit.MakerModel
import ConLecheX86.F2.Prove.F10.BiInit.MakerModelPf
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.BiInit

private theorem setW64_toNat (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.isLt (by decide))]

private theorem z32 : (0#32 : BitVec 32) = 0 := rfl

/-- **PROJ's model step** (op 19), from the ghost's: slot `a` is a name and slot `b` an expression; after
`mkProj` with the field index 0 the step writes its handle to `dst`. -/
theorem proj_model {T : BiTabs} {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 19) :
    ∃ hf ha, (c.hs.getD (decStep (x.mws.getD k 0)).a 0).toNat = hf ∧
      (c.hs.getD (decStep (x.mws.getD k 0)).b 0).toNat = ha ∧
      (c.r.st.decodeN hf).isSome ∧ (c.r.st.decodeE ha).isSome ∧
      ∀ h st', c.r.st.mkProj2 hf 0 ha = some (h, st') →
        stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) =
          some { c.r with st := st', H := upd c.r.H (decStep (x.mws.getD k 0)).dst h } := by
  obtain ⟨g', hg, -⟩ := ghost_step hinv hkN
  generalize decStep (x.mws.getD k 0) = s at hg hop ⊢
  obtain ⟨op, dst, a, b⟩ := s
  simp only at hop
  subst hop
  unfold stepG at hg
  by_cases hd : cBIH ≤ dst
  · simp only [hd, ↓reduceIte] at hg; cases hg
  simp only [hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨f, hf, e, he, -⟩ := hg
  obtain ⟨h1, hh1, hd1, hs1⟩ := slotN_of_ghost hinv hf
  obtain ⟨h2, hh2, hd2, hs2⟩ := slotE_of_ghost hinv he
  refine ⟨h1, h2, hs1, hs2, by rw [hd1]; rfl, by rw [hd2]; rfl, fun h st' hmk => ?_⟩
  unfold stepHMkF2
  simp only [hd, ↓reduceIte, hh1, hh2, hmk, Option.bind_eq_bind, Option.bind_some, Option.map_some]

variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_proj {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (hmk : BiMakers T) (x : Args T) (R : SepProp)
    (ra : Int64) (t : MachineData) (k : Nat) (c : LoopG T) :
    (cuts x R ra t).Region (Post x R ra t) (.arm .proj k c) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩, hkN, hop, hdst, hbp, hdi, hsi⟩, hinv, hacc, hal⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hstk⟩ := hacc
  simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  rw [← h14, ← h15] at hA1; rw [← h14] at hA2 hA3
  have hhl : c.hs.length = 4096 := hinv.hrel.1
  have hbpl : s.regs.rbp.toBitVec.toNat < c.hs.length := by
    rw [hhl]; simp only [rg] at hbp; rw [hbp]; exact hdst
  simp only [rg] at hbp hdi hsi
  xstep 5
  rotate_right 1
  · rename_i hlt hlt2
    have ha20 : (decStep (x.mws.getD k 0)).a < 2 ^ 20 := by simp only [decStep]; lia
    have hb20 : (decStep (x.mws.getD k 0)).b < 2 ^ 20 := by simp only [decStep]; lia
    have hb : s.regs.rdi.toBitVec.toNat < c.hs.length := by
      rw [hhl]
      simp only [BitVec.ult, BitVec.toNat_setWidth, decide_eq_true_eq] at hlt
      rw [Nat.mod_eq_of_lt (by lia)] at hlt
      simpa using hlt
    have hb2 : s.regs.rsi.toBitVec.toNat < c.hs.length := by
      rw [hhl]
      simp only [BitVec.ult, BitVec.toNat_setWidth, decide_eq_true_eq] at hlt2
      rw [Nat.mod_eq_of_lt (by lia)] at hlt2
      simpa using hlt2
    xrun hk
    have hi1 : s.regs.rdi.toBitVec.toNat < 2 ^ 62 := by lia
    have hi2 : s.regs.rsi.toBitVec.toNat < 2 ^ 62 := by lia
    rw [idx4_eq _ _ hi1, idx4_eq _ _ hi2, hdi, hsi]
    obtain ⟨hf, ha, ehf, eha, hdf1, hda1, hmod⟩ := proj_model hinv hkN hop
    xcallHe hmk.proj with (⟨c.r.st, c.img, c.vi⟩ : MkArgs2 T.V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        SepProp.emp_sepConj, SepProp.sepConj_emp]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hinv.img, hinv.vok, declword_of_w2 hinv.w2 hinv.decl hinv.fl, ?_, ?_⟩
      · show (c.r.st.decodeN (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32)).toNat).isSome = true
        rw [setW64_toNat, z32, ehf]; exact hdf1
      · show (c.r.st.decodeE (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).b 0#32)).toNat).isSome = true
        rw [setW64_toNat, z32, eha]; exact hda1
    case hacc => exact ⟨hA1, hA2, trivial⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      have hs := hstk
      unfold StackOK StackAt at hs
      refine ⟨hs.1.within ?_, hs.2.within ?_⟩ <;> (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, h14', h15', hdf', hkp⟩ := hends
      subst ha
      exact Runs.done (Or.inl (bi_exh (h14'.trans h14) (h15'.trans h15) hdf'
        ⟨hkp.1.trans hkept.1, hkp.2.1.trans hkept.2.1, hkp.2.2.1.trans hkept.2.2.1, hkp.2.2.2.trans hkept.2.2.2⟩
        (any_absorb hm')))
    case hret =>
      intro s' _
      simp only [mkVC2]
      refine wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk', hok', hvok', hvacc', hgr, hfw, hpz⟩ := hφ
      xrun hk
      have hmk2 : c.r.st.mkProj2 (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32)).toNat 0
          (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).b 0#32)).toNat =
          some (s'.regs.rax.toBitVec.toNat, st') := hmk'
      rw [setW64_toNat, setW64_toNat, z32, ehf, eha] at hmk2
      have hstep := hmod _ _ hmk2
      have h32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := intern_lt32 hmk2 hok'.wf
      have hdl : (decStep (x.mws.getD k 0)).dst < c.hs.length := by rw [hhl]; exact hdst
      have hv32 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      obtain ⟨g', hinv'⟩ := inv_succ hinv hkN hstep (img' := img') (vi' := vi')
        (hs' := c.hs.set (decStep (x.mws.getD k 0)).dst (BitVec.setWidth 32 s'.regs.rax.toBitVec))
        hok' hvok' (ConLecheX86.F2.Prove.F10.BiInit.Geom.of_grow hgr) (hrel_upd hinv.hrel hdl hv32)
        (w2_intern hmk2 hinv.img hgr (fun ⟨_, h⟩ => nomatch h) hinv.w2 (frel_names hinv.frel))
        (e2_intern hmk2 hinv.img hgr (fun _ _ => hfw 2 (by simp)) hinv.e2)
        (c3_intern hmk2 hinv.img hgr (fun ⟨_, _, h⟩ => nomatch h) hinv.c3) hinv.fl
        (hpads := hpz hinv.pads)
      xcut (.loop (k + 1) ⟨img', vi', c.hs.set (decStep (x.mws.getD k 0)).dst (BitVec.setWidth 32 s'.regs.rax.toBitVec),
        { c.r with st := st', H := upd c.r.H (decStep (x.mws.getD k 0)).dst s'.regs.rax.toBitVec.toNat }, g'⟩)
      · refine ⟨⟨hsp, rfl, hkept, h14, h15, hbx, h13, ?_⟩, hinv', ?_, hal⟩
        · show s.regs.r12.toBitVec + 1#64 = _
          rw [h12, ofNat_succ64]
        · obtain ⟨hB1, -, hB3, hB4, hB5, hB6, hB7, hB8⟩ := hacc0
          refine ⟨StoreAcc2.of_grow hB1 hgr, ?_, hB3, hB4, hB5, hB6, hB7, hB8⟩
          rw [← h14]; exact hvacc'
      · have hb20 : s.regs.rbp.toBitVec.toNat < 2 ^ 62 := by lia
        rw [idx4_eq _ _ hb20, hbp] at hm
        simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
        xsep hm
      · lia
  all_goals (xrun hk; xend; exact bi_exh h14 h15 hdf hkept hm)

end ConLecheX86.F2.Prove.F10.BiInit
