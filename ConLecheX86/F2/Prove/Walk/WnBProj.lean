import ConLecheX86.F2.Prove.Walk.WnGProj
import ConLecheX86.F2.Prove.Walk.WnBBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb frame2 frame5 node_at stack_kid stage_word Kept.trans')
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
/-- **The region `proj` of `inst_rev_go_b`**: the compound frame, the
structure `e` (unit h+3, `movl 12(%r15,%rbx,4)`) walked by the recursive call with no cutoff test, then
`st_mk_proj(sn, i, e')` (`sn` unit h+2, `movl 8`; `i` the 64-bit word at unit h+6, `movq 24`) and the jump to
`out3`. The depth stays in `rbp`. -/
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBCode.code_inst_rev_go_b k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (ih : GoBBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (sn i e : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.proj sn i e) := by
  xenter hk
  obtain ⟨hh, hv⟩ := hpre
  xstep 1
  refine wpS_two hargs hacc hstk hdd hfr hh (fun s hpre => ?_)
  clear hh
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hg⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hsa, hva, hwW, hrA, hwN⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only [] at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hc0 : StOK x t.regs.r14.toBitVec (St.init x) := StOK.init hargs hva
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.state
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsnh, heh, nn, ee, hdn, hde⟩ := proj_kids' hok.wf hv hdec
  have hi64 := proj_fits hok.wf hv
  simp only [Handle] at hsnh heh
  have he32 : e < 2 ^ 32 := by lia
  have hsn32 : sn < 2 ^ 32 := by lia
  obtain ⟨v, hv', htg, hfl, hspan⟩ := node_at hok hdec
  rw [hv] at hv'
  cases hv'
  rw [show (Node.e (.proj sn i e)).units = 8 from rfl] at hspan
  have hfl' : u64At x.img.us (t.regs.rdi.toBitVec.toNat + 2) = pack sn e ∧
      u64At x.img.us (t.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := hfl
  obtain ⟨hu2, hu3⟩ := GoP.pack_units hfl'.1 hsn32 he32
  rw [show t.regs.rdi.toBitVec.toNat + 2 + 1 = t.regs.rdi.toBitVec.toNat + 3 by lia] at hu3
  have hcute : lbrCut x.st e t.regs.rbp.toBitVec.toNat = false := by rw [lbrCut_proj hok.wf hv]; exact hcut
  rw [← hdi] at hdec hv hfl' hspan hdi32 hcut hu2 hu3
  rw [← hsi] at hsi1 hcut hcute
  have hev : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e :=
    GoP.kid_val hu3 he32
  have esd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16) = t.regs.rsp.toBitVec - BitVec.ofNat 64 dd := by
    rw [hsp]; exact addr_sub (a := 16) (by lia) hdd
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16)) (dd - 16 + 8) :=
    hstk.2.within (by rw [esd, BitVec.sub_self, BitVec.toNat_zero]; lia)
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16)) (dd - 16 + 8) :=
    hstk.1.within (by rw [esd, BitVec.sub_self, BitVec.toNat_zero]; lia)
  have et : t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16) = s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 16) := by
    rw [hsp]
  have et8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; exact proj_e8 _
  have et16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec := by rw [hsp]
  have et24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; exact proj_e24 _
  have et32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 16#64 := by rw [hsp]; exact proj_e32 _
  have et40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; exact proj_e40 _
  simp only [frame2, cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [et, et8, et16, ← h14, ← h15]
  xrun hk
  refine kid_call (x := x) (c := St.init x) (E := ee)
    (F := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗ (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
      (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
      (s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t ∗ s.regs.rsp.toBitVec ↦₆₄ slotAddr x t ∗ R)
    ih (by xtgt) (by lia) hdd (by
      refine ClassRoom.at (hcr.proj_e hok hc0.grow (show x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e) from hdi ▸ hv) (by lia) ?_) hev
      show t.regs.rsp.toBitVec.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48
      rw [hsp, proj_n48 hr48]
      lia)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [cellsAt, St.init, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [show dd - 16 - 8 - 8 - 8 = dd - 40 by lia]
    xent
  · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [hsp]; exact proj_al hal
  · refine kid_args hargs hc0 (hc0.noLP hargs (v := .proj sn i e) (hdi ▸ hv) rfl hde hde) (by first | rfl | exact hbp | exact hbpB | (simp only [callEntry, MachineData.noMem]; exact hbp)) ?_ ?_ ?_ ?_ ?_
    · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < 2 ^ 32
      rw [hev]; exact he32
    · show x.st.decodeE (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = some ee
      rw [hev]; exact hde
    · exact hsi1
    · show lbrCut x.st (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat
        s.regs.rbp.toBitVec.toNat = false
      rw [hev]; exact hcute
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat →
        (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 48 + x.lim.toNat
      have := hrsp; have := hfr
      rw [hsp, proj_n48 hr48]
      lia
  · exact kid_acc hacc hc0 h14 h15
  · exact stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; exact proj_c48 _)
  · intro ra' a' s' h1 h2 h3 h4 h5 hm'
    subst h1
    exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
      (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
  ·
    intro s' c' hpc h1 h2 h3 hc' hl hm'
    refine Runs.done (Or.inl (go_back5 (c := c') (key := keyOf x t) (sa := slotAddr x t) (bx := t.regs.rbx.toBitVec) (bp := t.regs.rbp.toBitVec) (r12 := t.regs.r12.toBitVec) (by lia) hdd hpc
      (h1.trans h14) (h2.trans h15) h3 (hc0.of_kid (E := ee) (by rw [← h14]; exact hc')) ?_ ?_))
    · show Left _ _ _ _ _ _ _
      rw [← hdi, ← hsi]
      exact left_proj hv (by rw [hdi]; exact heh) hcute hde (hev ▸ hl)
    · simp only [frame5]
      rw [et8, et16, et24, et32, et40, ← hbx, ← hbp, ← h12, ← h14, ← h15]
      xsep hm'
  · intro s2 st' img' vi' gen' ws' hrun hok' hvok' hva' hgr hwl' hm' hsl'
    rw [hev] at hrun
    obtain ⟨hc1, hen, ⟨E', hE'⟩, hx1⟩ := hc0.kid hkn hsi1 hcute hde hrun hok' hvok' (by rw [← h14]; exact hva') hgr
      hwl' hm' hsl'
    have hw8' : s.regs.rdi.toBitVec.toNat + 8 ≤ img'.us.length := by rw [hgr.len]; exact hspan
    have hwB' : RdOK s.regs.r15.toBitVec (4 * img'.us.length) := by rw [hgr.len]; exact hwB
    have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := handle_lt32 hok'.wf hE'
    have hw2 : img'.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 sn := by
      rw [stage_word hok hgr hv (j := 2) (by show 2 < 8; lia)]; exact hu2
    have hw6 : u64At img'.us (s.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
      have h6 := hfl'.2
      simp only [u64At] at h6 ⊢
      rw [show s.regs.rdi.toBitVec.toNat + 6 + 1 = s.regs.rdi.toBitVec.toNat + 7 by lia] at h6 ⊢
      have a6 : img'.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0 = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0 :=
        stage_word hok hgr hv (j := 6) (by show 6 < 8; lia)
      have a7 : img'.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0 = x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0 :=
        stage_word hok hgr hv (j := 7) (by show 7 < 8; lia)
      rw [a6, a7]
      exact h6
    have hsn' : (BitVec.setWidth 64 (img'.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = sn :=
      GoP.kid_val hw2 hsn32
    have hi' : (u64At img'.us (s.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
      rw [hw6, BitVec.toNat_ofNat]; lia
    have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
        s2.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; lia
    have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' := by
      rw [h14, h15]; exact StoreAcc2.of_grow hsa hgr
    have hdn' : st'.decodeN sn = some nn := decodeN_ext hx1 hdn
    simp only [cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    xrun hk
    xcallRe cal.proj with (⟨st', img', vi'⟩ : MkArgs2 V)
    case frame =>
      exact WalkCellsM s.regs.r14.toBitVec x x.gen ws' ∗
        (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗ (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗ t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ keyOf x t ∗ s.regs.rsp.toBitVec ↦₆₄ slotAddr x t ∗ R
    case room => exact dd - 40
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hsp]; exact proj_al hal
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok', hvok', cal.decl _ _ _ hvok', ?_, ?_⟩
      · rw [hsn', hdn']; rfl
      · rw [hrdx, hE']; rfl
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa', hva', trivial⟩
    case hstk =>
      show StackAt dm (s.regs.rsp.toBitVec - 24#64 - 8)
      exact StackAt.mono (stack_kid hstk (j := 48) (by lia) hdd (by rw [hsp]; exact proj_c48 _)) (by lia)
        (by lia)
    case hend =>
      intro ra' a' s3 hends hm3
      obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (go_exh (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm3)))))))))
    case hret =>
      intro s3 _
      simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2]
      refine wpS_openMk (fun st2 img2 vi2 hφ => ?_)
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hmk, hok2, hvok2, hva2, hgr2, -⟩ := hφ
      rw [hsn', hi', hrdx] at hmk
      obtain ⟨-, hx2, -⟩ := mkProj2_spec hok'.wf hdn' hE' hmk
      xrun hk
      xcut (.out3 ⟨st2, img2, vi2, gen', ws'⟩ s3.regs.rax.toBitVec.toNat)
      · refine ⟨⟨?_, h13, h14, h15, rfl, hkept⟩, hg, rfl, ?_,
          StOK.maker hc1 hok2 hvok2 (by rw [← h14]; exact hva2) hgr2 hx2⟩
        · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 40#64
          rw [hsp]; exact (proj_e40 _).symm
        · show instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
            { st := x.st } = some (s3.regs.rax.toBitVec.toNat, { st := st2 })
          rw [← hdi, ← hsi]
          exact go_proj_run hv (by rw [hdi]; exact heh) hen hmk
      · simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        rw [et8, et16, et24, et32, et40, ← hbx, ← hbp, ← h12, ← h14, ← h15]
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.B
