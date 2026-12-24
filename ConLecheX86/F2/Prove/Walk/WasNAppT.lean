import ConLecheX86.F2.Prove.Walk.WnGAppT
import ConLecheX86.F2.Prove.Walk.WasNDefs
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.WasNBase
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.WasNCuts
import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.Walk.LbrApp
import ConLecheX86.F2.Prove.Walk.GoMAppLem
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Walk.WasNOut
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.F2.Prove.Walk.WasNAppA
import ConLecheX86.F2.Prove.Walk.WnWasCode
import ConLecheX86.F2.Prove.Walk.WasNWay
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (any_absorb app_hit_units app_notApp fold3 frame3 stack_kid swk_call3 Kept.trans')

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_appT {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnWasCode.code_inst_rev_was_n k) {V : Tables2}
    {dm dd : Nat} (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (f' a' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.appT c f' a') := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, hkey, hnb, hcont, hf', ha', hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, hwN⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hrsp hg; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf'
  obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.mp ha'
  have hf32 : f' < 2 ^ 32 := handle_lt32 hc.ok.wf hef
  have ha32 : a' < 2 ^ 32 := handle_lt32 hc.ok.wf hea
  obtain ⟨hf2, hfw, -⟩ := MkApp.kid_facts2 hc.ok hf'
  obtain ⟨ha2, haw, -⟩ := MkApp.kid_facts2 hc.ok ha'
  have hsa' := hsa.of_grow hc.grow
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa'.state
  have hB : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := by rw [h15]; exact hsa'.arena
  have hT := hsa'.tapp
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec c.img := by rw [h14, h15]; exact hsa'
  have hsl3 := MkApp.slot_facts2 hc.ok (by lia)
  have hws : c.img.us.length ≤ 2 ^ 32 := hc.ok.arena.len ▸ hc.ok.wf2.cap_le
  have hlen : c.img.tapp.slots.length = c.img.tapp.n := hc.ok.tapp.len
  have hpow : c.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hc.ok.tapp.lg_le
  simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  have hhome : ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0 < c.img.tapp.n :=
    ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq_lt _ _ _
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64)).toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0 := by
    rw [hkey]; exact hc.ok.tapp.first_step _
  generalize BitVec.ofInt 64 ((BitVec.unsigned (21474836484#64 * s.regs.r9.toBitVec) *
      (BitVec.ofNat 64 c.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    lia
  have hv3 : (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ c.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < c.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : c.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0) =
      (BitVec.setWidth 64 (c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [MkApp.zext_toNat, hidx]; rfl
  generalize hv : c.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  xstep 1
  rw [hv]
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < c.img.us.length := by rw [MkApp.zext_toNat]; lia
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < c.img.us.length := by rw [MkApp.zext_toNat]; lia
  xstep 2
  ·
    rename_i hz
    obtain ⟨h1, h2⟩ := app_hit_units hkey hf32 ha32 hz
    clear hz
    rw [← hslot] at h1 h2
    have hmk := GoP.home_hit hc.ok hhome hf32 ha32 hf2 h1 h2
    rw [hslot] at hmk
    xcut (.out c (BitVec.setWidth 64 v).toNat)
    · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hg, rfl, hcont _ _ hmk, hc⟩
    · rw [hsp, h14, h15] at hm
      simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    rename_i hne
    have hna : MkApp.NotApp c.img.us (c.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0)) f' a' := by
      rw [hslot]; exact app_notApp hkey hf32 hne
    clear hne
    xrun hk
    refine swk_call3 (st := c.st) (img := c.img) (f := f') (a := a') (d := 0)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ WalkCellsM s.regs.r14.toBitVec x x.gen c.ws ∗ R)
      cal.appSwk (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xent
    · show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · refine ⟨hc.ok, hf', ha', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
      · show D.toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0
        exact hdx
      · rfl
      · show (BitVec.setWidth 64 v).toNat = c.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0)
        rw [hslot]
    · exact hsa2
    · exact (stack_kid hstk (j := 32) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
    · intro ra' a2 s' h1 h2 h3 h4 h5 hm'
      subst h1
      exact Runs.done (Or.inl (go_exh (h2.trans h14) (h3.trans h15) h4 (Kept.trans' hkept h5)
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))))
    · intro s2 st' img' hrun hok' hgr
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : StOK x t.regs.r14.toBitVec ⟨st', img', c.vi, c.gen, c.ws⟩ :=
        hc.maker hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.gen, c.ws⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hrun, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frame3, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells] at hm ⊢
        xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was
