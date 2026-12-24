import ConLecheX86.F2.Prove.Walk.LrNtab
import ConLecheX86.F2.Prove.Walk.LrWasAsm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

open ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoM (frame3 swk_call3 stack_kid any_absorb app_hit_units app_notApp)

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

variable [XHost]

open ConLecheX86.F2.Prove.Store (Behind.behind_none Behind.behind_read Behind.behind_hit Behind.behind_miss Behind.max_reg Behind.unit_back Behind.tag_range Behind.tag_five)

set_option maxHeartbeats 16000000 in
/-- **The table of applications**: the home slot, else the maker's entry behind it. -/
theorem r_ntab {k : Nat} (hk : XInfixAt LrWasCode.code_inst_lr_was k) {dm dd : Nat} (cal : CalleesL V Λ dm) (x : LrArgs V Λ)
    (R : SepProp) (ra : Int64) (t : MachineData) (G : Given V Λ dm dd x t) (c : LSt V Λ) (f' a' : Nat) :
    (cuts V Λ dd x R ra t).Region (PostL V Λ dm dd x R ra t) (.ntab c f' a') := by
  xenter hk
  obtain ⟨hin, hkey, hnb, hcont0, hf', ha', hc⟩ := hpre
  obtain ⟨hP, hdi32, hdecT, -, hsi1, hcut, -, hlim, hrsp⟩ := id G.args
  obtain ⟨hsa, hva, hwW, hrA, hwT, hla⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hstk := G.stk
  simp only [MachineData.noMem] at hdi32 hdecT hsi1 hcut hrsp hsa hva hla
  obtain ⟨hsp0, hbx0, hbp, h12, h13, h14, h15, hdf, hg⟩ := id hin
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hsp0
  have hcont : ∀ r3 st3, c.st.mkApp2 f' a' = some (r3, st3) → st3.WF2 → Ext c.st st3 → GoDone x t r3 st3 := hcont0
  have hdd48 : 48 + dm ≤ dd := by have := hrsp.2; lia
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
  simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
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
    · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, hdf, hg⟩, rfl, (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).1,
        (hcont _ _ hmk hc.ok.wf2 (Ext.refl _)).2, (ConLecheX86.F2.Prove.Walk.Lr.app_dec hc.ok hf' ha' hmk), hc⟩
    · rw [hsp, h14, h15] at hm
      simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
      xsep hm
  ·
    rename_i hne
    have hna : MkApp.NotApp c.img.us (c.img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq c.img.tapp (pack f' a') 0)) f' a' := by
      rw [hslot]; exact app_notApp hkey hf32 hne
    clear hne
    xrun hk
    refine swk_call3 (st := c.st) (img := c.img) (f := f') (a := a') (d := 0)
      (F := t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyL x t ∗
        (t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotL x t ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec ∗
        V.cells s.regs.r14.toBitVec c.vi ∗ GoN.Was.WalkCellsM s.regs.r14.toBitVec x.toGoMArgs x.gen c.ws ∗
        Λ.cells s.regs.r15.toBitVec s.regs.r14.toBitVec c.li ∗ R)
      cal.appSwk (by xtgt) (by lia) hdd ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
    · simp only [StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells]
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
      exact Runs.done (Or.inl (lr_exh ConLecheX86.Prove.Exit.GiveUp.exhausted (h2.trans h14) (h3.trans h15) h4
        (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))))
    · intro s2 st' img' hrun hok' hgr
      have hspec := mkApp2_spec hc.ok.wf hef hea hrun
      have hc1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec ⟨st', img', c.vi, c.ws, c.li⟩ :=
        hc.step hok' (cal.keep.app hrun hc.ok hok' hgr hc.vok) hc.vacc hgr hspec.2.1
      have hdn := hcont _ _ hrun hok'.wf2 hspec.2.1
      xrun hk
      xcut (.out ⟨st', img', c.vi, c.ws, c.li⟩ s2.regs.rax.toBitVec.toNat)
      · exact ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15, rfl, hg⟩, rfl, hdn.1, hdn.2, by rw [hspec.2.2]; rfl, hc1⟩
      · rw [hsp, h14, h15] at hm
        simp only [frameL, Site.depth, ite_true, frame3, lrCells, StoreCells2, HotCellsApp2, HotCells, GoN.Was.WalkCellsM, GoN.Was.WalkCells, GoN.StateCells] at hm ⊢
        xsep hm

/-- The region at every reservation: what `lrGo_meets` asks for. -/
theorem ntabR {k : Nat} (hk : XInfixAt LrWasCode.code_inst_lr_was k) {dm : Nat} (cal : CalleesL V Λ dm) : NtabR V Λ dm :=
  fun _ x R ra t G c f' a' => r_ntab hk cal x R ra t G c f' a'

end ConLecheX86.F2.Prove.Walk.Lr.Was
