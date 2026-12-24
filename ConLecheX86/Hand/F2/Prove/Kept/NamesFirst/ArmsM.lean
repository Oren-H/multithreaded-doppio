import ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.Lend
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd LpsAt u32At lpsWords)
open ConLecheX86.Prove.Walk (aWords StampsLe LiveFrom)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 HotCells HotCellsApp2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice slice_split
  declRest declCells_split resZ_of_toNat)
open ConLecheX86.Hand.Prove.Lpu (RCells)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells)
open ConLecheX86.Hand.Prove.Lpu2.Top (TArgs2 RInv2 firstC)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell keptRestU irTailW_split keptU imgOf keptOK_U keptAccW_U ok_lpu
  acc_lpu rinv_of_ok rinv2_of_ok acc_of acc2_of fit_lpu fit2_lpu ok_imgOf same_imgOf length_lt length2_lt dict_imgOf
  hi_imgOf dict2_imgOf hi2_imgOf)
open ConLecheX86.Hand.Compose.LpuLend (NQU keepQU post_elim9)
open ConLecheX86.Hand.Compose.LaterLend (gUL growsW_UL keptRestUL keptRestU_later)
open ConLecheX86.Hand.Compose.LaterKept (keptOK_L keptAccW_L ok_later acc_later)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Same)

open ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM (frameL pre_eq pureW_U)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs Outer DG)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesFirst

variable [XHost] {l : Int64} (M : LMap) {L2 : ConLecheX86.Model.Lim2} (O : Outer L2)
variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : ConLecheX86.F2.Prove.F9.IfaceWhole.IfaceWholeLawsR L2 rd room cap preB)

/-- **The refinement obligations at one entry**, over the map, against the lending form `firstL`: the ghost (the
native's, the tenant's dictionaries, words and tables), the frame, the routine's arguments and access facts, the
return. -/
theorem first_arms_pre
    (y : ConLecheX86.F2.Prove.F9.Arms.AArgsR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)
      ConLecheX86.F2.Prove.F9.Arms.LpsE)
    (t : MachineData) (m : Mem 64) (R : SepProp)
    (hargs : (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).args y t.noMem)
    (hacc : (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).acc y t.noMem)
    (hm : m ⊨ (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R) :
    ∃ (x : TArgs2) (F : SepProp),
      ((ConLecheX86.F2.Prove.F9.Arms.namesFirstCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ⊢
        firstL.pre x t.noMem ∗ F) ∧
      firstL.args x t.noMem ∧
      firstL.acc x t.noMem ∧
      (∀ s, firstL.res x t.noMem s →
        firstL.post x t.noMem s ∗ F ⊢
          (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
            (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).post y t.noMem s) ∧
      (∀ s, firstL.res x t.noMem s →
        (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).res y t.noMem s) ∧
      (∀ a s, firstL.ends x t.noMem a s →
        (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
          (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).ends y t.noMem a s) := by
  obtain ⟨h14, h15, ⟨hdi, hsi, ⟨⟨j, hL, hat⟩, hbl, htop, hnw⟩, ⟨hlive, hdec⟩⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hA, hDA⟩, hSA⟩ := hacc
  have hA' : ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap y.S y.B := hA
  have hDA' : DeclRd y.S y.d := hDA
  have hlo' : y.lo.toNat + ConLecheX86.F2.Model.Layout.C_STACK_SLACK ≤ y.g.lim.toNat := hlo
  have hneed' : y.lo.toNat + ConLecheX86.F2.Prove.F9.Arms.calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hcn : ConLecheX86.F2.Prove.F9.Arms.calleeNeed = 2048 := rfl
  have hcs : ConLecheX86.F2.Model.Layout.C_STACK_SLACK = 331776 := rfl
  have hjK : j + lpsWords y.a.lps.length ≤ y.d.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.bw.length := by omega
  have hsl : ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length = lpsWords y.a.lps.length := by
    rw [List.length_take, List.length_drop]; omega
  have hn : y.a.lps.length + 1 ≤ 2 * ((y.d.bw.drop j).take (lpsWords y.a.lps.length)).length := by
    rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  let hi0 := y.g.w.kept.mem.fr.lpu.cw.extractLsb' 32 32
  let hi20 := y.g.w.kept.mem.fr.lpu.cw2.extractLsb' 32 32
  have e : (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).pre y t.noMem ∗ R =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g⌝ ∗
        ((((y.d.bb + BitVec.ofNat 64 (8 * j)) ↦₃₂*
          pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) ∗
        (((X86WP.Heap.pointsToWords32 y.B y.g.w.img.us) ∗ ((y.S + 56#64) ↦₆₄ y.g.lim) ∗
          ((y.S + 532#64) ↦₃₂ y.g.w.kept.gen) ∗
          ((y.S + 928#64) ↦₆₄ y.g.w.kept.wb) ∗ (y.g.w.kept.wb ↦₆₄* y.g.w.kept.walk) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          (RCells (y.S + rOff) (ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw
            y.g.w.kept.mem.fr.lpu.ws ∗
           (R2Cells (y.S + rOff) (ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw2
            y.g.w.kept.mem.fr.lpu.ws2 ∗ FrLater.cells y.S y.g.w.kept.mem.fr.later)))) ∗
        frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20)) ∗ R := by
    show ((DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R = _
    rw [pre_eq M O y.S y.B y.d y.σ y.g _ j _ _ hj hn _ hi0 _ hi20 rfl rfl rfl rfl]
  rw [e] at hm
  have hP : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW hm
  have hwf : (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store.WF2 := hP.1.1.wf2
  have hwl : y.g.w.kept.walk.length = aWords := hP.1.2.2.2.2.1.walkLen
  have hW := hP.2.1 hA'
  have hok := ok_lpu hP.1.2.2.2.2
  have hlat : FrLater.Holds (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store y.g.w.kept.mem.fr.later := ok_later hP.1.2.2.2.2
  have hla : ConLecheX86.Hand.Kept.FrLpu.Acc y.S y.g.w.kept.mem.fr.lpu := acc_lpu hW.2.2.2
  have hnames : ConLecheX86.Prove.F9.Lp.names
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) = y.a.lps := by
    refine names_pv hn fun i hi => ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) (i + 1) (by unfold lpsWords; omega)]
    exact hat.2.2 i hi
  have hps : ConLecheX86.Prove.F9.Lp.PsOK
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) := by
    refine psOK_pv hn ?_
    rw [u32At_slice y.d.bw j (lpsWords y.a.lps.length) 0 (by unfold lpsWords; omega)]
    exact hat.2.1
  refine ⟨⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
      (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
      ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩,
    frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h.1⟩
  ·
    show (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ y.g) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      ((X86WP.Heap.pointsToWords32 t.noMem.regs.rdi.toBitVec
          (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) ∗
        NQU ⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
            ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩
          t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec y.g.w.kept.gen y.g.w.kept.walk
          (ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw y.g.w.kept.mem.fr.lpu.ws
          (ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu) y.g.w.kept.mem.fr.lpu.dw2 y.g.w.kept.mem.fr.lpu.ws2 y.g.w.kept.mem.fr.later
          t.noMem.regs.rsp.toBitVec) ∗
        frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20
    rw [hdi, hL, h14, h15, pre_eq M O y.S y.B y.d y.σ y.g _ j _ _ hj hn _ hi0 _ hi20 rfl rfl rfl rfl]
    exact pure_elim fun _ => entails_refl _
  ·
    refine ⟨⟨hwf, hP.1.1.arena, ?_, hps, hwl, hP.1.2.2.2.2.1.stamps, ?_, hP.1.2.2.2.2.2.wfit, ?_⟩,
      ⟨rinv_of_ok hok hwf.toWF, ?_, rinv2_of_ok hok hwf.toWF, ?_, ?_, hlat⟩, ?_⟩
    · show ((ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store.viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome = true
      rw [hsi]
      exact ConLecheX86.Prove.F11.WalkPureAux.viewE_isSome_of_decodeE hdec
    · show y.lo.toNat + 32 ≤ y.g.lim.toNat
      omega
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit_lpu hla
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit2_lpu hla
    · show y.lo.toNat + 48 ≤ y.g.lim.toNat
      omega
    · show y.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hSA⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.g.w.img.us.length)
      rw [h15]; exact hW.1.2.1
    · show RdOK t.noMem.regs.rdi.toBitVec
        (4 * (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length).length)
      rw [hdi, hL, hpl]
      exact (hDA'.2.2).sub (8 * j) _ (by unfold lpsWords at hjK; omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hDA'.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hDA'.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hDA'.1.sub 928 8 (by omega))
    · show WrOK y.g.w.kept.wb (8 * aWords)
      rw [← hwl]; exact hW.2.2.2.2.2.2.2.2.1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff) 260
      rw [h14]; exact (acc_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc_of hla hok).2
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) 260
      rw [h14]; exact (acc2_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc2_of hla hok).2
    · show ConLecheX86.Hand.Kept.FrLater.Acc t.noMem.regs.r14.toBitVec y.g.w.kept.mem.fr.later
      rw [h14]; exact acc_later hW.2.2.2
  ·
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    have hsays : ConLecheX86.F2.Prove.F9.Arms.FirstSays (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).K
        (ConLecheX86.F2.Prove.F9.Arms.stOR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L) y.σ) y.a.lps y.a.e r := by
      intro b hb
      have hb0 : allLPDefinedH (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store
          (ConLecheX86.Prove.F9.Lp.names
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length))
          t.noMem.regs.rsi.toBitVec.toNat = some b := hr b hb
      rw [hnames, hsi] at hb0
      exact hb0
    show ((X86WP.Heap.pointsToWords32 t.noMem.regs.rdi.toBitVec
          (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length)) ∗
        keepQU ⟨ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLP.xOf O y.σ y.g
            (pvOf ((y.d.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) y.lo,
            ConLecheX86.Hand.Kept.FrLpu.dict y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw, y.g.w.kept.mem.fr.lpu.ws,
      ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.w.kept.mem.fr.lpu, y.g.w.kept.mem.fr.lpu.dw2, y.g.w.kept.mem.fr.lpu.ws2, y.g.w.kept.mem.fr.later⟩
          t.noMem) ∗ frameL M O y.S y.B y.d y.σ y.g j (lpsWords y.a.lps.length) y.a.lps.length hi0 hi20 ⊢ _
    unfold keepQU
    refine post_elim9 fun gen' aws' D' dw' ws' D2' dw2' ws2' q' hψ => ?_
    obtain ⟨⟨hl', hs', -⟩, -, -, hR, hR2, hq'⟩ := hψ
    have hq2 : FrLater.Holds (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store q' := hq'
    have hqs : FrLater.Same y.g.w.kept.mem.fr.later q' := hq2.1.trans hlat.1.symm
    have hR' : RInv (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store D' dw' ws' := hR
    have hR2' : RInv2 (ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs y.σ).store D' D2' dw2' ws2' := hR2
    have hD' := length_lt hR'
    have hD2' := length2_lt hR2'
    refine entails_trans ?_ (sepExists_intro r)
    refine entails_trans ?_ (sepExists_intro (gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q' :
      (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L).G))
    refine entails_trans ?_
      (pure_intro ⟨hsays, firstW_rax hrax,
        growsW_UL O y.σ y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q' (hl'.trans hwl.symm) (same_imgOf hi0 hi20 hok hR' hR2') hqs⟩)
    show _ ⊢ (DeclCells y.S y.d ∗ ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M y.S y.B y.σ
        (gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q')) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [pre_eq M O y.S y.B y.d y.σ (gUL O y.g gen' aws' (imgOf D' dw' ws' hi0 D2' dw2' ws2' hi20) q') _ j _ _ hj hn D' hi0 D2' hi20
      (dict_imgOf ws' hi0 hR'.1 hD') (hi_imgOf dw' ws' hi0 hD') (dict2_imgOf ws2' hi20 hR2'.1 hD2')
      (hi2_imgOf dw2' ws2' hi20 hD2')]
    refine entails_trans ?_ (pure_intro (pureW_U M O hP hl' hs' (ok_imgOf hi0 hi20 hR' hR2') (same_imgOf hi0 hi20 hok hR' hR2') hq2 hqs))
    rw [hdi, hL, h14, h15]
    all_goals exact entails_refl _

/-- **`names_first` in the arms' form**, at every map. -/
theorem first_arms (h : firstC.Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.namesFirstCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 l :=
  ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res (firstL_meets h) fun y t m R hargs hacc hm => first_arms_pre M O L y t m R hargs hacc hm

end ConLecheX86.Hand.F2.Prove.Kept.NamesFirst
