import ConLecheX86.F2.Prove.F9.LpLift
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.Hand.Compose.LpuKept
import ConLecheX86.Hand.Compose.LaterKept
import ConLecheX86.Hand.Prove.Lpu2.TopSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11 ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Lp (refineR lps_facts pre_elim lift_post_intro map_toNat_inj entails_of_eq decode_of_live)
open ConLecheX86.F2.Prove.F9.Lp (allLPN NArgs storeRest)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Prove.Lpu (RCells)
open ConLecheX86.Hand.Prove.Lpu.Top (TCells rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu2.Top (allLPU2 TArgs2 TCells2 RInv2)
open ConLecheX86.Hand.Compose.LaterKept (irTailUL irTailU_later irTailW_later irTailUL_keptU irTailUL_keptL keptL keptOK_L memSame_L ok_later acc_later)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell irTailU imgOf cells_imgOf keptU irTailW_split irTailU_keptU
  lpu_keptU keptOK_U memSame_U ok_lpu acc_lpu rinv_of_ok rinv2_of_ok acc_of acc2_of fit_lpu fit2_lpu ok_imgOf
  same_imgOf length_lt length2_lt)

namespace ConLecheX86.Hand.Prove.Lpu.Lift

/-- `perm_pre` with the kept cells' last atom split into the rest, the two regions and the count words' upper
halves: the regions go beside the native's cells, the rest and the upper halves stay in the frame. -/
theorem perm_preU (Ar SR Tc En H X P G Lc D1 D2 W1 W2 W3 I1 I2 I3 I4 J1 J2 J3 J4 J5 J6 IT IU RC HI RC2 HI2 LT Lm Fu To
    O M : SepProp) (hIT : IT = ((IU ∗ LT) ∗ ((RC ∗ HI) ∗ (RC2 ∗ HI2)))) :
    (((Ar ∗ SR) ∗ Tc ∗ En ∗ H ∗ X ∗ P ∗ G ∗ Lc ∗ D1 ∗ D2 ∗ W1 ∗ W2 ∗ W3 ∗ I1 ∗ I2 ∗ I3 ∗ I4 ∗
        (J1 ∗ J2 ∗ J3 ∗ J4 ∗ J5 ∗ J6 ∗ IT)) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) =
      ((((Ar ∗ O ∗ Lm ∗ W2 ∗ W1 ∗ W3 ∗ M) ∗ RC) ∗ (RC2 ∗ LT)) ∗
        (SR ∗ Tc ∗ En ∗ H ∗ X ∗ P ∗ G ∗ Lc ∗ D1 ∗ D2 ∗ I1 ∗ I2 ∗ I3 ∗ I4 ∗
          (J1 ∗ J2 ∗ J3 ∗ J4 ∗ J5 ∗ J6 ∗ (IU ∗ (HI ∗ HI2))) ∗ Fu ∗ To)) := by
  subst hIT
  ac_rfl

/-- The kept cells' last atom at the entry: the rest, the two regions and the count words' upper halves. -/
theorem irTail_split2 (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) :
    ConLecheX86.F2.Prove.View.irTailW S k = ((irTailUL S k ∗ FrLater.cells S k.mem.fr.later) ∗
      ((RCells (S + rOff) (FrLpu.dict k.mem.fr.lpu) k.mem.fr.lpu.dw k.mem.fr.lpu.ws ∗
        hiCell S (k.mem.fr.lpu.cw.extractLsb' 32 32)) ∗
      (R2Cells (S + rOff) (FrLpu.dict2 k.mem.fr.lpu) k.mem.fr.lpu.dw2 k.mem.fr.lpu.ws2 ∗
        hi2Cell S (k.mem.fr.lpu.cw2.extractLsb' 32 32)))) := by
  rw [irTailW_split, irTailU_later, ConLecheX86.Hand.Compose.LpuKept.cells_split]

/-- The kept cells' last atom at the return: the rest, the new regions and the count words' upper halves. -/
theorem irTail_imgOf (S : BitVec 64) (k : ConLecheX86.F2.Prove.View.KeptW) (g : BitVec 32) (aws : List (BitVec 64))
    {D : List Handle} {dw : List (BitVec 32)} (ws : List (BitVec 64)) (hi : BitVec 32)
    {D2 : List Handle} {dw2 : List (BitVec 32)} (ws2 : List (BitVec 64)) (hi2 : BitVec 32)
    (hd : ConLecheX86.Hand.Lp.DictOK D dw) (hD : D.length < 2 ^ 32)
    (hd2 : ConLecheX86.Hand.Lp.DictOK D2 dw2) (hD2 : D2.length < 2 ^ 32) (l : FrLater.Img) :
    ConLecheX86.F2.Prove.View.irTailW S (keptL (keptU k g aws (imgOf D dw ws hi D2 dw2 ws2 hi2)) l) =
      ((irTailUL S k ∗ FrLater.cells S l) ∗ ((RCells (S + rOff) D dw ws ∗ hiCell S hi) ∗ (R2Cells (S + rOff) D2 dw2 ws2 ∗ hi2Cell S hi2))) := by
  rw [irTailW_split, irTailU_later, irTailUL_keptL, irTailUL_keptU, ConLecheX86.Hand.Compose.LaterKept.later_keptL, ConLecheX86.Hand.Compose.LaterKept.lpu_keptL, lpu_keptU, cells_imgOf S ws hi ws2 hi2 hd hD hd2 hD2]

theorem post_elim9 {ψ : BitVec 32 → List (BitVec 64) → List Handle → List (BitVec 32) → List (BitVec 64) →
      List Handle → List (BitVec 32) → List (BitVec 64) → FrLater.Img → Prop}
    {Nc : BitVec 32 → List (BitVec 64) → List Handle → List (BitVec 32) → List (BitVec 64) →
      List Handle → List (BitVec 32) → List (BitVec 64) → FrLater.Img → SepProp}
    {F Q : SepProp} (h : ∀ g a D dw ws D2 dw2 ws2 q, ψ g a D dw ws D2 dw2 ws2 q → Nc g a D dw ws D2 dw2 ws2 q ∗ F ⊢ Q) :
    (∃∗ g, ∃∗ a, ∃∗ D, ∃∗ dw, ∃∗ ws, ∃∗ D2, ∃∗ dw2, ∃∗ ws2, ∃∗ q, ⌜ψ g a D dw ws D2 dw2 ws2 q⌝ ∗ Nc g a D dw ws D2 dw2 ws2 q) ∗
      F ⊢ Q := by
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun g => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun a => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun D => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun dw => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun ws => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun D2 => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun dw2 => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun ws2 => ?_
  rw [sepExists_sepConj]
  refine Entails.sepExists_elim fun q => ?_
  rw [sepConj_assoc]
  exact Entails.pure_left (h g a D dw ws D2 dw2 ws2 q)

variable [XHost]

section LiftUM

open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (KeptW)

set_option maxHeartbeats 1600000 in
/-- **The lift at any shared ends, over the map, from `allLPU2`.** -/
theorem allLPD_of_U_endsM (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 96 ≤ nd)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    {E : MachineData → Int64 → MachineData → Prop}
    (hn : ({ allLPU2 with ends := fun _ t a s => E t a s } : Contract TArgs2).Meets 0
      (Kraken.Labels.label! "all_lparams_defined")) :
    ({ ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd with ends := fun _ t a s => E t a s }).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine refineR hn ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hdn⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  obtain ⟨vs, hvs, hlen, hrd⟩ := lps_facts hsat
  have hwf : y.σ.store.WF := hrep.1.wf
  have hwl : y.x.kept.walk.length = aWords := hrep.2.2.2.2.1.walkLen
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := hrep.2.2.2.2.1.stamps
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.L := hdi
  have hvl : vs.length = y.a.lps.length := by rw [← hvs, List.length_map]
  have hpvl : (BitVec.ofNat 32 y.a.lps.length :: vs).length = y.a.lps.length + 1 := by
    rw [List.length_cons, hvl]
  have hI : ∀ s, @ConLecheX86.Model.Ind.IndCtx.store RState I s = s.store := fun s =>
    ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩ s
  have hok := ok_lpu hrep.2.2.2.2
  have hla := acc_lpu (M := M) (B := y.B) hka.2.2.2.2
  refine ⟨⟨⟨y.σ.store, y.x.img.us, BitVec.ofNat 32 y.a.lps.length :: vs, y.lim, y.x.kept.gen, y.x.kept.wb,
      y.x.kept.walk, y.lo⟩, FrLpu.dict y.x.kept.mem.fr.lpu, y.x.kept.mem.fr.lpu.dw, y.x.kept.mem.fr.lpu.ws,
      FrLpu.dict2 y.x.kept.mem.fr.lpu, y.x.kept.mem.fr.lpu.dw2, y.x.kept.mem.fr.lpu.ws2, y.x.kept.mem.fr.later⟩,
    storeRest y.S y.x.img ∗ (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells y.S y.x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs) ∗ XCells y.S y.x.kept.x ∗ PairCells y.S y.x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells y.S y.x.kept.l ∗
      ConLecheX86.Prove.Store.LitCell y.S y.x.kept.lr ∗
      DCells y.S oRuleB oRuleM oRuleS y.x.kept.rule ∗ DCells y.S oLeqvB oLeqvM oLeqvS y.x.kept.leqv ∗
      ((y.S + 448#64) ↦₆₄ y.x.kept.irTop) ∗ ((y.S + 456#64) ↦₆₄ y.x.kept.irK) ∗ ((y.S + 464#64) ↦₃₂ y.x.kept.irOne) ∗
      ((y.S + 472#64) ↦₆₄ y.x.kept.ilTop) ∗ (((y.S + 480#64) ↦₆₄ y.x.kept.ilK) ∗
        ConLecheX86.Prove.Nat.Node.LimbCells y.S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap y.S) y.x.kept.lsp ∗
        ConLecheX86.Prove.Nat.Node.BoolCells y.S y.x.kept.bt y.x.kept.bf ∗ y.x.kept.lbvI.cells y.S ∗
        T1MCells y.S y.x.kept.t1m ∗ T2MCells y.S y.x.kept.t2m ∗ (irTailUL y.S y.x.kept ∗
          (hiCell y.S (y.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) ∗ hi2Cell y.S (y.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)))) ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    simp only [allLPU2, TCells2, TCells, h14', h15', hdi']
    refine pre_elim (φ := fun vs => vs.map BitVec.toNat = y.a.lps ∧ y.a.lps.length < 2 ^ 32 ∧
        RdOK y.a.L (4 * (y.a.lps.length + 1)))
      (C := fun vs => y.a.L ↦₃₂ᵣ* (BitVec.ofNat 32 y.a.lps.length :: vs)) fun vs' hφ => ?_
    have hv : vs' = vs := map_toNat_inj (hφ.1.trans hvs.symm)
    subst vs'
    have hIT := irTail_split2 y.S y.x.kept
    exact entails_of_eq (perm_preU (X86WP.Heap.pointsToWords32 y.B y.x.img.us) (storeRest y.S y.x.img)
      ((ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells y.S y.x.tv) (ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env) (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs)
      (XCells y.S y.x.kept.x) (PairCells y.S y.x.kept.p) (ConLecheX86.Prove.Kept.LGCells y.S y.x.kept.l)
      (ConLecheX86.Prove.Store.LitCell y.S y.x.kept.lr)
      (DCells y.S oRuleB oRuleM oRuleS y.x.kept.rule)
      (DCells y.S oLeqvB oLeqvM oLeqvS y.x.kept.leqv) ((y.S + 928#64) ↦₆₄ y.x.kept.wb)
      ((y.S + 532#64) ↦₃₂ y.x.kept.gen) (y.x.kept.wb ↦₆₄* y.x.kept.walk)
      ((y.S + 448#64) ↦₆₄ y.x.kept.irTop) ((y.S + 456#64) ↦₆₄ y.x.kept.irK) ((y.S + 464#64) ↦₃₂ y.x.kept.irOne)
      ((y.S + 472#64) ↦₆₄ y.x.kept.ilTop) ((y.S + 480#64) ↦₆₄ y.x.kept.ilK)
        (ConLecheX86.Prove.Nat.Node.LimbCells y.S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap y.S) y.x.kept.lsp)
        (ConLecheX86.Prove.Nat.Node.BoolCells y.S y.x.kept.bt y.x.kept.bf) (y.x.kept.lbvI.cells y.S)
        (T1MCells y.S y.x.kept.t1m) (T2MCells y.S y.x.kept.t2m) (ConLecheX86.F2.Prove.View.irTailW y.S y.x.kept)
        (irTailUL y.S y.x.kept)
        (RCells (y.S + rOff) (FrLpu.dict y.x.kept.mem.fr.lpu) y.x.kept.mem.fr.lpu.dw y.x.kept.mem.fr.lpu.ws)
        (hiCell y.S (y.x.kept.mem.fr.lpu.cw.extractLsb' 32 32))
        (R2Cells (y.S + rOff) (FrLpu.dict2 y.x.kept.mem.fr.lpu) y.x.kept.mem.fr.lpu.dw2 y.x.kept.mem.fr.lpu.ws2)
        (hi2Cell y.S (y.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32)) (FrLater.cells y.S y.x.kept.mem.fr.later)
      ((y.S + 56#64) ↦₆₄ y.lim)
      (ConLecheX86.Prove.F7.FuelCell y.S y.φ) (ConLecheX86.Prove.F7.TowerCell y.S y.e) (y.a.L ↦₃₂ᵣ* (BitVec.ofNat 32 y.a.lps.length :: vs))
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) hIT)
  ·
    refine ⟨⟨hrep.1.wf2, hrep.1.arena, ?_, ⟨?_, ?_⟩, hwl, hst, ?_, hwfit _ _ _ hrep, ?_⟩,
      ⟨rinv_of_ok hok hwf, ?_, rinv2_of_ok hok hwf, ?_, ?_, ok_later hrep.2.2.2.2⟩, ?_⟩
    · show (y.σ.store.viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome = true
      rw [hsi]; exact hlive
    · show 1 ≤ (BitVec.ofNat 32 y.a.lps.length :: vs).length
      rw [hpvl]; omega
    · show (BitVec.ofNat 32 y.a.lps.length).toNat + 1 = (BitVec.ofNat 32 y.a.lps.length :: vs).length
      rw [hpvl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
    · show y.lo.toNat + 32 ≤ y.lim.toNat
      have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
      omega
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit_lpu hla
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit2_lpu hla
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      have : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
      omega
    · show y.lo.toNat + 96 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, harea⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show RdOK t.noMem.regs.rdi.toBitVec (4 * (BitVec.ofNat 32 y.a.lps.length :: vs).length)
      rw [hdi, hpvl]; exact hrd
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; exact hka.2.2.2.2.2.2.2.2.2.1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff) 260
      rw [h14]; exact (acc_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc_of hla hok).2
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + d2Off) 260
      rw [h14]; exact (acc2_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + sOff) (8 * sWords)
      rw [h14]; exact (acc2_of hla hok).2
    · show FrLater.Acc t.noMem.regs.r14.toBitVec y.x.kept.mem.fr.later
      rw [h14]; exact acc_later (M := M) (B := y.B) hka.2.2.2.2
  ·
    intro s hres
    generalize hhi : y.x.kept.mem.fr.lpu.cw.extractLsb' 32 32 = hi
    generalize hhi2 : y.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32 = hi2
    obtain ⟨b, hb, hrax⟩ := hres
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hdn
    obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp (decode_of_live hwf hlive)
    have hb' : allLPDefinedH y.σ.store y.a.lps y.a.e = some b := by
      rw [← hsi, ← hvs]; exact hb
    have hbv : b = ex.allLevelParamsDefined ks := ConLecheX86.Link.allLPDefinedH_eq hwf hks hex hb'
    have hwfI : (@ConLecheX86.Model.Ind.IndCtx.store RState I y.σ).WF := by rw [hI]; exact hwf
    have hksI : (@ConLecheX86.Model.Ind.IndCtx.store RState I y.σ).decNs y.a.lps = some ks := by rw [hI]; exact hks
    have hexI : (@ConLecheX86.Model.Ind.IndCtx.store RState I y.σ).decodeE y.a.e = some ex := by rw [hI]; exact hex
    have hm : @ConLecheX86.Model.Ind.allLevelParamsDefined RState I y.a.lps y.a.e y.σ = .ok (b, y.σ) := by
      rw [hbv]
      exact @ConLecheX86.Prove.F9.LpM.alp_ok RState I y.σ hwfI y.a.lps ks y.a.e ex hksI hexI
        (ConLecheX86.Prove.F7.LiveE.lt32 hwf hlive)
    refine post_elim9 fun gen' aws' D' dw' ws' D2' dw2' ws2' q' hψ => ?_
    obtain ⟨⟨hl', hs', _⟩, _, _, hR, hR2, hQ⟩ := hψ
    have hQ' : FrLater.Holds y.σ.store q' := hQ
    have hR' : RInv y.σ.store D' dw' ws' := hR
    have hR2' : RInv2 y.σ.store D' D2' dw2' ws2' := hR2
    have hD' := length_lt hR'
    have hD2' := length2_lt hR2'
    have hIT := irTail_imgOf y.S y.x.kept gen' aws' ws' hi ws2' hi2 hR'.1 hD' hR2'.1 hD2' q'
    have hkrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (⟨y.x.img, y.x.tv, y.x.env, keptL (keptU y.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) q', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_L (keptOK_U hrep.2.2.2.2 hl' hs' (ok_imgOf hi hi2 hR' hR2')) hQ'⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (⟨y.x.img, y.x.tv, y.x.env, keptL (keptU y.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) q', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, (memSame_U (same_imgOf hi hi2 hok hR' hR2')).trans (memSame_L (k := keptU y.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) (hQ'.1.trans (ok_later hrep.2.2.2.2).1.symm))⟩⟩
    refine Entails.sepExists_right b (Entails.sepExists_right y.σ (Entails.sepExists_right
      (⟨y.x.img, y.x.tv, y.x.env, keptL (keptU y.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) q', y.x.hs⟩ : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨hm, hrax, hkrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    refine lift_post_intro (φ := fun vs => vs.map BitVec.toNat = y.a.lps ∧ y.a.lps.length < 2 ^ 32 ∧
        RdOK y.a.L (4 * (y.a.lps.length + 1)))
      (C := fun vs => y.a.L ↦₃₂ᵣ* (BitVec.ofNat 32 y.a.lps.length :: vs)) vs ⟨hvs, hlen, hrd⟩ ?_
    simp only [TCells2, TCells, h14', h15', hdi']
    exact entails_of_eq (perm_preU (X86WP.Heap.pointsToWords32 y.B y.x.img.us) (storeRest y.S y.x.img)
      ((ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).T.cells y.S y.x.tv) (ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env) (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs)
      (XCells y.S y.x.kept.x) (PairCells y.S y.x.kept.p) (ConLecheX86.Prove.Kept.LGCells y.S y.x.kept.l)
      (ConLecheX86.Prove.Store.LitCell y.S y.x.kept.lr)
      (DCells y.S oRuleB oRuleM oRuleS y.x.kept.rule)
      (DCells y.S oLeqvB oLeqvM oLeqvS y.x.kept.leqv) ((y.S + 928#64) ↦₆₄ y.x.kept.wb)
      ((y.S + 532#64) ↦₃₂ gen') (y.x.kept.wb ↦₆₄* aws')
      ((y.S + 448#64) ↦₆₄ y.x.kept.irTop) ((y.S + 456#64) ↦₆₄ y.x.kept.irK) ((y.S + 464#64) ↦₃₂ y.x.kept.irOne)
      ((y.S + 472#64) ↦₆₄ y.x.kept.ilTop) ((y.S + 480#64) ↦₆₄ y.x.kept.ilK)
        (ConLecheX86.Prove.Nat.Node.LimbCells y.S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap y.S) y.x.kept.lsp)
        (ConLecheX86.Prove.Nat.Node.BoolCells y.S y.x.kept.bt y.x.kept.bf) (y.x.kept.lbvI.cells y.S)
        (T1MCells y.S y.x.kept.t1m) (T2MCells y.S y.x.kept.t2m)
        (ConLecheX86.F2.Prove.View.irTailW y.S (keptL (keptU y.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) q'))
        (irTailUL y.S y.x.kept) (RCells (y.S + rOff) D' dw' ws') (hiCell y.S hi)
        (R2Cells (y.S + rOff) D2' dw2' ws2') (hi2Cell y.S hi2) (FrLater.cells y.S q')
      ((y.S + 56#64) ↦₆₄ y.lim)
      (ConLecheX86.Prove.F7.FuelCell y.S y.φ) (ConLecheX86.Prove.F7.TowerCell y.S y.e) (y.a.L ↦₃₂ᵣ* (BitVec.ofNat 32 y.a.lps.length :: vs))
      (memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) hIT).symm

/-- **The lift, X form, over the map, from `allLPU2`**: at the map's whole view, `all_lparams_defined` meets the
knot's `allLPDN T nd` with the give-up at `cl_exhausted` when it meets `allLPU2` (whose give-up is at `cl_exhausted`). -/
theorem allLPDX_of_UM (T : ConLecheX86.F2.Prove.F11.TierI) (M : LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 96 ≤ nd)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hn : allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined")) :
    (ConLecheX86.Prove.F9.Exh.exh (ConLecheX86.F2.Prove.F9.Resolve.allLPDN T nd)).Meets 0
      (Kraken.Labels.label! "all_lparams_defined") :=
  allLPD_of_U_endsM T M L hV hnd hwfit
    (E := fun t a s => ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted") hn

end LiftUM

end ConLecheX86.Hand.Prove.Lpu.Lift
