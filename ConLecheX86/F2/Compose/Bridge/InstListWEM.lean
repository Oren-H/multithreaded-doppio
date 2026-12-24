import ConLecheX86.F2.Compose.Bridge.InstListW
import ConLecheX86.F2.Compose.Bridge.KeptTblB
import ConLecheX86.F2.Compose.Bridge.OpenPisI
import ConLecheX86.F2.Compose.Bridge.Inst1
import ConLecheX86.F2.Prove.F5.InstListModel
import ConLecheX86.F2.Prove.F5.InstListPolicy
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Compose.Bridge.B20
import ConLecheX86.Tactic.XentU2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11 (IbList)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-! ## B3 at `WkE` over the map -/

theorem instListWC_of_rangeC_EM (T : TierI) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : WholeLaws L2) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (fe : EnvV)
    (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) {nw dm : Nat} (hnw : 32 ≤ nw)
    (hdm : 4816 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hD : ∀ (fe : EnvV) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState), KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      ConLecheX86.Prove.Store.DeclWordOK2 σ.store x.img.us)
    (hm : ∀ (st0 : Store) (i0 : ConLecheX86.Prove.Store.StoreTImg) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg i0)) st0) g) dm dd).Meets dd
        (Kraken.Labels.label! "inst_list")) :
    (@ConLecheX86.F2.Prove.F11.G0.instListWC _ RState T.I (WkE T fe σ0 x0 φ0 lim nw)).Meets 0
      (Kraken.Labels.label! "inst_list") := by
  obtain ⟨V, K, I, I_eq, noRO⟩ := T
  subst hV
  letI : IndCtx RState := I
  have hst : ∀ s, I.store s = s.store := TierI.store_eq ⟨_, K, I, I_eq, noRO⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := TierI.setStore_eq ⟨_, K, I, I_eq, noRO⟩
  have hW := meets_areaS (ι := Store × ConLecheX86.Prove.Store.StoreTImg × ConLecheX86.F2.Prove.Kept.MemoTable.TblImg × Nat)
    (α := fun i => ConLecheX86.F2.Prove.Walk.Range.Args (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg i.2.1)) i.1) i.2.2.1))
    (c := fun i => ConLecheX86.F2.Prove.Walk.Range.rangeC (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg i.2.1)) i.1) i.2.2.1) dm
      i.2.2.2)
    (dd := fun i => i.2.2.2)
    (e := Kraken.Labels.label! "inst_list") (fun i => hm i.1 i.2.1 i.2.2.1 i.2.2.2)
  refine Contract.Meets.refine hW ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨⟨hrep, hx0, hgeo, hφ⟩, henv0⟩, hwf, ⟨hrdi, hview, hvs⟩, hlok, hneed, hrsi, hrdx, hrcx, hp⟩ := hargs
  obtain ⟨hka, hrd, hsa⟩ := hacc
  have hlok' : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ lim.toNat := hlok
  have hneed' : y.lo.toNat + nw ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hka' : KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec y.wi.x := hka
  have hkaW : ConLecheX86.F2.Prove.View.WholeM.keptAccW M t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec
      y.wi.x.kept := hka'.2.2.2.2
  obtain ⟨hsa0, hta, -, -, -, -, -, -, -, hwa⟩ := hka'
  have hdw := hD fe y.wi.x _ hrep
  obtain ⟨hso, htok, henv, hh, hkept⟩ := hrep
  obtain ⟨vE, hvE⟩ := Option.isSome_iff_exists.1 hview
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (decodeE_isSome_of_view hwf.toWF hvE)
  have hp4 : (y.p + BitVec.ofNat 64 (4 * y.vs.length)).toNat = y.p.toNat + 4 * y.vs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * y.vs.length) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hpb : t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.vs.length) = y.p := by
    rw [hrsi]; exact BitVec.add_sub_cancel _ _
  have hrsi4 : 4 * y.vs.length ≤ t.noMem.regs.rsi.toBitVec.toNat := by rw [hrsi, hp4]; omega
  have hwl : (KeptW.walk y.wi.x.kept).length = ConLecheX86.Prove.Walk.aWords := hkept.1.walkLen
  have hwa' : WrOK (KeptW.wb y.wi.x.kept) (8 * ConLecheX86.Prove.Walk.aWords) := by
    rw [← hwl]; first | exact hwa.1 | exact hwa
  have hrd' : RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.vs.length)) (4 * y.vs.length) := by
    rw [hpb]; exact hrd
  have h48 : 4816 + dm ≤ lim.toNat := by omega
  have h16dd : 32 ≤ t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat := by omega
  have h16 : 32 ≤ t.noMem.regs.rsp.toBitVec.toNat := by omega
  have hlimr : lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat + 4096 → t.noMem.regs.rsp.toBitVec.toNat + 4816 + dm ≤
      (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) + lim.toNat := fun _ => by omega
  have hlodd : y.lo.toNat + (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ≤ t.noMem.regs.rsp.toBitVec.toNat := by
    omega
  refine ⟨⟨(I.store y.s, y.wi.x.tv, y.wi.x.kept.mem, t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat),
      (⟨I.store y.s, y.wi.x.img, (y.wi.x.tv, y.wi.x.kept.mem), argsOf (I.store y.s) y.vs, y.vs, E,
        KeptW.walk y.wi.x.kept, KeptW.wb y.wi.x.kept, KeptW.gen y.wi.x.kept, lim,
        KeptW.irTop y.wi.x.kept, KeptW.irK y.wi.x.kept, KeptW.irK48 y.wi.x.kept⟩ :
        ConLecheX86.F2.Prove.Walk.Range.Args (ConLecheX86.F2.Prove.Kept.MemoTable.imT (freshT (dwT (wTg y.wi.x.tv)) (I.store y.s))
          y.wi.x.kept.mem)), y.lo⟩,
    (wEnvCells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec y.wi.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (t.noMem.regs.r14.toBitVec + 8192#64) y.wi.x.hs) ∗
    (ConLecheX86.Prove.Kept.XCells t.noMem.regs.r14.toBitVec (KeptW.x y.wi.x.kept) ∗ ConLecheX86.Prove.Kept.PairCells t.noMem.regs.r14.toBitVec (KeptW.p y.wi.x.kept) ∗
      ConLecheX86.Prove.Kept.LGCells t.noMem.regs.r14.toBitVec (KeptW.l y.wi.x.kept) ∗
      LitCell t.noMem.regs.r14.toBitVec (KeptW.lr y.wi.x.kept) ∗
      ConLecheX86.Prove.Kept.DCells t.noMem.regs.r14.toBitVec ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
        ConLecheX86.Prove.View.oRuleS (KeptW.rule y.wi.x.kept) ∗
      ConLecheX86.Prove.Kept.DCells t.noMem.regs.r14.toBitVec ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
        ConLecheX86.Prove.View.oLeqvS (KeptW.leqv y.wi.x.kept) ∗
      ((t.noMem.regs.r14.toBitVec + 464#64) ↦₃₂ KeptW.irOne y.wi.x.kept) ∗
      ((t.noMem.regs.r14.toBitVec + 472#64) ↦₆₄ KeptW.ilTop y.wi.x.kept) ∗
      ((t.noMem.regs.r14.toBitVec + 480#64) ↦₆₄ KeptW.ilK y.wi.x.kept) ∗
      ConLecheX86.Prove.Nat.Node.LimbCells t.noMem.regs.r14.toBitVec
        (ConLecheX86.Prove.View.WholeM.limbW M.toLMap t.noMem.regs.r14.toBitVec) (KeptW.lsp y.wi.x.kept) ∗
      ConLecheX86.Prove.Nat.Node.BoolCells t.noMem.regs.r14.toBitVec (KeptW.bt y.wi.x.kept) (KeptW.bf y.wi.x.kept) ∗
      (KeptW.lbvI y.wi.x.kept).cells t.noMem.regs.r14.toBitVec ∗
      T1MCells t.noMem.regs.r14.toBitVec (KeptW.t1m y.wi.x.kept) ∗
      T2MCells t.noMem.regs.r14.toBitVec (KeptW.t2m y.wi.x.kept) ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest t.noMem.regs.r14.toBitVec (KeptW.mem y.wi.x.kept)) ∗
    (ConLecheX86.Prove.F7.FuelCell t.noMem.regs.r14.toBitVec y.wi.φ ∗
      ConLecheX86.Prove.F7.TowerCell t.noMem.regs.r14.toBitVec false),
    ?_, ⟨⟨hso, ⟨⟨⟨⟨htok, rfl, rfl, rfl⟩, hdw⟩, FreshFrom.refl _ _⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Prove.Kept.MemoTable.TblKeep.refl _⟩,
      argsDec_of hvs, hrdx, hrsi4, hrdi,
      hE, hwl, hkept.2.wfit, hkept.1.stamps, h48, h16dd, h16, hlimr⟩, hlodd⟩,
    ⟨⟨hsa0, ⟨hta, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hkaW⟩, hwa', hrd'⟩, hsa⟩, ?_, fun _ _ => trivial, fun _ _ he => ⟨Or.inr (Or.inr he.1), he.2⟩⟩
  ·
    dsimp only [ConLecheX86.F2.Prove.F11.G0.instListWC, withAreaS, ConLecheX86.F2.Prove.Walk.Range.rangeC]
    rw [wkE_cells_img]
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.irTailW, KeptW.lbvI, ConLecheX86.Prove.Kept.LGCells, KnotWords, LimitCell,
      ConLecheX86.F2.Prove.Walk.Range.Cells, freshT, dwT, wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT, ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split, IbList,
      heap_words32_eq, ConLecheX86.Prove.F11.G0.StackMem, hpb, SepProp.sepConj_assoc]
    xentU2
  ·
    intro s
    dsimp only [ConLecheX86.F2.Prove.F11.G0.instListWC, withAreaS, ConLecheX86.F2.Prove.Walk.Range.rangeC]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun tp => sepExists_elim fun kk => sepExists_elim fun gen' => sepExists_elim fun ws' =>
      sepExists_elim fun c' => ?_
    simp only [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨hrun, hso', hvo', hva', hgr, hwl', hst'⟩ => ?_
    have hrc : t.noMem.regs.rcx.toBitVec.toNat = 0 := by rw [hrcx]; rfl
    have hsz : ((y.vs.map fun v => v.toNat).toArray).size = y.vs.length := by simp
    have hrun0 : instRevRangeWF2 memoNever (I.store y.s) t.noMem.regs.rdi.toBitVec.toNat
        (y.vs.map fun v => v.toNat).toArray 0 y.vs.length 0 = some (s.regs.rax.toBitVec.toNat, st') := by
      have h := hrun; rw [hrc] at h; exact h
    have hspec' := instRevRangeW_specF2 hwf.toWF hE (argsDec_of hvs) hrun0
    have hrun1 : instRevRangeWF2 memoNever (I.store y.s) t.noMem.regs.rdi.toBitVec.toNat
        (y.vs.map fun v => v.toNat).toArray 0 (y.vs.map fun v => v.toNat).toArray.size 0 =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [hsz]; exact hrun0
    rw [ConLecheX86.F2.Prove.F5.InstList.rangeC_post_instListW_policy memoNever 0 hwf.toWF (argsDec_of hvs)] at hrun1
    have hext : (I.store y.s).Ext st' := hspec'.2.1.ext
    have hstep : StoreStep2 (I.store y.s) st' y.wi.x.img img' :=
      storeStep_of_fresh hgr hvo'.1.2 ⟨hspec'.2.1.decl, hspec'.2.1.natRes, hspec'.2.1.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hspec'.2.1)
    have hrun' := runStoreW_of (σ := RState) (s := y.s)
        (f := fun st => instListWF2 memoNever st t.noMem.regs.rdi.toBitVec.toNat
          (y.vs.map fun v => v.toNat).toArray.reverse 0) hrun1
    have hk1 : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img' y.wi.x.kept { σ0 with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L (σ := { σ0 with store := I.store y.s }) hkept hso hext hstep
    have hts : ConLecheX86.F2.Prove.Kept.MemoTable.TblKeep (KeptW.mem y.wi.x.kept) vi'.2 := hvo'.2.2
    let k' : KeptW := { (y.wi.x.kept : KeptW) with
      gen := gen', walk := ws', irTop := tp, irK := kk, irK48 := c',
      mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter (KeptW.mem y.wi.x.kept) vi'.2 }
    have hkept' : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img' k' { σ0 with store := st' } :=
      ⟨{ hk1.1 with walkLen := hwl', stamps := hst' }, { hk1.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hk1.2.mem hvo'.2.1 hts rfl }⟩
    let x' : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) := ⟨img', vi'.1, y.wi.x.env, k', y.wi.x.hs⟩
    have hkg : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.wi.x x' :=
      ⟨grow_geom hgr, hvo'.1.1.1.2, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hwl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after' hts⟩⟩
    have hrep' : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x' { σ0 with store := st' } :=
      ⟨hso', hvo'.1.1.1.1, L.env_step henv hso hext hstep, L.h_step hh hext, hkept'⟩
    refine Entails.sepExists_right (I.setStore y.s st')
      (Entails.sepExists_right (⟨x', y.wi.φ⟩ : WkImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) ?_)
    refine entails_trans ?_ (SepProp.pure_intro ⟨?_, ⟨⟨?_, ?_, igeom_kgeom _ hgeo hkg, ⟨hφ.1, ?_⟩⟩, henv0⟩,
      KAcc.of_geom hka hkg, hlok⟩)
    · rw [wkE_cells]
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.irTailW, KeptW.lbvI, ConLecheX86.Prove.Kept.LGCells, KnotWords, LimitCell,
        ConLecheX86.F2.Prove.Walk.Range.Cells, freshT, dwT, wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT, ConLecheX86.F2.Compose.Bridge.KeptTblB.tblAll_split, IbList,
        heap_words32_eq, ConLecheX86.Prove.F11.G0.StackMem, hpb, SepProp.sepConj_assoc, x', k', ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after,
        ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after' hts]
      xentU2
    · unfold instantiateListFastShF2
      exact hrun'
    · show KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x' { σ0 with store := I.store (I.setStore y.s st') }
      rw [hset, hst]
      exact hrep'
    · show σ0.store.Ext (I.store (I.setStore y.s st'))
      rw [hset, hst]
      exact Store.Ext.trans hx0 hext
    · show ConLecheX86.F2.Prove.F7.KPadsKept σ0.store (I.store (I.setStore y.s st')) x0.img img'
      rw [hset, hst]
      exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hx0 hext hφ.2 (ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old)

end ConLecheX86.F2.Compose.Bridge
