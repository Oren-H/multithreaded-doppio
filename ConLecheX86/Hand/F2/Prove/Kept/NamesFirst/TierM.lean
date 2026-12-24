import ConLecheX86.Hand.F2.Prove.Kept.NamesFirst.Lend
import ConLecheX86.F2.Compose.Bridge.CcvAllLpWE191M

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Compose.Bridge.WalkFuelK (ent_of_eq)
open ConLecheX86.Prove.F9.Arms (resZ pureChk calleeNeed)
open ConLecheX86.Prove.F9.Lp (names PsOK)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)
open ConLecheX86.Compose.Bridge.CcvArmsB.AllLP (pvOf tailOf pvOf_length names_pv psOK_pv u32At_slice
  resZ_of_toNat)
open ConLecheX86.Compose.Bridge.CcvAllLP278 (sliceRO_split)
open ConLecheX86.Hand.Compose.LpuKept (hiCell hi2Cell imgOf cells_imgOf keptU
  lpu_keptU keptOK_U memSame_U ok_lpu acc_lpu rinv_of_ok rinv2_of_ok acc_of acc2_of
  fit_lpu fit2_lpu ok_imgOf same_imgOf length_lt length2_lt)
open ConLecheX86.Hand.Compose.LaterKept (keptL lpu_keptL later_keptL irTailW_later irTailUL_keptL irTailUL_keptU ok_later keptOK_L memSame_L acc_later)
open ConLecheX86.Hand.Compose.LaterLend (keptRestUL)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Same FrLater.Acc)
open ConLecheX86.Hand.Prove.Lpu.Top (TCells rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (allLPU2 TArgs2 TCells2 TPost2 RInv2 firstC)

open ConLecheX86.F2.Prove.F9.Arms (CcvI FirstSays firstW)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesFirst

variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

/-- The pure part of the tier's cells, read off a memory that holds them. -/
theorem q_of_first (T : ConLecheX86.F2.Prove.F11.TierI) (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat)
    {y : CcvI.WArgs (T.toCcvE K hlb hf cap) ConLecheX86.F2.Prove.F9.Arms.LpsE} {t : MachineData} {R : SepProp} {m : Mem 64} (h : m ⊨ (CcvI.namesFirstWR (T.toCcvE K hlb hf cap)).pre y t ∗ R) :
    ConLecheX86.F2.Prove.F11.CcvQ T y.S y.B y.d y.σ.core y.g.1 := by
  have h2 : m ⊨ ((⌜ConLecheX86.F2.Prove.F11.CcvQ T y.S y.B y.d y.σ.core y.g.1⌝ ∗ ConLecheX86.F2.Prove.F11.CcvCells T y.S y.B y.d y.g.1) ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R := h
  rw [sepConj_assoc, sepConj_assoc] at h2
  exact ConLecheX86.Prove.F11.sat_pure (R := emp) (by rw [sepConj_emp]; exact h2)

/-- The return of the tier's form, the model's state kept. -/
theorem first_post_intro {T : CcvI} {y : CcvI.WArgs T ConLecheX86.F2.Prove.F9.Arms.LpsE} {t s : MachineData} (r : Option Bool) (g' : T.G) (h1 : FirstSays T.K (T.stW y.σ) y.a.lps y.a.e r)
    (h2 : s.regs.rax.toBitVec.setWidth 32 = firstW r) (h3 : T.Grows y.σ y.g y.σ g') :
    T.W y.S y.B y.d y.σ g' ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢ (CcvI.namesFirstWR T).post y t s :=
  fun h hh => ⟨r, g', SepProp.pure_intro ⟨h1, h2, h3⟩ h hh⟩

set_option maxHeartbeats 1600000 in
/-- **`names_first` at the environment-keeping tier.** -/
theorem first_tierE (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat)
    {l : Int64}
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hALP : ∀ st ps h, K.allLPDefinedH st ps h = ConLecheX86.Model.allLPDefinedH st ps h)
    (h : firstC.Meets 0 l) :
    (ConLecheX86.F2.Prove.F9.Arms.CcvI.namesFirstWR (T.toCcvE K hlb hf cap)).Meets 0 l := by
  obtain ⟨V, Kc, I, I_eq, cn⟩ := T
  subst hV
  refine meets_refine_res h ?_
  intro y t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, ⟨⟨j, hL, hat⟩, htop⟩, ⟨hlive, hdec⟩⟩, hlo, hneed⟩ := hargs
  obtain ⟨⟨hB, hHs, hbl⟩, hSA⟩ := hacc
  have hq : ConLecheX86.F2.Prove.F11.CcvQ _ y.S y.B y.d y.σ.core y.g.1 := q_of_first _ K hlb hf cap hsat
  have hrep := hq.1
  have hka := hq.2.1
  have hwf2 : y.σ.core.store.WF2 := hrep.1.wf2
  have hwl : y.g.1.x.kept.walk.length = aWords :=
    ConLecheX86.F2.Compose.Bridge.CcvAllLP278M.kept_walkLenMF hrep.2.2.2.2
  have hst : StampsLe y.g.1.x.kept.gen y.g.1.x.kept.walk :=
    ConLecheX86.F2.Compose.Bridge.CcvAllLP278M.kept_stampsMF hrep.2.2.2.2
  have hlo' : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.g.1.lim.toNat := hlo
  have hneed' : y.lo.toNat + calleeNeed ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hcn : calleeNeed = 2048 := rfl
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.d.b.bb + BitVec.ofNat 64 (8 * j) := by
    have hd := hdi
    rw [hL] at hd
    exact hd
  have hjK : j + lpsWords y.a.lps.length ≤ y.d.b.bw.length := Nat.le_trans hat.1 htop
  have hj : j ≤ y.d.b.bw.length := by omega
  have hsl : ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length = lpsWords y.a.lps.length := by
    rw [List.length_take, List.length_drop]; omega
  have hn : y.a.lps.length + 1 ≤ 2 * ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length := by
    rw [hsl]; unfold lpsWords; omega
  have hpl := pvOf_length hn
  have hnames : names (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) = y.a.lps := by
    refine names_pv hn fun i hi => ?_
    rw [u32At_slice y.d.b.bw j (lpsWords y.a.lps.length) (i + 1) (by unfold lpsWords; omega)]
    exact hat.2.2 i hi
  have hps : PsOK (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length) := by
    refine psOK_pv hn ?_
    rw [u32At_slice y.d.b.bw j (lpsWords y.a.lps.length) 0 (by unfold lpsWords; omega)]
    exact hat.2.1
  have hok := ok_lpu hrep.2.2.2.2
  have hlat : FrLater.Holds y.σ.core.store y.g.1.x.kept.mem.fr.later := ok_later hrep.2.2.2.2
  have hla := acc_lpu (M := M) (B := y.B) hka.2.2.2.2
  refine ⟨⟨⟨y.σ.core.store, y.g.1.x.img.us,
      pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length, y.g.1.lim,
      y.g.1.x.kept.gen, y.g.1.x.kept.wb, y.g.1.x.kept.walk, y.lo⟩,
      ConLecheX86.Hand.Kept.FrLpu.dict y.g.1.x.kept.mem.fr.lpu, y.g.1.x.kept.mem.fr.lpu.dw,
      y.g.1.x.kept.mem.fr.lpu.ws, ConLecheX86.Hand.Kept.FrLpu.dict2 y.g.1.x.kept.mem.fr.lpu,
      y.g.1.x.kept.mem.fr.lpu.dw2, y.g.1.x.kept.mem.fr.lpu.ws2, y.g.1.x.kept.mem.fr.later⟩,
    ConLecheX86.F2.Compose.Bridge.CcvAllLP278.storeRestF y.S y.g.1.x.img ∗ wT.cells y.S y.g.1.x.tv ∗ wEnvCells y.S y.B y.g.1.x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.g.1.x.hs ∗
      keptRestUL M y.S y.g.1.x.kept ∗ hiCell y.S (y.g.1.x.kept.mem.fr.lpu.cw.extractLsb' 32 32) ∗
      hi2Cell y.S (y.g.1.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32) ∗
      ConLecheX86.Prove.F7.FuelCell y.S y.g.1.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
      IbRoom y.S y.d.rb y.g.1.rt y.d.rl ∗
      memRegion y.d.rt0 (y.g.1.rt.toNat - y.d.rt0.toNat) ∗
      (y.d.b.bb ↦₆₄ᵣ* y.d.b.bw.take j) ∗
      ((y.d.b.bb + BitVec.ofNat 64 (8 * j) +
        BitVec.ofNat 64 (8 * ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)).length)) ↦₆₄ᵣ*
        (y.d.b.bw.drop j).drop (lpsWords y.a.lps.length)) ∗
      ConLecheX86.Prove.F9.pointsToWords32RO
        (y.d.b.bb + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (4 * (y.a.lps.length + 1)))
        (tailOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length),
    ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he.1⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F9.Arms.CcvI.namesFirstWR, ConLecheX86.F2.Prove.F9.Arms.CcvI.amW, ConLecheX86.F2.Prove.F9.Arms.CcvI.allLPW,
      ConLecheX86.F2.Prove.F11.TierI.toCcvE, ConLecheX86.F2.Prove.F11.TierI.toCcvR, ConLecheX86.F2.Prove.F11.CcvW, ConLecheX86.F2.Prove.F11.CcvCells,
      KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, Blk.cells,
      firstC, allLPU2, TCells2, TCells, ConLecheX86.F2.Prove.F9.Lp.NCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.KeptW.lbvI, irTailW_later, keptRestUL, ConLecheX86.Hand.Compose.LpuKept.cells_split, walkCellsW,
      ConLecheX86.F2.Compose.Bridge.CcvAllLP278.storeRestF, wT, h14', h15', hdi']
    rw [ConLecheX86.F2.Prove.F11.LpsTier.wordsRO3 y.d.b.bb y.d.b.bw j (lpsWords y.a.lps.length) hj,
      sliceRO_split _ _ y.a.lps.length hn]
    simp only [sepConj_assoc]
    refine pure_elim fun _ => ?_
    refine ent_of_eq ?_
    ac_rfl
  ·
    refine ⟨⟨hwf2, hrep.1.arena, ?_, hps, hwl, hst, ?_, hwfit _ _ _ hrep, ?_⟩, ⟨rinv_of_ok hok hwf2.toWF, ?_,
      rinv2_of_ok hok hwf2.toWF, ?_, ?_, hlat⟩, ?_⟩
    · show (y.σ.core.store.viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hsi]
      exact WalkPureAux.viewE_isSome_of_decodeE hdec
    · show y.lo.toNat + 32 ≤ y.g.1.lim.toNat
      omega
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit_lpu hla
    · show (t.noMem.regs.r14.toBitVec + rOff).toNat + _ + _ ≤ _
      rw [h14]; exact fit2_lpu hla
    · show y.lo.toNat + 48 ≤ y.g.1.lim.toNat
      omega
    · show y.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hSA⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.g.1.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show RdOK t.noMem.regs.rdi.toBitVec
        (4 * (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length).length)
      rw [hdi, hL, hpl]
      exact hbl.sub (8 * j) _ (by unfold lpsWords at hjK; omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.g.1.x.kept.wb (8 * aWords)
      rw [← hwl]
      first
        | exact hka.2.2.2.2.2.2.2.2.2
        | exact hka.2.2.2.2.2.2.2.2.2.1
        | exact hka.2.2.2.2.2.2.2.2.1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff) 260
      rw [h14]; exact (acc_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc_of hla hok).2
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) 260
      rw [h14]; exact (acc2_of hla hok).1
    · show WrOK (t.noMem.regs.r14.toBitVec + rOff + _) _
      rw [h14]; exact (acc2_of hla hok).2
    · show FrLater.Acc t.noMem.regs.r14.toBitVec y.g.1.x.kept.mem.fr.later
      rw [h14]; exact acc_later (M := M) (B := y.B) hka.2.2.2.2
  ·
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    have hsays : ConLecheX86.F2.Prove.F9.Arms.FirstSays K y.σ.core.store y.a.lps y.a.e r := by
      intro b hb
      have hb0 : ConLecheX86.Model.allLPDefinedH y.σ.core.store
          (names (pvOf ((y.d.b.bw.drop j).take (lpsWords y.a.lps.length)) y.a.lps.length))
          t.noMem.regs.rsi.toBitVec.toNat = some b := hr b hb
      rw [hnames, hsi] at hb0
      rw [hALP]
      exact hb0
    show _ ⊢ _
    simp only [firstC, allLPU2, TPost2, TCells2, TCells, ConLecheX86.F2.Prove.F9.Lp.NCells, hdi', h14', h15',
      sepExists_sepConj]
    refine sepExists_elim fun gen' => sepExists_elim fun aws' => sepExists_elim fun D' =>
      sepExists_elim fun dw' => sepExists_elim fun ws' => sepExists_elim fun D2' =>
      sepExists_elim fun dw2' => sepExists_elim fun ws2' => sepExists_elim fun q' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hψ => ?_
    obtain ⟨⟨hl', hs', -⟩, -, -, hR, hR2, hq'⟩ := hψ
    have hq2 : FrLater.Holds y.σ.core.store q' := hq'
    have hqs : FrLater.Same y.g.1.x.kept.mem.fr.later q' := hq2.1.trans hlat.1.symm
    have hR' : RInv y.σ.core.store D' dw' ws' := hR
    have hR2' : RInv2 y.σ.core.store D' D2' dw2' ws2' := hR2
    have hD' := length_lt hR'
    have hD2' := length2_lt hR2'
    let hi := y.g.1.x.kept.mem.fr.lpu.cw.extractLsb' 32 32
    let hi2 := y.g.1.x.kept.mem.fr.lpu.cw2.extractLsb' 32 32
    let x' : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
      ⟨y.g.1.x.img, y.g.1.x.tv, y.g.1.x.env, keptL (keptU y.g.1.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) q',
        y.g.1.x.hs⟩
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.g.1.fe x' y.σ.core :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1,
        keptOK_L (keptOK_U hrep.2.2.2.2 hl' hs' (ok_imgOf hi hi2 hR' hR2')) hq2⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.g.1.x x' :=
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, (memSame_U (same_imgOf hi hi2 hok hR' hR2')).trans
            (memSame_L (k := keptU y.g.1.x.kept gen' aws' (imgOf D' dw' ws' hi D2' dw2' ws2' hi2)) hqs)⟩⟩
    have hqw : ConLecheX86.F2.Prove.F11.CcvQ (⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kc, I, I_eq, cn⟩ : ConLecheX86.F2.Prove.F11.TierI)
        y.S y.B y.d y.σ.core { y.g.1 with x := x' } :=
      ⟨hkrep, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeom, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
        hq.2.2.2.2.2⟩
    refine entails_trans ?_ (first_post_intro
      (T := (⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kc, I, I_eq, cn⟩ : ConLecheX86.F2.Prove.F11.TierI).toCcvE K hlb hf cap)
      (y := y) (t := t.noMem) (s := s) r ⟨{ y.g.1 with x := x' }, y.g.2⟩ hsays (firstW_rax hrax)
      ⟨⟨Store.Ext.refl _,
        ConLecheX86.F2.Prove.F11.IGeom.of_kgeom
          (⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kc, I, I_eq, cn⟩ : ConLecheX86.F2.Prove.F11.TierI) hgeom,
        Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, rfl, rfl, id⟩, rfl⟩)
    show _ ⊢ ConLecheX86.F2.Prove.F11.CcvW
      (⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, Kc, I, I_eq, cn⟩ : ConLecheX86.F2.Prove.F11.TierI) y.S y.B y.d y.σ.core
      { y.g.1 with x := x' } ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)
    simp only [x', ConLecheX86.F2.Prove.F11.CcvW, ConLecheX86.F2.Prove.F11.CcvCells, KCells, StoreCells2,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, Blk.cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.KeptW.lbvI, irTailW_later, keptRestUL, irTailUL_keptL, irTailUL_keptU, lpu_keptL, lpu_keptU, later_keptL,
      cells_imgOf y.S ws' hi ws2' hi2 hR'.1 hD' hR2'.1 hD2', walkCellsW, ConLecheX86.F2.Compose.Bridge.CcvAllLP278.storeRestF, wT]
    simp only [keptL, keptU, sepConj_assoc]
    refine entails_trans ?_ (pure_intro hqw)
    rw [ConLecheX86.F2.Prove.F11.LpsTier.wordsRO3 y.d.b.bb y.d.b.bw j (lpsWords y.a.lps.length) hj,
      sliceRO_split _ _ y.a.lps.length hn]
    refine ent_of_eq ?_
    ac_rfl

/-- **`names_first` at the plain tier**: the same call, with less said of the layout after it. -/
theorem first_tierR {T : ConLecheX86.F2.Prove.F11.TierI} (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : ConLecheX86.F2.Prove.F11.CcvFactsR T K hlb) (cap : Nat) {l : Int64}
    (h : (CcvI.namesFirstWR (T.toCcvE K hlb hf cap)).Meets 0 l) : (CcvI.namesFirstWR (T.toCcvR K hlb hf cap)).Meets 0 l := by
  refine meets_refine_res h fun y t _ _ hargs hacc _ =>
    ⟨⟨y.S, y.B, y.d, y.σ, y.g, y.lo, y.a⟩, emp, ?_, hargs, hacc, fun s _ => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    exact entails_refl _
  · rw [sepConj_emp]
    show (∃∗ r : Option Bool, ∃∗ g' : ConLecheX86.F2.Prove.F11.CcvGT T, _) ⊢ _
    refine sepExists_elim fun r => sepExists_elim fun g' => pure_elim fun hφ => ?_
    refine entails_trans ?_ (sepExists_intro r)
    refine entails_trans ?_ (sepExists_intro g')
    exact pure_intro ⟨hφ.1, hφ.2.1, hφ.2.2.1⟩

end ConLecheX86.Hand.F2.Prove.Kept.NamesFirst
