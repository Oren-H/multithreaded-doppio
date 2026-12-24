import ConLecheX86.F2.Prove.F11.MentionsGo
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.Prove.F11.MentionsAny
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.MentionsAny
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.MentionsAny
open ConLecheX86.Prove.F11.MentionsGo (mentKind names bw area_top2 area_top4 wpS_open1)
open ConLecheX86.F2.Prove.F11.MentionsAnyCode
open ConLecheX86.F2.Prove.F11.MentionsGo (mentGoC mentAnyC MAArgs MentQ mentGo_met)
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc NumGeom oWn wnWords numW setEnts setEnts_ok wpS_entsKeep wpS_entsZero wpS_entsBack)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode area_step numCells_two setMark setMark_ok)

variable [XHost]

/-- The facts of the entry `t`. -/
def AEntry (y : MAArgs) (t : MachineData) : Prop :=
  mentAnyC.args y t ∧ mentAnyC.acc y t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8

omit [XHost] in
theorem numW_next (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  unfold numW
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem area_top80 (lo r : BitVec 64) (h : lo.toNat + 80 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 80#64) 64 ∗ memRegion lo ((r - 80#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 80#64).toNat - lo.toNat) + 64 + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia), memRegion_split lo _ 64 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 80#64).toNat - lo.toNat) = r - 80#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 ((r - 80#64).toNat - lo.toNat + 64) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a3 : lo + BitVec.ofNat 64 ((r - 80#64).toNat - lo.toNat + 64 + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2, a3]
  generalize memRegion lo _ = A
  generalize memRegion (r - 80#64) 64 = B
  generalize memRegion (r - 16#64) 8 = C
  generalize memRegion (r - 8#64) 8 = D
  ac_rfl

def Later (x : MAArgs) (t : MachineData) (y : MAArgs) (s : MachineData) : Prop :=
  (∃ c : NumSt, NumOK c ∧ y = { x with w := { x.w with c := c } }) ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

abbrev AnyDoor (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := Again mentAnyC 0 Later (Kraken.Labels.label! "ib_mentions_any_b") y R ra t st

abbrev AnyFin (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW mentAnyC AnyDoor 0 y R ra t st

def AFrame (ra : Int64) (t : MachineData) (r : BitVec 64) (e : BitVec 32) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ memRegion (r - 64#64) 8 ∗ ((r - 72#64) ↦₆₄ BitVec.setWidth 64 e)

omit [XHost] in
theorem area_top10 (lo r : BitVec 64) (h : lo.toNat + 80 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 72#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion lo ((r - 80#64).toNat - lo.toNat) := by
  have h0 := area_step (lo := lo) (r := r) 0 8 rfl (by lia)
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r] at h0
  rw [h0, area_step 8 16 rfl (by lia), area_step 16 24 rfl (by lia), area_step 24 32 rfl (by lia), area_step 32 40 rfl (by lia), area_step 40 48 rfl (by lia), area_step 48 56 rfl (by lia),
    area_step 56 64 rfl (by lia), area_step 64 72 rfl (by lia), area_step 72 80 rfl (by lia)]

def AMem (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      KDoorCells t.regs.r14.toBitVec y.w.lim c ∗ memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ∗ R)

inductive KDCut | entry | run (c : NumSt) | full (c : NumSt) (e : BitVec 32)

def acuts (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts KDCut where
  lab
    | .entry => "ib_mentions_any__door" | .run _ => "ib_mentions_any__run" | .full _ _ => "ib_mentions_any__full"
  pre
    | .entry => fun s => ARegs t s ∧ AEntry y t
    | .run c => fun s => ARegs t s ∧ AEntry y t ∧ Memo (MentQ y.w.st (names y.as) c.num) c.num c
    | .full c _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ AEntry y t ∧ NumOK c
  mem
    | .entry => fun _ => SepProp.Satisfies (AMem y R ra t y.w.c)
    | .run c => fun _ => SepProp.Satisfies (AMem y R ra t c)
    | .full c e => fun _ => SepProp.Satisfies (AFrame ra t t.regs.rsp.toBitVec e ∗ memRegion (t.regs.rsp.toBitVec - 80#64) 8 ∗ memRegion y.w.lo ((t.regs.rsp.toBitVec - 80#64).toNat - y.w.lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗ KWalkCells t.regs.r14.toBitVec y.w.lim c ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)
  meas
    | .entry => fun _ => 2 | .run _ => fun _ => 1 | .full _ _ => fun _ => 0

theorem acuts_mem_run (y : MAArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) (m : DataMem) :
    (acuts y R ra t).mem (.run c) s m = SepProp.Satisfies (AMem y R ra t c) m := rfl

theorem acuts_pre_run (y : MAArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (c : NumSt) :
    (acuts y R ra t).pre (.run c) s = (ARegs t s ∧ AEntry y t ∧ Memo (MentQ y.w.st (names y.as) c.num) c.num c) := rfl

/-- The post from the cells after the walk. -/
theorem any_post_intro {y : MAArgs} {t st : MachineData} (c : NumSt) (ha : KDoorAfter y.w.c c) :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      KDoorCells t.regs.r14.toBitVec y.w.lim c ∗ memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ⊢ mentAnyC.post y t st :=
  fun h hp => ⟨c, (pure_intro ha) h hp⟩

/-- **A return of `ib_mentions_any`**: what the outcome asks, from the cells after the walk. -/
theorem any_ret {y : MAArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (c : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : KDoorAfter y.w.c c)
    (hres : st.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
        KDoorCells t.regs.r14.toBitVec y.w.lim c ∗ memRegion y.w.lo (t.regs.rsp.toBitVec.toNat - y.w.lo.toNat)) ∗ R)) :
    AnyFin y R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (any_post_intro (st := st) c ha))) hm

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (acuts y R ra t).Region (AnyFin y R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hwf, har, hdx32, hve, ⟨hok, hslack⟩, hrsi, h60, hlo80⟩, ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩, hal, hrR⟩ := id hE
  obtain ⟨hwT, hng, hwW⟩ := id hNA
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4 hwT hng
  have hS3640 : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := hS4.sub 3640 4 (by decide)
  have hR3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr hS3640
  simp only [AMem, KDoorCells, KWalkCells, NumCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hc
    have hN := raise_lt hok.num hc
    have hmm : Memo (MentQ y.w.st (names y.as) (y.w.c.num + 1)) (y.w.c.num + 1) { y.w.c with num := y.w.c.num + 1 } :=
      Memo.start hok hN fun k r h => Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r h
    xcutm (KDCut.run { y.w.c with num := y.w.c.num + 1 })
    · rw [acuts_pre_run]
      exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hmm⟩
    · rw [acuts_mem_run]
      simp only [AMem, KDoorCells, KWalkCells, NumCells]
      rw [← h14, ← h15, ← hsp, memRegion_zero, SepProp.emp_sepConj, ← numW_next]
      xsep hm
    · show 1 < 2
      decide
  ·
    have hlo80' : y.w.lo.toNat + 80 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; exact hlo80
    rw [area_top80 y.w.lo s.regs.rsp.toBitVec hlo80']
    have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e80 : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hstk80 := hSA.guard (slack := 80) (by lia)
    rw [← hsp] at hstk80
    xcallHe hbw with ({ y.w.c with num := y.w.c.num + 1 } : NumSt) (frame := F)
    case hd => decide
    case hmem =>
      simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [e16, e80, ← numW_next]
      xent
    case hal =>
      xnormt
      have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    case hdf => xn hdf
    case hargs => exact ⟨hok.len, hng⟩
    case hacc => exact ⟨hS4, hwT⟩
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hstk80.1.within ?_, hstk80.2.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, h14', h15', hdf', -⟩ := hends
      refine Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ha ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩, SepProp.Satisfies.mono (by xaf) hm'⟩)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, -, hdx', hdi', hsi', -, -, htn⟩ := hφ
      have hmm : Memo (MentQ y.w.st (names y.as) 1) 1 y.w.c.cleared := Memo.cleared hok.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (by decide) k r h
      xrun hk
      xcutm (KDCut.run y.w.c.cleared)
      · rw [acuts_pre_run]
        refine ⟨⟨hsp, hsaved, by first | rfl | assumption, Kept.intro, ?_, ?_, ?_⟩, hE, hmm⟩
        · exact hdi'.trans hdi
        · exact hsi'.trans hsi
        · exact hdx'.trans hdx
      · rw [acuts_mem_run]
        simp only [AMem, KDoorCells, KWalkCells]
        rw [← h14, ← h15, ← hsp, area_top80 y.w.lo s.regs.rsp.toBitVec hlo80', memRegion_zero, SepProp.emp_sepConj]
        rw [show ({ y.w.c with num := y.w.c.num + 1 } : NumSt).cleared = y.w.c.cleared from rfl] at hm
        xsep hm
      · show 1 < 2
        decide

set_option maxHeartbeats 2000000 in
theorem r_run {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (hgo : ∀ n p as, ConLecheX86.F2.Prove.F11.MentionsGo.Met n p as) (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) : (acuts y R ra t).Region (AnyFin y R ra t) (.run c) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hmm⟩ := hpre
  obtain ⟨⟨hwf, har, hdx32, hve, ⟨hok, hslack⟩, hrsi, h60, hlo80⟩, ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩, hal, hrR⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS4 hNA
  rw [← h15] at hB
  rw [← hsp] at hSA hlo80 hal
  have hr8 := s.regs.rsp.toBitVec.isLt
  have h80n : (s.regs.rsp.toBitVec - 80#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp80 : s.regs.rsp.toBitVec - 72#64 - 8 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp80' : s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 := hsp80
  have hWs : WrOK (s.regs.rsp.toBitVec - 80#64) 88 := hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hS4.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  have hed : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = t.regs.rdx.toBitVec.toNat := by
    rw [hdx]; simp only [BitVec.toNat_setWidth]; lia
  simp only [AMem, KDoorCells, KWalkCells]
  obtain ⟨Z0, eZ0, eZ0'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c
  rw [← h14, ← h15, ← hsp, area_top10 y.w.lo s.regs.rsp.toBitVec hlo80, memRegion_zero, SepProp.emp_sepConj, eZ0]
  xrun hk
  refine wpS_callDoor (D := 8) ?htgt (hgo (t.regs.rdx.toBitVec.toNat + 1) t.regs.rdi.toBitVec y.as) (x := { y.w with c := setEnts c 0#32 })
    (W := OwnLeft (MentQ y.w.st (names y.as) c.num) ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as)) { y.w with c := setEnts c 0#32 } s.regs.r14.toBitVec
      (s.regs.rsp.toBitVec - 80#64))
    (F := AFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R) (by decide) (by decide) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ hw
    have h := own_door hw
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at h ⊢
    rw [hsp80] at h ⊢
    exact h
  case hmem =>
    simp only [mentGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp80, hsp80', eZ0']
    simp only [AFrame]
    rw [← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [mentGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, ⟨hmm.ents 0#32, hslack⟩, ?_, ?_, h60⟩
    · xnormt; rw [hed]; lia
    · xnormt; rw [hed]; exact hdx32
    · xnormt; rw [hed]; exact hve
    · xnormt; rw [hdi]
    · xnormt; rw [hsi, hrsi]
  case hacc =>
    simp only [mentGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp80]
    exact ⟨⟨hB, hS4, hNA, hSA.below (by lia)⟩, hP⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp80]
    exact (hSA.below (n := 80) (by lia)).guard (by rw [h80n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨hg, SepProp.Satisfies.mono (by xaf) hm'⟩)))
  case hret =>
    intro s'' hres
    refine wpS_open0 (fun c1 hφ => ?_)
    simp only [KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    obtain ⟨Z1, eZ1, eZ1'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c1
    rw [hsp80, hsp80', eZ1]
    simp only [AFrame]
    have hres' : s''.regs.rax.toBitVec = bw (mentP y.w.st (names y.as) t.regs.rdx.toBitVec.toNat) := by
      have h := hres
      simp only [mentGoC] at h
      xnorm_at h
      rw [hed] at h
      exact h
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 80#64 = 0#64 := by simpa using hz
      rw [h0] at h80n
      simp at h80n
      lia
    xrun hk
    xend
    have hw : BitVec.setWidth 32 (BitVec.setWidth 64 c.wk.ents) = c.wk.ents := by simp
    refine any_ret (setEnts c1 c.wk.ents) (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ Kept.intro (setEnts_ok hφ.memo.ok _) hres' ?_
    simp only [KDoorCells, KWalkCells]
    rw [← h14, ← h15, ← hsp, area_top10 y.w.lo s.regs.rsp.toBitVec hlo80, eZ1']
    try rw [hw] at hm
    refine Satisfies.mono (?_ : _ ⊢ _) hm
    xent
  case hback =>
    intro s'' b1 b2 b3 b4
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    refine wpS_conseq (M' := fun m => ∃ c1 : NumSt, NumOK c1 ∧ (m ⊨ ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (AFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
      memRegion y.w.lo ((s.regs.rsp.toBitVec - 80#64).toNat - y.w.lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as) ∗
      KWalkCells s.regs.r14.toBitVec y.w.lim c1 ∗ R))) (fun m hm => ?_) ?_
    · simp only [Reg64s.get64] at hm
      rw [show s.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 80#64 from hsp80] at hm
      unfold OwnLeft at hm
      have h1 : m ⊨ (memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec y.w.ws) ∗ (t.regs.rdi.toBitVec ↦₃₂ᵣ* y.as)) ∗
          ((∃∗ c' : NumSt, ⌜KAfter (MentQ y.w.st (names y.as) c.num) (setEnts c 0#32) c'⌝ ∗ KWalkCells s.regs.r14.toBitVec y.w.lim c') ∗
            (memRegion y.w.lo ((s.regs.rsp.toBitVec - 80#64).toNat - y.w.lo.toNat) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (AFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R)))) := by
        refine Satisfies.mono (Entails.of_eq ?_) hm
        generalize (∃∗ c' : NumSt, ⌜KAfter (MentQ y.w.st (names y.as) c.num) (setEnts c 0#32) c'⌝ ∗ KWalkCells s.regs.r14.toBitVec y.w.lim c') = N
        ac_rfl
      obtain ⟨c1, hc1, h2⟩ := open0 h1
      refine ⟨c1, hc1.memo.ok, Satisfies.mono (Entails.of_eq ?_) h2⟩
      ac_rfl
    refine wpS_exists fun c1 => wpS_prop fun hc1 => ?_
    rw [← g14]
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    xstep 2
    xcut (.full c1 c.wk.ents)
    · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, hE, hc1⟩
    · rw [g14] at hm
      rw [← hsp, ← h14, ← h15]
      refine Satisfies.mono (Entails.of_eq ?_) hm
      ac_rfl

set_option maxHeartbeats 1000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (y : MAArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (e : BitVec 32) (hstk : StackOK 0 t) :
    (acuts y R ra t).Region (AnyFin y R ra t) (.full c e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hE, hc⟩ := hpre
  obtain ⟨⟨hwf, har, hdx32, hve, ⟨hok, hslack⟩, hrsi, h60, hlo80⟩, ⟨⟨hB, hS4, hNA, hSA⟩, hP⟩, hal, hrR⟩ := id hE
  have hr8 := t.regs.rsp.toBitVec.isLt
  rw [← h14] at hS4
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hWs : WrOK s.regs.rsp.toBitVec 80 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 80 := RdOK.of_wr hWs
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS4.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS4.sub 3908 4 (by decide)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := hsp.symm
  have a80 : t.regs.rsp.toBitVec - 80#64 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [AFrame, KWalkCells]
  rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, ht, ← h14, ← h15, eZ]
  xrun hk
  refine again_exit (y := { y with w := { y.w with c := setMark (setEnts c e) (c.wk.mark - 1#64) } }) (fun st h => Or.inl (Or.inr h)) (fun _ => ⟨⟨_, setMark_ok (setEnts_ok hc _) _, rfl⟩, rfl, rfl, rfl⟩)
    (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf ⟨hwf, har, hdx32, hve, ⟨setMark_ok (setEnts_ok hc _) _, hslack⟩, hrsi, h60, ?_⟩ ?_ hstk ?_
  · xnormt; rw [← ht]; exact hlo80
  · show KWalkAcc _ _ ∧ _
    refine ⟨?_, hP⟩
    unfold KWalkAcc
    xnormt
    rw [← ht, h15, h14]
    exact ⟨hB, h14 ▸ hS4, hNA, hSA⟩
  · simp only [mentAnyC, KDoorCells, KWalkCells, MachineData.noMem]
    xnormt
    rw [← ht, area_top10 y.w.lo t.regs.rsp.toBitVec hlo80, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, eZ']
    xent

theorem mentAny_met {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl)
    (hlh : ConLecheX86.Prove.F9.LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (look : KLookRuns) :
    MeetsW mentAnyC AnyDoor 0 (Kraken.Labels.label! "ib_mentions_any__door") := by
  have hgo := mentGo_met hk hlh look
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (acuts y R ra t).runs_label (fun
    | .entry => r_entry hk hbw y R ra t
    | .run c => r_run hk hleaf hgo y R ra t c
    | .full c e => r_full hk y R ra t c e hstk) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.MentionsAny
