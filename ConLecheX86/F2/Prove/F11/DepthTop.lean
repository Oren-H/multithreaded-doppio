import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.F11.DepthGo
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells numW numW_toNat)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says KLookRuns bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode area_step numCells_two setMark setMark_ok)

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-! ## Frames -/

omit [XHost] in
/-- The top 16 bytes of the stack area, as two cells. -/
theorem area_top2 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 16#64).toNat - lo.toNat) + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 16#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8)]

omit [XHost] in
theorem numW_up {N : Nat} (h : N + 1 < 2 ^ 16) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat (by lia), numW_toNat h, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem numW_over {N : Nat} (h1 : N < 2 ^ 16) (h : ¬ N + 1 < 2 ^ 16) : numW N + 65536#32 = numW 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat h1, numW_toNat (by decide), BitVec.toNat_ofNat]
  lia

/-! ## `ib_depth` -/

def Later (x : KWalk) (t : MachineData) (y : KWalk) (s : MachineData) : Prop := (∃ c : NumSt, NumOK c ∧ y = { x with c := c }) ∧ s.regs.rdi = t.regs.rdi

abbrev DepthDoor (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := Again depthC 0 Later (Kraken.Labels.label! "ib_depth_b") x R ra t st

abbrev TopFin (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW depthC DepthDoor 0 x R ra t st

def TopMem (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KDoorCells t.regs.r14.toBitVec x.lim c ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def TopFrame (ra : Int64) (t : MachineData) (r : BitVec 64) (e : BitVec 32) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ memRegion (r - 48#64) 8 ∗ ((r - 56#64) ↦₆₄ BitVec.setWidth 64 e)

omit [XHost] in
theorem area_top8 (lo r : BitVec 64) (h : lo.toNat + 64 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion lo ((r - 64#64).toNat - lo.toNat) := by
  have h0 := area_step (lo := lo) (r := r) 0 8 rfl (by lia)
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r] at h0
  rw [h0, area_step 8 16 rfl (by lia), area_step 16 24 rfl (by lia), area_step 24 32 rfl (by lia), area_step 32 40 rfl (by lia), area_step 40 48 rfl (by lia), area_step 48 56 rfl (by lia),
    area_step 56 64 rfl (by lia)]

inductive TCut | entry | run (c : NumSt) | full (c : NumSt) (e : BitVec 32)

abbrev TopEnt (x : KWalk) (t : MachineData) : Prop := t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ depthC.args x t ∧ depthC.acc x t ∧ RdOK t.regs.rsp.toBitVec 8

def topCuts (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab
    | .entry => "ib_depth__door"
    | .run _ => "ib_depth__run"
    | .full _ _ => "ib_depth__full"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ TopEnt x t
    | .run c => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ TopEnt x t ∧ Memo (DepthQ x.st c.num) c.num c
    | .full c _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ TopEnt x t ∧ NumOK c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (depthC.pre x t.noMem ∗ R))
    | .run c => fun _ => SepProp.Satisfies (TopMem x R ra t c)
    | .full c e => fun _ => SepProp.Satisfies (TopFrame ra t t.regs.rsp.toBitVec e ∗ memRegion (t.regs.rsp.toBitVec - 64#64) 8 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 64#64).toNat - x.lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)
  meas
    | .entry => fun _ => 2
    | .run _ => fun _ => 1
    | .full _ _ => fun _ => 0

omit [XHost] in
theorem top_post_intro {x : KWalk} {t : MachineData} (c' : NumSt) (hφ : KDoorAfter x.c c') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ KDoorCells t.regs.r14.toBitVec x.lim c' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ TopPost x t :=
  fun h hp => ⟨c', (pure_intro hφ) h hp⟩

/-- **A return of `ib_depth`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : KWalk} {R : SepProp} {ra : Int64} {t st : MachineData} (c' : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hφ : KDoorAfter x.c c')
    (hres : st.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ TopMem x R ra t c') : TopFin x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (top_post_intro (t := t.noMem) c' hφ))) hm

set_option maxHeartbeats 1000000 in
theorem t_entry {k : Nat} (hk : XInfixAt code k) (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (topCuts x R ra t).Region (TopFin x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hent⟩ := hpre
  obtain ⟨hal, hargs, hacc, hrR⟩ := id hent
  obtain ⟨hwf, har, h32, hve, ⟨hno, hslack⟩, hlo⟩ := id hargs
  obtain ⟨hB, hS, hNA, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hNA
  rw [← h15] at hB
  rw [← hsp] at hSA hlo
  have hsp80 : s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  have hsp16' : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [depthC, KDoorCells, KWalkCells, NumCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hc
    have hN := raise_lt hno.num hc
    rw [numW_up hN]
    xcut (.run { x.c with num := x.c.num + 1 })
    · exact ⟨hsp, hrdi, hsaved, hdf, hent, Memo.start hno hN (fun k r h => Says.oldP (Nat.le_add_left 1 _) hN (Nat.lt_succ_self _) k r h)⟩
    · simp only [TopMem, KDoorCells, KWalkCells, NumCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    rename_i hc
    rw [numW_over hno.num (raise_ge hno.num hc), area_top2 x.lo s.regs.rsp.toBitVec (by lia),
      area_top x.lo (s.regs.rsp.toBitVec - 16#64) 64 (by rw [h16n]; lia)]
    xcallHe hclr with ({ x.c with num := 0 } : NumSt) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64).toNat - x.lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.ws) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ R
    case hd => decide
    case hmem =>
      simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp16']
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs => exact ⟨hno.len, hNA.2.1⟩
    case hacc => exact ⟨hS, hNA.1⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp16']
      exact (hSA.below (n := 16) (by lia)).guard (by rw [h16n]; lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, g14, g15, gdf, -⟩ := hends
      exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨GiveUp.exhausted, g14.trans h14, g15.trans h15, gdf, Kept.intro⟩,
        any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))⟩)))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      rw [hsp16']
      obtain ⟨-, -, -, hdi', -, -, -, htn⟩ := hφ
      xrun hk
      xcut (.run ({ x.c with num := 0 } : NumSt).cleared)
      · exact ⟨hsp, hdi'.trans hrdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hent,
          Memo.cleared (c := { x.c with num := 0 }) hno.wk htn (fun k r h => Says.oldP (Nat.le_refl 1) (by decide) (by decide) k r h)⟩
      · simp only [TopMem, KDoorCells, KWalkCells]
        rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia),
          area_top x.lo (s.regs.rsp.toBitVec - 16#64) 64 (by rw [h16n]; lia), hsp80]
        xsep hm

set_option maxHeartbeats 2000000 in
theorem t_run {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (look : KLookRuns) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (topCuts x R ra t).Region (TopFin x R ra t) (.run c) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hent, hmemo⟩ := hpre
  obtain ⟨hal, hargs, hacc, hrR⟩ := id hent
  obtain ⟨hwf, har, h32, hve, ⟨hno, hslack⟩, hlo⟩ := id hargs
  obtain ⟨hB, hS, hNA, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hNA
  rw [← h15] at hB
  rw [← hsp] at hSA hlo hal hrR
  rw [← hrdi] at h32 hve
  have hr8 := s.regs.rsp.toBitVec.isLt
  have h64n : (s.regs.rsp.toBitVec - 64#64).toNat = s.regs.rsp.toBitVec.toNat - 64 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsp64 : s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp64' : s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 := hsp64
  have hWs : WrOK (s.regs.rsp.toBitVec - 64#64) 72 := hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hS.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  simp only [TopMem, KDoorCells, KWalkCells]
  obtain ⟨Z0, eZ0, eZ0'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c
  rw [← h14, ← h15, ← hsp, area_top8 x.lo s.regs.rsp.toBitVec (by lia), eZ0]
  xrun hk
  refine wpS_callDoor (D := 8) ?htgt (depthGo_met hk look (2 ^ 32)) (x := { x with c := ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32 })
    (W := OwnLeft (DepthQ x.st c.num) (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.ws) { x with c := ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32 } s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 64#64))
    (F := TopFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R) (by decide) (by decide) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ hw
    have h := own_door hw
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at h ⊢
    rw [hsp64] at h ⊢
    exact h
  case hmem =>
    simp only [depthGoC, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp64, hsp64', eZ0']
    simp only [TopFrame]
    rw [← hbx, ← hbp, ← h12, ← h13, ← hrdi]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hwf, har, h32, h32, hve, ⟨ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hmemo.ok _, hmemo.num, hmemo.pos, hmemo.first, hmemo.second⟩, hslack⟩
  case hacc =>
    simp only [depthGoC, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp64]
    exact ⟨hB, hS, hNA, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp64]
    exact (hSA.below (n := 64) (by lia)).guard (by rw [h64n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨hg, any_absorb (any_absorb hm')⟩)))
  case hret =>
    intro s'' hres
    refine wpS_open0 (fun c1 hφ => ?_)
    simp only [KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    obtain ⟨Z1, eZ1, eZ1'⟩ := ConLecheX86.F2.Prove.Walk.Wn.numCells_ents s.regs.r14.toBitVec c1
    rw [hsp64, hsp64', eZ1]
    simp only [TopFrame]
    have hres' : s''.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat := by
      have h := hres
      simp only [depthGoC] at h
      xnorm_at h
      rw [hrdi] at h
      exact h
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 64#64 = 0#64 := by simpa using hz
      rw [h0] at h64n
      simp at h64n
      lia
    xrun hk
    xend
    have hw : BitVec.setWidth 32 (BitVec.setWidth 64 c.wk.ents) = c.wk.ents := by simp
    refine top_ret (ConLecheX86.F2.Prove.Walk.Wn.setEnts c1 c.wk.ents) (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl
      ⟨rfl, rfl, rfl, rfl, h14, h15⟩ (ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hφ.memo.ok _) hres' ?_
    simp only [TopMem, KDoorCells, KWalkCells]
    rw [← h14, ← h15, ← hsp, area_top8 x.lo s.regs.rsp.toBitVec (by lia), eZ1']
    try rw [hw] at hm
    refine Satisfies.mono (?_ : _ ⊢ _) hm
    xent
  case hback =>
    intro s'' b1 b2 b3 b4
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    refine wpS_conseq (M' := fun m => ∃ c1 : NumSt, NumOK c1 ∧ (m ⊨ ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (TopFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 64#64).toNat - x.lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.ws) ∗ KWalkCells s.regs.r14.toBitVec x.lim c1 ∗ R))) (fun m hm => ?_) ?_
    · simp only [Reg64s.get64] at hm
      rw [show s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 64#64 from hsp64] at hm
      unfold OwnLeft at hm
      have h1 : m ⊨ (memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.ws)) ∗ ((∃∗ c' : NumSt, ⌜KAfter (DepthQ x.st c.num) (ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32) c'⌝ ∗
          KWalkCells s.regs.r14.toBitVec x.lim c') ∗ (memRegion x.lo ((s.regs.rsp.toBitVec - 64#64).toNat - x.lo.toNat) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (TopFrame ra t s.regs.rsp.toBitVec c.wk.ents ∗ R)))) := by
        refine Satisfies.mono (Entails.of_eq ?_) hm
        generalize (∃∗ c' : NumSt, ⌜KAfter (DepthQ x.st c.num) (ConLecheX86.F2.Prove.Walk.Wn.setEnts c 0#32) c'⌝ ∗ KWalkCells s.regs.r14.toBitVec x.lim c') = N
        ac_rfl
      obtain ⟨c1, hc1, h2⟩ := open0 h1
      refine ⟨c1, hc1.memo.ok, Satisfies.mono (Entails.of_eq ?_) h2⟩
      ac_rfl
    refine wpS_exists fun c1 => wpS_prop fun hc1 => ?_
    rw [← g14]
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    xstep 2
    · xcut (.full c1 c.wk.ents)
      · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, hent, hc1⟩
      · rw [g14] at hm
        rw [← hsp, ← h14, ← h15]
        refine Satisfies.mono (Entails.of_eq ?_) hm
        ac_rfl

set_option maxHeartbeats 1000000 in
theorem t_full {k : Nat} (hk : XInfixAt code k) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (e : BitVec 32) (hstk : StackOK 0 t) :
    (topCuts x R ra t).Region (TopFin x R ra t) (.full c e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hent, hok⟩ := hpre
  obtain ⟨hal, hargs, hacc, hrR⟩ := id hent
  obtain ⟨hwf, har, h32, hve, ⟨hno, hslack⟩, hlo⟩ := id hargs
  obtain ⟨hB, hS, hNA, hSA⟩ := id hacc
  have hr8 := t.regs.rsp.toBitVec.isLt
  rw [← h14] at hS
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hWs : WrOK s.regs.rsp.toBitVec 64 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 64 := RdOK.of_wr hWs
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS.sub 3908 4 (by decide)
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec c
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := hsp.symm
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [TopFrame, KWalkCells]
  rw [a8, a16, a24, a32, a40, a48, a56, ht, ← h14, ← h15, eZ]
  xrun hk
  refine again_exit (y := { x with c := setMark (ConLecheX86.F2.Prove.Walk.Wn.setEnts c e) (c.wk.mark - 1#64) }) (fun st h => Or.inl (Or.inr h)) (fun _ => ⟨⟨_, setMark_ok (ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hok _) _, rfl⟩, rfl⟩)
    (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf ⟨hwf, har, h32, hve, ⟨setMark_ok (ConLecheX86.F2.Prove.Walk.Wn.setEnts_ok hok _) _, hslack⟩, ?_⟩ ?_ hstk ?_
  · xnormt; rw [← ht]; exact hlo
  · show KWalkAcc _ _
    unfold KWalkAcc
    xnormt
    rw [← ht, h15, h14]
    exact ⟨hB, h14 ▸ hS, hNA, hSA⟩
  · simp only [depthC, KDoorCells, KWalkCells, MachineData.noMem]
    xnormt
    rw [← ht, area_top8 x.lo t.regs.rsp.toBitVec (by lia), a8, a16, a24, a32, a40, a48, a56, a64, eZ']
    xent

theorem depth_met {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (look : KLookRuns) (hclr : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) :
    MeetsW depthC DepthDoor 0 (Kraken.Labels.label! "ib_depth__door") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (topCuts x R ra t).runs_label (fun
    | .entry => t_entry hk hclr x R ra t
    | .run c => t_run hk hleaf look x R ra t c
    | .full c e => t_full hk x R ra t c e hstk)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hal, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.DepthGo
