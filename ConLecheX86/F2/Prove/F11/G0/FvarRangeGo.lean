import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.WkKept
import ConLecheX86.F2.Prove.F11.G0.FvarGoMeets
import ConLecheX86.F2.Prove.F11.G0.FvarRangeC
import ConLecheX86.Prove.F11.G0.FvarRangeGo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.Prove.F11.DreadSlotsCuts
import ConLecheX86.Prove.F11.HoleMHeap
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.Prove.F11.G0.FvarGo (open1 absorb1)
open ConLecheX86.Prove.F11.G0.FvarRange (eOf area_top2)

open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo KLookRuns bwClearC raise_lt raise_ge)

open ConLecheX86.F2.Prove.Walk.Wn (setEnts setEnts_ok setKept)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW Again again_exit wpS_callDoor leafCode area_step numCells_three setHints setHints_ok)

variable [XHost]

def wx {σ : Type} [IndCtx σ] (x : FArgs σ) (c : NumSt) : KWalk := ⟨IndCtx.store x.s, x.img.us, x.lim, c, x.lo⟩

def Later {σ : Type} (x : FArgs σ) (t : MachineData) (y : FArgs σ) (s : MachineData) : Prop := (∃ c : NumSt, NumOK c ∧ y = { x with c := c }) ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 (eOf t)

abbrev FvarDoor {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  Again (fvarRangeC σ) 0 Later (Kraken.Labels.label! "ib_fvar_range_b") x R ra t st

abbrev FvarFin {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop := OutcomeW (fvarRangeC σ) FvarDoor 0 x R ra t st

def FFrame (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ BitVec.ofNat 64 (eOf t))

omit [XHost] in
theorem area_top6 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion lo ((r - 48#64).toNat - lo.toNat) := by
  have h0 := area_step (lo := lo) (r := r) 0 8 rfl (by lia)
  rw [show r - BitVec.ofNat 64 0 = r from BitVec.sub_zero r] at h0
  rw [h0, area_step 8 16 rfl (by lia), area_step 16 24 rfl (by lia), area_step 24 32 rfl (by lia), area_step 32 40 rfl (by lia), area_step 40 48 rfl (by lia)]

inductive Cut
  | entry
  | go (c : NumSt)
  | full (c : NumSt)

abbrev FEnt {σ : Type} [IndCtx σ] (x : FArgs σ) (t : MachineData) : Prop := t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvarRangeC σ).args x t ∧ (fvarRangeC σ).acc x t ∧ RdOK t.regs.rsp.toBitVec 8

def GoOK {σ : Type} [IndCtx σ] (x : FArgs σ) (t : MachineData) (c : NumSt) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 (eOf t) ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ FEnt x t ∧
    Memo (FvQ (IndCtx.store x.s) c.num) c.num c

def TopEntry {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fvarRangeC σ).pre x t.noMem ∗ R)

def GoMem {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (W : SepProp) : SepProp :=
  FFrame ra t t.regs.rsp.toBitVec ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat) ∗
    X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗ W ∗ R

def cuts {σ : Type} [IndCtx σ] (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_fvar_range__door"
    | .go _ => "ib_fvar_range__go"
    | .full _ => "ib_fvar_range__full"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fvarRangeC σ).args x t ∧
        (fvarRangeC σ).acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .go c => fun s => GoOK x t c s
    | .full c => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ FEnt x t ∧ NumOK c
  mem
    | .entry => fun _ => SepProp.Satisfies (TopEntry x R ra t)
    | .go c => fun _ => SepProp.Satisfies (GoMem x R ra t c (memRegion (t.regs.r14.toBitVec + 3920#64) 8))
    | .full c => fun _ => SepProp.Satisfies (GoMem x R ra t c ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64))
  meas
    | .entry => fun _ => 2
    | .go _ => fun _ => 1
    | .full _ => fun _ => 0

/-- **A return of `ib_fvar_range`**: what the outcome asks. -/
theorem fr_ret {σ : Type} [IndCtx σ] {x : FArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (c : NumSt)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (ha : KDoorAfter x.c c)
    (hres : ∃ r, fvarB coreWalkFuel (eOf t) x.s = .ok (r, x.s) ∧ st.regs.rax.toBitVec.toNat = r)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((Arena t.regs.r15.toBitVec x.img ∗
      KDoorCells t.regs.r14.toBitVec x.lim c ∗ StackMem x.lo t) ∗ R)) :
    FvarFin x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩)
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (fun h hp => ⟨c, (pure_intro ha) h hp⟩))) hm

set_option maxHeartbeats 2000000 in
theorem r_go {σ : Type} [IndCtx σ] {k kl : Nat} (hk : XInfixAt code k) (hleaf : XInfixAt leafCode kl) (hfvr : ∀ n, Met n) (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) :
    (cuts x R ra t).Region (FvarFin x R ra t) (.go c) := by
  xenter hk
  unfold GoOK at hpre
  obtain ⟨hsp, hrdi, h14, h15, hdf, hent, hmm⟩ := hpre
  obtain ⟨hal, hargs, hacc, hrR⟩ := id hent
  obtain ⟨⟨hwf, har⟩, hve, hok, hlo112, hlim⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  have he32 : eOf t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have heN : (BitVec.ofNat 64 (eOf t)).toNat = eOf t := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  have hr8 := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h8n : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [← a48]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hS4' := hS4
  rw [← h14] at hS4 hNA
  rw [← h15] at hB
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hS4.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS4.sub 3908 4 (by decide)
  have hR08 : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr h08
  have hPart12 : WrOK (s.regs.r14.toBitVec + 3912#64) 4 := hS4.sub 3912 4 (by decide)
  have hR12 : RdOK (s.regs.r14.toBitVec + 3912#64) 4 := RdOK.of_wr hPart12
  have hWs : WrOK (s.regs.rsp.toBitVec - 8#64) 56 := hSA.2.2.within (by rw [← a48]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 48 := RdOK.of_wr (hWs.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  have hSA8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [← a48]; exact hSA.below (n := 48) (by lia)
  obtain ⟨Z0, eZ0, eZ0'⟩ := numCells_three s.regs.r14.toBitVec c
  obtain ⟨c0, hc0⟩ : ∃ c0 : NumSt, c0 = setHints c 0#32 c.wk.ents c.wk.mark := ⟨_, rfl⟩
  have hmm0 : Memo (FvQ (IndCtx.store x.s) c.num) c.num c0 := by
    rw [hc0]; exact (ConLecheX86.F2.Prove.Walk.Wn.Key.Memo.kept hmm c.wk.ents).ents 0#32
  have hn0 : c0.num = c.num := by rw [hc0]; rfl
  simp only [GoMem, FFrame, KWalkCells]
  rw [a8, a16, a24, a32, a40, a48, ht, ← h14, ← h15, eZ0]
  xrun hk
  refine wpS_callDoor (D := 8) ?htgt (hfvr (eOf t + 1)) (x := wx x c0)
    (W := OwnLeft (FvQ (IndCtx.store x.s) c.num) (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) (wx x c0) s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64))
    (F := FFrame ra t t.regs.rsp.toBitVec ∗ R) (by decide) (by decide) hleaf ?hX h20x ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case htgt => xtgt
  case hX =>
    rintro R' ra' t' st ⟨m', ra2, rfl⟩ hw
    have h := own_door hw
    simp only [callEntry, Reg64s.get64, Reg64s.set64, wx] at h ⊢
    rw [hn0] at h
    exact h
  case hmem =>
    simp only [fvrGoC, wx, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hc0, eZ0']
    simp only [FFrame]
    rw [a8, a16, a24, a32, a40, ht]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  case hdf => xn hdf
  case hargs =>
    simp only [fvrGoC, wx, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, ?_⟩
    · rw [hrdi, heN]; exact Nat.lt_succ_self _
    · rw [hrdi, heN]; exact he32
    · rw [hrdi, heN]; exact hve
    · rw [hn0]; exact ⟨hn0.symm ▸ hmm0, hlim⟩
  case hacc =>
    simp only [fvrGoC, wx, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hB, hS4, hNA, hSA8⟩
  case hstk =>
    simp only [Reg64s.get64]
    exact hSA8.guard (by have := hSA8.1; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨hg, SepProp.Satisfies.mono (by xaf) hm'⟩)))
  case hret =>
    intro s'' hres
    refine wpS_open0 (fun c1 hφ => ?_)
    simp only [wx, KWalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    obtain ⟨Z1, eZ1, eZ1'⟩ := numCells_three s.regs.r14.toBitVec c1
    rw [eZ1]
    simp only [FFrame]
    rw [a8, a16, a24, a32, a40, ht]
    have hres' : s''.regs.rax.toBitVec.toNat = fvP (IndCtx.store x.s) (eOf t) := by
      have h := hres
      simp only [fvrGoC, wx] at h
      xnorm_at h
      rw [hrdi, heN] at h
      exact h
    xstep 2
    ·
      exfalso
      rename_i hz
      have h0 : s.regs.rsp.toBitVec - 8#64 = 0#64 := by simpa using hz
      rw [h0] at h8n
      simp at h8n
      lia
    xrun hk
    xend
    refine fr_ret (setHints c1 c1.wk.kept c1.wk.kept c1.wk.mark) (by xnormt; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ Kept.intro (setHints_ok hφ.memo.ok _ _ _)
      ⟨_, fvarB_run hwf.toWF hve he32, by xnormt; exact hres'⟩ ?_
    simp only [Arena, StackMem, KDoorCells, KWalkCells]
    rw [← h14, ← h15, area_top6 x.lo t.regs.rsp.toBitVec (by lia), a8, a16, a24, a32, a40, a48, eZ1', ht]
    refine Satisfies.mono (?_ : _ ⊢ _) hm
    xent
  case hback =>
    intro s'' b1 b2 b3 b4
    have hsp2 : s''.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [b1]
    have g14 : s''.regs.r14 = s.regs.r14 := b2
    have g15 : s''.regs.r15 = s.regs.r15 := b3
    refine wpS_conseq (M' := fun m => ∃ c1 : NumSt, NumOK c1 ∧ (m ⊨ ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (FFrame ra t t.regs.rsp.toBitVec ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ KWalkCells s.regs.r14.toBitVec x.lim c1 ∗ R))) (fun m hm => ?_) ?_
    · simp only [Reg64s.get64] at hm
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 from rfl] at hm
      unfold OwnLeft at hm
      have h1 : m ⊨ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((∃∗ c' : NumSt, ⌜KAfter (FvQ (IndCtx.store x.s) c.num) c0 c'⌝ ∗
          KWalkCells s.regs.r14.toBitVec x.lim c') ∗ (memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ (FFrame ra t t.regs.rsp.toBitVec ∗ R)))) := by
        refine Satisfies.mono (Entails.of_eq ?_) hm
        simp only [wx]
        generalize (∃∗ c' : NumSt, ⌜KAfter (FvQ (IndCtx.store x.s) c.num) c0 c'⌝ ∗ KWalkCells s.regs.r14.toBitVec x.lim c') = N
        ac_rfl
      obtain ⟨c1, hc1, h2⟩ := open0 h1
      refine ⟨c1, hc1.memo.ok, Satisfies.mono (Entails.of_eq ?_) h2⟩
      ac_rfl
    refine wpS_exists fun c1 => wpS_prop fun hc1 => ?_
    rw [← g14]
    have hR20' : RdOK (s''.regs.r14.toBitVec + 3920#64) 8 := by rw [g14]; exact hR20
    xstep 2
    xcut (.full c1)
    · exact ⟨by rw [hsp2, hsp], g14.trans h14, g15.trans h15, b4, hent, hc1⟩
    · rw [g14] at hm
      simp only [GoMem]
      rw [a48, ← h14, ← h15]
      refine Satisfies.mono (Entails.of_eq ?_) hm
      ac_rfl

set_option maxHeartbeats 1000000 in
theorem r_full {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt code k) (x : FArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) (hstk : StackOK 0 t) :
    (cuts x R ra t).Region (FvarFin x R ra t) (.full c) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hent, hc⟩ := hpre
  obtain ⟨hal, hargs, hacc, hrR⟩ := id hent
  obtain ⟨⟨hwf, har⟩, hve, hok, hlo112, hlim⟩ := id hargs
  obtain ⟨hB, hS4, hNA, hSA⟩ := id hacc
  have he32 : eOf t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have heE : (BitVec.ofNat 64 (eOf t)).toNat % 2 ^ 32 = eOf t := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show eOf t < 2 ^ 64 by lia), Nat.mod_eq_of_lt he32]
  have hr8 := t.regs.rsp.toBitVec.isLt
  rw [← h14] at hS4
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hWs : WrOK s.regs.rsp.toBitVec 48 := hSA.2.2.within (by rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hRs : RdOK s.regs.rsp.toBitVec 48 := RdOK.of_wr hWs
  have h96x : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hS4.sub 96 8 (by decide)
  have hR96 : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr h96x
  have h08 : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hS4.sub 3908 4 (by decide)
  have hR12 : RdOK (s.regs.r14.toBitVec + 3912#64) 4 := RdOK.of_wr (hS4.sub 3912 4 (by decide))
  obtain ⟨Z, eZ, eZ'⟩ := numCells_three s.regs.r14.toBitVec c
  simp only [GoMem, FFrame, KWalkCells]
  rw [a8, a16, a24, a32, a40, a48, ht, ← h14, ← h15, eZ]
  xrun hk
  refine again_exit (y := { x with c := setHints c c.wk.kept c.wk.kept (c.wk.mark - 1#64) }) (fun st h => Or.inl (Or.inr h)) (fun _ => ⟨⟨_, setHints_ok hc _ _ _, rfl⟩, rfl⟩)
    (by xnormt; rw [ht]) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hal hdf ⟨⟨hwf, har⟩, ?_, setHints_ok hc _ _ _, ?_, hlim⟩ ?_ hstk ?_
  · show ((IndCtx.store x.s).viewE? ((BitVec.ofNat 64 (eOf t)).toNat % 2 ^ 32)).isSome
    rw [heE]; exact hve
  · xnormt; rw [← ht]; exact hlo112
  · show ArenaAcc _ _ ∧ _
    xnormt
    rw [← ht, h15, h14]
    exact ⟨hB, h14 ▸ hS4, hNA, hSA⟩
  · simp only [fvarRangeC, Arena, StackMem, KDoorCells, KWalkCells, MachineData.noMem]
    xnormt
    rw [← ht, area_top6 x.lo t.regs.rsp.toBitVec (by lia), a8, a16, a24, a32, a40, a48, eZ']
    xent

end ConLecheX86.F2.Prove.F11.G0.FvarRange
