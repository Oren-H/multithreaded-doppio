import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.Env.FindLemmas
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr.Find
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr

/-- The stack area up to `r` is the two words below `r` and the area below them. -/
theorem split2 {lo r : BitVec 64} (hlo : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion lo ((r - 16#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 16) hlo, e16]
  have s1 := memRegion_split (r - 16#64) 8 8 (by lia)
  have e1 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r - BitVec.ofNat 64 16 = r - 16#64 := rfl
  rw [e1] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8)]

/-- Opening the callee's post (an existential fuel and its bound) after a call. -/
theorem wpS_open_post {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {D F : SepProp} {A : Nat → SepProp} {φ : Nat → Prop} [XHost]
    (h : ∀ f', φ f' → wpS p Q E s (SepProp.Satisfies (D ∗ (A f' ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (D ∗ ((∃∗ f', ⌜φ f'⌝ ∗ A f') ∗ F))) := by
  intro m ⟨hh, hP, hK⟩
  rw [sepExists_sepConj_left, sepExists_sepConj_right] at hP
  obtain ⟨f', hP⟩ := hP
  dsimp only at hP
  rw [sepConj_assoc, sepConj_pure_left_comm, pure_sepConj] at hP
  exact h f' hP.1 m ⟨hh, hP.2, hK⟩

theorem anyAbs {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A record `env_find` returns lies above address 0 (`EnvRep.eb_geom`, `rb_geom`): its address is not 0. -/
theorem crec_ne_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    (hrep : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (h : CRecAt e c rax rdx) : rax ≠ 0#64 := by
  obtain ⟨o, ⟨hax, -, hok⟩ | ⟨hax, -, hok⟩⟩ := h
  · have h1 := hok.1
    have h2 := hrep.et_le
    have h3 := hrep.eb_geom
    intro h0
    rw [h0] at hax
    have := congrArg BitVec.toNat hax
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    lia
  · have h1 := hok.1
    have h2 := hrep.rt_le
    have h3 := hrep.rb_geom
    intro h0
    rw [h0] at hax
    have := congrArg BitVec.toNat hax
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    lia

theorem baseW_ne {e : EnvImg} (h : (baseW e == 0#64) = false) : e.n = 0 := by
  unfold baseW at h
  split at h
  · assumption
  · simp at h

/-- The result byte of `testq %rax, %rax; setne %al; movzbl %al, %eax`. -/
theorem setne_res (w : BitVec 64) (b : Bool) (h : (w == 0#64) = !b) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (!w == 0#64).toNat)) = if b then 1#64 else 0#64 := by
  rw [h]; cases b <;> rfl

variable [XHost] in
/-- **A return of `cr_find`**: what the contract's outcome asks, from the result and the memory (the fuel at
`f'`). -/
theorem cf_ret {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (f' : Nat) (hf' : f' ≤ x.f)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if findB x.st x.V x.h then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (FindCells x f' t.regs.rsp.toBitVec ∗ R)) :
    crFindX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [crFindX, crFindC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right f' (SepProp.pure_intro hf')

inductive FCut | entry

variable [XHost]

def fcuts (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "cr_find"
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ crFindX.args x t ∧ crFindX.acc x t ∧
      t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (crFindX.pre x t.noMem ∗ R))
  meas | .entry => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem rf_entry {k : Nat} (hk : XInfixAt code k) (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcuts x R ra t).Region (crFindX.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  obtain ⟨h14, h15, h12, hdi, hok, hrep, ⟨v, hnv⟩, hf64, hlo⟩ := hargsT
  obtain ⟨hsacc, heacc, hsa⟩ := haccT
  have heacc' := heacc
  have hsacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by
    rw [hregs, h14, h15]; exact hsacc
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [hregs]; exact h12
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc
  obtain ⟨hwE, hwO, hwM, hwR⟩ := heacc
  rw [← h14s] at hwS
  rw [← h15s] at hwB
  have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hnv
  have hn0 := ConLecheX86.F2.Prove.Env.name_pos_nat hok hnv
  have hcap := ConLecheX86.F2.Prove.Env.ws_cap_nat hok
  have hdi4 : s.regs.rdi.toBitVec.toNat + 4 < x.img.us.length := by lia
  have hspl := split2 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by rw [hsp]; exact hlo)
  rw [show crFindX.pre x t.noMem = FindCells x x.f t.regs.rsp.toBitVec from rfl]
  simp only [FindCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
  rw [← h14s, ← h15s, ← hsp, hspl]
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have h14r : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15r : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia
  have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have h1 := hsa.below (n := 16) hlo
    have h2 := StackArea.guard (slack := 0) h1 (by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
    exact h2
  have e16 : s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  ·
    refine wpS_callR' (x := ⟨x.st, x.V, x.img, x.e, x.h, 0, x.f⟩) (D := 8)
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗ R)
      (by xtgt) hef (by lia) (by decide) ?_ hal0 hdf ⟨⟨hok, hrep, ⟨v, hnv⟩, hdis⟩, hf64⟩ ?_ ?_ ⟨hsacc', heacc'⟩ hstk
    · simp only [envFindXL, ConLecheX86.F2.Prove.Env.envFindC, callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2,
        HotCells, EnvCells, FuelCell]
      rw [e16]
      xent
    · intro s' hres
      refine wpS_open_post fun f' hf' => ?_
      simp only [envFindXL, ConLecheX86.F2.Prove.Env.envFindC, callEntry, Reg64s.get64, Reg64s.set64] at hres
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      rw [e16]
      simp only [afterCall] at hres
      have hrax : (s'.regs.rax.toBitVec == 0#64) = !findB x.st x.V x.h := by
        obtain ⟨hres1, -⟩ := hres
        simp only [findB]
        revert hres1
        cases x.V.findV x.st x.h with
        | none => intro h; rw [h.1]; rfl
        | some c => intro h; simpa using crec_ne_zero hrep h
      xrun hk
      xend
      refine cf_ret f' hf' (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
        (setne_res _ _ hrax) ?_
      show m ⊨ _
      simp only [FindCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      rw [← hsp, ← h14s, ← h15s, hspl]
      xsep hm
    · intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg.1 h14r h15r hkept, hg.2⟩, anyAbs (anyAbs (anyAbs hm'))⟩))
  ·
    have hne : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdis] at hne
    have hw : ConLecheX86.F2.Prove.Env.nw x.img.us x.h ≠ 0 := by rw [ConLecheX86.F2.Prove.Env.nw_toNat]; exact ConLecheX86.F2.Prove.Env.u32_ne_zero hne
    obtain ⟨c, hfv, -⟩ := ConLecheX86.F2.Prove.Env.findV_P hrep hnv hw
    have hfb : findB x.st x.V x.h = true := by simp [findB, hfv]
    xend
    refine cf_ret x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (by rw [hfb]; rfl) ?_
    show m ⊨ _
    simp only [FindCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [← hsp, ← h14s, ← h15s, hspl]
    xsep hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    have hb : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    rw [h12s] at hb
    have hz' := hz
    rw [hdis] at hz'
    have hw : ConLecheX86.F2.Prove.Env.nw x.img.us x.h = 0 := by rw [ConLecheX86.F2.Prove.Env.nw_toNat]; exact ConLecheX86.F2.Prove.Env.u32_eq_zero hz'
    have hfv := ConLecheX86.F2.Prove.Env.findV_Z hrep hnv hw (baseW_ne hb)
    have hfb : findB x.st x.V x.h = false := by simp [findB, hfv]
    xend
    refine cf_ret x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (by rw [hfb]; exact ConLecheX86.F2.Prove.Env.sw64_u32_zero hz) ?_
    show m ⊨ _
    simp only [FindCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [← hsp, ← h14s, ← h15s, hspl]
    xsep hm

end ConLecheX86.F2.Prove.F9.Cr.Find

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr.Find

variable [XHost]

/-- **`cr_find` meets `crFindX`** on every host that holds the code of `consts_resolve.s` (`CrCode.code`) at any
placement `k`, given that `env_find` meets `envFindXL`: for every store image and environment image that stand
for `st` and `V` (`StoreImgOK`, `EnvRep`), every name node `h` in `rdi` and `r12 = baseW e`, the call returns with
`rax = 1` iff `findV st V h` is some (`findB`), the System V registers kept, the memory as at the call but the fuel
word (not above its value at the call) and the stack area below `rsp` (any contents); or it ends in the give-up form
(`env_find`'s fuel ran out). -/
theorem cr_find_meets_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find")) :
    crFindX.Meets 0 (Kraken.Labels.label! "cr_find") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fcuts x R ra t).runs_label (fun | .entry => rf_entry hk hef x R ra t) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F9.Cr
