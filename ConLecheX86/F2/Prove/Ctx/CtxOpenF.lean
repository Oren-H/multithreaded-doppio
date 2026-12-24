import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts
import ConLecheX86.F2.Prove.Ctx.CtxOpenS
import ConLecheX86.F2.Prove.Ctx.FrontPlace

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

structure FrontArgs (V : Tables2) extends OpenArgs V where
  fv : List (BitVec 32)

variable [XHost]

def ctxOpenF (V : Tables2) : Contract (FrontArgs V) where
  pre x t := (ctxOpenC V).pre x.toOpenArgs t ∗ FvCells t.regs.r14.toBitVec x.fv
  args x t := (ctxOpenC V).args x.toOpenArgs t ∧ FvOK x.st x.fv
  post x t s := ∃∗ fv' : List (BitVec 32), ⌜∀ v st', openS x.st x.opened t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some (v, st') → FvOK st' fv'⌝ ∗
    ((ctxOpenC V).post x.toOpenArgs t s ∗ FvCells t.regs.r14.toBitVec fv')
  res x := (ctxOpenC V).res x.toOpenArgs
  ends x := (ctxOpenC V).ends x.toOpenArgs
  acc x t := (ctxOpenC V).acc x.toOpenArgs t ∧ FvAcc t.regs.r14.toBitVec

def FvEnd {V : Tables2} (x : FrontArgs V) (t : MachineData) (fv : List (BitVec 32)) : Prop :=
  ∀ v st', openS x.st x.opened t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some (v, st') → FvOK st' fv

theorem out_front {V : Tables2} {d : Nat} {x : FrontArgs V} {fv : List (BitVec 32)} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (hF : FvEnd x t fv)
    (h : (ctxOpenC V).Outcome d x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t st) : (ctxOpenF V).Outcome d x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hm⟩, hk, hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm2 => ?_) hm') hm
    refine SepProp.Satisfies.mono ?_ hm2
    rw [← sepConj_assoc]
    exact sepConj_mono_left (X86WP.Heap.Entails.sepExists_right fv (SepProp.pure_intro hF))
  · refine Or.inr ⟨hend, SepProp.Satisfies.mono ?_ hm⟩
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

/-! ## The cuts -/

def OpenCut.late {V : Tables2} : OpenCut V → Bool
  | .first .. | .again .. | .named .. | .put .. => true
  | _ => false

inductive FCut (V : Tables2)
  | old (c : OpenCut V) (fv : List (BitVec 32))
  | fv (ws : List (BitVec 32)) (sers : List (BitVec 64))
  | fvd (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ : Nat) (sers : List (BitVec 64)) (fv : List (BitVec 32))

def FvAt {V : Tables2} (x : FrontArgs V) (t : MachineData) (c : OpenCut V) (fv : List (BitVec 32)) : Prop :=
  if c.late then FvEnd x t fv else fv = x.fv ∧ FvOK x.st x.fv

structure FvRegs (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

def frontCuts (V : Tables2) (mk : Nat) (x : FrontArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (FCut V) where
  lab
    | .old c fv => (openCuts V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t).lab c
    | .fv .. => "ctx_open__fv"
    | .fvd .. => "ctx_open__fvd"
  pre
    | .old c fv => fun s => (openCuts V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t).pre c s ∧ FvAt x t c fv ∧ OpenEntry V mk x.toOpenArgs t ∧ FvAcc t.regs.r14.toBitVec
    | .fv ws sers => fun s => FvRegs t s ∧ s.regs.rsi = t.regs.rsi ∧ OpenEntry V mk x.toOpenArgs t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x.toOpenArgs t.regs.rdi.toBitVec.toNat ws ∧
        SersAt x.toOpenArgs t.regs.rdi.toBitVec.toNat sers ∧ FvOK x.st x.fv ∧ FvAcc t.regs.r14.toBitVec
    | .fvd st img vi ws v₀ sers fv => fun s => FvRegs t s ∧ OpenEntry V mk x.toOpenArgs t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x.toOpenArgs t.regs.rdi.toBitVec.toNat ws ∧
        One x.toOpenArgs t st img vi v₀ ∧ s.regs.rax.toBitVec.toNat = v₀ ∧ SersAt x.toOpenArgs t.regs.rdi.toBitVec.toNat sers ∧ FvEnd x t fv ∧ FvAcc t.regs.r14.toBitVec
  mem
    | .old c fv => (openCuts V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t).mem c
    | .fv ws sers => fun _ => SepProp.Satisfies (OpenMem3 V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec x.fv ∗ R) ra t x.img x.vi (t.regs.rdi.toBitVec + 1#64) ws sers x.mq)
    | .fvd _ img vi ws _ sers fv => fun _ => SepProp.Satisfies (OpenMem3 V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t img vi (t.regs.rdi.toBitVec + 1#64) ws sers x.mq)
  meas
    | .old c fv => (openCuts V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t).meas c
    | .fv .. => fun _ => 90
    | .fvd .. => fun _ => 80

omit [XHost] in
theorem land2046 (x : Nat) : x &&& 2046 = 2 * (x / 2 % 1024) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    rw [show Nat.testBit 2046 0 = false by decide, Bool.and_false, Nat.testBit_zero]
    exact (decide_eq_false (by lia)).symm
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ 2046, Nat.testBit_succ (2 * _), Nat.mul_div_cancel_left _ (by decide), show 2046 / 2 = 2 ^ 10 - 1 by decide,
      show 1024 = 2 ^ 10 by decide, ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and]

def fvPlace (T : BitVec 64) : Nat := T.toNat / 2 % 1024

omit [XHost] in
theorem fvPlace_lt (T : BitVec 64) : fvPlace T < 1024 := Nat.mod_lt _ (by decide)

omit [XHost] in
theorem fvAddr (S T : BitVec 64) : S + BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 2046#32) * 2#64 + 2637824#64 = S + 2637824#64 + BitVec.ofNat 64 (4 * fvPlace T) := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 2046#32) * 2#64 = BitVec.ofNat 64 (4 * fvPlace T) := by
    apply BitVec.eq_of_toNat_eq
    have hp := fvPlace_lt T
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 2046 % 2 ^ 32 = 2046 by decide, land2046]
    unfold fvPlace at hp ⊢
    lia
  rw [e, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), ← BitVec.add_assoc]

omit [XHost] in
theorem rdFv {P F : SepProp} {S : BitVec 64} {fv : List (BitVec 32)} {T : BitVec 64} (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 2637824#64) fv) ∗ F) (hl : fv.length = 1024) :
    X86WP.MemRd (Satisfies P) (S + BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 2046#32) * 2#64 + 2637824#64) .W32 (fv.getD (fvPlace T) 0#32) := by
  rw [fvAddr]
  rw [WordList.words32_cell _ fv (fvPlace T) (by rw [hl]; exact fvPlace_lt T), sepConj_assoc] at h
  exact MemRd.of_pts32 h

omit [XHost] in
theorem wrFv {P F : SepProp} {S : BitVec 64} {fv : List (BitVec 32)} {T : BitVec 64} {v : BitVec 32} (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 2637824#64) fv) ∗ F) (hl : fv.length = 1024) :
    X86WP.MemWr (Satisfies P) (S + BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 2046#32) * 2#64 + 2637824#64) .W32 v
      (Satisfies ((X86WP.Heap.pointsToWords32 (S + 2637824#64) (fv.set (fvPlace T) v)) ∗ F)) := by
  have hb : fvPlace T < fv.length := by rw [hl]; exact fvPlace_lt T
  rw [fvAddr]
  rw [WordList.words32_cell _ fv _ hb, sepConj_assoc] at h
  refine X86WP.Heap.MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set _ fv _ hb v] at hm
  exact hm

theorem okFv {S T : BitVec 64} (h : FvAcc S) : WrOK (S + BitVec.setWidth 64 (BitVec.setWidth 32 T &&& 2046#32) * 2#64 + 2637824#64) 4 := by
  rw [fvAddr]
  refine WrOK.within h ?_
  have := fvPlace_lt T
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * fvPlace T) (2 ^ 64)
  lia

section
variable {V : Tables2} {mk : Nat} {x : FrontArgs V} {R : SepProp} {ra : Int64} {t : MachineData}

theorem openS_ext {st st' : Store} {opened : List Handle} {d : Nat} {T v : Handle} (hw : st.WF2) (hT : (st.decodeE T).isSome) (h : openS st opened d T = some (v, st')) : Ext st st' :=
  (openS_facts hw hT h).2.2.1.ext

theorem fvEnd_of {st₁ : Store} {v₀ : Handle} {fv : List (BitVec 32)} (hE : OpenEntry V mk x.toOpenArgs t) (hd : t.regs.rdi.toBitVec.toNat < 65536)
    (hr : x.st.internE2 (.fvar nameBase t.regs.rsi.toBitVec.toNat) = some (v₀, st₁)) (hf : FvOK st₁ fv) : FvEnd x t fv := by
  intro v st' h
  obtain ⟨w1, g1, -, -⟩ := mkVar_facts hE.1.1.wf2 hE.1.2.2.1 hr
  unfold openS at h
  rw [ite_eq_left hd, hr] at h
  simp only at h
  split at h
  · cases h; exact hf
  · have hT1 : (st₁.decodeE t.regs.rsi.toBitVec.toNat).isSome := by
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hE.1.2.2.1
      rw [ConLecheX86.Link.decodeE_ext g1.ext hE']; rfl
    exact hf.ext (mkVar_facts w1 hT1 h).2.1.ext

theorem FvAt.done {c : OpenCut V} {fv : List (BitVec 32)} (h : FvAt x t c fv) (hE : OpenEntry V mk x.toOpenArgs t) : FvEnd x t fv := by
  unfold FvAt at h
  split at h
  · exact h
  · obtain ⟨rfl, h⟩ := h
    exact fun v st' hs => h.ext (openS_ext hE.1.1.wf2 hE.1.2.2.1 hs)

theorem late_meas {c : OpenCut V} (R' : SepProp) (s : MachineData) : (c.late = true → (openCuts V mk x.toOpenArgs R' ra t).meas c s ≤ 60) ∧ (c.late = false → 100 ≤ (openCuts V mk x.toOpenArgs R' ra t).meas c s) := by
  cases c with
  | entry => exact ⟨fun h => Bool.noConfusion h, fun _ => show 100 ≤ 2 ^ 70 by decide⟩
  | off p ws => exact ⟨fun h => Bool.noConfusion h, fun _ => show 100 ≤ 2 ^ 20 + p by lia⟩
  | fill p ws sers => exact ⟨fun h => Bool.noConfusion h, fun _ => show 100 ≤ 2 ^ 20 + (t.regs.rdi.toBitVec.toNat - p) by lia⟩
  | top ws sers => exact ⟨fun h => Bool.noConfusion h, fun _ => Nat.le_refl 100⟩
  | first => exact ⟨fun _ => show 50 ≤ 60 by decide, fun h => Bool.noConfusion h⟩
  | again => exact ⟨fun _ => show 60 ≤ 60 by decide, fun h => Bool.noConfusion h⟩
  | named => exact ⟨fun _ => show 55 ≤ 60 by decide, fun h => Bool.noConfusion h⟩
  | put => exact ⟨fun _ => show 20 ≤ 60 by decide, fun h => Bool.noConfusion h⟩

theorem lift {c : OpenCut V} {fv : List (BitVec 32)}
    (h : (openCuts V mk x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t).Region ((ctxOpenC V).Outcome (mk + 32) x.toOpenArgs (FvCells t.regs.r14.toBitVec fv ∗ R) ra t) c) :
    (frontCuts V mk x R ra t).Region ((ctxOpenF V).Outcome (mk + 32) x R ra t) (.old c fv) := by
  intro s hs m hm
  obtain ⟨hp, hf, hE, ha⟩ := hs
  refine (h s hp m hm).mono fun st hT => ?_
  rcases hT with hT | ⟨j, hpc, hP, hlt⟩
  · exact Or.inl (out_front (hf.done hE) hT)
  · refine Or.inr ⟨.old j fv, hpc, ⟨⟨hP.1, ?_, hE, ha⟩, hP.2⟩, hlt⟩
    unfold FvAt
    split
    · exact hf.done hE
    · rename_i hj
      have hc : c.late = false := by
        cases hc : c.late with
        | false => rfl
        | true =>
          have h1 := (late_meas (mk := mk) (x := x) (ra := ra) (t := t) (c := c) (FvCells t.regs.r14.toBitVec fv ∗ R) s).1 hc
          have h2 := (late_meas (mk := mk) (x := x) (ra := ra) (t := t) (c := j) (FvCells t.regs.r14.toBitVec fv ∗ R) st.data).2 (by simpa using hj)
          exact absurd (Nat.lt_of_lt_of_le hlt h1) (by lia)
      unfold FvAt at hf
      rw [hc] at hf
      exact hf

end

end ConLecheX86.F2.Prove.Ctx
