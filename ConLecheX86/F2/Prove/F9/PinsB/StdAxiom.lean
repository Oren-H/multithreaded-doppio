import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.SlotRun
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsB.StdAxiom

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.StdAxiom
open_if_ns ConLecheX86.Prove.F9.PinsB.StdAxiom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F9.PinsB.StdAxiom

/-! ## The pinned records the code passes (M6's ghost table, read by the kernel) -/

/-! ## The contract -/

/-- The state's ghost values with the fuel word `f` (after a callee lowered it). -/
abbrev xf (x : PArgs) (f : Nat) : PArgs := { x with f := f }

variable [XHost]

def cuts (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F9.PinsB.StdAxiom.Cut where
  lab | .entry => "std_axiom_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ stdAxiomC.args x s ∧ stdAxiomC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (stdAxiomC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem sa_pre (x : CArgs CvA) (t : MachineData) :
    stdAxiomC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗
      (x.a.L.lb ↦₆₄* x.a.L.lw) ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

/-- **A return with `rax = 0`** (the block `std_axiom_ok__no`) where the model's answer is `false`: the cells (fuel
`f' ≤ f`), the list, the frame given back. -/
theorem sa_ret {x : CArgs CvA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = 0#64) (hb : stdAxiomOkH x.x.st x.x.V x.a.cv = false)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ (PCells x.x f' ∗ x.a.L.cells) ∗ R)) :
    stdAxiomC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨false, by simp only [hb], by simpa [resB] using hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [stdAxiomC, pC, cvSig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ x.a.L.cells ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (ConLecheX86.Prove.F9.PinsB.StdAxiom.frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

/-- The arguments of a call of `pin_crec_ok` on the name in H slot `j` and the pin record at slot `b`. -/
theorem crec_args {x : PArgs} {s' : MachineData} {f1 j b : Nat} {N : Name} {ci : ConstantInfo}
    {kk : PinCrec.CK} {nP nF : Nat}
    (hrep : PRep x) (hf1 : f1 < 2 ^ 64)
    (h14 : s'.regs.r14.toBitVec = x.S) (h15 : s'.regs.r15.toBitVec = x.B)
    (hdi : s'.regs.rdi.toBitVec = BitVec.setWidth 64 (x.hs.getD j 0#32))
    (hdN : x.st.decodeN (x.hs.getD j 0#32).toNat = some N)
    (hsi : s'.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * b)) (hrec : recG gH b = some ci ∧ ci.toConstantVal.type.hasFvar = false)
    (hdx : s'.regs.rdx.toBitVec = BitVec.ofNat 64 kk.code)
    (hcx : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (nP + 2 ^ 32 * nF)) (hP : nP < 2 ^ 32) (hF : nF < 2 ^ 32)
    (hlo : x.lo.toNat + 32 ≤ s'.regs.rsp.toBitVec.toNat) :
    ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.args ⟨xf x f1, ⟨(x.hs.getD j 0#32).toNat, N, b, ci, kk, nP, nF⟩⟩ s' := by
  refine ⟨h14, h15, ⟨?_, hdN, hsi, hrec, hdx, hcx, hP, hF⟩,
    ⟨hrep.img, hrep.env, hrep.okv, hrep.pins, hf1, hrep.slack⟩, hlo⟩
  rw [hdi, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := (x.hs.getD j 0#32).isLt; lia)

/-- The access facts of a call of `pin_crec_ok` 32 bytes below the entry `r`. -/
theorem crec_acc {x : PArgs} {a : PinCrec.CrecA} {s' : MachineData} {f1 : Nat} {r : BitVec 64}
    (hpacc : PAcc x) (hsa : StackArea x.lo r) (hlo : x.lo.toNat + 64 ≤ r.toNat)
    (hrsp : s'.regs.rsp.toBitVec = r - 32#64) :
    ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.acc ⟨xf x f1, a⟩ s' := by
  refine ⟨hpacc, trivial, ?_⟩
  show StackArea x.lo s'.regs.rsp.toBitVec
  rw [hrsp]
  exact hsa.below (n := 32) (by lia)

/-- `pin_cv_ok`'s ghost values at the tail jump: the H area, the pin record at slot `b`, the value's list. -/
def cvArgs (x : CArgs CvA) (b : Nat) : PinCv.Args := ⟨x.x.S + 8192#64, x.x.hs, b, x.a.L.lb, x.a.L.lw, x.a.L.o⟩

omit [XHost] in
/-- **`pin_cv_ok`'s answer at the tail jump is the model's `matchesPinH`** on the value `cv` and the pin. -/
theorem tail_res {x : CArgs CvA} {t3 : MachineData} {b : Nat} {pin : ConstantVal} {B : Bool}
    (hok : x.a.ok x.x.st) (hwf : x.x.st.WF) (hp : PinRecAt x.x.st x.x.hs b pin) (hlen : x.x.hs.length = 4096)
    (hb : b + 4 + pin.levelParams.length ≤ 4096)
    (hn : t3.regs.rdi.toBitVec.toNat = x.a.cv.name) (ht : t3.regs.rdx.toBitVec.toNat = x.a.cv.type)
    (hB : B = matchesPinH x.x.st x.a.cv pin) :
    (if PinCv.cvM (cvArgs x b) t3 then 1#64 else 0#64) = if B then 1#64 else 0#64 := by
  obtain ⟨hL, hn32, ht32, v, hv⟩ := hok
  obtain ⟨hc, hl, hlen'⟩ := ConLecheX86.Prove.F9.PinsB.StdAxiom.lps_halves hL.1
  rw [hB]
  refine PinCv.pinCv_model hwf hv hp ?_ ?_ hn32 ?_ ht32 hc hl ?_
  · show b + 4 + (x.x.hs.getD (b + 3) 0#32).toNat ≤ x.x.hs.length
    rw [hp.2.2.1, hlen]; exact hb
  · apply BitVec.eq_of_toNat_eq; rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  · apply BitVec.eq_of_toNat_eq; rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  · show 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤ (halves x.a.L.lw).length
    rw [hc]; exact hlen'

/-- `pin_cv_ok`'s arguments at the tail jump. -/
theorem tail_args {x : CArgs CvA} {t3 : MachineData} {b : Nat} {pin : ConstantVal}
    (hok : x.a.ok x.x.st) (hp : PinRecAt x.x.st x.x.hs b pin) (hlen : x.x.hs.length = 4096)
    (hb : b + 4 + pin.levelParams.length ≤ 4096)
    (hcx : t3.regs.rcx.toBitVec = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * b))
    (hsi : t3.regs.rsi.toBitVec = x.a.L.addr) : PinCv.pinCvC.args (cvArgs x b) t3 := by
  obtain ⟨hL, -, -, -⟩ := hok
  obtain ⟨hc, -, hlen'⟩ := ConLecheX86.Prove.F9.PinsB.StdAxiom.lps_halves hL.1
  refine ⟨hcx, hsi, ?_, ?_⟩
  · show b + 4 + (x.x.hs.getD (b + 3) 0#32).toNat ≤ x.x.hs.length
    rw [hp.2.2.1, hlen]; exact hb
  · show 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤ 2 * x.a.L.lw.length
    rw [hc]; rw [halves_length] at hlen'; exact hlen'

/-- The frame `pin_cv_ok` is handed at the tail jump: the cells it does not read, the three pushed words and the
return cell of the calls, the stack area below them. -/
def TailF (x : CArgs CvA) (f' : Nat) (r v1 v2 v3 : BitVec 64) : SepProp :=
  (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f' ∗ LimitCell x.x.S x.x.lim) ∗
    (((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion x.x.lo ((r - 32#64).toNat - x.x.lo.toNat))

set_option maxRecDepth 4000 in
theorem sa_no {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsB.StdAxiom.code k) {x : CArgs CvA} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {T : MachineState → Prop} (hT : ∀ q, stdAxiomC.Outcome 0 x R ra t q → T q) {P : SepProp} {f' : Nat}
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ (PCells x.x f' ∗ x.a.L.cells) ∗ R))
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64) (hrd : RdOK (t.regs.rsp.toBitVec - 24#64) 32)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s) (h13 : st.regs.r13 = t.regs.r13)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hkept : Kept t st)
    (hb : stdAxiomOkH x.x.st x.x.V x.a.cv = false) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "std_axiom_ok__no") st (SepProp.Satisfies P) := by
  obtain ⟨C, hC⟩ : ∃ C, (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) = C := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (PCells x.x f' ∗ x.a.L.cells) = D := ⟨_, rfl⟩
  have b1 : t.regs.rsp.toBitVec - 24#64 = st.regs.rsp.toBitVec := hrsp.symm
  have b2 : t.regs.rsp.toBitVec - 16#64 = st.regs.rsp.toBitVec + 8#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b3 : t.regs.rsp.toBitVec - 8#64 = st.regs.rsp.toBitVec + 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b4 : t.regs.rsp.toBitVec = st.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have r1 : RdOK st.regs.rsp.toBitVec 8 := by rw [← b1]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r2 : RdOK (st.regs.rsp.toBitVec + 8#64) 8 := by rw [← b2]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r3 : RdOK (st.regs.rsp.toBitVec + 16#64) 8 := by rw [← b3]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r4 : RdOK (st.regs.rsp.toBitVec + 24#64) 8 := by rw [← b4]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hC, hD, b1, b2, b3, b4] at hP
  refine fun m hm => ?_
  revert m
  suffices h : X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "std_axiom_ok__no") st (SepProp.Satisfies _)
    from fun m hm => h m (Satisfies.mono hP hm)
  clear hP hrd
  xrun hk
  refine exit_runs fun m hm => X86WP.Runs.done (hT _ ?_)
  refine sa_ret (f' := f') (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec)
    hf hlo ?_ hdf ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, h13, h14, h15⟩ hkept rfl hb ?_
  · show st.regs.rsp.toBitVec + 32#64 = _
    rw [b4, BitVec.add_assoc]; rfl
  · rw [hD, b1, b2, b3]
    rw [show ∀ A B C' : SepProp, (A ∗ B ∗ C' ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) = (A ∗ B ∗ C' ∗ C) from fun _ _ _ => by rw [hC]]
    rw [b4]
    exact Satisfies.mono (by xent) hm

/-- **The tail jump's outcome is `std_axiom_ok`'s**: `pin_cv_ok` returns to the caller's `ra` with its answer, which
is the model's (`hres`), and the cells handed back. -/
theorem sa_tail {x : CArgs CvA} {R : SepProp} {ra : Int64} {t s3 : MachineData}
    {st : MachineState} {b f' : Nat} {v1 v2 v3 : BitVec 64}
    (h : PinCv.pinCvC.Outcome 0 (cvArgs x b) (TailF x f' t.regs.rsp.toBitVec v1 v2 v3 ∗ R) ra s3 st)
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hsp : s3.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s3) (hkept : Kept t s3)
    (hres : (if PinCv.cvM (cvArgs x b) s3.noMem then 1#64 else 0#64) =
      if stdAxiomOkH x.x.st x.x.V x.a.cv then 1#64 else 0#64) :
    (cuts x R ra t).Tgt (stdAxiomC.Outcome 0 x R ra t) 0 st := by
  refine Or.inl ?_
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres', -, -, -⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hr2, ?_, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, ⟨_, rfl, ?_⟩⟩
    · rw [hr1]; show s3.regs.rsp.toBitVec + 8 = _; rw [hsp]
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    · have e : s3.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
      rw [e] at hr4
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h' => SepProp.Satisfies.mono ?_ h') h) hr4
      simp only [PinCv.pinCvC, stdAxiomC, pC, cvSig, cvArgs, TailF, MachineData.noMem]
      have hc := ConLecheX86.Prove.F9.PinsB.StdAxiom.frame_close x.x.lo t.regs.rsp.toBitVec hlo v1 v2 v3
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hc))) ?_
      refine entails_trans ?_ (sepConj_mono_left (sepExists_intro f'))
      refine entails_trans ?_ (sepConj_mono_left (pure_intro hf))
      simp only [PCells, HCells, LList.cells]
      xent
    · show st.data.regs.rax.toBitVec = _
      rw [hres']; exact hres
  · exact he.elim

set_option hygiene false in
/-- The side goals of a call of `pin_crec_ok` from `std_axiom_ok`'s frame (three pushes; the call at `rsp - 24`): the
grant, the memory split (the checks' cells and the stack area below `rsp - 32` to the callee, the rest framed), the
alignment, DF, the access facts, the callee's stack, the give-up ends. -/
macro "crec_side" : tactic => `(tactic| (
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC, pC, PCells, HCells, ConLecheX86.F2.Prove.F9.PinCrec.sig, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, memRegion_zero, h14, h15]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => first | exact hdf | rfl
    case hacc => exact crec_acc hpacc hsa hneed (by show s.regs.rsp.toBitVec - 24#64 - 8 = _; bv_omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))))

set_option hygiene false in
/-- After a call of `pin_crec_ok`: the returned state `sv`, the fuel word `f ≤` the one before (`hf`), the answer
`c` (`hc`: it is the model's; `hr`: `rax` holds it); the cells unfolded, `S`, `B` as the registers; then the
test of the answer: first the goal where it is 1, second the jump to `std_axiom_ok__no`. -/
macro "crec_ret " sv:ident f:ident hf:ident c:ident hc:ident hr:ident : tactic => `(tactic| (
    intro $sv:ident hres
    simp only [ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC, pC]
    refine wpS_open1 (fun $f:ident $hf:ident => ?_)
    obtain ⟨$c:ident, $hc:ident, $hr:ident⟩ := hres
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCells, HCells, ConLecheX86.F2.Prove.F9.PinCrec.sig, xf,
      memRegion_zero, emp_sepConj]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, ← h14, ← h15]
    xstep 2
    rotate_left))

set_option hygiene false in
/-- A return through `std_axiom_ok__no` (`rax = 0`) with fuel `f` (`hf : f ≤ x.x.f`) where the model is `false`
(`hb`). -/
macro "no_exit " f:term:max hf:term:max hb:term:max : tactic => `(tactic| (
    exact sa_no hk (fun _ h => Or.inl h) (f' := $f) (s := s)
      (by simp only [hsp, h14, h15, PCells, HCells, LList.cells]; xent)
      $hf (by rw [← hsp]; omega) (by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp])
      (by rw [← hsp]; exact hrd32.within (by bv_omega)) (by first | rfl | exact hdf) hsaved hsaved.2.2.2.1 h14' h15' hkept $hb))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsB.StdAxiom.code k) (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (stdAxiomC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hok⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, hLacc, hsa⟩⟩ := hpre
  simp only [cvSig] at hneed hdi hsi hdx hok hLacc
  rw [sa_pre]
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 32 (by lia), region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hpacc : PAcc x.x := ⟨hsacc, heacc, hhacc⟩
  rw [hlen] at hhacc
  rw [← h14] at hhacc
  have hrd : ∀ j, j < 4096 → RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * j)) 4 := by
    intro j hj
    have := hhacc.sub (4 * j) 4 (by lia)
    rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this
  have hr46 := hrd 46 (by decide)
  have hr47 := hrd 47 (by decide)
  have hr0 := hrd 0 (by decide)
  have hr48 := hrd 48 (by decide)
  have hr49 := hrd 49 (by decide)
  have hr50 := hrd 50 (by decide)
  have hr51 := hrd 51 (by decide)
  have hr52 := hrd 52 (by decide)
  have hr53 := hrd 53 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at hr46 hr47 hr0 hr48 hr49 hr50 hr51 hr52 hr53
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  have hdP := pins_wk hpins .propextName
  have hdC := pins_wk hpins .choiceName
  have hdE := pins_wk hpins .eqName
  have hdI := pins_wk hpins .iffName
  have hdII := pins_wk hpins .iffIntroName
  have hdIR := pins_wk hpins .iffRecName
  have hdN := pins_wk hpins .nonemptyName
  have hdNI := pins_wk hpins .nonemptyIntroName
  have hdNR := pins_wk hpins .nonemptyRecName
  simp only [WkN.idx, WkN.name] at hdP hdC hdE hdI hdII hdIR hdN hdNI hdNR
  rw [← h14, ← h15]
  xstep 7
  refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 46 8376 (by xent) (by lia) rfl (by decide) (fun rd46 => ?_)
  xstep 2
  rotate_left
  clear rd46
  refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 47 8380 (by xent) (by lia) rfl (by decide) (fun rd47 => ?_)
  xstep 3
  rotate_right 1
  ·
    rename_i heq46
    clear rd46
    refine SlotRun.exS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 0 8192 (by xent) (by lia) rfl (by decide) (fun rd0 => ?_)
    xrun hk
    have hwf := himg.wf
    obtain ⟨-, hn32, -, v, hv⟩ := id hok
    have hnP := ConLecheX86.Prove.F9.PinsB.StdAxiom.name_hit hdi hn32 hdP heq46
    have hM := ConLecheX86.Prove.F9.PinsB.StdAxiom.model_propext (V := x.x.V) hnP
    xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 0 0#32).toNat, 0, x.x.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F0)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨himg, henv, node_of_decodeN hdE, ?_⟩, hfuel⟩
      simp only [callEntry, Reg64s.set64, Reg64s.get64, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 0 0#32).isLt; lia)
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64]
      rw [h14, h15]; exact ⟨hsacc, heacc⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s0 hres0
      simp only [ConLecheX86.F2.Prove.Env.envFindC]
      refine wpS_open1 (fun f0 hf0 => ?_)
      have hz0 := find_rax henv hres0.1
      simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xstep 2
      rotate_left
      · rename_i hnz0
        refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 48 8384 (by xent) (by lia) rfl (by decide) (fun rd48 => ?_)
        xrun hk
        have hE := ConLecheX86.Prove.F9.PinsB.StdAxiom.find_some hz0 hokv hdE hnz0
        xcallHe hC with (⟨xf x.x f0, ⟨(x.x.hs.getD 48 0#32).toNat, iffName, 1024, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1024, .ind, 0, 0⟩⟩ :
          CArgs PinCrec.CrecA) (frame := F1)
        crec_side
        case hargs =>
          exact crec_args hrep (by lia) h14 h15 rfl hdI (by show s.regs.r14.toBitVec + 12288#64 = _; rw [h14])
            (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.1) rfl rfl (by decide) (by decide)
            (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        case hret =>
          crec_ret s1 f1 hf1 c1 hc1 hr1
          · rename_i hnz1
            refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 49 8388 (by xent) (by lia) rfl (by decide) (fun rd49 => ?_)
            xrun hk
            have e1 : indPinH x.x.st (findN x.x.st x.x.V iffName) iffA.toConstantVal = c1 := by
              rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.1).2]; exact Option.some.inj hc1
            have b1 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr1 hnz1
            xcallHe hC with (⟨xf x.x f1, ⟨(x.x.hs.getD 49 0#32).toNat, iffIntroName, 1056, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1056, .ctor, 2, 2⟩⟩ :
              CArgs PinCrec.CrecA) (frame := F2)
            crec_side
            case hargs =>
              exact crec_args hrep (by lia) h14 h15 rfl hdII
                (by show s.regs.r14.toBitVec + 12416#64 = _; rw [h14])
                (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.2.1) rfl rfl (by decide) (by decide)
                (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
            case hret =>
              crec_ret s2 f2 hf2 c2 hc2 hr2
              · rename_i hnz2
                refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 50 8392 (by xent) (by lia) rfl (by decide) (fun rd50 => ?_)
                xrun hk
                have e2 : ctorPinH x.x.st 2 2 (findN x.x.st x.x.V iffIntroName) iffIntroA.toConstantVal = c2 := by
                  rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.1).2]; exact Option.some.inj hc2
                have b2 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr2 hnz2
                xcallHe hC with (⟨xf x.x f2, ⟨(x.x.hs.getD 50 0#32).toNat, iffRecName, 1088, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1088, .recr, 4, 4⟩⟩ :
                  CArgs PinCrec.CrecA) (frame := F3)
                crec_side
                case hargs =>
                  exact crec_args hrep (by lia) h14 h15 rfl hdIR
                    (by show s.regs.r14.toBitVec + 12544#64 = _; rw [h14])
                    (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.2.2.1) rfl rfl (by decide) (by decide)
                    (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                case hret =>
                  crec_ret s3 f3 hf3 c3 hc3 hr3
                  rotate_left
                  · rename_i hz3
                    have e3 : recPinH x.x.st 4 4 (findN x.x.st x.x.V iffRecName) iffRecA.toConstantVal = c3 := by
                      rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.1).2]; exact Option.some.inj hc3
                    no_exit f3 (by lia) (by rw [hM, hE, e1, e2, e3, b1, b2, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr3 hz3]; rfl)
                  ·
                    rename_i hnz3
                    xrun hk
                    have e3 : recPinH x.x.st 4 4 (findN x.x.st x.x.V iffRecName) iffRecA.toConstantVal = c3 := by
                      rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.1).2]; exact Option.some.inj hc3
                    have b3 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr3 hnz3
                    refine ConLecheX86.Prove.F9.Decl.exit_tail hV (x := cvArgs x 1120) (ra := ra)
                      (R := TailF x f3 t.regs.rsp.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
                        s.regs.rbx.toBitVec ∗ R)
                      (by decide) ?_ hal rfl ?_ ⟨hpacc.2.2, hLacc⟩ (ConLecheX86.Prove.F9.PinsB.StdAxiom.stk0 hwr32) ?_
                    · intro m hm
                      show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
                        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
                        ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗
                          (TailF x f3 t.regs.rsp.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec
                            s.regs.rbx.toBitVec ∗ R))
                      rw [hsp, memRegion_zero, emp_sepConj]
                      rw [hsp, h14, h15] at hm
                      simp only [TailF]
                      xsep hm
                    · exact tail_args hok (ConLecheX86.Prove.F9.PinsB.StdAxiom.PinG.recAt hpins std_pins.2.2.2.1) hlen (by decide)
                        (by show s.regs.r14.toBitVec + 12672#64 = _; rw [h14]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hsi
                    · intro m' st hm' ho
                      exact sa_tail ho (by lia) (by rw [← hsp]; lia) hsp hsaved hkept
                        (tail_res hok hwf (ConLecheX86.Prove.F9.PinsB.StdAxiom.PinG.recAt hpins std_pins.2.2.2.1) hlen (by decide) hdi hdx
                          (by rw [hM, hE, e1, e2, e3, b1, b2, b3]; rfl))
              · rename_i hz2
                have e2 : ctorPinH x.x.st 2 2 (findN x.x.st x.x.V iffIntroName) iffIntroA.toConstantVal = c2 := by
                  rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.1).2]; exact Option.some.inj hc2
                no_exit f2 (by lia) (by rw [hM, hE, e1, e2, b1, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr2 hz2]; rfl)
          · rename_i hz1
            have e1 : indPinH x.x.st (findN x.x.st x.x.V iffName) iffA.toConstantVal = c1 := by
              rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.1).2]; exact Option.some.inj hc1
            no_exit f1 (by lia) (by rw [hM, hE, e1, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr1 hz1]; rfl)
      · rename_i hq0
        no_exit f0 hf0 (by rw [hM, ConLecheX86.Prove.F9.PinsB.StdAxiom.find_none hz0 hokv hdE hq0]; rfl)
  ·
    rename_i hne46 heq47
    clear rd47
    refine SlotRun.exS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 51 8396 (by xent) (by lia) rfl (by decide) (fun rd51 => ?_)
    xrun hk
    have hwf := himg.wf
    obtain ⟨-, hn32, -, v, hv⟩ := id hok
    have hvn := (decCV_iff.mp hv).1
    have hnP := ConLecheX86.Prove.F9.PinsB.StdAxiom.name_miss hwf hdi hn32 hvn hdP hne46
    have hnC := ConLecheX86.Prove.F9.PinsB.StdAxiom.name_hit hdi hn32 hdC heq47
    have hM := ConLecheX86.Prove.F9.PinsB.StdAxiom.model_choice (V := x.x.V) hnP hnC
    xcallHe hC with (⟨xf x.x x.x.f, ⟨(x.x.hs.getD 51 0#32).toNat, nonemptyName, 1152, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1152, .ind, 0, 0⟩⟩ :
      CArgs PinCrec.CrecA) (frame := F1)
    crec_side
    case hargs =>
      exact crec_args hrep hfuel h14 h15 rfl hdN (by show s.regs.r14.toBitVec + 12800#64 = _; rw [h14])
        (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.2.2.2.2.1) rfl rfl (by decide) (by decide)
        (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hret =>
      crec_ret s1 f1 hf1 c1 hc1 hr1
      · rename_i hnz1
        refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 52 8400 (by xent) (by lia) rfl (by decide) (fun rd52 => ?_)
        xrun hk
        have e1 : indPinH x.x.st (findN x.x.st x.x.V nonemptyName) nonemptyA.toConstantVal = c1 := by
          rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.1).2]; exact Option.some.inj hc1
        have b1 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr1 hnz1
        xcallHe hC with (⟨xf x.x f1, ⟨(x.x.hs.getD 52 0#32).toNat, nonemptyIntroName, 1184, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1184, .ctor, 1, 1⟩⟩ :
          CArgs PinCrec.CrecA) (frame := F2)
        crec_side
        case hargs =>
          exact crec_args hrep (by lia) h14 h15 rfl hdNI (by show s.regs.r14.toBitVec + 12928#64 = _; rw [h14])
            (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.2.2.2.2.2.1) rfl rfl (by decide) (by decide)
            (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        case hret =>
          crec_ret s2 f2 hf2 c2 hc2 hr2
          · rename_i hnz2
            refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 53 8404 (by xent) (by lia) rfl (by decide) (fun rd53 => ?_)
            xrun hk
            have e2 : ctorPinH x.x.st 1 1 (findN x.x.st x.x.V nonemptyIntroName) nonemptyIntroA.toConstantVal = c2 := by
              rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.2.1).2]; exact Option.some.inj hc2
            have b2 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr2 hnz2
            xcallHe hC with (⟨xf x.x f2, ⟨(x.x.hs.getD 53 0#32).toNat, nonemptyRecName, 1216, ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt 1216, .recr, 3, 3⟩⟩ :
              CArgs PinCrec.CrecA) (frame := F3)
            crec_side
            case hargs =>
              exact crec_args hrep (by lia) h14 h15 rfl hdNR
                (by show s.regs.r14.toBitVec + 13056#64 = _; rw [h14])
                (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_closed std_pins.2.2.2.2.2.2.1) rfl rfl (by decide) (by decide)
                (by show _ ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
            case hret =>
              crec_ret s3 f3 hf3 c3 hc3 hr3
              rotate_left
              · rename_i hz3
                have e3 : recPinH x.x.st 3 3 (findN x.x.st x.x.V nonemptyRecName) nonemptyRecA.toConstantVal = c3 := by
                  rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.2.2.1).2]; exact Option.some.inj hc3
                no_exit f3 (by lia) (by rw [hM, e1, e2, e3, b1, b2, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr3 hz3]; rfl)
              ·
                rename_i hnz3
                xrun hk
                have e3 : recPinH x.x.st 3 3 (findN x.x.st x.x.V nonemptyRecName) nonemptyRecA.toConstantVal = c3 := by
                  rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.2.2.1).2]; exact Option.some.inj hc3
                have b3 := ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_true hr3 hnz3
                refine ConLecheX86.Prove.F9.Decl.exit_tail hV (x := cvArgs x 1248) (ra := ra)
                  (R := TailF x f3 t.regs.rsp.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec s.regs.rbx.toBitVec ∗ R)
                  (by decide) ?_ hal rfl ?_ ⟨hpacc.2.2, hLacc⟩ (ConLecheX86.Prove.F9.PinsB.StdAxiom.stk0 hwr32) ?_
                · intro m hm
                  show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
                    ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗
                      (TailF x f3 t.regs.rsp.toBitVec s.regs.r12.toBitVec s.regs.rbp.toBitVec s.regs.rbx.toBitVec ∗ R))
                  rw [hsp, memRegion_zero, emp_sepConj]
                  rw [hsp, h14, h15] at hm
                  simp only [TailF]
                  xsep hm
                · exact tail_args hok (ConLecheX86.Prove.F9.PinsB.StdAxiom.PinG.recAt hpins std_pins.2.2.2.2.2.2.2) hlen (by decide)
                    (by show s.regs.r14.toBitVec + 13184#64 = _; rw [h14]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hsi
                · intro m' st hm' ho
                  exact sa_tail ho (by lia) (by rw [← hsp]; lia) hsp hsaved hkept
                    (tail_res hok hwf (ConLecheX86.Prove.F9.PinsB.StdAxiom.PinG.recAt hpins std_pins.2.2.2.2.2.2.2) hlen (by decide) hdi hdx
                      (by rw [hM, e1, e2, e3, b1, b2, b3]; rfl))
          · rename_i hz2
            have e2 : ctorPinH x.x.st 1 1 (findN x.x.st x.x.V nonemptyIntroName) nonemptyIntroA.toConstantVal = c2 := by
              rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.2.1).2]; exact Option.some.inj hc2
            no_exit f2 (by lia) (by rw [hM, e1, e2, b1, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr2 hz2]; rfl)
      · rename_i hz1
        have e1 : indPinH x.x.st (findN x.x.st x.x.V nonemptyName) nonemptyA.toConstantVal = c1 := by
          rw [← (ConLecheX86.Prove.F9.PinsB.StdAxiom.ciAt_of std_pins.2.2.2.2.1).2]; exact Option.some.inj hc1
        no_exit f1 hf1 (by rw [hM, e1, ConLecheX86.Prove.F9.PinsB.StdAxiom.bit_false hr1 hz1]; rfl)
  ·
    rename_i hne46 hne47
    have hwf := himg.wf
    obtain ⟨-, hn32, -, v, hv⟩ := id hok
    have hvn := (decCV_iff.mp hv).1
    no_exit x.x.f (Nat.le_refl _)
      (ConLecheX86.Prove.F9.PinsB.StdAxiom.model_none (ConLecheX86.Prove.F9.PinsB.StdAxiom.name_miss hwf hdi hn32 hvn hdP hne46) (ConLecheX86.Prove.F9.PinsB.StdAxiom.name_miss hwf hdi hn32 hvn hdC hne47))

/-- **`std_axiom_ok` meets `stdAxiomC`** (`rax` = M4a's `stdAxiomOkH st V cv`) on every host that holds its code at any
placement `k`, relative to the contracts of `env_find`, `pin_crec_ok` and `pin_cv_ok`. -/
theorem stdAxiom_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.PinsB.StdAxiom.code k)
    (hF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : ConLecheX86.F2.Prove.F9.PinCrec.pinCrecC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    stdAxiomC.Meets 0 (Kraken.Labels.label! "std_axiom_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hF hC hV x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.StdAxiom
