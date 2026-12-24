import ConLecheX86.Prove.F9.PinsB.OfReduceAx
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsB.Forms
import ConLecheX86.F2.Prove.F9.PinsB.SlotRun
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env hiding FindArgs FindPre envFindC
open ConLecheX86.F2.Prove.Env (FindArgs FindPre envFindC envFindTableC envFindProjC)
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinCrec
open ConLecheX86.Prove.F9.PinsB hiding PArgs PCells PRep PAcc PSig CArgs cvSig pC
open ConLecheX86.F2.Prove.F9.PinsB (PArgs PCells PRep PAcc PSig CArgs cvSig pC find_rax)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 exit_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

open ConLecheX86.Prove.F9.PinsB.CrecV
open ConLecheX86.F2.Prove.F9.PinsB.CrecV (sigV pinCrecVC meets_pinCrecC)
open ConLecheX86.Prove.F9.PinsB.OfReduceAx (pins_reduce pin_nat b0 b1 b2 b3 code model_nat model_bool isNat_iff setw32_iff region48 frame_close48 Cut hslot)

variable [XHost]

/-! ## The tail jump to `pin_cv_ok` -/

/-- **An outcome of the tail jump to `pin_cv_ok`** is an outcome of a check of the form `pC (cvSig need) mdl`
entered in `t`: the jump state `s` keeps `rsp`, the saved registers and `Kept` of `t`; `pin_cv_ok`'s cells and the
rest `R'` give the check's post; `pin_cv_ok`'s answer is the model's `bm`. -/
theorem cv_tail_out {need : Nat} {mdl : PArgs → CvA → Option Bool} {x : CArgs CvA} {R : SepProp} {ra : Int64}
    {t s : MachineData} {xc : PinCv.Args} {R' : SepProp} {st : MachineState} {bm : Bool}
    (h : PinCv.pinCvC.Outcome 0 xc R' ra s st) (hbm : mdl x.x x.a = some bm)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hent : PinCv.pinCvC.post xc s.noMem st.data.noMem ∗ R' ⊢
      (pC (cvSig need) mdl).post x t.noMem st.data.noMem ∗ R)
    (hres : (if PinCv.cvM xc s.noMem then 1#64 else 0#64) = if bm then 1#64 else 0#64) :
    (pC (cvSig need) mdl).Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1⟩, hkp1, hres1⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ⟨bm, hbm, ?_⟩⟩
    · rw [hrsp1, hsp]
    · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
        hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
        hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h' => SepProp.Satisfies.mono hent h') h) hm1
    · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
        hkp1.2.2.2.trans hkept.2.2.2⟩
    · show st.data.regs.rax.toBitVec = _
      rw [hres1.1, hres]
  · exact he.elim

/-- **`pin_cv_ok`'s post and the rest are the check's post** (fuel `f' ≤ f`; the right side is the post of
`pC (cvSig need) mdl` at an entry with stack pointer `r`). -/
theorem cv_post_ent {x : CArgs CvA} {R : SepProp} {r : BitVec 64} {t1 st1 : MachineData} {xc : PinCv.Args} {f' : Nat}
    (hf : f' ≤ x.x.f)
    (hb : xc.hb = x.x.S + 8192#64) (hs : xc.hs = x.x.hs) (hlb : xc.lb = x.a.L.lb) (hlw : xc.lw = x.a.L.lw) :
    PinCv.pinCvC.post xc t1 st1 ∗
      ((StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f' ∗ LimitCell x.x.S x.x.lim) ∗
        memRegion x.x.lo (r.toNat - x.x.lo.toNat) ∗ R) ⊢
      (∃∗ f'' : Nat, ⌜f'' ≤ x.x.f⌝ ∗ (PCells x.x f'' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
        memRegion x.x.lo (r.toNat - x.x.lo.toNat))) ∗ R := by
  show (X86WP.Heap.pointsToWords32 xc.hb xc.hs ∗ (xc.lb ↦₆₄* xc.lw)) ∗ _ ⊢ _
  rw [hb, hs, hlb, hlw]
  refine entails_trans ?_ (sepConj_mono_left (entails_trans (pure_intro hf) (sepExists_intro (P := fun f'' =>
    ⌜f'' ≤ x.x.f⌝ ∗ (PCells x.x f'' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
      memRegion x.x.lo (r.toNat - x.x.lo.toNat))) f')))
  simp only [PCells, HCells]
  xent

/-- **A return** of `of_reduce_ax_ok` with the model's answer in `rax`: the cells (fuel `f' ≤ f`), the frame given
back. -/
theorem or_ret {x : CArgs CvA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if ofReduceAxOkH x.x.st x.x.V x.a.cv then 1#64 else 0#64)
    {v1 v2 v3 v4 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 32#64) ↦₆₄ v4) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v3) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ R)) :
    ofReduceAxC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, rfl, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [ofReduceAxC, pC, cvSig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
        memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close48 _ _ hlo v1 v2 v3 v4))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

set_option maxRecDepth 4000 in
theorem or_no {k : Nat} (hk : XInfixAt code k) {x : CArgs CvA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {T : MachineState → Prop} (hT : ∀ q, ofReduceAxC.Outcome 0 x R ra t q → T q) {P : SepProp} {f' : Nat}
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ R))
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (hrd : RdOK (t.regs.rsp.toBitVec - 32#64) 40)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hkept : Kept t st) (hres : ofReduceAxOkH x.x.st x.x.V x.a.cv = false) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "of_reduce_ax_ok__no") st (SepProp.Satisfies P) := by
  obtain ⟨C, hC⟩ : ∃ C, (memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.x.lo.toNat)) = C := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) = D := ⟨_, rfl⟩
  have b1 : t.regs.rsp.toBitVec - 32#64 = st.regs.rsp.toBitVec + 8#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b2 : t.regs.rsp.toBitVec - 24#64 = st.regs.rsp.toBitVec + 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b3 : t.regs.rsp.toBitVec - 16#64 = st.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b4 : t.regs.rsp.toBitVec - 8#64 = st.regs.rsp.toBitVec + 32#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have b5 : t.regs.rsp.toBitVec = st.regs.rsp.toBitVec + 40#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have r1 : RdOK (st.regs.rsp.toBitVec + 8#64) 8 := by rw [← b1]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r2 : RdOK (st.regs.rsp.toBitVec + 16#64) 8 := by rw [← b2]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r3 : RdOK (st.regs.rsp.toBitVec + 24#64) 8 := by rw [← b3]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r4 : RdOK (st.regs.rsp.toBitVec + 32#64) 8 := by rw [← b4]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r5 : RdOK (st.regs.rsp.toBitVec + 40#64) 8 := by rw [← b5]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hC, hD, b1, b2, b3, b4, b5] at hP
  refine fun m hm => ?_
  revert m
  suffices h : X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "of_reduce_ax_ok__no") st (SepProp.Satisfies _)
    from fun m hm => h m (Satisfies.mono hP hm)
  clear hP hrd
  xrun hk
  refine exit_runs fun m hm => X86WP.Runs.done (hT _ ?_)
  refine or_ret (f' := f') (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.r12.toBitVec)
    (v4 := s.regs.r13.toBitVec) hf hlo ?_ hdf
    ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, h14, h15⟩ hkept ?_ ?_
  · show st.regs.rsp.toBitVec + 48#64 = _
    rw [b5, BitVec.add_assoc]; rfl
  · show (0#64 : BitVec 64) = _
    rw [hres]; rfl
  · rw [hD, b1, b2, b3, b4]
    rw [show ∀ A B C' D' : SepProp, (A ∗ B ∗ C' ∗ D' ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion x.x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.x.lo.toNat)) =
        (A ∗ B ∗ C' ∗ D' ∗ C) from fun _ _ _ _ => by rw [hC]]
    rw [b5]
    exact Satisfies.mono (by xent) hm

omit [XHost] in
/-- **The memory at the tail jump to `pin_cv_ok`** (four pushes popped, the pad given back). -/
theorem tail_mem48 {m : DataMem} {x : CArgs CvA} {r : BitVec 64} {ra : Int64} {f' : Nat} {R : SepProp}
    {v1 v2 v3 v4 : BitVec 64} (hlo : x.x.lo.toNat + 48 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra.toBitVec) ∗ ((((r - 32#64) ↦₆₄ v4) ∗ ((r - 24#64) ↦₆₄ v3) ∗ ((r - 16#64) ↦₆₄ v2) ∗
      ((r - 8#64) ↦₆₄ v1) ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion x.x.lo ((r - 48#64).toNat - x.x.lo.toNat)) ∗
        (PCells x.x f' ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ R)) :
    m ⊨ (r ↦₆₄ ra.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 0) 0 ∗
      ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗
        ((StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f' ∗ LimitCell x.x.S x.x.lim) ∗
          memRegion x.x.lo (r.toNat - x.x.lo.toNat) ∗ R)) := by
  have h3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (frame_close48 _ _ hlo v1 v2 v3 v4))) hm
  rw [memRegion_zero]
  simp only [PCells, HCells] at h3
  xsep h3

def cuts (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "of_reduce_ax_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ofReduceAxC.args x s ∧ ofReduceAxC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ofReduceAxC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem or_pre (x : CArgs CvA) (t : MachineData) :
    ofReduceAxC.pre x t = (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ (x.a.L.lb ↦₆₄* x.a.L.lw) ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    (x : CArgs CvA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (ofReduceAxC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hok⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, hlacc, hsa⟩⟩ := hpre
  simp only [cvSig] at hneed hdi hsi hdx hok
  have hhacc0 := hhacc
  have hsa0 := hsa
  rw [or_pre]
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [hlen, ← h14] at hhacc
  have hrE : RdOK (s.regs.r14.toBitVec + 8192#64) 4 := by simpa using hslot hhacc 0 (by decide)
  have hrO : RdOK (s.regs.r14.toBitVec + 8428#64) 4 := hslot hhacc 59 (by decide)
  have hrB : RdOK (s.regs.r14.toBitVec + 8360#64) 4 := hslot hhacc 42 (by decide)
  have hrRB : RdOK (s.regs.r14.toBitVec + 8424#64) 4 := hslot hhacc 58 (by decide)
  have hrN : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := hslot hhacc 3 (by decide)
  have hrRN : RdOK (s.regs.r14.toBitVec + 8420#64) 4 := hslot hhacc 57 (by decide)
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  have hdE := pins_wk hpins .eqName
  have hdO := pins_wk hpins .ofReduceNatName
  have hdB := pins_wk hpins .boolName
  have hdRB := pins_wk hpins .reduceBoolName
  have hdN := pins_wk hpins .natName
  have hdRN := pins_wk hpins .reduceNatName
  simp only [WkN.idx, WkN.name] at hdE hdO hdB hdRB hdN hdRN
  rw [← h14, ← h15]
  xstep 9
  refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 0 8192 (by xent) (by lia) rfl (by decide) (fun rd0 => ?_)
  xrun hk
  xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, (x.x.hs.getD 0 0#32).toNat, 0, x.x.f⟩ : FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨himg, henv, node_of_decodeN hdE, ?_⟩, hfuel⟩
    simp only [callEntry, Reg64s.set64, Reg64s.get64, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 0 0#32).isLt; lia)
  case hacc =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw48
    · exact hw48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [envFindC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    have hz1 := find_rax henv hres1.1
    have hbE : (s1.regs.rax.toBitVec = 0#64) ↔ (findN x.x.st x.x.V eqName).isSome = false := by
      rw [← findV_isSome_findN hokv hdE]; exact hz1
    obtain ⟨⟨hL, hLb, hLw⟩, hn32, ht32, v, hv⟩ := hok
    have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hn32
    have hO := isNat_iff himg.wf hv hdO
    xstep 2
    ·
      have h0 : s1.regs.rax.toBitVec = 0#64 := by assumption
      have hEf := hbE.mp h0
      refine or_no hk (fun _ h => Or.inl h) (f' := f1) (s := s) (by simp only [hsp, h14, h15, PCells, HCells, sigV]; xent)
        (by lia) (by rw [← hsp]; lia) (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp])
        (by rw [← hsp]; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hdf) hsaved h14' h15' hkept ?_
      simp only [ofReduceAxOkH, hEf, Bool.false_and]
    have hne0 : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
    refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 59 8428 (by xent) (by lia) rfl (by decide) (fun rd59 => ?_)
    xstep 2
    rotate_left
    ·
      have hneN : (BitVec.setWidth 32 s.regs.rdi.toBitVec == x.x.hs.getD 59 0#32) = false := by assumption
      clear rd59
      refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 42 8360 (by xent) (by lia) rfl (by decide) (fun rd42 => ?_)
      xrun hk
      have hE : (findN x.x.st x.x.V eqName).isSome = true := by
        cases h : (findN x.x.st x.x.V eqName).isSome
        · exfalso; have := hbE.mpr h; simp [this] at hne0
        · rfl
      have hisN : x.x.st.pinEqN x.a.cv.name ofReduceNatName = false := by
        cases h : x.x.st.pinEqN x.a.cv.name ofReduceNatName
        · rfl
        · exfalso
          have e1 := hO.mp h
          have e2 : BitVec.setWidth 32 s.regs.rdi.toBitVec = x.x.hs.getD 59 0#32 := by
            rw [setw32_iff hdi32, hdi, e1]
          simp [e2] at hneN
      have hmodel := model_bool (V := x.x.V) hisN
      xcallHe hC with (⟨{ x.x with f := f1 },
          ⟨(x.x.hs.getD 42 0#32).toNat, boolName, 1376, boolCvA, .ind, 0, 0⟩⟩ : CArgs CrecVA) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14,
          ← h15]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨h14, h15, ⟨?_, hdB, ?_, ⟨pins_reduce.1, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
          (by show 0 < 2 ^ 32; decide)⟩, ⟨himg, henv, hokv, hpins, (by show f1 < 2 ^ 64; lia), hrep.slack⟩, ?_⟩
        · show (BitVec.setWidth 64 (x.x.hs.getD 42 0#32)).toNat = _
          rw [BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 42 0#32).isLt; lia)
        · show s.regs.r14.toBitVec + 13696#64 = _
          rw [h14]; try rfl
        · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hacc =>
        refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
        show StackArea x.x.lo (s.regs.rsp.toBitVec - 40#64 - 8)
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hsa0.below (by lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
        · exact RdOK.of_wr hw48
        · exact hw48
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [pinCrecVC, pC]
        refine wpS_open1 (fun f2 hf2 => ?_)
        obtain ⟨b2, hb2, hr2⟩ := hres2
        have hb2' : b2 = indPinH x.x.st (findN x.x.st x.x.V boolName) boolCvA := (Option.some.inj hb2).symm
        have hr2' : s2.regs.rax.toBitVec = if b2 then 1#64 else 0#64 := hr2
        simp only [PCells, HCells, sigV]
        rw [← h14, ← h15]
        xstep 2
        ·
          have heq : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          have hf : b2 = false := by
            cases b2
            · rfl
            · rw [hr2'] at heq; simp at heq
          refine or_no hk (fun _ h => Or.inl h) (f' := f2) (s := s) (by simp only [hsp, h14, h15, PCells, HCells, sigV]; xent)
            (by lia) (by rw [← hsp]; lia) (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp])
            (by rw [← hsp]; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hdf) hsaved h14' h15' hkept ?_
          rw [hmodel, ← hb2', hf]; simp
        have hne2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 58 8424 (by xent) (by lia) rfl (by decide) (fun rd58 => ?_)
        xrun hk
        have hb2t : b2 = true := by
          cases b2
          · rw [hr2'] at hne2; simp at hne2
          · rfl
        xcallHe hC with (⟨{ x.x with f := f2 }, ⟨(x.x.hs.getD 58 0#32).toNat, reduceBoolName, 1440,
            reduceOpCvA reduceBoolName, .ax, 0, 0⟩⟩ : CArgs CrecVA) (frame := F3)
        case hd => decide
        case hmem =>
          simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14,
            ← h15]
          xnormt
          xent
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          refine ⟨h14, h15, ⟨?_, hdRB, ?_, ⟨pins_reduce.2.2.1, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
            (by show 0 < 2 ^ 32; decide)⟩, ⟨himg, henv, hokv, hpins, (by show f2 < 2 ^ 64; lia), hrep.slack⟩, ?_⟩
          · show (BitVec.setWidth 64 (x.x.hs.getD 58 0#32)).toNat = _
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 58 0#32).isLt; lia)
          · show s.regs.r14.toBitVec + 13952#64 = _
            rw [h14]; try rfl
          · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hacc =>
          refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
          show StackArea x.x.lo (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact hsa0.below (by lia)
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
          · exact RdOK.of_wr hw48
          · exact hw48
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
        case hret =>
          intro s3 hres3
          simp only [pinCrecVC, pC]
          refine wpS_open1 (fun f3 hf3 => ?_)
          obtain ⟨b3, hb3, hr3⟩ := hres3
          have hb3' : b3 = axPinH x.x.st (findN x.x.st x.x.V reduceBoolName) (reduceOpCvA reduceBoolName) :=
            (Option.some.inj hb3).symm
          have hr3' : s3.regs.rax.toBitVec = if b3 then 1#64 else 0#64 := hr3
          xstep 2
          ·
            have heq : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
            have hf : b3 = false := by
              cases b3
              · rfl
              · rw [hr3'] at heq; simp at heq
            refine or_no hk (fun _ h => Or.inl h) (f' := f3) (s := s) (by simp only [hsp, h14, h15, PCells, HCells, sigV]; xent)
              (by lia) (by rw [← hsp]; lia) (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp])
              (by rw [← hsp]; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hdf) hsaved h14' h15' hkept ?_
            rw [hmodel, ← hb2', ← hb3', hb2t, hf]; simp
          have hne3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
          xrun hk
          have hb3t : b3 = true := by
            cases b3
            · rw [hr3'] at hne3; simp at hne3
            · rfl
          have hrec : PinRecAt x.x.st x.x.hs 1504 ofReduceBoolA := PinsOK.cvAt hpins pins_reduce.2.2.2.2
          have hkp : (x.x.hs.getD (1504 + 3) 0#32).toNat = 0 := hrec.2.2.1
          obtain ⟨hc0, hl0, hlen0⟩ := PinCv.listAt_halves hL (Nat.le_refl _)
          refine exit_tail hV (x := (⟨x.x.S + 8192#64, x.x.hs, 1504, x.a.L.lb, x.a.L.lw, x.a.L.o⟩ : PinCv.Args))
            (R := (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f3 ∗
              LimitCell x.x.S x.x.lim) ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) ∗ R) (ra := ra)
            (by decide) ?_ hal rfl ?_ ?_ ?_ ?_
          · intro m' hm'
            show m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
              ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ _)
            rw [← hsp]
            refine tail_mem48 (f' := f3) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
              (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (by lia) ?_
            simp only [PCells, HCells, sigV] at hm' ⊢
            xsep hm'
          · refine ⟨?_, ?_, ?_, ?_⟩
            · show s.regs.r14.toBitVec + 14208#64 = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * 1504)
              rw [h14]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · exact hsi
            · show 1504 + 4 + (x.x.hs.getD (1504 + 3) 0#32).toNat ≤ x.x.hs.length
              rw [hkp, hlen]; decide
            · rw [halves_length] at hlen0
              show 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤ 2 * x.a.L.lw.length
              lia
          · exact ⟨hhacc0, hlacc⟩
          · exact hsa0.guard (slack := 0) (by lia)
          · intro m' st hm' ho
            have hk4 : 1504 + 4 + (x.x.hs.getD (1504 + 3) 0#32).toNat ≤ x.x.hs.length := by
              rw [hkp, hlen]; decide
            have hdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.cv.name := by
              apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat]; lia
            have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.cv.type := by
              apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; lia
            have hlen' : 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤
                (halves x.a.L.lw).length := by rw [hc0]; exact hlen0
            have hans : ofReduceAxOkH x.x.st x.x.V x.a.cv = matchesPinH x.x.st x.a.cv ofReduceBoolA := by
              rw [hmodel, ← hb2', ← hb3', hE, hb2t, hb3t]; simp
            refine Or.inl (cv_tail_out (need := 80) (mdl := fun x a => some (ofReduceAxOkH x.st x.V a.cv))
              ho rfl hsp hsaved hkept ?_ ?_)
            · exact cv_post_ent (by lia) rfl rfl rfl rfl
            · rw [hans]
              exact PinCv.pinCv_model himg.wf hv hrec hk4 hdi' hn32 hdx' ht32 hc0 hl0 hlen'
    ·
      have hisN0 : BitVec.setWidth 32 s.regs.rdi.toBitVec = x.x.hs.getD 59 0#32 := by assumption
      clear rd59
      refine SlotRun.exS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 3 8204 (by xent) (by lia) rfl (by decide) (fun rd3 => ?_)
      xrun hk
      have hE : (findN x.x.st x.x.V eqName).isSome = true := by
        cases h : (findN x.x.st x.x.V eqName).isSome
        · exfalso; have := hbE.mpr h; simp [this] at hne0
        · rfl
      have hisN : x.x.st.pinEqN x.a.cv.name ofReduceNatName = true := by
        apply hO.mpr
        rw [← hdi]; exact (setw32_iff hdi32).mp hisN0
      have hmodel := model_nat (V := x.x.V) hisN
      xcallHe hC with (⟨{ x.x with f := f1 },
          ⟨(x.x.hs.getD 3 0#32).toNat, natName, 224, natA.toConstantVal, .ind, 0, 0⟩⟩ : CArgs CrecVA) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14,
          ← h15]
        xnormt
        xent
      case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨h14, h15, ⟨?_, hdN, ?_, ⟨pin_nat, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
          (by show 0 < 2 ^ 32; decide)⟩, ⟨himg, henv, hokv, hpins, (by show f1 < 2 ^ 64; lia), hrep.slack⟩, ?_⟩
        · show (BitVec.setWidth 64 (x.x.hs.getD 3 0#32)).toNat = _
          rw [BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 3 0#32).isLt; lia)
        · show s.regs.r14.toBitVec + 9088#64 = _
          rw [h14]; try rfl
        · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hacc =>
        refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
        show StackArea x.x.lo (s.regs.rsp.toBitVec - 40#64 - 8)
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact hsa0.below (by lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
        rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
        · exact RdOK.of_wr hw48
        · exact hw48
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [pinCrecVC, pC]
        refine wpS_open1 (fun f2 hf2 => ?_)
        obtain ⟨b2, hb2, hr2⟩ := hres2
        have hb2' : b2 = indPinH x.x.st (findN x.x.st x.x.V natName) natA.toConstantVal := (Option.some.inj hb2).symm
        have hr2' : s2.regs.rax.toBitVec = if b2 then 1#64 else 0#64 := hr2
        simp only [PCells, HCells, sigV]
        rw [← h14, ← h15]
        xstep 2
        ·
          have heq : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          have hf : b2 = false := by
            cases b2
            · rfl
            · rw [hr2'] at heq; simp at heq
          refine or_no hk (fun _ h => Or.inl h) (f' := f2) (s := s) (by simp only [hsp, h14, h15, PCells, HCells, sigV]; xent)
            (by lia) (by rw [← hsp]; lia) (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp])
            (by rw [← hsp]; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hdf) hsaved h14' h15' hkept ?_
          rw [hmodel, ← hb2', hf]; simp
        have hne2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        refine SlotRun.wpS_slot (S := s.regs.r14.toBitVec) (hs := x.x.hs) 57 8420 (by xent) (by lia) rfl (by decide) (fun rd57 => ?_)
        xrun hk
        have hb2t : b2 = true := by
          cases b2
          · rw [hr2'] at hne2; simp at hne2
          · rfl
        xcallHe hC with (⟨{ x.x with f := f2 }, ⟨(x.x.hs.getD 57 0#32).toNat, reduceNatName, 1408,
            reduceOpCvA reduceNatName, .ax, 0, 0⟩⟩ : CArgs CrecVA) (frame := F3)
        case hd => decide
        case hmem =>
          simp only [pinCrecVC, pC, sigV, PCells, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, ← h14,
            ← h15]
          xnormt
          xent
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          refine ⟨h14, h15, ⟨?_, hdRN, ?_, ⟨pins_reduce.2.1, rfl⟩, rfl, rfl, (by show 0 < 2 ^ 32; decide),
            (by show 0 < 2 ^ 32; decide)⟩, ⟨himg, henv, hokv, hpins, (by show f2 < 2 ^ 64; lia), hrep.slack⟩, ?_⟩
          · show (BitVec.setWidth 64 (x.x.hs.getD 57 0#32)).toNat = _
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by have := (x.x.hs.getD 57 0#32).isLt; lia)
          · show s.regs.r14.toBitVec + 13824#64 = _
            rw [h14]; try rfl
          · show x.x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 40#64 - 8).toNat
            ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hacc =>
          refine ⟨⟨hsacc, heacc, hhacc0⟩, trivial, ?_⟩
          show StackArea x.x.lo (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact hsa0.below (by lia)
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
          · exact RdOK.of_wr hw48
          · exact hw48
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
        case hret =>
          intro s3 hres3
          simp only [pinCrecVC, pC]
          refine wpS_open1 (fun f3 hf3 => ?_)
          obtain ⟨b3, hb3, hr3⟩ := hres3
          have hb3' : b3 = axPinH x.x.st (findN x.x.st x.x.V reduceNatName) (reduceOpCvA reduceNatName) :=
            (Option.some.inj hb3).symm
          have hr3' : s3.regs.rax.toBitVec = if b3 then 1#64 else 0#64 := hr3
          xstep 2
          ·
            have heq : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
            have hf : b3 = false := by
              cases b3
              · rfl
              · rw [hr3'] at heq; simp at heq
            refine or_no hk (fun _ h => Or.inl h) (f' := f3) (s := s) (by simp only [hsp, h14, h15, PCells, HCells, sigV]; xent)
              (by lia) (by rw [← hsp]; lia) (by show s.regs.rsp.toBitVec - 40#64 = _; rw [hsp])
              (by rw [← hsp]; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hdf) hsaved h14' h15' hkept ?_
            rw [hmodel, ← hb2', ← hb3', hb2t, hf]; simp
          have hne3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
          xrun hk
          have hb3t : b3 = true := by
            cases b3
            · rw [hr3'] at hne3; simp at hne3
            · rfl
          have hrec : PinRecAt x.x.st x.x.hs 1472 ofReduceNatA := PinsOK.cvAt hpins pins_reduce.2.2.2.1
          have hkp : (x.x.hs.getD (1472 + 3) 0#32).toNat = 0 := hrec.2.2.1
          obtain ⟨hc0, hl0, hlen0⟩ := PinCv.listAt_halves hL (Nat.le_refl _)
          refine exit_tail hV (x := (⟨x.x.S + 8192#64, x.x.hs, 1472, x.a.L.lb, x.a.L.lw, x.a.L.o⟩ : PinCv.Args))
            (R := (StoreCells2 x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S f3 ∗
              LimitCell x.x.S x.x.lim) ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) ∗ R) (ra := ra)
            (by decide) ?_ hal rfl ?_ ?_ ?_ ?_
          · intro m' hm'
            show m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
              ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (x.a.L.lb ↦₆₄* x.a.L.lw)) ∗ _)
            rw [← hsp]
            refine tail_mem48 (f' := f3) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
              (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (by lia) ?_
            simp only [PCells, HCells, sigV] at hm' ⊢
            xsep hm'
          · refine ⟨?_, ?_, ?_, ?_⟩
            · show s.regs.r14.toBitVec + 14080#64 = x.x.S + 8192#64 + BitVec.ofNat 64 (4 * 1472)
              rw [h14]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            · exact hsi
            · show 1472 + 4 + (x.x.hs.getD (1472 + 3) 0#32).toNat ≤ x.x.hs.length
              rw [hkp, hlen]; decide
            · rw [halves_length] at hlen0
              show 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤ 2 * x.a.L.lw.length
              lia
          · exact ⟨hhacc0, hlacc⟩
          · exact hsa0.guard (slack := 0) (by lia)
          · intro m' st hm' ho
            have hk4 : 1472 + 4 + (x.x.hs.getD (1472 + 3) 0#32).toNat ≤ x.x.hs.length := by
              rw [hkp, hlen]; decide
            have hdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.cv.name := by
              apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat]; lia
            have hdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.cv.type := by
              apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; lia
            have hlen' : 2 * x.a.L.o + 1 + ((halves x.a.L.lw).getD (2 * x.a.L.o) 0#32).toNat ≤
                (halves x.a.L.lw).length := by rw [hc0]; exact hlen0
            have hans : ofReduceAxOkH x.x.st x.x.V x.a.cv = matchesPinH x.x.st x.a.cv ofReduceNatA := by
              rw [hmodel, ← hb2', ← hb3', hE, hb2t, hb3t]; simp
            refine Or.inl (cv_tail_out (need := 80) (mdl := fun x a => some (ofReduceAxOkH x.st x.V a.cv))
              ho rfl hsp hsaved hkept ?_ ?_)
            · exact cv_post_ent (by lia) rfl rfl rfl rfl
            · rw [hans]
              exact PinCv.pinCv_model himg.wf hv hrec hk4 hdi' hn32 hdx' ht32 hc0 hl0 hlen'

/-- **`of_reduce_ax_ok` meets `ofReduceAxC`** (`rax` = M4a's `ofReduceAxOkH st V cv`) on every host that holds its
code at any placement `k`, relative to `env_find`'s contract (`envFindC`), `pin_crec_ok`'s over pin records of any
kind (`pinCrecVC`) and `pin_cv_ok`'s (`pinCvC`). -/
theorem of_reduce_ax_ok_meets_code {k : Nat} (hk : XInfixAt code k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hC : pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    ofReduceAxC.Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hF hC hV x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem
end ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx
