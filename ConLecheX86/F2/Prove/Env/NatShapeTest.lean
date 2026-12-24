import ConLecheX86.F2.Prove.Env.RecordArea
import ConLecheX86.F2.Prove.Env.TestModel
import ConLecheX86.F2.Prove.F9.PinsC.NatShapeBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)
open ConLecheX86.Prove.F9.Decl (stack_split frame32)
open ConLecheX86.Prove.F9.PinsC (NSArgs)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (code rd_off iff_zero iff_kind iff_type iff_count off3 off_count crec_fields wpS_rd rd_lo rd_hi nb_ty nb_kd nb_lp nb_true)

namespace ConLecheX86.F2.Prove.Env.Tests

theorem kindM_eq (c : CInfoH) : kindM c = ckOf c := by cases c <;> rfl

theorem shapeM_some {st : Store} {V : EnvV} {n kd t lp : Nat} {c : CInfoH} (h : V.findV st n = some c) :
    shapeM st V n kd t lp = decide ((kd = 0 ∨ ckOf c = kd) ∧ c.cv.type = t ∧ (lp = 0 ∨ c.cv.lps.length = 0)) := by
  unfold shapeM; rw [h]; simp only [List.length_eq_zero_iff, kindM_eq]

theorem shapeM_none {st : Store} {V : EnvV} {n kd t lp : Nat} (h : V.findV st n = none) :
    shapeM st V n kd t lp = false := by unfold shapeM; rw [h]

/-- The arguments of `nat_shape`; 32 bytes of the stack area (three pushes and `env_find`'s return cell). -/
def sigShape : ESig NSArgs where
  regs x a t := t.regs.rdi.toBitVec.toNat = a.n ∧ (∃ v, x.st.node? a.n = some (.n v)) ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 a.kd ∧ a.kd < 2 ^ 32 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 a.t ∧
    a.t < 2 ^ 32 ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 a.lp ∧ a.lp ≤ 1
  need := 32

variable [XHost]

/-- **The contract of `nat_shape` as a test.** -/
def shapeC : Contract (EArgs NSArgs) := eC sigShape (fun x a => shapeM x.st x.V a.n a.kd a.t a.lp)

namespace Shape

inductive Cut | entry | out

/-- The memory at `nat_shape__out`, `r` the entry's stack pointer: the saved registers `v13 v12 v3`, the return cell. -/
def Out (x : EX) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (f' : Nat) : SepProp :=
  memRegion (r - 32#64) 8 ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
        FuelCell t.regs.r14.toBitVec f') ∗
      ((r - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (r ↦₆₄ ra.toBitVec) ∗
          ((LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs) ∗
            memRegion x.lo ((r - 32#64).toNat - x.lo.toNat)) ∗ R)

def OutP (x : EX) (R : SepProp) (ra : Int64) (t : MachineData) (m : DataMem) : Prop :=
  ∃ f', f' ≤ x.f ∧ m ⊨ Out x R ra t t.regs.rsp.toBitVec f'

def cuts (x : EArgs NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_shape" | .out => "nat_shape__out"
  pre
    | .entry => fun s => s = t
    | .out => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        resB (shapeM x.x.st x.x.V x.a.n x.a.kd x.a.t x.a.lp) s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (shapeC.pre x t.noMem ∗ R))
    | .out => fun _ => OutP x.x R ra t
  meas
    | .entry => fun _ => 1
    | .out => fun _ => 0

/-- What the entry knows. -/
structure Ent (x : EArgs NSArgs) (t : MachineData) : Prop where
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  regs : sigShape.regs x.x x.a t
  rep : ERep x.x
  room : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  acc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.x
  area : StackArea x.x.lo t.regs.rsp.toBitVec

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : EArgs NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent x t) :
    (cuts x R ra t).Region (shapeC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hdi, ⟨v, hnv⟩, hsi, hkd, hdx, ht32, hcx, hlp⟩, hrep, hroom, ⟨hsacc, heacc, hhacc⟩, harea⟩ := hx
  have harea32 : StackArea x.x.lo (s.regs.rsp.toBitVec - 24#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea.below hroom
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8) := harea32.guard (by have := harea32.1; lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hroom
  simp only [shapeC, eC, ECells, MachineData.noMem]
  rw [stack_split hroom, show (BitVec.ofNat 64 32 : BitVec 64) = 32#64 from rfl, frame32]
  xrun hk
  xcallHe hef with (⟨x.x.st, x.x.V, x.x.img, x.x.e, x.a.n, 0, x.x.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨⟨hrep.img, hrep.env, ⟨v, hnv⟩, hdi⟩, hrep.fuel⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsacc, heacc⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC, afterCall, MachineData.noMem] at hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
    obtain ⟨hres, hdi1, h91, h101, h111⟩ := hres1
    cases hfv : EnvV.findV x.x.st x.x.V x.a.n with
    | none =>
      rw [hfv] at hres
      obtain ⟨hax, hdx1⟩ := hres
      xrun hk
      all_goals xcut .out
      all_goals first
        | exact ⟨f', hf', hm⟩
        | decide
        | exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [shapeM_none hfv]; rfl⟩
    | some c =>
      rw [hfv] at hres
      obtain ⟨a, ws, lim, o, Rest, hcells, hdx1, hax, hc, hlim, hpos, hgeo, -, hwE⟩ :=
        crecAt_area (S := s.regs.r14.toBitVec) hrep.env heacc hres
      rw [hcells]
      have ho6 := hc.1
      have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat (hax.symm.trans h0)
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; lia
      obtain ⟨e0, e2, e1⟩ := off3 hax hgeo (Nat.le_trans ho6 hlim)
      obtain ⟨fk, ft, fc, fl⟩ := crec_fields hc
      have hk4 := off_count (w := ws.getD (o + 1) 0#64) hdx1
      have hlw : 1 ≤ listWords c.cv.lps.length := by unfold listWords; lia
      have e2' : (s1.regs.rax.toBitVec + 16#64 - a).toNat = 8 * (o + 2) := by lia
      have e1' : (s1.regs.rax.toBitVec + 12#64 - a).toNat = 8 * (o + 1) + 4 := by lia
      have ra0 : RdOK s1.regs.rax.toBitVec 1 := by
        rw [X86WP.eq_add_of_toNat e0]; exact X86WP.RdOK.of_wr (hwE.sub _ 1 (by lia))
      have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
        rw [X86WP.eq_add_of_toNat e2]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by lia))
      have ra12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
        rw [X86WP.eq_add_of_toNat e1]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by lia))
      have ra4 : RdOK (s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
          (ws.getD (o + 1) 0#64 >>> (8 * 4))) <<< 3) 4 := by
        rw [X86WP.eq_add_of_toNat hk4]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by lia))
      refine wpS_rd (rd_lo (i := o) (w := .W8) (by xent) e0 (by lia)) (fun rd0 => ?_)
      refine wpS_rd (rd_lo (i := o + 2) (w := .W32) (by xent) e2' (by lia)) (fun rd16 => ?_)
      refine wpS_rd (rd_hi (i := o + 1) (by xent) e1' (by lia)) (fun rd12 => ?_)
      refine wpS_rd (rd_lo (w := .W32) (by xent) hk4 (by lia)) (fun rd4 => ?_)
      have hK0 := iff_zero hsi hkd
      have hLP := iff_zero hcx (by lia : x.a.lp < 2 ^ 32)
      have hKD := iff_kind hsi hkd fk
      have hTY := iff_type hdx ht32 ft
      have hCT := iff_count fc
      xnorm_at rd0
      xnorm_at rd16
      xnorm_at rd12
      xnorm_at rd4
      have E := fun (_ : Unit) => (⟨hK0, hLP, hKD, hTY, hCT⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hK0 hLP hKD hTY hCT fk ft fc fl hk4 e0 e1 e2 e1' e2' hwE hlw hc hgeo hlim ho6 hax hdx1
      generalize ws.getD (o + 1) 0#64 >>> (8 * 4) = v12 at *
      xrun hk
      all_goals obtain ⟨hK0, hLP, hKD, hTY, hCT⟩ := E ()
      all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
      all_goals xcut .out
      all_goals first
        | exact ⟨f', hf', by unfold Out; rw [hcells]; exact hm⟩
        | decide
        | (refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
           rw [shapeM_some hfv]
           simp only [beq_eq_false_iff_ne, ne_eq, hK0, hLP, hKD, hTY, hCT] at *
           first
             | (rw [nb_ty ‹_›]; rfl)
             | (rw [nb_kd ‹_› ‹_›]; rfl)
             | (rw [nb_lp ‹_› ‹_›]; rfl)
             | (rw [nb_true (.inl ‹_›) ‹_› (.inl ‹_›)]; rfl)
             | (rw [nb_true (.inl ‹_›) ‹_› (.inr ‹_›)]; rfl)
             | (rw [nb_true (.inr ‹_›) ‹_› (.inl ‹_›)]; rfl)
             | (rw [nb_true (.inr ‹_›) ‹_› (.inr ‹_›)]; rfl))

omit [XHost] in
theorem out_at {x : EX} {R : SepProp} {ra : Int64} {t : MachineData} {r q : BitVec 64} {f' : Nat}
    (h : q = r - 24#64) : Out x R ra t r f' = (memRegion (q - 8#64) 8 ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
        FuelCell t.regs.r14.toBitVec f') ∗
      (q ↦₆₄ t.regs.r13.toBitVec) ∗ ((q + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((q + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((q + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs) ∗
            memRegion x.lo ((q - 8#64).toNat - x.lo.toNat)) ∗ R)) := by
  subst h
  unfold Out
  rw [show r - 24#64 - 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 24#64 + 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 24#64 + 16#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 24#64 + 24#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt code k) (x : EArgs NSArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hx : Ent x t) : (cuts x R ra t).Region (shapeC.Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hrsp, hdf, hbp, h14, h15, hres⟩ := hpre
  obtain ⟨hal, -, -, hrep, hroom, -, harea⟩ := hx
  obtain ⟨hsr, -⟩ := harea.guard (slack := 32) hroom
  have r0 : RdOK s.regs.rsp.toBitVec 8 := rd_off (off := 8) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 :=
    rd_off (off := 16) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 :=
    rd_off (off := 24) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 :=
    rd_off (off := 32) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  clear hmem
  intro mm hmm
  obtain ⟨f', hf', hmm⟩ := hmm
  rw [out_at hrsp] at hmm
  revert mm
  show wpS _ _ _ _ (SepProp.Satisfies _)
  xrun hk
  xend
  refine ret_eC (f' := f') (by lia) (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
    ⟨rfl, hbp, rfl, rfl, h14, h15⟩ ⟨rfl, rfl, rfl, rfl⟩ hf' hres ?_
  have hm' : m ⊨ Out x.x R ra t t.regs.rsp.toBitVec f' := by rw [out_at hrsp]; exact hm
  have h32 := stack_split (lo := x.x.lo) (r := t.regs.rsp.toBitVec) (n := 32) hroom
  have h8 := area8 (lo := x.x.lo) (r := t.regs.rsp.toBitVec) (by lia)
  have hM : ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x.x f' ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) = Body x.x R ra t f' := by
    unfold Body; rw [h8]; ac_rfl
  rw [← hM, h32, show (BitVec.ofNat 64 32 : BitVec 64) = 32#64 from rfl, frame32]
  unfold Out at hm'
  unfold ECells
  have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm'
  xsep hm2

end Shape

/-- **`nat_shape` meets its contract as a test**, given `env_find`'s. -/
theorem nat_shape_test {k : Nat} (hk : XInfixAt code k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    shapeC.Meets 0 (Kraken.Labels.label! "nat_shape") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hx : Shape.Ent x t := ⟨hal, hdf, hargs.1, hargs.2.1, hargs.2.2, hacc.1, hacc.2⟩
  have hr : ∀ i, (Shape.cuts x R ra t).Region (shapeC.Outcome 0 x R ra t) i := by
    intro i
    cases i with
    | entry => exact Shape.r_entry hk hef x R ra t hx
    | out => exact Shape.r_out hk x R ra t hx
  exact (Shape.cuts x R ra t).runs_label hr .entry rfl rfl hmem

end ConLecheX86.F2.Prove.Env.Tests
