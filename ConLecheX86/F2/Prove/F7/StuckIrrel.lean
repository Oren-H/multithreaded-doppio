import ConLecheX86.F2.Prove.F7.StuckPair
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep nw)

namespace ConLecheX86.F2.Prove.F7.StuckIrrel
open_if_ns ConLecheX86.Prove

def c_entry : Program := ⸨prog|
stuck_irrel:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  movl %edi, %ebx
  movl %esi, %ebp
  movq %rdx, %r12
  movl %edi, %eax
  xorl %edx, %edx⸩

def c_side : Program := ⸨prog|
stuck_irrel__side:
  xorl %ecx, %ecx⸩

def c_arg : Program := ⸨prog|
stuck_irrel__arg:
  cmpb $5, (%r15,%rax,4)
  jne stuck_irrel__head
  movl 4(%r15,%rax,4), %eax
  addq $1, %rcx
  jmp stuck_irrel__arg⸩

def c_head : Program := ⸨prog|
stuck_irrel__head:
  cmpb $4, (%r15,%rax,4)
  jne stuck_irrel__ask
  movl 8(%r15,%rax,4), %r8d
  movl 16(%r15,%r8,4), %r8d
  testl %r8d, %r8d
  je stuck_irrel__ask
  movq 1248(%r14), %r9
  leaq (%r9,%r8,8), %r8
  cmpb $5, (%r8)
  jne stuck_irrel__ask
  movl 24(%r8), %r10d
  movl 28(%r8), %r11d
  addq %r11, %r10
  cmpq %r10, %rcx
  jne stuck_irrel__ask
  movl 12(%r15,%rax,4), %r10d
  movl 12(%r8), %r11d
  movl (%r9,%r11,8), %r11d
  cmpq %r11, 8(%r15,%r10,4)
  jne stuck_irrel__ask
  movl 20(%r8), %r10d
  movl 16(%r15,%r10,4), %r10d
  testl %r10d, %r10d
  je stuck_irrel__ask
  movl (%r9,%r10,8), %r10d
  andl $196863, %r10d
  cmpl $131076, %r10d
  jne stuck_irrel__ask
  movl %ebp, %eax
  addl $1, %edx
  cmpl $1, %edx
  je stuck_irrel__side
  xorl %eax, %eax
  jmp stuck_irrel__ret⸩

def c_ask : Program := ⸨prog|
stuck_irrel__ask:
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq rec_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebp, %edi
  movl %ebx, %esi
  movq %r12, %rdx
  callq rec_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq struct_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebp, %edi
  movl %ebx, %esi
  movq %r12, %rdx
  callq struct_eta_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq struct_unit_cert
  testl %eax, %eax
  jne stuck_irrel__true
  movl %ebx, %edi
  movl %ebp, %esi
  movq %r12, %rdx
  callq proof_irrel
  jmp stuck_irrel__ret⸩

def c_true : Program := ⸨prog|
stuck_irrel__true:
  movl $1, %eax⸩

def c_ret : Program := ⸨prog|
stuck_irrel__ret:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The text of `stuck_irrel`. -/
def code : Program := c_entry ++ c_side ++ c_arg ++ c_head ++ c_ask ++ c_true ++ c_ret

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `proof_irrel`'s model in the arm order. -/
noncomputable abbrev proofIrrelA : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool :=
  fun e k fe d a b => ConLecheX86.Model.proofIrrelHF2 fe e k d a b

/-- The view with the environment. -/
abbrev VE (W : KView) : KView := ConLecheX86.F2.Prove.F7.KView.withEnv W

/-- Side `i`. -/
def side (x : HHD) (i : Nat) : Handle := if i = 0 then x.a else x.b

/-- What stays from the call to the end: the arguments, the access facts, the stack's room. -/
structure Top (n : Nat) (x : KArgs (VE W) HHD) (t : MachineData) : Prop where
  args : (armC (VE W) K M3c.stuckIrrelHF2 n).args x t
  acc : (armC (VE W) K M3c.stuckIrrelHF2 n).acc x t
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  room : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The registers behind the three pushes. -/
structure Fr (x : KArgs (VE W) HHD) (t s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx.toBitVec.toNat = x.a.a
  rbp : s.regs.rbp.toBitVec.toNat = x.a.b
  r12 : s.regs.r12.toBitVec.toNat = x.a.d
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s

/-- The memory behind the three pushes (`r` = the stack pointer there). -/
def SMem (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  KCells (VE W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
    memRegion x.lo (r.toNat - x.lo.toNat) ∗ (r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ R

/-- The arena's units in that memory. -/
theorem smem_units (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) :
    ∃ F, SMem W x R ra t r ⊢ (X86WP.Heap.pointsToWords32 x.B x.x.img.us) ∗ F := by
  simp only [SMem, KCells, StoreCells2]
  apply Exists.intro
  xent

/-- The environment's words and the word that names them. -/
theorem smem_env (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) :
    ∃ ev : EnvImg, ev = x.x.env ∧ (∃ F, SMem W x R ra t r ⊢ (ev.eb ↦₆₄* ev.ews) ∗ F) ∧ ∃ F, SMem W x R ra t r ⊢ ((x.S + 1248#64) ↦₆₄ ev.eb) ∗ F := by
  refine ⟨x.x.env, rfl, ?_⟩
  have hE : (VE W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env := rfl
  simp only [SMem, KCells, hE, EnvCells]
  constructor <;> apply Exists.intro <;> xent

/-- On side `i`'s spine, at `e` behind `n` arguments. -/
structure On (x : KArgs (VE W) HHD) (i e n : Nat) (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec.toNat = e
  rcx : s.regs.rcx.toBitVec.toNat = n
  rdx : s.regs.rdx.toBitVec.toNat = i
  le : i ≤ 1
  live : LiveE x.σ.store e
  num : Red.numArgsS x.σ.store (side x.a i) 0 = Red.numArgsS x.σ.store e n
  fn : Red.appFnS x.σ.store (side x.a i) = Red.appFnS x.σ.store e
  small : n + e < 2 ^ 32
  first : i = 1 → M3c.plainCtorH x.fe x.a.a x.σ = .ok (true, x.σ)

inductive Cut
  | entry
  | arg (i e n : Nat)
  | head (i h k : Nat)
  | ask

def cuts (n : Nat) (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "stuck_irrel" | .arg _ _ _ => "stuck_irrel__arg" | .head _ _ _ => "stuck_irrel__head" | .ask => "stuck_irrel__ask"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armC (VE W) K M3c.stuckIrrelHF2 n).args x s ∧
        (armC (VE W) K M3c.stuckIrrelHF2 n).acc x s ∧ (armC (VE W) K M3c.stuckIrrelHF2 n).args x t ∧ (armC (VE W) K M3c.stuckIrrelHF2 n).acc x t
    | .arg i e m => fun s => Top W K n x t ∧ Fr W x t s ∧ On W x i e m s
    | .head i h k => fun s => Top W K n x t ∧ Fr W x t s ∧ On W x i h k s ∧ ∀ f a, x.σ.store.viewE? h ≠ some (.app f a)
    | .ask => fun s => Top W K n x t ∧ Fr W x t s ∧ M3c.plainPairH x.fe x.a.a x.a.b x.σ = .ok (false, x.σ)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (VE W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .arg _ _ _ => fun s => Satisfies (SMem W x R ra t s.regs.rsp.toBitVec)
    | .head _ _ _ => fun s => Satisfies (SMem W x R ra t s.regs.rsp.toBitVec)
    | .ask => fun s => Satisfies (SMem W x R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 40
    | .arg i e _ => fun _ => (1 - i) * 2 ^ 34 + 2 * e + 3
    | .head i h _ => fun _ => (1 - i) * 2 ^ 34 + 2 * h + 2
    | .ask => fun _ => 0

/-- The model's tail after each step (`stuckIrrelH`'s `else` branches). -/
noncomputable def tl5 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool :=
  ConLecheX86.Model.proofIrrelHF2 fe e k d a b
noncomputable def tl4 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structUnitCertHF2 e k fe d a b then pure true else tl5 e k fe d a b
noncomputable def tl3 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structEtaCertHF2 e k fe d b a then pure true else tl4 e k fe d a b
noncomputable def tl2 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.structEtaCertHF2 e k fe d a b then pure true else tl3 e k fe d a b
noncomputable def tl1 (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) : RM Bool := do
  if ← M3c.recEtaCertHF2 e k fe d b a then pure true else tl2 e k fe d a b

omit [XHost] in
theorem stuck_no (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) (σ : RState) (h : M3c.plainPairH fe a b σ = .ok (true, σ)) :
    M3c.stuckIrrelHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold M3c.stuckIrrelHF2
  rw [RM.bind_ok h]; rfl

omit [XHost] in
theorem stuck_eq (e : Bool) (k : KnotH) (fe : EnvV) (d : Nat) (a b : Handle) (σ : RState) (h : M3c.plainPairH fe a b σ = .ok (false, σ)) :
    M3c.stuckIrrelHF2 e k fe d a b σ = (do if ← M3c.recEtaCertHF2 e k fe d a b then pure true else tl1 e k fe d a b) σ := by
  unfold M3c.stuckIrrelHF2
  rw [RM.bind_ok h]; rfl

/-- **The return** of `stuck_irrel` (the frame of three pushed words given back to the stack area). -/
theorem si_ret {n : Nat} {x : KArgs (VE W) HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg (VE W)) (φ' : Nat)
    (hr : r = t.regs.rsp.toBitVec - 24#64) (h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : M3c.stuckIrrelHF2 x.e (K x.fe n x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep (VE W) x.fe x' σ') (hgeo : KGeom (VE W) x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells (VE W) x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo (r.toNat - x.lo.toNat) ∗ (r ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ R) :
    (armC (VE W) K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  subst hr
  have e8 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  rw [e8, e16, e24] at hm
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (VE W) v σ' x' φ' (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-- **The entry**: the guard, the three pushes, side 0 from its top. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((armC (VE W) K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩, ⟨hacc, -, harea⟩, hargsT, haccT⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  rw [← h14]
  xrun hk stops ["stuck_irrel__arg"]
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (VE W) Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    rw [memRegion_split_below (n := 24) h24]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xrun hk stops ["stuck_irrel__arg"]
    xcut (.arg 0 x.a.a 0)
    · refine ⟨⟨hargsT, haccT, by rw [← hsp]; exact hal, by rw [← hsp]; exact hge⟩,
        ⟨by rw [← hsp], zx32 hdi ha32, zx32 hsi hb32, hdx, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by first | rfl | exact hdf, hkept⟩,
        ⟨zx32 hdi ha32, rfl, rfl, by decide, hla, rfl, rfl, by simpa using ha32, fun h => absurd h (by decide)⟩⟩
    · simp only [SMem]
      rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, h14] at hm
      have e8 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e16 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e24 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
      rw [e8, e16, e24, hr24]
      xsep hm
    · exact (fun A (h : A < 2 ^ 32) => (by lia : (1 - 0) * 2 ^ 34 + 2 * A + 3 < 2 ^ 40)) x.a.a ha32

/-- **One step down a spine**, or its head. -/
theorem r_arg {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (i e q : Nat) :
    (cuts W K n x R ra t).Region ((armC (VE W) K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t) (.arg i e q) := by
  xenter hk
  obtain ⟨hT, hF, hO⟩ := hpre
  obtain ⟨-, h15, -, hrep, -, -, -, -⟩ := hT.args
  obtain ⟨hacc, -, -⟩ := hT.acc
  have hB : s.regs.r15.toBitVec = x.B := by rw [hF.r15]; exact h15
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (x.σ.store.viewE? e).isSome = true from hO.live)
  obtain ⟨-, hfl, -, hlen, he32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv
  have hlen' : e + 3 ≤ x.x.img.us.length := hlen
  have hBr : RdOK x.B (4 * x.x.img.us.length) := hacc.1.2.1
  have hra := hO.rax
  obtain ⟨F, hP⟩ := smem_units W x R ra t s.regs.rsp.toBitVec
  have l0 := unit_rd (w := .W8) (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (idx := s.regs.rax.toBitVec) hP 0 (by rw [hB]; exact (BitVec.add_zero _).symm) (j := e) (by lia) (by lia) (by decide)
  have r0 := unit_ok hBr (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (idx := s.regs.rax.toBitVec) 0 1 (by rw [hB]; exact (BitVec.add_zero _).symm) (j := e) (by lia) (by lia)
  have htag : (x.x.img.us.getD e 0#32).setWidth 8 = BitVec.ofNat 8 (tagOf (.e v)) := tag8 hrep.1.arena hv
  change MemRd _ _ .W8 (BitVec.setWidth 8 (x.x.img.us.getD e 0#32)) at l0
  rw [htag] at l0
  have hO1 := hO.le
  by_cases happ : ∃ f a, v = .app f a
  · obtain ⟨f, a, rfl⟩ := happ
    obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hrep.1.wf hv
    have l1 := unit_rd (w := .W32) (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 4#64) (idx := s.regs.rax.toBitVec) hP 1 (by rw [hB]) (j := e + 1) (by lia) (by lia) (by decide)
    have r1 := unit_ok hBr (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 4#64) (idx := s.regs.rax.toBitVec) 1 4 (by rw [hB]) (j := e + 1) (by lia) (by lia)
    change MemRd _ _ .W32 (BitVec.setWidth 32 (x.x.img.us.getD (e + 1) 0#32)) at l1
    rw [BitVec.setWidth_eq, show x.x.img.us.getD (e + 1) 0#32 = BitVec.ofNat 32 f from hfl.1] at l1
    have hf32 : f < 2 ^ 32 := Nat.lt_trans hf he32
    change MemRd _ _ .W8 5#8 at l0
    xrun hk stops ["stuck_irrel__arg", "stuck_irrel__head"]
    xcut (.arg i f (q + 1))
    · refine ⟨hT, ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩, ⟨?_, ?_, hO.rdx, hO.le, hlf, ?_, ?_, ?_, hO.first⟩⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      · show (s.regs.rcx.toBitVec + 1#64).toNat = q + 1
        have := hO.small
        rw [BitVec.toNat_add, hO.rcx, BitVec.toNat_ofNat]; lia
      · rw [hO.num]; exact ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf _
      · rw [hO.fn]; exact ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf
      · have := hO.small; have hf' : f < e := hf; lia
    · exact hm
    · have hf' : f < e := hf
      show (1 - i) * 2 ^ 34 + 2 * f + 3 < (1 - i) * 2 ^ 34 + 2 * e + 3; lia
  · have ht5 : (BitVec.ofNat 8 (tagOf (.e v)) == 5#8) = false := by
      cases v with
      | app f a => exact absurd ⟨f, a, rfl⟩ happ
      | _ => rfl
    obtain ⟨t8, ht8⟩ : ∃ t8, t8 = BitVec.ofNat 8 (tagOf (.e v)) := ⟨_, rfl⟩
    rw [← ht8] at l0 ht5
    xrun hk stops ["stuck_irrel__arg", "stuck_irrel__head"]
    xcut (.head i e q)
    · exact ⟨hT, ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩,
        ⟨hO.rax, hO.rcx, hO.rdx, hO.le, hO.live, hO.num, hO.fn, hO.small, hO.first⟩, fun f a h => happ ⟨f, a, Option.some.inj (hv.symm.trans h)⟩⟩
    · exact hm
    · show (1 - i) * 2 ^ 34 + 2 * e + 2 < (1 - i) * 2 ^ 34 + 2 * e + 3; lia

omit [XHost] in
theorem meas_side {A h : Nat} (h' : A < 2 ^ 32) : (1 - 1) * 2 ^ 34 + 2 * A + 3 < (1 - 0) * 2 ^ 34 + 2 * h + 2 := by lia

set_option maxHeartbeats 4000000 in
/-- **The spine's head**: a full constructor of a plain family (the other side, or the end), or the six questions. -/
theorem r_head {k0 : Nat} (hk : XInfixAt code k0) (n : Nat) (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (i h k : Nat) :
    (cuts W K n x R ra t).Region ((armC (VE W) K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t) (.head i h k) := by
  xenter hk
  obtain ⟨hT, hF, hO, hna⟩ := hpre
  obtain ⟨h14, h15, ⟨-, -, -, hla, hlb⟩, hrep, -, -, hlim, -⟩ := hT.args
  obtain ⟨hacc, -, harea⟩ := hT.acc
  have hB : s.regs.r15.toBitVec = x.B := by rw [hF.r15]; exact h15
  have hS : s.regs.r14.toBitVec = x.S := by rw [hF.r14]; exact h14
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (x.σ.store.viewE? h).isSome = true from hO.live)
  have hnapp : ∀ f a, v ≠ .app f a := fun f a e => hna f a (by rw [hv, e])
  have hok := hrep.1
  have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.rep
  have hEA : EnvAcc x.x.env := hacc.2.2.1
  have hrun := plainCtor_run (fe := x.fe) (σ := x.σ) (hO.fn.trans (ConLecheX86.F2.Prove.F5.Spine.appFnS_other hv hnapp))
    (hO.num.trans (ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hv hnapp k)) hv (fun c us e => by
      subst e
      obtain ⟨-, -, hl⟩ := Spine.const_kids2 hok.wf hv
      exact ls_of_dec hl)
  have hO1 := hO.le
  have hno : plainOf x.fe x.σ.store h k = false → M3c.plainPairH x.fe x.a.a x.a.b x.σ = .ok (false, x.σ) := by
    intro e
    rw [e] at hrun
    rcases Nat.lt_or_ge i 1 with hi | hi
    · obtain rfl : i = 0 := by lia
      exact pair_first hrun
    · obtain rfl : i = 1 := by lia
      exact pair_second (hO.first rfl) hrun
  have hask : ∀ s' : MachineData, Fr W x t s' → plainOf x.fe x.σ.store h k = false → Top W K n x t ∧ Fr W x t s' ∧ M3c.plainPairH x.fe x.a.a x.a.b x.σ = .ok (false, x.σ) :=
    fun s' h1 h2 => ⟨hT, h1, hno h2⟩
  obtain ⟨-, hfl, -, hlen, he32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hlen' : h + 3 ≤ x.x.img.us.length := hlen
  have hBr : RdOK x.B (4 * x.x.img.us.length) := hacc.1.2.1
  have hra := hO.rax
  obtain ⟨F, hP⟩ := smem_units W x R ra t s.regs.rsp.toBitVec
  have l0 := unit_rd (w := .W8) (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (idx := s.regs.rax.toBitVec) hP 0 (by rw [hB]; exact (BitVec.add_zero _).symm) (j := h) (by lia) (by lia) (by decide)
  have r0 := unit_ok hBr (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) (idx := s.regs.rax.toBitVec) 0 1 (by rw [hB]; exact (BitVec.add_zero _).symm) (j := h) (by lia) (by lia)
  change MemRd _ _ .W8 (BitVec.setWidth 8 (x.x.img.us.getD h 0#32)) at l0
  rw [tag8 hok.arena hv] at l0
  by_cases hc : ∃ c us, v = .const c us
  rotate_left
  · have ht4 : (BitVec.ofNat 8 (tagOf (.e v)) == 4#8) = false := by
      cases v with
      | const c us => exact absurd ⟨c, us, rfl⟩ hc
      | _ => rfl
    obtain ⟨t8, ht8⟩ : ∃ t8, t8 = BitVec.ofNat 8 (tagOf (.e v)) := ⟨_, rfl⟩
    rw [← ht8] at l0 ht4
    xrun hk stops ["stuck_irrel__side", "stuck_irrel__arg", "stuck_irrel__ask"]
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      unfold plainOf; rw [hv]
      cases v with
      | const c us => exact absurd ⟨c, us, rfl⟩ hc
      | _ => rfl
    · exact hm
    · show 0 < _; lia
  obtain ⟨c, us, rfl⟩ := hc
  change MemRd _ _ .W8 4#8 at l0
  obtain ⟨hch, hush, hdl⟩ := Spine.const_kids2 hok.wf hv
  have hc32 : c < 2 ^ 32 := Nat.lt_trans hch he32
  have hus32 : us < 2 ^ 32 := Nat.lt_trans hush he32
  obtain ⟨-, hfl2, -, hlen2, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have hu4 : 4 ≤ (Node.e (NodeE.const c us)).units := by simp [Node.units, Node.small, Node.words]
  have hlen4 : h + 4 ≤ x.x.img.us.length := Nat.le_trans (Nat.add_le_add_left hu4 h) hlen2
  obtain ⟨u2, u3⟩ := ConLecheX86.Prove.Store.u64At_pack (us := x.x.img.us) (j := h + 2) hfl2 hc32 hus32
  obtain ⟨L, hL⟩ := ls_of_dec hdl
  obtain ⟨vn, hcn⟩ := StructEtaCert.const_name hok.wf hv
  have hcl : c + 5 < x.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hok hcn
  obtain ⟨c32, hc3⟩ : ∃ c32, c32 = BitVec.ofNat 32 c := ⟨_, rfl⟩
  have hcv : (BitVec.setWidth 64 c32).toNat = c := by rw [hc3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have l2 := unit_rd (w := .W32) (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64) (idx := s.regs.rax.toBitVec) hP 2 (by rw [hB]) (j := h + 2) (by lia) (by lia) (by decide)
  have r2 := unit_ok hBr (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 8#64) (idx := s.regs.rax.toBitVec) 2 4 (by rw [hB]) (j := h + 2) (by lia) (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (x.x.img.us.getD (h + 2) 0#32)) at l2
  rw [BitVec.setWidth_eq, show x.x.img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 c from u2, ← hc3] at l2
  have l3 := unit_rd (w := .W32) (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 c32 * 4#64 + 16#64) (idx := BitVec.setWidth 64 c32) hP 4 (by rw [hB]) (j := c + 4) (by lia) (by lia) (by decide)
  have r3 := unit_ok hBr (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 c32 * 4#64 + 16#64) (idx := BitVec.setWidth 64 c32) 4 4 (by rw [hB]) (j := c + 4) (by lia) (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (x.x.img.us.getD (c + 4) 0#32)) at l3
  rw [BitVec.setWidth_eq] at l3
  have hnw : nw x.x.img.us c = (x.x.img.us.getD (c + 4) 0#32).toNat := ConLecheX86.F2.Prove.Env.nw_toNat _ _
  obtain ⟨k32, hk3⟩ : ∃ k32, k32 = x.x.img.us.getD (c + 4) 0#32 := ⟨_, rfl⟩
  rw [← hk3] at l3 hnw
  by_cases hk0 : k32 = 0#32
  · have hnone := link_none hER hcn (by rw [hnw, hk0]; rfl)
    rw [hk0] at l3
    xrun hk stops ["stuck_irrel__side", "stuck_irrel__arg", "stuck_irrel__ask"]
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      unfold plainOf; rw [hv]; simp only [hnone]
    · exact hm
    · show 0 < _; lia
  have hkne : (k32 == 0#32) = false := by simpa using hk0
  obtain ⟨C, hCb, hCf, hCr⟩ := link_some hER hcn (by rw [hnw]; intro e; exact hk0 (BitVec.eq_of_toNat_eq e))
  rw [hnw] at hCr
  xstep 7
  case ht => exact absurd (by assumption) hk0
  obtain ⟨ev, hev, ⟨Fw, hW⟩, ⟨Fe, hEb⟩⟩ := smem_env W x R ra t s.regs.rsp.toBitVec
  rw [← hev] at hER hEA hCr
  have hN : 8 * ev.ews.length ≤ 2 ^ 64 := by have := hER.eb_geom.2; lia
  have hWr : WrOK ev.eb (8 * ev.ews.length) := hEA.1
  have het : ev.et ≤ ev.ews.length := hER.et_le
  have ho6 : k32.toNat + 6 ≤ ev.et := hCr.1
  have hkv : (BitVec.setWidth 64 k32).toNat = k32.toNat := by rw [BitVec.toNat_setWidth]; have := k32.isLt; lia
  have l48 : MemRd (Satisfies (SMem W x R ra t s.regs.rsp.toBitVec)) (s.regs.r14.toBitVec + 1248#64) .W64 ev.eb := by rw [hS]; exact MemRd.of_pts64 hEb
  have r48 : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by rw [hS]; exact RdOK.of_wr (hacc.1.1.sub 1248 8 (by decide))
  xstep 1
  clear l48 r48
  have w0 := word_lo (w := .W8) (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64) (idx := BitVec.setWidth 64 k32) hW 0 (BitVec.add_zero _).symm (o := k32.toNat) (by lia) (by lia) hN
  have x0 := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64) (idx := BitVec.setWidth 64 k32) 0 1 (BitVec.add_zero _).symm (by lia)
  have w12 := word_hi (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 12#64) (idx := BitVec.setWidth 64 k32) hW 1 rfl (o := k32.toNat + 1) (by lia) (by lia) hN
  have x12 := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 12#64) (idx := BitVec.setWidth 64 k32) 12 4 rfl (by lia)
  have w20 := word_hi (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 20#64) (idx := BitVec.setWidth 64 k32) hW 2 rfl (o := k32.toNat + 2) (by lia) (by lia) hN
  have x20 := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 20#64) (idx := BitVec.setWidth 64 k32) 20 4 rfl (by lia)
  have w24 := word_lo (w := .W32) (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 24#64) (idx := BitVec.setWidth 64 k32) hW 3 rfl (o := k32.toNat + 3) (by lia) (by lia) hN
  have x24 := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 24#64) (idx := BitVec.setWidth 64 k32) 24 4 rfl (by lia)
  have w28 := word_hi (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 28#64) (idx := BitVec.setWidth 64 k32) hW 3 rfl (o := k32.toNat + 3) (by lia) (by lia) hN
  have x28 := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 k32 * 8#64 + 28#64) (idx := BitVec.setWidth 64 k32) 28 4 rfl (by lia)
  change MemRd _ _ .W8 (BitVec.setWidth 8 (ev.ews.getD k32.toNat 0#64)) at w0
  by_cases hk5 : BitVec.setWidth 8 (ev.ews.getD k32.toNat 0#64) = 5#8
  rotate_left
  · obtain ⟨kb, hkb⟩ : ∃ kb, kb = BitVec.setWidth 8 (ev.ews.getD k32.toNat 0#64) := ⟨_, rfl⟩
    have hk5' : (kb == 5#8) = false := by rw [hkb]; simpa using hk5
    rw [← hkb] at w0
    xrun hk stops ["stuck_irrel__side", "stuck_irrel__arg", "stuck_irrel__ask"]
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      unfold plainOf; rw [hv]; simp only [hCb]
      cases C with
      | ctorInfo cv np nf T =>
        exfalso; apply hk5
        apply BitVec.eq_of_toNat_eq
        rw [StructEtaCert.tag_byteW]; exact hCr.2.2.2.2.1
      | _ => rfl
    · exact hm
    · show 0 < _; lia
  obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hTf⟩ := StructEtaCert.ctor_of hCr hk5
  rw [hk5] at w0
  have hTn : IsNameN x.σ.store T := hrep.2.2.1.names c _ hCf
  obtain ⟨vT, hTn⟩ := hTn
  obtain ⟨p32, hp⟩ : ∃ p32, p32 = BitVec.setWidth 32 (ev.ews.getD (k32.toNat + 3) 0#64) := ⟨_, rfl⟩
  obtain ⟨f32, hf⟩ : ∃ f32, f32 = BitVec.setWidth 32 (ev.ews.getD (k32.toNat + 3) 0#64 >>> 32) := ⟨_, rfl⟩
  change MemRd _ _ .W32 (BitVec.setWidth 32 (ev.ews.getD (k32.toNat + 3) 0#64)) at w24
  rw [← hp] at w24
  rw [← hf] at w28
  have hsum : (BitVec.setWidth 64 f32 + BitVec.setWidth 64 p32).toNat = np + nf := by
    rw [hf, hp]; exact (StructEtaCert.sum_val (k := 32) rfl hnp hnf).trans (Nat.add_comm _ _)
  xstep 8
  · rename_i hne
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      have hk' : k ≠ np + nf := by
        intro e
        have e2 : s.regs.rcx.toBitVec = BitVec.setWidth 64 f32 + BitVec.setWidth 64 p32 := BitVec.eq_of_toNat_eq (by rw [hsum, hO.rcx]; exact e)
        rw [e2] at hne; simp at hne
      unfold plainOf; rw [hv]; simp only [hCb, hk', false_and, decide_false, Bool.false_and]
    · exact hm
    · show 0 < _; lia
  rename_i hke
  have hkk : k = np + nf := by have := congrArg BitVec.toNat hke; rw [hsum, hO.rcx] at this; exact this
  clear w24 w28 x24 x28
  obtain ⟨hus1, hus2, hus3⟩ := ls_units hok hL
  obtain ⟨u32, hu3⟩ : ∃ u32, u32 = BitVec.ofNat 32 us := ⟨_, rfl⟩
  have huv : (BitVec.setWidth 64 u32).toNat = us := by rw [hu3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have l12 := unit_rd (w := .W32) (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 12#64) (idx := s.regs.rax.toBitVec) hP 3 (by rw [hB]) (j := h + 3) (by lia) (by lia) (by decide)
  have r12 := unit_ok hBr (ea := s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 12#64) (idx := s.regs.rax.toBitVec) 3 4 (by rw [hB]) (j := h + 3) (by lia) (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (x.x.img.us.getD (h + 3) 0#32)) at l12
  rw [BitVec.setWidth_eq, show x.x.img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 us from u3, ← hu3] at l12
  have l8 := pair_rd (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 u32 * 4#64 + 8#64) (idx := BitVec.setWidth 64 u32) hP 2 (by rw [hB]) (j := us + 2) (by lia) (by lia)
  have r8 := unit_ok hBr (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 u32 * 4#64 + 8#64) (idx := BitVec.setWidth 64 u32) 2 8 (by rw [hB]) (j := us + 2) (by lia) (by lia)
  rw [hus1] at l8
  obtain ⟨hLb, hlcnt, -⟩ := hCr.2.2.1
  obtain ⟨p, hpv⟩ : ∃ p, p = fld (ev.ews.getD (k32.toNat + 1) 0#64) 32 32 := ⟨_, rfl⟩
  have hlb' : p + ConLecheX86.Prove.Env.listWords cv.lps.length ≤ ev.et := by rw [hpv]; exact hLb
  have hpl : p < ev.ews.length := by
    have : 1 ≤ ConLecheX86.Prove.Env.listWords cv.lps.length := by unfold ConLecheX86.Prove.Env.listWords; lia
    lia
  obtain ⟨q32, hq⟩ : ∃ q32, q32 = BitVec.setWidth 32 (ev.ews.getD (k32.toNat + 1) 0#64 >>> 32) := ⟨_, rfl⟩
  have hqv : (BitVec.setWidth 64 q32).toNat = p := by rw [hq]; exact StructEtaCert.hi_val (k := 32) rfl hpv.symm
  rw [← hq] at w12
  have wq := word_lo (w := .W32) (ea := ev.eb + BitVec.setWidth 64 q32 * 8#64) (idx := BitVec.setWidth 64 q32) hW 0 (BitVec.add_zero _).symm (o := p) (by lia) hpl hN
  have xq := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 q32 * 8#64) (idx := BitVec.setWidth 64 q32) 0 4 (BitVec.add_zero _).symm (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (ev.ews.getD p 0#64)) at wq
  have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ev.ews.getD p 0#64))).toNat = cv.lps.length := StructEtaCert.lo_val (by rw [hpv]; exact hlcnt)
  obtain ⟨n32, hn3⟩ : ∃ n32, n32 = BitVec.setWidth 32 (ev.ews.getD p 0#64) := ⟨_, rfl⟩
  rw [← hn3] at wq hcnt
  have hLl : (BitVec.ofNat 64 L.length).toNat = L.length := by rw [BitVec.toNat_ofNat]; lia
  have hlsl : x.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
  xstep 5
  · rename_i hne
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      have hk' : ¬ L.length = cv.lps.length := by
        intro e
        have e2 : BitVec.ofNat 64 L.length = BitVec.setWidth 64 n32 := BitVec.eq_of_toNat_eq (by rw [hLl, hcnt]; exact e)
        rw [e2] at hne; simp at hne
      unfold plainOf; rw [hv]; simp only [hCb, hlsl, Option.some.injEq, hk', and_false, decide_false, Bool.false_and]
    · exact hm
    · show 0 < _; lia
  rename_i hle
  have hll : L.length = cv.lps.length := by have := congrArg BitVec.toNat hle; rw [hLl, hcnt] at this; exact this
  clear l12 r12 l8 r8 wq xq w12 x12
  have hT32 : @LT.lt Nat _ T (2 ^ 32) := ConLecheX86.F2.Prove.Env.name_lt32_nat hok hTn
  have hTl : @LT.lt Nat _ (@HAdd.hAdd Nat Nat Nat _ T 5) x.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hok hTn
  obtain ⟨t32, ht3⟩ : ∃ t32, t32 = BitVec.setWidth 32 (ev.ews.getD (k32.toNat + 2) 0#64 >>> 32) := ⟨_, rfl⟩
  have htv : @Eq Nat (BitVec.setWidth 64 t32).toNat T := by rw [ht3]; exact StructEtaCert.hi_val (k := 32) rfl hTf
  rw [← ht3] at w20
  have l4 := unit_rd (w := .W32) (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 t32 * 4#64 + 16#64) (idx := BitVec.setWidth 64 t32) hP 4 (by rw [hB]) (j := T + 4) (by lia) (by lia) (by decide)
  have r4 := unit_ok hBr (ea := s.regs.r15.toBitVec + BitVec.setWidth 64 t32 * 4#64 + 16#64) (idx := BitVec.setWidth 64 t32) 4 4 (by rw [hB]) (j := T + 4) (by lia) (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (x.x.img.us.getD (T + 4) 0#32)) at l4
  rw [BitVec.setWidth_eq] at l4
  have hnwT : nw x.x.img.us T = (x.x.img.us.getD (T + 4) 0#32).toNat := ConLecheX86.F2.Prove.Env.nw_toNat _ _
  obtain ⟨j32, hj3⟩ : ∃ j32, j32 = x.x.img.us.getD (T + 4) 0#32 := ⟨_, rfl⟩
  rw [← hj3] at l4 hnwT
  have hval : plainOf x.fe x.σ.store h k = (match x.fe.base.findH x.σ.store T with | some (.indInfo _ caps) => caps.neverZero && !caps.eta | _ => false) := by
    unfold plainOf; rw [hv]
    simp only [hCb, hlsl, hkk, hll, and_self, decide_true, Bool.true_and]
    rfl
  xstep 4
  · rename_i hj0
    have hnone := link_none hER hTn (by rw [hnwT, hj0]; rfl)
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      rw [hval, hnone]
    · exact hm
    · show 0 < _; lia
  rename_i hj0
  obtain ⟨D, hDb, -, hDr⟩ := link_some hER hTn (by rw [hnwT]; intro e; rw [BitVec.eq_of_toNat_eq (y := 0#32) e] at hj0; simp at hj0)
  rw [hnwT] at hDr
  have hjv : (BitVec.setWidth 64 j32).toNat = j32.toNat := by rw [BitVec.toNat_setWidth]; have := j32.isLt; lia
  have hj6 : j32.toNat + 6 ≤ ev.et := hDr.1
  have wf := word_lo (w := .W32) (ea := ev.eb + BitVec.setWidth 64 j32 * 8#64) (idx := BitVec.setWidth 64 j32) hW 0 (BitVec.add_zero _).symm (o := j32.toNat) (by lia) (by lia) hN
  have xf := word_ok hWr (ea := ev.eb + BitVec.setWidth 64 j32 * 8#64) (idx := BitVec.setWidth 64 j32) 0 4 (BitVec.add_zero _).symm (by lia)
  change MemRd _ _ .W32 (BitVec.setWidth 32 (ev.ews.getD j32.toNat 0#64)) at wf
  have hfam := fam_word hDr
  obtain ⟨g32, hg3⟩ : ∃ g32, g32 = BitVec.setWidth 32 (ev.ews.getD j32.toNat 0#64) := ⟨_, rfl⟩
  rw [← hg3] at wf hfam
  xstep 4
  · rename_i hne
    xcut .ask
    · refine hask _ ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩ ?_
      rw [hval, hDb]
      cases D with
      | indInfo cw caps =>
        cases hq : caps.neverZero && !caps.eta with
        | false => exact hq
        | true =>
          rw [hfam.2 ⟨cw, caps, rfl, hq⟩] at hne; simp at hne
      | _ => rfl
    · exact hm
    · show 0 < _; lia
  rename_i hfe
  obtain ⟨cw, caps, rfl, hcaps⟩ := hfam.1 hfe
  have hyes : plainOf x.fe x.σ.store h k = true := by rw [hval, hDb]; exact hcaps
  rw [hyes] at hrun
  clear w0 w20 wf l0 l2 l3 l4 x0 x20 xf r0 r2 r3 r4
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hok.wf
  rcases Nat.lt_or_ge i 1 with hi | hi
  ·
    obtain rfl : i = 0 := by lia
    have hd0 : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hO.rdx
    have hne2 : BitVec.setWidth 32 s.regs.rdx.toBitVec + 1#32 = 1#32 := by rw [hd0]; decide
    xrun hk stops ["stuck_irrel__arg", "stuck_irrel__ret"]
    xcut (.arg 1 x.a.b 0)
    · refine ⟨hT, ⟨hF.sp, hF.rbx, hF.rbp, hF.r12, hF.r13, hF.r14, hF.r15, by first | rfl | exact hF.df, hF.kept⟩, ⟨zx32 hF.rbp hb32, rfl, ?_, by decide, hlb, rfl, rfl, by simpa using hb32, fun _ => hrun⟩⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec + 1#32)).toNat = 1
      rw [hd0]; rfl
    · exact hm
    · exact meas_side hb32
  ·
    obtain rfl : i = 1 := by lia
    have hd1 : s.regs.rdx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq hO.rdx
    have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have := hT.room; unfold cStackSlack at hlim; lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
    have hsp' : t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec := hF.sp.symm
    rw [hsp'] at hsr hsw
    simp only [SMem]
    xrun hk stops ["stuck_irrel__arg"]
    · rename_i h2 _
      rw [hd1] at h2
      exact absurd h2 (by decide)
    · xend
      exact si_ret W K false x.σ x.x x.φ hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept (stuck_no _ _ _ _ _ _ _ (pair_second (hO.first rfl) hrun)) rfl hrep
        (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) hm

set_option maxHeartbeats 4000000 in
/-- **The six questions.** -/
theorem r_ask {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hrec : (armC (VE W) K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC (VE W) K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC (VE W) K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC (VE W) K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel"))
    (x : KArgs (VE W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((armC (VE W) K M3c.stuckIrrelHF2 n).Outcome 0 x R ra t) .ask := by
  xenter hk
  obtain ⟨hT, hF, hpr⟩ := hpre
  obtain ⟨h14, h15, ⟨-, -, -, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := hT.args
  obtain ⟨hacc, -, harea⟩ := hT.acc
  have hB : s.regs.r15.toBitVec = x.B := by rw [hF.r15]; exact h15
  have hS : s.regs.r14.toBitVec = x.S := by rw [hF.r14]; exact h14
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hroom := hT.room
  have hal := hT.al
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
  have h32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
  have hr24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hF.sp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  have hsp' : t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec := hF.sp.symm
  rw [hsp'] at hsr hsw
  have hneed' : x.lo.toNat + sigHHDB.need + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    show x.lo.toNat + 0 + 8 ≤ _; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hF.sp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  simp only [SMem]
  xrun hk
  xcallK hrec with x (frame := F1)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  case h14 => exact hS
  case h15 => exact hB
  case hregs => exact ⟨zx32 hF.rbx ha32, zx32 hF.rbp hb32, hF.r12, hla, hlb⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => exact hneed'
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hF.df
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hG1 : KGeom (VE W) x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ x.φ := hφ1
    xrun hk
    rotate_left
    · rename_i hb
      have hv := resB_true hres1 hb
      subst hv
      xend
      exact si_ret W K true σ1 x1 φ1 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
        ((stuck_eq _ _ _ _ _ _ _ hpr).trans (RM.ite_true hm1)) rfl hrep1 hG1 hX1 hΦ1 hX1_pk hm
    rename_i hb
    have hv := resB_false hres1 hb
    subst hv
    have hM1 := (stuck_eq _ _ _ _ _ _ _ hpr).trans (RM.ite_false hm1)
    xcallK hrec with { x with x := x1, σ := σ1, φ := φ1, a := ⟨x.a.b, x.a.a, x.a.d⟩ } (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hregs => exact ⟨(zx32 hF.rbp hb32), (zx32 hF.rbx ha32), hF.r12, (hlb.ext hX1), (hla.ext hX1)⟩
    case hrep => exact hrep1
    case hn => exact (Nat.le_trans hΦ1 hφn)
    case htop => exact (Nat.le_trans hΦ1 hφt)
    case hlo => exact hlim
    case hneed => exact hneed'
    case hacc => exact (hacc.of_geom hG1)
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hF.df
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      have hG2 : KGeom (VE W) x.x x2 := hG1.trans hgeo2
      have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
      xrun hk
      rotate_left
      · rename_i hb
        have hv := resB_true hres2 hb
        subst hv
        xend
        exact si_ret W K true σ2 x2 φ2 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
          (hM1.trans (RM.ite_true hm2)) rfl hrep2 hG2 hX2 hΦ2 hX2_pk hm
      rename_i hb
      have hv := resB_false hres2 hb
      subst hv
      have hM2 := hM1.trans (RM.ite_false hm2)
      xcallK hse with { x with x := x2, σ := σ2, φ := φ2, a := x.a } (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact hS
      case h15 => exact hB
      case hregs => exact ⟨(zx32 hF.rbx ha32), (zx32 hF.rbp hb32), hF.r12, (hla.ext hX2), (hlb.ext hX2)⟩
      case hrep => exact hrep2
      case hn => exact (Nat.le_trans hΦ2 hφn)
      case htop => exact (Nat.le_trans hΦ2 hφt)
      case hlo => exact hlim
      case hneed => exact hneed'
      case hacc => exact (hacc.of_geom hG2)
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hF.df
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
          (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hG3 : KGeom (VE W) x.x x3 := hG2.trans hgeo3
        have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
        xrun hk
        rotate_left
        · rename_i hb
          have hv := resB_true hres3 hb
          subst hv
          xend
          exact si_ret W K true σ3 x3 φ3 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
            (hM2.trans (RM.ite_true hm3)) rfl hrep3 hG3 hX3 hΦ3 hX3_pk hm
        rename_i hb
        have hv := resB_false hres3 hb
        subst hv
        have hM3 := hM2.trans (RM.ite_false hm3)
        xcallK hse with { x with x := x3, σ := σ3, φ := φ3, a := ⟨x.a.b, x.a.a, x.a.d⟩ } (frame := F4)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          xent
        case h14 => exact hS
        case h15 => exact hB
        case hregs => exact ⟨(zx32 hF.rbp hb32), (zx32 hF.rbx ha32), hF.r12, (hlb.ext hX3), (hla.ext hX3)⟩
        case hrep => exact hrep3
        case hn => exact (Nat.le_trans hΦ3 hφn)
        case htop => exact (Nat.le_trans hΦ3 hφt)
        case hlo => exact hlim
        case hneed => exact hneed'
        case hacc => exact (hacc.of_geom hG3)
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hF.df
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        case hret =>
          intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          have hG4 : KGeom (VE W) x.x x4 := hG3.trans hgeo4
          have hX4 : x.σ.store.Ext σ4.store := hX3.trans hext4
          have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
          have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
          xrun hk
          rotate_left
          · rename_i hb
            have hv := resB_true hres4 hb
            subst hv
            xend
            exact si_ret W K true σ4 x4 φ4 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
              (hM3.trans (RM.ite_true hm4)) rfl hrep4 hG4 hX4 hΦ4 hX4_pk hm
          rename_i hb
          have hv := resB_false hres4 hb
          subst hv
          have hM4 := hM3.trans (RM.ite_false hm4)
          xcallK hsu with { x with x := x4, σ := σ4, φ := φ4, a := x.a } (frame := F5)
          case hmem =>
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
            xent
          case h14 => exact hS
          case h15 => exact hB
          case hregs => exact ⟨(zx32 hF.rbx ha32), (zx32 hF.rbp hb32), hF.r12, (hla.ext hX4), (hlb.ext hX4)⟩
          case hrep => exact hrep4
          case hn => exact (Nat.le_trans hΦ4 hφn)
          case htop => exact (Nat.le_trans hΦ4 hφt)
          case hlo => exact hlim
          case hneed => exact hneed'
          case hacc => exact (hacc.of_geom hG4)
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hF.df
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
              (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
          case hret =>
            intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
            have hG5 : KGeom (VE W) x.x x5 := hG4.trans hgeo5
            have hX5 : x.σ.store.Ext σ5.store := hX4.trans hext5
            have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)
            have hΦ5 : φ5 ≤ x.φ := Nat.le_trans hφ5 hΦ4
            xrun hk
            rotate_left
            · rename_i hb
              have hv := resB_true hres5 hb
              subst hv
              xend
              exact si_ret W K true σ5 x5 φ5 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
                (hM4.trans (RM.ite_true hm5)) rfl hrep5 hG5 hX5 hΦ5 hX5_pk hm
            rename_i hb
            have hv := resB_false hres5 hb
            subst hv
            have hM5 := hM4.trans (RM.ite_false hm5)
            xcallK hpi with { x with x := x5, σ := σ5, φ := φ5, a := x.a } (frame := F6)
            case hmem =>
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              xent
            case h14 => exact hS
            case h15 => exact hB
            case hregs => exact ⟨(zx32 hF.rbx ha32), (zx32 hF.rbp hb32), hF.r12, (hla.ext hX5), (hlb.ext hX5)⟩
            case hrep => exact hrep5
            case hn => exact (Nat.le_trans hΦ5 hφn)
            case htop => exact (Nat.le_trans hΦ5 hφt)
            case hlo => exact hlim
            case hneed => exact hneed'
            case hacc => exact (hacc.of_geom hG5)
            case hxacc => trivial
            case harea => exact harea'
            case hal => exact hal'
            case hdf => first | rfl | exact hF.df
            case hend =>
              intro ra' a' s' hg' hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (VE W) hg' hF.r14 hF.r15 hF.kept
                (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
            case hret =>
              intro s6 v6 σ6 x6 φ6 hm6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              have hG6 : KGeom (VE W) x.x x6 := hG5.trans hgeo6
              have hX6 : x.σ.store.Ext σ6.store := hX5.trans hext6
              have hX6_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX5 hext6 hX5_pk hext6_pk)
              have hΦ6 : φ6 ≤ x.φ := Nat.le_trans hφ6 hΦ5
              xrun hk
              xend
              exact si_ret W K v6 σ6 x6 φ6 hF.sp h24 rfl (by first | rfl | exact hF.df) ⟨rfl, rfl, rfl, hF.r13, hF.r14, hF.r15⟩ hF.kept
                (hM5.trans hm6) hres6 hrep6 hG6 hX6 hΦ6 hX6_pk hm

/-- **`stuck_irrel` meets its contract** on every host that holds its code, at every placement `k`, when the code at its four callees meets their contracts at the same rank. -/
theorem stuckIrrel_meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hrec : (armC (VE W) K M3c.recEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "rec_eta_cert"))
    (hse : (armC (VE W) K M3c.structEtaCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_eta_cert"))
    (hsu : (armC (VE W) K M3c.structUnitCertHF2 n).Meets 0 (Kraken.Labels.label! "struct_unit_cert"))
    (hpi : (armC (VE W) K proofIrrelA n).Meets 0 (Kraken.Labels.label! "proof_irrel")) :
    (armC (VE W) K M3c.stuckIrrelHF2 n).Meets 0 (Kraken.Labels.label! "stuck_irrel") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [armC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts W K n x R ra t).runs_label (fun
      | .entry => r_entry W K hk n x R ra t
      | .arg i e q => r_arg W K hk n x R ra t i e q
      | .head i h k => r_head W K hk n x R ra t i h k
      | .ask => r_ask W K hk n hrec hse hsu hpi x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F7.StuckIrrel
