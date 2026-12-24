import ConLecheX86.F2.Prove.Kept.PwmPut
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX sidePut nres guard_eq)
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells PwmOK pwmPutC mAfter pwmPutC_pre)

namespace ConLecheX86.F2.Prove.Kept.PwOut

/-! ## The blocks -/

/-- `prop_pw__out:` (14 instructions). -/
def o0 : Program := ⸨prog|
prop_pw__out:
  testl %r8d, %r8d
  je prop_pw__out_ret
  movl %r8d, %edi
  movl 8(%r15,%rdi,4), %ecx
  movl 16(%r15,%rcx,4), %edx
  testl %edx, %edx
  je prop_pw__out_ret
  movq 1248(%r14), %rcx
  leaq (%rcx,%rdx,8), %rdx
  movl 16(%rdx), %esi
  testl $1024, 0(%r15,%rsi,4)
  jne prop_pw__out_ret
  cmpb $7, 0(%r15,%rsi,4)
  jne prop_pw__out_app⸩

/-- `prop_pw__out_pi:` (3 instructions). -/
def o1 : Program := ⸨prog|
prop_pw__out_pi:
  movl 8(%r15,%rsi,4), %esi
  cmpb $7, 0(%r15,%rsi,4)
  je prop_pw__out_pi⸩

/-- `prop_pw__out_app:` (2 instructions). -/
def o2 : Program := ⸨prog|
prop_pw__out_app:
  cmpb $5, 0(%r15,%rsi,4)
  jne prop_pw__out_hd⸩

/-- `prop_pw__out_app_l:` (3 instructions). -/
def o3 : Program := ⸨prog|
prop_pw__out_app_l:
  movl 4(%r15,%rsi,4), %esi
  cmpb $5, 0(%r15,%rsi,4)
  je prop_pw__out_app_l⸩

/-- `prop_pw__out_hd:` (11 instructions). -/
def o4 : Program := ⸨prog|
prop_pw__out_hd:
  cmpb $4, 0(%r15,%rsi,4)
  jne prop_pw__out_put
  movl 8(%r15,%rsi,4), %ecx
  movl 16(%r15,%rcx,4), %edx
  testl %edx, %edx
  je prop_pw__out_ret
  movq 1248(%r14), %rcx
  leaq (%rcx,%rdx,8), %rdx
  movl 16(%rdx), %esi
  testl $1024, 0(%r15,%rsi,4)
  jne prop_pw__out_ret⸩

/-- `prop_pw__out_put:` (2 instructions). -/
def o5 : Program := ⸨prog|
prop_pw__out_put:
  movl %eax, %esi
  jmp pwm_put⸩

/-- `prop_pw__out_ret:` (1 instruction). -/
def o6 : Program := ⸨prog|
prop_pw__out_ret:
  retq⸩

def ocode : Program := o0 ++ o1 ++ o2 ++ o3 ++ o4 ++ o5 ++ o6

/-! ## The rule, as functions of the arena and the CREC words -/

/-- Unit `i` of the arena, as a number. -/
def u (us : List (BitVec 32)) (i : Nat) : Nat := (us.getD i 0#32).toNat

/-- A node's tag: byte 0 of its unit. -/
def tagAt (us : List (BitVec 32)) (t : Nat) : Nat := u us t % 256

/-- The CREC index of a const node `t`: unit 4 of its name node (unit 2 of `t`). -/
def crIx (us : List (BitVec 32)) (t : Nat) : Nat := u us (u us (t + 2) + 4)

/-- The type node of the CREC at index `ix`: the low half of its word 2. -/
def crTy (cr : List (BitVec 64)) (ix : Nat) : Nat := (cr.getD (ix + 2) 0#64).toNat % 2 ^ 32

/-- The bodies of `forallE` nodes (tag 7, unit 2), at most `f` steps. -/
def walkPi (us : List (BitVec 32)) : Nat → Nat → Nat
  | 0, t => t
  | f + 1, t => if tagAt us t = 7 then walkPi us f (u us (t + 2)) else t

/-- The functions of `app` nodes (tag 5, unit 1), at most `f` steps. -/
def walkApp (us : List (BitVec 32)) : Nat → Nat → Nat
  | 0, t => t
  | f + 1, t => if tagAt us t = 5 then walkApp us f (u us (t + 1)) else t

/-- The head the rule tests: the `forallE` bodies of `tc`, then the `app` functions of that. -/
def headOf (us : List (BitVec 32)) (tc : Nat) : Nat :=
  walkApp us (walkPi us (tc + 1) tc + 1) (walkPi us (tc + 1) tc)

/-- What the rule's reads need of the arena and the CREC words, at the nodes `live` names (the header units the
walk visits; a field unit may carry any tag byte): a live node is in the arena; every unit the rule reads from it
is in the arena, every CREC word in the CREC area; each walk step goes to a smaller live node, and a const node's
CREC type node is live. -/
structure OutWF (us : List (BitVec 32)) (cr : List (BitVec 64)) (live : Nat → Prop) : Prop where
  lt : ∀ t, live t → t < us.length
  pi : ∀ t, live t → tagAt us t = 7 → t + 2 < us.length ∧ u us (t + 2) < t ∧ live (u us (t + 2))
  app : ∀ t, live t → tagAt us t = 5 → t + 1 < us.length ∧ u us (t + 1) < t ∧ live (u us (t + 1))
  cnst : ∀ t, live t → tagAt us t = 4 → t + 2 < us.length ∧ u us (t + 2) + 4 < us.length ∧
    (crIx us t ≠ 0 → crIx us t + 2 < cr.length ∧ crTy cr (crIx us t) < us.length ∧ live (crTy cr (crIx us t)))

/-- The rule holds for the node `h`. -/
def OutPut (us : List (BitVec 32)) (cr : List (BitVec 64)) (h : Nat) : Prop :=
  h ≠ 0 ∧ crIx us h ≠ 0 ∧ nres us (crTy cr (crIx us h)) = false ∧
    (tagAt us (headOf us (crTy cr (crIx us h))) = 4 →
      crIx us (headOf us (crTy cr (crIx us h))) ≠ 0 ∧
      nres us (crTy cr (crIx us (headOf us (crTy cr (crIx us h))))) = false)

instance (us : List (BitVec 32)) (cr : List (BitVec 64)) (h : Nat) : Decidable (OutPut us cr h) := by
  unfold OutPut; infer_instance

/-- The contract's ghost: the arena units, the CREC words and their base, the value, PWM's image, the nodes the
walk may visit. -/
structure OArgs where
  us : List (BitVec 32)
  cr : List (BitVec 64)
  cb : BitVec 64
  v : Nat
  m : SideImg
  live : Nat → Prop

/-- PWM's image after: `pwm_put`'s when the rule holds for `h`, else unchanged. -/
def outAfter (x : OArgs) (h : Nat) : SideImg :=
  if OutPut x.us x.cr h then mAfter ⟨x.us, h, x.v, x.m⟩ else x.m

/-! ## The walks -/

theorem walkPi_fuel {us : List (BitVec 32)} {cr : List (BitVec 64)} {live : Nat → Prop} (hok : OutWF us cr live) :
    ∀ f g t, t < f → t < g → live t → walkPi us f t = walkPi us g t
  | 0, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | f + 1, g + 1, t, hf, hg, hl => by
    simp only [walkPi]
    split
    · rename_i h7
      obtain ⟨h2, hc, hl'⟩ := hok.pi t hl h7
      exact walkPi_fuel hok f g _ (by omega) (by omega) hl'
    · rfl

theorem walkApp_fuel {us : List (BitVec 32)} {cr : List (BitVec 64)} {live : Nat → Prop} (hok : OutWF us cr live) :
    ∀ f g t, t < f → t < g → live t → walkApp us f t = walkApp us g t
  | 0, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | f + 1, g + 1, t, hf, hg, hl => by
    simp only [walkApp]
    split
    · rename_i h5
      obtain ⟨h2, hc, hl'⟩ := hok.app t hl h5
      exact walkApp_fuel hok f g _ (by omega) (by omega) hl'
    · rfl

/-- One `forallE` step. -/
theorem walkPi_step {us : List (BitVec 32)} {cr : List (BitVec 64)} {live : Nat → Prop} (hok : OutWF us cr live)
    {t : Nat} (hl : live t) (h7 : tagAt us t = 7) :
    walkPi us (t + 1) t = walkPi us (u us (t + 2) + 1) (u us (t + 2)) := by
  obtain ⟨h2, hc, hl'⟩ := hok.pi t hl h7
  simp only [walkPi, h7, ↓reduceIte]
  exact walkPi_fuel hok t _ _ hc (Nat.lt_succ_self _) hl'

theorem walkPi_stop {us : List (BitVec 32)} {t : Nat} (h7 : tagAt us t ≠ 7) : walkPi us (t + 1) t = t := by
  simp only [walkPi, h7, ↓reduceIte]

/-- One `app` step. -/
theorem walkApp_step {us : List (BitVec 32)} {cr : List (BitVec 64)} {live : Nat → Prop} (hok : OutWF us cr live)
    {t : Nat} (hl : live t) (h5 : tagAt us t = 5) :
    walkApp us (t + 1) t = walkApp us (u us (t + 1) + 1) (u us (t + 1)) := by
  obtain ⟨h2, hc, hl'⟩ := hok.app t hl h5
  simp only [walkApp, h5, ↓reduceIte]
  exact walkApp_fuel hok t _ _ hc (Nat.lt_succ_self _) hl'

theorem walkApp_stop {us : List (BitVec 32)} {t : Nat} (h5 : tagAt us t ≠ 5) : walkApp us (t + 1) t = t := by
  simp only [walkApp, h5, ↓reduceIte]

/-! ## Words -/

theorem bv_of_toNat {r : BitVec 64} {c : Nat} (hr : r.toNat = c) : r = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hr, Nat.mod_eq_of_lt r.isLt]

theorem toNat_ofNat_of_lt {c : Nat} (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem key_ne {r : BitVec 64} (h : (BitVec.setWidth 32 r == 0#32) = false) : r.toNat % 2 ^ 32 ≠ 0 := by
  have h' : BitVec.setWidth 32 r ≠ 0#32 := by simpa using h
  intro hz
  apply h'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem key_eq {r : BitVec 64} (h : BitVec.setWidth 32 r = 0#32) : r.toNat % 2 ^ 32 = 0 := by
  have := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this

theorem zx_key (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]
  omega

theorem zx_u (us : List (BitVec 32)) (i : Nat) : (BitVec.setWidth 64 (us.getD i 0#32)).toNat = u us i := by
  simp only [u, BitVec.toNat_setWidth]
  have := (us.getD i 0#32).isLt
  omega

theorem u_lt (us : List (BitVec 32)) (i : Nat) : u us i < 2 ^ 32 := (us.getD i 0#32).isLt

/-! ## The contract -/

variable [XHost]

/-- The key: the low half of `r8`. -/
def key (t : MachineData) : Nat := t.regs.r8.toBitVec.toNat % 2 ^ 32

/-- The cells of `outC`: the arena, the CREC area's base word and words, PWM. -/
def OCells (B S : BitVec 64) (x : OArgs) (m : SideImg) : SepProp :=
  X86WP.Heap.pointsToWords32 B x.us ∗ (((S + 1248#64) ↦₆₄ x.cb) ∗ (x.cb ↦₆₄* x.cr) ∗ PwmCells S m)

/-- **The contract of `prop_pw__out`** (reservation 0). -/
def outC : Contract OArgs where
  pre x t := OCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.m
  args x t := x.us.length ≤ 2 ^ 32 ∧ t.regs.rax.toBitVec.toNat % 2 ^ 32 = x.v ∧ PwmOK x.m ∧ OutWF x.us x.cr x.live ∧
    (key t ≠ 0 → x.live (key t) ∧ tagAt x.us (key t) = 4) ∧ x.cb.toNat + 8 * x.cr.length ≤ 2 ^ 64
  post x t _ := OCells t.regs.r15.toBitVec t.regs.r14.toBitVec x (outAfter x (key t))
  res _ t s := s.regs.rax = t.regs.rax
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧
    RdOK x.cb (8 * x.cr.length) ∧ WrOK x.m.base (8 * x.m.slots.length)

theorem outC_pre (x : OArgs) (t : MachineData) :
    outC.pre x t = OCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.m := rfl

/-- The type node of the key's CREC. -/
def Tc (x : OArgs) (t : MachineData) : Nat := crTy x.cr (crIx x.us (key t))

/-- What every cut after the entry carries: the entry's registers, the facts read on the way, the guard of the
type node clear. -/
def Base [XHost] (x : OArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rax = t.regs.rax ∧ s.regs.rdi.toBitVec.toNat = key t ∧ x.us.length ≤ 2 ^ 32 ∧
    t.regs.rax.toBitVec.toNat % 2 ^ 32 = x.v ∧ PwmOK x.m ∧ OutWF x.us x.cr x.live ∧
    x.cb.toNat + 8 * x.cr.length ≤ 2 ^ 64 ∧ outC.acc x s ∧
    StackOK 0 s ∧ Kraken.X64.Stack.EntryAligned s ∧
    key t ≠ 0 ∧ key t < x.us.length ∧ crIx x.us (key t) ≠ 0 ∧ Tc x t < x.us.length ∧
    nres x.us (Tc x t) = false

inductive OCut | entry | pi (c : Nat) | app (c : Nat) | hd

def cuts (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts OCut where
  lab
    | .entry => "prop_pw__out"
    | .pi _ => "prop_pw__out_pi"
    | .app _ => "prop_pw__out_app_l"
    | .hd => "prop_pw__out_hd"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rax = t.regs.rax ∧ s.regs.r8 = t.regs.r8 ∧ outC.args x s ∧ outC.acc x s ∧ StackOK 0 s ∧
        Kraken.X64.Stack.EntryAligned s
    | .pi c => fun s => Base x t s ∧ s.regs.rsi.toBitVec.toNat = c ∧ x.live c ∧ tagAt x.us c = 7 ∧
        walkPi x.us (c + 1) c = walkPi x.us (Tc x t + 1) (Tc x t)
    | .app c => fun s => Base x t s ∧ s.regs.rsi.toBitVec.toNat = c ∧ x.live c ∧ tagAt x.us c = 5 ∧
        walkApp x.us (c + 1) c = headOf x.us (Tc x t)
    | .hd => fun s => Base x t s ∧ s.regs.rsi.toBitVec.toNat = headOf x.us (Tc x t) ∧
        x.live (headOf x.us (Tc x t))
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (outC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .pi c => fun _ => c + x.us.length + 2
    | .app c => fun _ => c + 1
    | .hd => fun _ => 0

omit [XHost] in
/-- `16(%a,%r,8)`: the index of word `c + 2`. -/
theorem idx2 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) :
    (r * 8#64 + 16#64).toNat / 8 = c + 2 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem tag_eq {v : BitVec 32} {k : Nat} (hk : k < 256) (h : BitVec.setWidth 8 v = BitVec.ofNat 8 k) :
    v.toNat % 256 = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem tag_ne {v : BitVec 32} {k : Nat} (hk : k < 256) (h : (BitVec.setWidth 8 v == BitVec.ofNat 8 k) = false) :
    v.toNat % 256 ≠ k := by
  intro he
  have e : BitVec.setWidth 8 v = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp [e] at h

omit [XHost] in
theorem nz32 {v : BitVec 32} (h : (v == 0#32) = false) : (BitVec.setWidth 64 v).toNat ≠ 0 := by
  have h' : v ≠ 0#32 := by simpa using h
  intro hz
  apply h'
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_setWidth] at hz
  simp only [BitVec.toNat_ofNat]
  omega

/-- A return with PWM unchanged, the rule not holding for the key. -/
theorem o_ret {x : OArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hax : st.regs.rax = t.regs.rax)
    (hn : ¬ OutPut x.us x.cr (key t))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (OCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.m ∗ R)) :
    outC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  have e : outAfter x (key t.noMem) = x.m := by
    show outAfter x (key t) = x.m
    simp only [outAfter, hn, ↓reduceIte]
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hax⟩
  apply sysv_ret_mem (by omega)
  simp only [outC, e, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The tail jump to `pwm_put` with the rule holding for the key: `pwm_put`'s contract, its outcome turned into
this one's. -/
theorem o_put {ι : Type} {C : Cuts ι} {n : Nat} (hp : pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put"))
    {x : OArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hsp : st.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hdf : st.df = false)
    (hkept : Kept t st) (hax : st.regs.rax = t.regs.rax) (hdi : st.regs.rdi.toBitVec.toNat = key t)
    (hsi : st.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.v) (hstk : StackOK 0 st)
    (hal : Kraken.X64.Stack.EntryAligned st) (hlen : x.us.length ≤ 2 ^ 32) (hpok : PwmOK x.m)
    (hkl : key t < x.us.length) (hS : WrOK st.regs.r14.toBitVec 4096)
    (hB : RdOK st.regs.r15.toBitVec (4 * x.us.length)) (hM : WrOK x.m.base (8 * x.m.slots.length))
    (hput : OutPut x.us x.cr (key t))
    (hm : st.dmem ⊨ (st.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 st.regs.r15.toBitVec x.us ∗ ((st.regs.r14.toBitVec + 1248#64) ↦₆₄ x.cb) ∗
        (x.cb ↦₆₄* x.cr) ∗ PwmCells st.regs.r14.toBitVec x.m) ∗ R)) :
    Runs (Kraken.Labels.label! "pwm_put") st (C.Tgt (outC.Outcome 0 x R ra t) n) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  refine hp.use (x := ⟨x.us, key t, x.v, x.m⟩)
    (R := (((st.regs.r14.toBitVec + 1248#64) ↦₆₄ x.cb) ∗ (x.cb ↦₆₄* x.cr)) ∗ R) (ra := ra) ?_ ?_ ?_ ?_
    (fun st' hst => Eventually.done _ (Or.inl ?_))
  · refine Tail.call_of_heap hal hdf (by decide) ?_
    simp only [pwmPutC_pre, PwmCells, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
    simp only [PwmCells] at hm
    xsep hm
  · exact ⟨hdi, hkl, hlen, hsi, hpok⟩
  · exact ⟨hS, hB, hM⟩
  · exact hstk
  · refine Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ (fun _ h => h.trans hax)
      (fun _ _ h => h.elim)
    intro s''
    have e : outAfter x (key t) = mAfter ⟨x.us, key t, x.v, x.m⟩ := by simp only [outAfter, hput, ↓reduceIte]
    show (X86WP.Heap.pointsToWords32 st.regs.r15.toBitVec x.us ∗
        PwmCells st.regs.r14.toBitVec (mAfter ⟨x.us, key t, x.v, x.m⟩)) ∗
        (((st.regs.r14.toBitVec + 1248#64) ↦₆₄ x.cb) ∗ (x.cb ↦₆₄* x.cr)) ⊢
      OCells t.regs.r15.toBitVec t.regs.r14.toBitVec x (outAfter x (key t))
    rw [e, ← h14, ← h15]
    simp only [OCells]
    xent

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ocode k) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (outC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hr8, ⟨hlen, hv, hpok, hok, hcon, hcb⟩, ⟨hS, hB, hC, hM⟩, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  rw [outC_pre]
  simp only [OCells, PwmCells]
  rw [← h14, ← h15]
  xstep 4
  rotate_left 1
  ·
    have ha : (BitVec.setWidth 32 s.regs.r8.toBitVec == 0#32) = false := by assumption
    have h0 : key s ≠ 0 := key_ne ha
    obtain ⟨hhv, hh4⟩ := hcon h0
    have hhl : key s < x.us.length := hok.lt _ hhv
    obtain ⟨hh2, hn4, hixf⟩ := hok.cnst _ hhv hh4
    have hk32 : key s < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [bv_of_toNat (zx_key s.regs.r8.toBitVec)]
    have hK : key s = s.regs.r8.toBitVec.toNat % 2 ^ 32 := rfl
    have hk64 : (BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat % 2 ^ 32)).toNat = key s :=
      toNat_ofNat_of_lt (by omega)
    have hk64' : (BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat % 4294967296)).toNat = key s := hk64
    have hn : (BitVec.setWidth 64
        (x.us.getD ((BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat % 4294967296)).toNat + 2) 0#32)).toNat =
        u x.us (key s + 2) := by rw [hk64']; exact zx_u _ _
    have hu2 : u x.us (key s + 2) < 2 ^ 32 := u_lt _ _
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.us) (by xent) hB (fun hU => ?_)
    obtain ⟨rd0, ra0⟩ := hU.unit (BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat % 4294967296)) 8 2 rfl (by rw [hk64']; exact hh2)
    xstep 1
    rw [bv_of_toNat hn]
    have hn64 : (BitVec.ofNat 64 (u x.us (key s + 2))).toNat = u x.us (key s + 2) :=
      toNat_ofNat_of_lt (by omega)
    have hkt : key t = key s := by simp only [key, hr8]
    obtain ⟨rd1, ra1⟩ := hU.unit (BitVec.ofNat 64 (u x.us (key s + 2))) 16 4 rfl (by rw [hn64]; exact hn4)
    xstep 5
    rotate_left 1
    ·
      have ha2 : (x.us.getD ((BitVec.ofNat 64 (u x.us (key s + 2))).toNat + 4) 0#32 == 0#32) = false := by
        assumption
      have hixe : (BitVec.setWidth 64
          (x.us.getD ((BitVec.ofNat 64 (u x.us (key s + 2))).toNat + 4) 0#32)).toNat = crIx x.us (key s) := by
        rw [hn64]; exact zx_u _ _
      have hix0 : crIx x.us (key s) ≠ 0 := hixe ▸ nz32 ha2
      obtain ⟨hix2, hty, hTv⟩ := hixf hix0
      have hiu : crIx x.us (key s) < 2 ^ 32 := u_lt _ _
      rw [bv_of_toNat hixe]
      have hix64 : (BitVec.ofNat 64 (crIx x.us (key s))).toNat = crIx x.us (key s) :=
        toNat_ofNat_of_lt (by omega)
      xstep 1
      first
        | have hT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (x.cr.getD ((BitVec.ofNat 64 (crIx x.us (key s)) * 8#64 + 16#64).toNat / 8) 0#64))).toNat =
              crTy x.cr (crIx x.us (key s)) := by
            rw [idx2 hix64 hiu]; simp only [crTy, BitVec.toNat_setWidth]; omega
          rw [bv_of_toNat hT]
        | have hT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (x.cr.getD ((BitVec.ofNat 64 (crIx x.us (key s))).toNat + 2) 0#64 >>> 0))).toNat =
              crTy x.cr (crIx x.us (key s)) := by
            rw [hix64]; simp only [crTy, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
          rw [bv_of_toNat hT]
      have hT64 : (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat = crTy x.cr (crIx x.us (key s)) :=
        toNat_ofNat_of_lt (by omega)
      have hTt : Tc x t = crTy x.cr (crIx x.us (key s)) := by unfold Tc; rw [hkt]
      have hdi' : (BitVec.ofNat 64 (s.regs.r8.toBitVec.toNat % 4294967296)).toNat = key t := hk64'.trans hkt.symm
      have hvt : t.regs.rax.toBitVec.toNat % 2 ^ 32 = x.v := by rw [← hax]; exact hv
      have h0t : key t ≠ 0 := by rw [hkt]; exact h0
      have hklt : key t < x.us.length := by rw [hkt]; exact hhl
      have hixt : crIx x.us (key t) ≠ 0 := by rw [hkt]; exact hix0
      have hTlt : Tc x t < x.us.length := by rw [hTt]; exact hty
      obtain ⟨rd2, ra2⟩ := hU.unit0 (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))) (by rw [hT64]; exact hty)
      obtain ⟨rd3, ra3⟩ := hU.tag (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))) (by rw [hT64]; exact hty)
      xrun hk
      ·
        have hg : x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32 &&& 1024#32 = 0#32 := by
          assumption
        have ht : BitVec.setWidth 8 (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32) =
            7#8 := by assumption
        rw [hT64] at hg ht
        have hn0 : nres x.us (crTy x.cr (crIx x.us (key s))) = false := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (key s))); rw [hg] at this; simpa using this
        have hnt : nres x.us (Tc x t) = false := by rw [hTt]; exact hn0
        have h7 : tagAt x.us (crTy x.cr (crIx x.us (key s))) = 7 := tag_eq (by decide) ht
        xcut (.pi (crTy x.cr (crIx x.us (key s))))
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hax, hdi', hlen, hvt, hpok, hok, hcb,
            ⟨hS, hB, hC, hM⟩, hstk, hal, h0t, hklt, hixt, hTlt, hnt⟩, hT64, hTv, h7, by rw [hTt]⟩
        · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
        · omega
      ·
        have hg : (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32 &&& 1024#32 ==
            0#32) = false := by assumption
        rw [hT64] at hg
        have hn1 : nres x.us (crTy x.cr (crIx x.us (key s))) = true := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (key s))); rw [hg] at this; simpa using this
        xend
        refine o_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
          hax (fun hp => ?_) ?_
        · rw [hkt] at hp; rw [hp.2.2.1] at hn1; exact absurd hn1 (by decide)
        · rw [← hsp, ← h14, ← h15]
          simp only [OCells, PwmCells]
          xsep hm
      ·
        have hg : x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32 &&& 1024#32 = 0#32 := by
          assumption
        have ht7 : (BitVec.setWidth 8 (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32) ==
            7#8) = false := by assumption
        have ht5 : (BitVec.setWidth 8 (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32) ==
            5#8) = false := by assumption
        rw [hT64] at hg ht7 ht5
        have hn0 : nres x.us (crTy x.cr (crIx x.us (key s))) = false := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (key s))); rw [hg] at this; simpa using this
        have hnt : nres x.us (Tc x t) = false := by rw [hTt]; exact hn0
        have h7' : tagAt x.us (crTy x.cr (crIx x.us (key s))) ≠ 7 := tag_ne (by decide) ht7
        have h5' : tagAt x.us (crTy x.cr (crIx x.us (key s))) ≠ 5 := tag_ne (by decide) ht5
        have hH : headOf x.us (Tc x t) = crTy x.cr (crIx x.us (key s)) := by
          rw [hTt]; unfold headOf; rw [walkPi_stop h7', walkApp_stop h5']
        xcut .hd
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hax, hdi', hlen, hvt, hpok, hok, hcb,
            ⟨hS, hB, hC, hM⟩, hstk, hal, h0t, hklt, hixt, hTlt, hnt⟩, hT64.trans hH.symm, by rw [hH]; exact hTv⟩
        · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
      ·
        have hg : x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32 &&& 1024#32 = 0#32 := by
          assumption
        have ht7 : (BitVec.setWidth 8 (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32) ==
            7#8) = false := by assumption
        have ht5 : BitVec.setWidth 8 (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (key s)))).toNat 0#32) =
            5#8 := by assumption
        rw [hT64] at hg ht7 ht5
        have hn0 : nres x.us (crTy x.cr (crIx x.us (key s))) = false := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (key s))); rw [hg] at this; simpa using this
        have hnt : nres x.us (Tc x t) = false := by rw [hTt]; exact hn0
        have h7' : tagAt x.us (crTy x.cr (crIx x.us (key s))) ≠ 7 := tag_ne (by decide) ht7
        have h5 : tagAt x.us (crTy x.cr (crIx x.us (key s))) = 5 := tag_eq (by decide) ht5
        have hA : walkApp x.us (crTy x.cr (crIx x.us (key s)) + 1) (crTy x.cr (crIx x.us (key s))) =
            headOf x.us (Tc x t) := by
          rw [hTt]; unfold headOf; rw [walkPi_stop h7']
        xcut (.app (crTy x.cr (crIx x.us (key s))))
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hax, hdi', hlen, hvt, hpok, hok, hcb,
            ⟨hS, hB, hC, hM⟩, hstk, hal, h0t, hklt, hixt, hTlt, hnt⟩, hT64, hTv, h5, hA⟩
        · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
        · omega
    ·
      xrun hk
      have ha2 : x.us.getD ((BitVec.ofNat 64 (u x.us (key s + 2))).toNat + 4) 0#32 = 0#32 := by assumption
      rw [hn64] at ha2
      have hix0 : crIx x.us (key s) = 0 := by
        show (x.us.getD (u x.us (key s + 2) + 4) 0#32).toNat = 0
        rw [ha2]; rfl
      xend
      refine o_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        hax (fun hp => hp.2.1 (hkt ▸ hix0)) ?_
      rw [← hsp, ← h14, ← h15]
      simp only [OCells, PwmCells]
      xsep hm
  ·
    xrun hk
    have ha : BitVec.setWidth 32 s.regs.r8.toBitVec = 0#32 := by assumption
    have hk0 : key t = 0 := by unfold key; rw [← hr8]; exact key_eq ha
    xend
    refine o_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      hax (fun hp => hp.1 hk0) ?_
    rw [← hsp, ← h14, ← h15]
    simp only [OCells, PwmCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem r_pi {k : Nat} (hk : XInfixAt ocode k) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : Nat) : (cuts x R ra t).Region (outC.Outcome 0 x R ra t) (.pi c) := by
  xenter hk
  obtain ⟨hBase, hsi, hcv, h7, hwp⟩ := hpre
  have hB0 := hBase
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hdi, hlen, hv, hpok, hok, hcb, ⟨hS, hB, hC, hM⟩, hstk, hal,
    h0, hkl, hix0, hTl, hTn⟩ := hB0
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcl : c < x.us.length := hok.lt c hcv
  rw [outC_pre]
  simp only [OCells, PwmCells]
  rw [← h14, ← h15]
  obtain ⟨hc2, hcc, hcv'⟩ := hok.pi c hcv h7
  have hcl' : u x.us (c + 2) < x.us.length := hok.lt _ hcv'
  have hn : (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat = u x.us (c + 2) := by
    rw [hsi]; exact zx_u _ _
  have hstep := walkPi_step hok hcv h7
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.unit s.regs.rsi.toBitVec 8 2 rfl (by rw [hsi]; exact hc2)
  obtain ⟨rd1, ra1⟩ := hU.tag (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)) (by rw [hn]; exact hcl')
  xrun hk
  ·
    have ht : BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2)
        0#32)).toNat 0#32) = 7#8 := by assumption
    rw [hn] at ht
    xcut (.pi (u x.us (c + 2)))
    · exact ⟨hBase, hn, hcv', tag_eq (by decide) ht, hstep.symm.trans hwp⟩
    · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
    · omega
  ·
    have ht7 : (BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2)
        0#32)).toNat 0#32) == 7#8) = false := by assumption
    have ht5 : (BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2)
        0#32)).toNat 0#32) == 5#8) = false := by assumption
    rw [hn] at ht7 ht5
    have h7' : tagAt x.us (u x.us (c + 2)) ≠ 7 := tag_ne (by decide) ht7
    have h5' : tagAt x.us (u x.us (c + 2)) ≠ 5 := tag_ne (by decide) ht5
    have hH : headOf x.us (Tc x t) = u x.us (c + 2) := by
      unfold headOf; rw [← hwp, hstep, walkPi_stop h7', walkApp_stop h5']
    xcut .hd
    · exact ⟨hBase, hn.trans hH.symm, by rw [hH]; exact hcv'⟩
    · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
    · omega
  ·
    have ht7 : (BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2)
        0#32)).toNat 0#32) == 7#8) = false := by assumption
    have ht5 : BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2)
        0#32)).toNat 0#32) = 5#8 := by assumption
    rw [hn] at ht7 ht5
    have h7' : tagAt x.us (u x.us (c + 2)) ≠ 7 := tag_ne (by decide) ht7
    have hA : walkApp x.us (u x.us (c + 2) + 1) (u x.us (c + 2)) = headOf x.us (Tc x t) := by
      unfold headOf; rw [← hwp, hstep, walkPi_stop h7']
    xcut (.app (u x.us (c + 2)))
    · exact ⟨hBase, hn, hcv', tag_eq (by decide) ht5, hA⟩
    · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt ocode k) (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : Nat) : (cuts x R ra t).Region (outC.Outcome 0 x R ra t) (.app c) := by
  xenter hk
  obtain ⟨hBase, hsi, hcv, h5, hwa⟩ := hpre
  have hB0 := hBase
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hdi, hlen, hv, hpok, hok, hcb, ⟨hS, hB, hC, hM⟩, hstk, hal,
    h0, hkl, hix0, hTl, hTn⟩ := hB0
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcl : c < x.us.length := hok.lt c hcv
  rw [outC_pre]
  simp only [OCells, PwmCells]
  rw [← h14, ← h15]
  obtain ⟨hc1, hcc, hcv'⟩ := hok.app c hcv h5
  have hcl' : u x.us (c + 1) < x.us.length := hok.lt _ hcv'
  have hn : (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat = u x.us (c + 1) := by
    rw [hsi]; exact zx_u _ _
  have hstep := walkApp_step hok hcv h5
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.unit s.regs.rsi.toBitVec 4 1 rfl (by rw [hsi]; exact hc1)
  obtain ⟨rd1, ra1⟩ := hU.tag (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)) (by rw [hn]; exact hcl')
  xrun hk
  ·
    have ht : BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 1)
        0#32)).toNat 0#32) = 5#8 := by assumption
    rw [hn] at ht
    xcut (.app (u x.us (c + 1)))
    · exact ⟨hBase, hn, hcv', tag_eq (by decide) ht, hstep.symm.trans hwa⟩
    · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
    · omega
  ·
    have ht5 : (BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 1)
        0#32)).toNat 0#32) == 5#8) = false := by assumption
    rw [hn] at ht5
    have h5' : tagAt x.us (u x.us (c + 1)) ≠ 5 := tag_ne (by decide) ht5
    have hH : headOf x.us (Tc x t) = u x.us (c + 1) := by
      rw [← hwa, hstep, walkApp_stop h5']
    xcut .hd
    · exact ⟨hBase, hn.trans hH.symm, by rw [hH]; exact hcv'⟩
    · simp only [outC_pre, OCells, PwmCells]; rw [← h14, ← h15]; xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_hd {k : Nat} (hk : XInfixAt ocode k) (hp : pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (outC.Outcome 0 x R ra t) .hd := by
  xenter hk
  obtain ⟨hBase, hsi, hHv⟩ := hpre
  have hB0 := hBase
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hdi, hlen, hv, hpok, hok, hcb, ⟨hS, hB, hC, hM⟩, hstk, hal,
    h0, hkl, hix0, hTl, hTn⟩ := hB0
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hHl : headOf x.us (Tc x t) < x.us.length := hok.lt _ hHv
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  rw [outC_pre]
  simp only [OCells, PwmCells]
  rw [← h14, ← h15]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rsi.toBitVec (by rw [hsi]; exact hHl)
  xstep 3
  rotate_left 1
  ·
    have ht : BitVec.setWidth 8 (x.us.getD s.regs.rsi.toBitVec.toNat 0#32) = 4#8 := by assumption
    rw [hsi] at ht
    have h4 : tagAt x.us (headOf x.us (Tc x t)) = 4 := tag_eq (by decide) ht
    obtain ⟨hH2, hHn4, hHixf⟩ := hok.cnst _ hHv h4
    have hn : (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat =
        u x.us (headOf x.us (Tc x t) + 2) := by rw [hsi]; exact zx_u _ _
    have hu2 : u x.us (headOf x.us (Tc x t) + 2) < 2 ^ 32 := u_lt _ _
    obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rsi.toBitVec 8 2 rfl (by rw [hsi]; exact hH2)
    obtain ⟨rd2, ra2⟩ := hU.unit (BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)) 16 4 rfl (by rw [hn]; exact hHn4)
    xstep 6
    rotate_left 1
    ·
      have ha2 : (x.us.getD ((BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat + 4)
          0#32 == 0#32) = false := by assumption
      have hixe : (BitVec.setWidth 64 (x.us.getD ((BitVec.setWidth 64
          (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat + 4) 0#32)).toNat =
          crIx x.us (headOf x.us (Tc x t)) := by
        rw [hn]; exact zx_u _ _
      have hixH : crIx x.us (headOf x.us (Tc x t)) ≠ 0 := hixe ▸ nz32 ha2
      obtain ⟨hix2, hty, -⟩ := hHixf hixH
      have hiu : crIx x.us (headOf x.us (Tc x t)) < 2 ^ 32 := u_lt _ _
      rw [bv_of_toNat hixe]
      have hix64 : (BitVec.ofNat 64 (crIx x.us (headOf x.us (Tc x t)))).toNat = crIx x.us (headOf x.us (Tc x t)) :=
        toNat_ofNat_of_lt (by omega)
      xstep 1
      first
        | have hT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (x.cr.getD ((BitVec.ofNat 64 (crIx x.us (headOf x.us (Tc x t))) * 8#64 + 16#64).toNat / 8) 0#64))).toNat =
              crTy x.cr (crIx x.us (headOf x.us (Tc x t))) := by
            rw [idx2 hix64 hiu]; simp only [crTy, BitVec.toNat_setWidth]; omega
          rw [bv_of_toNat hT]
        | have hT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (x.cr.getD ((BitVec.ofNat 64 (crIx x.us (headOf x.us (Tc x t)))).toNat + 2) 0#64 >>> 0))).toNat =
              crTy x.cr (crIx x.us (headOf x.us (Tc x t))) := by
            rw [hix64]; simp only [crTy, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]; omega
          rw [bv_of_toNat hT]
      have hT64 : (BitVec.ofNat 64 (crTy x.cr (crIx x.us (headOf x.us (Tc x t))))).toNat =
          crTy x.cr (crIx x.us (headOf x.us (Tc x t))) := toNat_ofNat_of_lt (by omega)
      obtain ⟨rd3, ra3⟩ := hU.unit0 (BitVec.ofNat 64 (crTy x.cr (crIx x.us (headOf x.us (Tc x t))))) (by rw [hT64]; exact hty)
      xrun hk
      ·
        have hg : (x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (headOf x.us (Tc x t))))).toNat 0#32 &&&
            1024#32 == 0#32) = false := by assumption
        rw [hT64] at hg
        have hn1 : nres x.us (crTy x.cr (crIx x.us (headOf x.us (Tc x t)))) = true := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (headOf x.us (Tc x t)))); rw [hg] at this; simpa using this
        xend
        refine o_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
          hax (fun hp' => Bool.false_ne_true (((hp'.2.2.2 h4).2).symm.trans hn1)) ?_
        rw [← hsp, ← h14, ← h15]
        simp only [OCells, PwmCells]
        xsep hm
      ·
        have hg : x.us.getD (BitVec.ofNat 64 (crTy x.cr (crIx x.us (headOf x.us (Tc x t))))).toNat 0#32 &&&
            1024#32 = 0#32 := by assumption
        rw [hT64] at hg
        have hn0 : nres x.us (crTy x.cr (crIx x.us (headOf x.us (Tc x t)))) = false := by
          have := guard_eq x.us (crTy x.cr (crIx x.us (headOf x.us (Tc x t)))); rw [hg] at this; simpa using this
        refine exit_runs (fun m hm => ?_)
        refine o_put hp hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hax hdi ?_ hstk hal hlen hpok hkl hS hB hM
          ⟨h0, hix0, hTn, fun _ => ⟨hixH, hn0⟩⟩ hm
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat % 2 ^ 32 = x.v
        simp only [BitVec.toNat_setWidth, hax]
        omega
    ·
      xrun hk
      have ha2 : x.us.getD ((BitVec.setWidth 64 (x.us.getD (s.regs.rsi.toBitVec.toNat + 2) 0#32)).toNat + 4)
          0#32 = 0#32 := by assumption
      rw [hn] at ha2
      have hixH : crIx x.us (headOf x.us (Tc x t)) = 0 := by
        show (x.us.getD (u x.us (headOf x.us (Tc x t) + 2) + 4) 0#32).toNat = 0
        rw [ha2]; rfl
      xend
      refine o_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        hax (fun hp' => (hp'.2.2.2 h4).1 hixH) ?_
      rw [← hsp, ← h14, ← h15]
      simp only [OCells, PwmCells]
      xsep hm
  ·
    xrun hk
    have ht : (BitVec.setWidth 8 (x.us.getD s.regs.rsi.toBitVec.toNat 0#32) == 4#8) = false := by assumption
    rw [hsi] at ht
    have h4' : tagAt x.us (headOf x.us (Tc x t)) ≠ 4 := tag_ne (by decide) ht
    refine exit_runs (fun m hm => ?_)
    refine o_put hp hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hdf hkept hax hdi ?_ hstk hal hlen hpok hkl hS hB hM
      ⟨h0, hix0, hTn, fun h => absurd h h4'⟩ hm
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat % 2 ^ 32 = x.v
    simp only [BitVec.toNat_setWidth, hax]
    omega

theorem out_meets {k : Nat} (hk : XInfixAt ocode k) (hp : pwmPutC.Meets 0 (Kraken.Labels.label! "pwm_put")) :
    outC.Meets 0 (Kraken.Labels.label! "prop_pw__out") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .pi c => r_pi hk x R ra t c
      | .app c => r_app hk x R ra t c
      | .hd => r_hd hk hp x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs, hacc, hstk, hal⟩
    hmem

end ConLecheX86.F2.Prove.Kept.PwOut
