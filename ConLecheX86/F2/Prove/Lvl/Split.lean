import ConLecheX86.F2.Prove.Lvl.SubstMC
import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Lvl.LeqByc
import ConLecheX86.F2.Prove.Lvl.Pivot

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (LPLists StackCells StackFit)
open ConLecheX86.F2.Prove.F5c (SubstArgs)
open ConLecheX86.F2.Prove.Lvl.SubstM (lvlSubstMC OnePair)

namespace ConLecheX86.F2.Prove.Lvl.Split

open ConLecheX86.Prove.Lvl.Leq (split56 frame56 toNat_sub_k)
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode
  callEntry_rsp' callEntry_r14' callEntry_r15' callEntry_rdi callEntry_rsi callEntry_rdx callEntry_rcx rsp_split8)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel
open ConLecheX86.F2.Prove.Lvl.Leq (St mkLZeroVC byc_param byc_split24 bycW bycW_cells byc_lists_ok byc_regs byc_zext)
open ConLecheX86.F2.Prove.Lvl.Pivot (pC PArgs pcode pcode_some pivot_some)

/-! ## The code -/

/-- `lvl_leq_split:` (10 instructions). -/
def b0 : Program := ⸨prog|
lvl_leq_split:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movl %edi, %ebx
  movl %esi, %ebp
  movl %ecx, %r12d⸩

/-- `lvl_leq_split__top:` (18 instructions). -/
def b1 : Program := ⸨prog|
lvl_leq_split__top:
  movl %ebx, %edi
  movl %ebp, %esi
  xorl %edx, %edx
  movl $1048576, %ecx
  callq lvl_leq_core
  cmpl $1, %eax
  je lvl_leq_split__out
  ja cl_decline
  movl %ebx, %edi
  xorl %esi, %esi
  callq lvl_pivot
  testl %eax, %eax
  jne lvl_leq_split__do
  movl %ebp, %edi
  xorl %esi, %esi
  callq lvl_pivot
  testl %eax, %eax
  je lvl_leq_split__out⸩

/-- `lvl_leq_split__do:` (53 instructions). -/
def b2 : Program := ⸨prog|
lvl_leq_split__do:
  subl $1, %r12d
  jb cl_decline
  movl %eax, %r13d
  movl 8(%r15,%r13,4), %eax
  movl %eax, (%rsp)
  callq st_mk_lzero
  movl %eax, 4(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebx, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, 8(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebp, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %esi
  movl 8(%rsp), %edi
  movl %r12d, %ecx
  callq lvl_leq_split
  testl %eax, %eax
  je lvl_leq_split__out
  movl %r13d, %edi
  callq st_mk_lsucc
  movl %eax, 4(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebx, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, 8(%rsp)
  movq %rsp, %rdi
  leaq 4(%rsp), %rsi
  movl $1, %edx
  movl %ebp, %ecx
  callq lvl_subst_m
  movl %eax, %edi
  callq lvl_simplify
  movl %eax, %ebp
  movl 8(%rsp), %ebx
  jmp lvl_leq_split__top⸩

/-- `lvl_leq_split__out:` (6 instructions). -/
def b3 : Program := ⸨prog|
lvl_leq_split__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- The blocks of `lvl_leq_split`, in order. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The model from its steps -/

theorem rm_bind_inv {α β : Type} {y : RM α} {f : α → RM β} {σ : RState} {r : β × RState}
    (h : (y >>= f) σ = .ok r) : ∃ a σ₁, y σ = .ok (a, σ₁) ∧ f a σ₁ = .ok r := by
  cases e : y σ with
  | error _ =>
    have : (y >>= f) σ = (match y σ with | .ok (a, s) => f a s | .error e => .error e) := by
      show (StateT.bind y f) σ = _
      unfold StateT.bind
      cases y σ <;> rfl
    rw [this, e] at h; cases h
  | ok p =>
    obtain ⟨a, σ₁⟩ := p
    rw [rm_bind_ok e] at h
    exact ⟨a, σ₁, rfl, h⟩

/-- What `leqSplitLHF2` does once the parameter `p` (its node `q`) is found, with one split of the budget taken. -/
noncomputable def splitRest (f : Nat) (q p l r : Handle) : RM (Option Bool) := do
  let z ← internLHF2 .zero
  let l₀ ← substSimpLHF2 p z l
  let r₀ ← substSimpLHF2 p z r
  match ← leqSplitLHF2 f l₀ r₀ with
  | some true =>
    let sq ← internLHF2 (.succ q)
    let ls ← substSimpLHF2 p sq l
    let rs ← substSimpLHF2 p sq r
    leqSplitLHF2 f ls rs
  | o => pure o

theorem split_true {f : Nat} {l r : Handle} {σ σ₁ : RState}
    (h : leqCoreLHF2 Level.defaultFuel l r 0 σ = .ok (some true, σ₁)) :
    leqSplitLHF2 f l r σ = .ok (some true, σ₁) := by
  rw [leqSplitLHF2.eq_def]; dsimp only; rw [rm_bind_ok h]; rfl

theorem split_none {f : Nat} {l r : Handle} {σ σ₁ : RState}
    (h : leqCoreLHF2 Level.defaultFuel l r 0 σ = .ok (some false, σ₁))
    (hp : (pivotAtLH σ₁.store l).or (pivotAtLH σ₁.store r) = none) :
    leqSplitLHF2 f l r σ = .ok (some false, σ₁) := by
  rw [leqSplitLHF2.eq_def]; dsimp only; rw [rm_bind_ok h]
  dsimp only
  rw [rm_get_bind, hp]; rfl

theorem split_some {f : Nat} {l r q p : Handle} {σ σ₁ : RState}
    (h : leqCoreLHF2 Level.defaultFuel l r 0 σ = .ok (some false, σ₁))
    (hp : (pivotAtLH σ₁.store l).or (pivotAtLH σ₁.store r) = some q)
    (hv : σ₁.store.viewL? q = some (.param p)) :
    leqSplitLHF2 (f + 1) l r σ = splitRest f q p l r σ₁ := by
  rw [leqSplitLHF2.eq_def]; dsimp only; rw [rm_bind_ok h]
  dsimp only
  rw [rm_get_bind, hp]
  dsimp only
  rw [hv]; rfl

/-- Every answer is a verdict: a comparison without one leaves by `throw`. -/
theorem split_isSome : ∀ {f : Nat} {l r : Handle} {σ σ' : RState} {o : Option Bool},
    leqSplitLHF2 f l r σ = .ok (o, σ') → ∃ b, o = some b := by
  intro f
  induction f with
  | zero =>
    intro l r σ σ' o h
    rw [leqSplitLHF2.eq_def] at h
    dsimp only at h
    obtain ⟨c, σ₁, -, h⟩ := rm_bind_inv h
    rcases c with _ | _ | _
    · cases h
    · dsimp only at h
      rw [rm_get_bind] at h
      cases hp : (pivotAtLH σ₁.store l).or (pivotAtLH σ₁.store r) with
      | none => rw [hp] at h; cases h; exact ⟨_, rfl⟩
      | some q => rw [hp] at h; cases h
    · cases h; exact ⟨_, rfl⟩
  | succ f ih =>
    intro l r σ σ' o h
    rw [leqSplitLHF2.eq_def] at h
    dsimp only at h
    obtain ⟨c, σ₁, -, h⟩ := rm_bind_inv h
    rcases c with _ | _ | _
    · cases h
    · dsimp only at h
      rw [rm_get_bind] at h
      cases hp : (pivotAtLH σ₁.store l).or (pivotAtLH σ₁.store r) with
      | none => rw [hp] at h; cases h; exact ⟨_, rfl⟩
      | some q =>
        rw [hp] at h
        dsimp only at h
        cases hv : σ₁.store.viewL? q with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h
          cases v with
          | zero => cases h
          | succ _ => cases h
          | max _ _ => cases h
          | imax _ _ => cases h
          | param p =>
            dsimp only at h
            obtain ⟨_, _, -, h⟩ := rm_bind_inv h
            obtain ⟨_, _, -, h⟩ := rm_bind_inv h
            obtain ⟨_, _, -, h⟩ := rm_bind_inv h
            obtain ⟨o', _, ho', h⟩ := rm_bind_inv h
            obtain ⟨b, rfl⟩ := ih ho'
            cases b with
            | false => cases h; exact ⟨_, rfl⟩
            | true =>
              obtain ⟨_, _, -, h⟩ := rm_bind_inv h
              obtain ⟨_, _, -, h⟩ := rm_bind_inv h
              obtain ⟨_, _, -, h⟩ := rm_bind_inv h
              exact ih h
    · cases h; exact ⟨_, rfl⟩

/-- `splitRest` when the first half answers `false`. -/
theorem rest_stop {f : Nat} {q p l r z h1 l0 h2 r0 : Handle} {σ σ2 σ3 σ4 : RState} {st1 st2 st3 : Store}
    (hz : σ.store.intern2 (.l .zero) = some (z, st1))
    (h1s : substLWF2 st1 [p] [z] l = some (h1, st2))
    (h1r : simplifyLHF2 h1 { σ with store := st2 } = .ok (l0, σ2))
    (h2s : substLWF2 σ2.store [p] [z] r = some (h2, st3))
    (h2r : simplifyLHF2 h2 { σ2 with store := st3 } = .ok (r0, σ3))
    (hc : leqSplitLHF2 f l0 r0 σ3 = .ok (some false, σ4)) :
    splitRest f q p l r σ = .ok (some false, σ4) := by
  rw [splitRest, rm_bind_ok (internLH_ok hz)]
  rw [rm_bind_ok ((substSimp_ok (σ := { σ with store := st1 }) h1s).trans h1r)]
  rw [rm_bind_ok ((substSimp_ok (σ := σ2) h2s).trans h2r)]
  rw [rm_bind_ok hc]
  rfl

/-- `splitRest` when the first half answers `true`: the second half. -/
theorem rest_go {f : Nat} {q p l r z h1 l0 h2 r0 sq h3 ls h4 rs : Handle}
    {σ σ2 σ3 σ4 σ6 σ7 : RState} {st1 st2 st3 st5 st6 st7 : Store}
    (hz : σ.store.intern2 (.l .zero) = some (z, st1))
    (h1s : substLWF2 st1 [p] [z] l = some (h1, st2))
    (h1r : simplifyLHF2 h1 { σ with store := st2 } = .ok (l0, σ2))
    (h2s : substLWF2 σ2.store [p] [z] r = some (h2, st3))
    (h2r : simplifyLHF2 h2 { σ2 with store := st3 } = .ok (r0, σ3))
    (hc : leqSplitLHF2 f l0 r0 σ3 = .ok (some true, σ4))
    (hsq : σ4.store.intern2 (.l (.succ q)) = some (sq, st5))
    (h3s : substLWF2 st5 [p] [sq] l = some (h3, st6))
    (h3r : simplifyLHF2 h3 { σ4 with store := st6 } = .ok (ls, σ6))
    (h4s : substLWF2 σ6.store [p] [sq] r = some (h4, st7))
    (h4r : simplifyLHF2 h4 { σ6 with store := st7 } = .ok (rs, σ7)) :
    splitRest f q p l r σ = leqSplitLHF2 f ls rs σ7 := by
  rw [splitRest, rm_bind_ok (internLH_ok hz)]
  rw [rm_bind_ok ((substSimp_ok (σ := { σ with store := st1 }) h1s).trans h1r)]
  rw [rm_bind_ok ((substSimp_ok (σ := σ2) h2s).trans h2r)]
  rw [rm_bind_ok hc]
  dsimp only
  rw [rm_bind_ok (internLH_ok hsq)]
  rw [rm_bind_ok ((substSimp_ok (σ := { σ4 with store := st5 }) h3s).trans h3r)]
  rw [rm_bind_ok ((substSimp_ok (σ := σ6) h4s).trans h4r)]

variable [XHost]

/-! ## The call rule of `lvl_pivot` -/

/-- **A call of `lvl_pivot` from a level state**: the store, the tables, the limit word and the stack area as they
were; `rax` the answer at the handle in `edi`. -/
theorem wpS_callP {V : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : pC.Meets 0 f) (y : LArgs V) (u : Nat) (l : Level) (m : Bool)
    (hmem : P ⊢ LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec y.img y.vi y.lim y.lo s.regs.rsp.toBitVec F)
    (hok : StoreImgOK2 y.σ.store y.img) (hu : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = u)
    (hm : (BitVec.setWidth 32 s.regs.rsi.toBitVec == 0#32) = !m) (hd : y.σ.store.decodeL u = some l)
    (hlo : y.lo.toNat + cSlack ≤ y.lim.toNat) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec y.img)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData),
      (afterCall s s').regs.rax.toBitVec = BitVec.ofNat 64 (pcode (pivotLH y.σ.store m l u)) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (LAt V s.regs.r15.toBitVec s.regs.r14.toBitVec y.img y.vi y.lim y.lo s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := callEntry_rsp' s 0
  have h14 := callEntry_r14' s 0
  have h15 := callEntry_r15' s 0
  have hrdi := callEntry_rdi s 0
  have hrsi := callEntry_rsi s 0
  have hcs : cSlack = 1048576 := rfl
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsplit := rsp_split8 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega)
  let z : PArgs := ⟨⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, y.σ.store, y.img.us, y.lo, y.lim, u, l⟩, m⟩
  let G : SepProp := ((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 y.img.top) ∗
    ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 y.img.limit) ∗
    ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (y.img.limit - 3)) ∗
    HotCellsApp2 s.regs.r14.toBitVec y.img.tapp ∗ HotCellsLam2 s.regs.r14.toBitVec y.img.tlam ∗
    HotCellsPi2 s.regs.r14.toBitVec y.img.tpi ∗ V.cells s.regs.r14.toBitVec y.vi ∗ F
  refine wpS_callR' htgt hc (x := z) (F := G) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (ConLecheX86.F2.Prove.Lvl.Zeroness.Cells z.z (callEntry s 0).noMem.regs.rsp.toBitVec ∗ G)
    simp only [LAt, LCells, StoreCells2, ConLecheX86.F2.Prove.Lvl.Zeroness.Cells, z, G]
    rw [hsplit, hsp]
    xent
  · refine ⟨by show _ = s.regs.r14.toBitVec; rw [h14], by show _ = s.regs.r15.toBitVec; rw [h15], ?_, ?_, hok.wf2, hok.arena, hd, by show y.lo.toNat + 32 ≤ y.lim.toNat; omega⟩
    · rw [hrdi]; exact hu
    · rw [hrsi]; exact hm
  · intro s' hres
    refine wpS_conseq (fun mm hmm => ?_) (hret s' hres)
    refine SepProp.Satisfies.mono ?_ hmm
    show (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (ConLecheX86.F2.Prove.Lvl.Zeroness.Cells z.z (callEntry s 0).noMem.regs.rsp.toBitVec ∗ G)) ⊢ _
    simp only [LAt, LCells, StoreCells2, ConLecheX86.F2.Prove.Lvl.Zeroness.Cells, z, G]
    rw [hsplit, hsp]
    xent
  · intro ra a' s' hg hm'
    refine hend ra a' s' hg ?_
    simp only [G] at hm'
    exact ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'
  · show RdOK _ _ ∧ RdOK _ 8 ∧ StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [hsp]
    exact ⟨RdOK.of_wr hacc.2.1, (RdOK.of_wr hacc.1).sub 56 8 (by omega), harea⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-! ## The contract by budget, the cuts -/

/-- The entry's budget. -/
abbrev bud0 (t : MachineData) : Nat := t.regs.rcx.toBitVec.toNat % 2 ^ 32

/-- `splitC` for entries whose budget is below `n` (the induction: every inner call has a smaller budget). -/
noncomputable def splitBelow (V : Tables2) (n : Nat) : Contract (LArgs V) :=
  lvC V 0 (fun x t => (LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec) ∧ bud0 t < n)
    (fun t => leqSplitLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

/-- The callees other than the function itself. -/
structure Callees (V : Tables2) : Prop where
  core : (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core")
  pivot : pC.Meets 0 (Kraken.Labels.label! "lvl_pivot")
  simp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify")
  subst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m")
  mkZero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  mkSucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")

/-- The entry's run of the model. -/
noncomputable abbrev M0 {V : Tables2} (x : LArgs V) (t : MachineData) : Except Stop (Option Bool × RState) :=
  leqSplitLHF2 (bud0 t) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ

inductive Cut (V : Tables2) where
  | entry
  | top (σ : RState) (img : StoreImg2) (vi : V.Img)
  | dob (σ : RState) (img : StoreImg2) (vi : V.Img)

/-- The frame of a cut inside the function: `rsp` = the entry's `rsp - 56` (the four saved registers and 24 bytes of
locals), the machine constants, the stack facts. -/
def Fr {V : Tables2} (x : LArgs V) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ RdOK s.regs.rsp.toBitVec 64 ∧ WrOK s.regs.rsp.toBitVec 64

/-- The loop registers: `rbx = l`, `rbp = r` level handles, `r12` the budget left. -/
def Lp (n : Nat) (t s : MachineData) (σ : RState) : Prop :=
  s.regs.r12.toBitVec.toNat ≤ bud0 t ∧ bud0 t < n ∧ LArg σ s.regs.rbx.toBitVec ∧ LArg σ s.regs.rbp.toBitVec

/-- The memory of a cut inside the function, at `rsp = r`. -/
def CM {V : Tables2} (x : LArgs V) (t : MachineData) (R : SepProp) (ra : Int64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 24 ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗ R)

def cuts (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "lvl_leq_split"
    | .top .. => "lvl_leq_split__top"
    | .dob .. => "lvl_leq_split__do"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (splitBelow V n).args x s ∧ (splitBelow V n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rcx = t.regs.rcx
    | .top σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ ∧
        M0 x t = leqSplitLHF2 s.regs.r12.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat σ
    | .dob σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ ∧
        ∃ p, s.regs.rax.toBitVec.toNat < 2 ^ 32 ∧ σ.store.viewL? s.regs.rax.toBitVec.toNat = some (.param p) ∧
          (σ.store.decodeL s.regs.rax.toBitVec.toNat).isSome ∧
          ∀ f, s.regs.r12.toBitVec.toNat = f + 1 →
            M0 x t = splitRest f s.regs.rax.toBitVec.toNat p s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat σ
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((splitBelow V n).pre x t.noMem ∗ R))
    | .top _ img vi | .dob _ img vi => fun s => SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 40
    | .top .. => fun s => 4 * s.regs.r12.toBitVec.toNat + 2
    | .dob .. => fun s => 4 * s.regs.r12.toBitVec.toNat + 1

/-- The target of a region of `cuts V n x R ra t` whose cut had the measure `m`. -/
abbrev Tg (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (m : Nat) :
    MachineState → Prop :=
  (cuts V n x R ra t).Tgt ((splitBelow V n).Outcome 0 x R ra t) m

/-! ## The exits -/

/-- The return: the System V registers, the return cell, the cells of the new image, the stack area, the model's
run. -/
theorem exit_ret {V : Tables2} {n : Nat} {x : LArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (σ' : RState) (img' : StoreImg2) (vi' : V.Img)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : ∃ o, M0 x t = .ok (o, σ') ∧ st.regs.rax.toBitVec.toNat = ocode o ∧
      LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (splitBelow V n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) hm
  refine Satisfies.mono (sepConj_mono_right ?_) hm'
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right σ'
    (Entails.sepExists_right img' (Entails.sepExists_right vi' (SepProp.pure_intro hφ))))))
  rw [SepProp.emp_sepConj]
  exact Entails.refl _

theorem out_runs {k : Nat} {V : Tables2} (hk : XInfixAt code k) {n : Nat} {x : LArgs V} {R : SepProp}
    {ra : Int64} {t : MachineData} {σ : RState} {img : StoreImg2} {vi : V.Img} {o : Option Bool}
    {s : MachineData} (m : Nat)
    (hfr : Fr x t s) (hst : St x t σ img vi) (hM : M0 x t = .ok (o, σ))
    (hax : s.regs.rax.toBitVec.toNat = ocode o)
    (hm : s.dmem ⊨ CM x t R ra img vi s.regs.rsp.toBitVec) :
    Runs (Kraken.Labels.label! "lvl_leq_split__out") s (Tg V n x R ra t m) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hlo, hlim, hsa, hrd, hwr⟩ := hfr
  obtain ⟨hpost, hacc⟩ := hst
  have hcs : cSlack = 1048576 := rfl
  have hr56 : s.regs.rsp.toBitVec.toNat + 56 < 2 ^ 64 := by
    have h1 := hlim
    rw [hrsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have := s.regs.rsp.toBitVec.isLt
    omega
  suffices h : ExitS (fun a s' => Runs a s' (Tg V n x R ra t m)) (Kraken.Labels.label! "lvl_leq_split__out") s
      (SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)) from h s.dmem hm
  simp only [Tg, CM]
  xrun hk
  xend
  refine exit_ret σ img vi ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨_, hM, hax, hpost⟩ ?_
  · rw [hrsp]; bv_omega
  · rw [hrsp, frame56 (by rw [← hrsp]; omega) hr56]
    xsep hm

omit [XHost] in
/-- The memory of a cut from the locals in pieces (the list word, the cell at 8). -/
theorem split_cm {V : Tables2} {x : LArgs V} {t : MachineData} {R : SepProp} {ra : Int64} {img : StoreImg2}
    {vi : V.Img} {r W : BitVec 64} {c : BitVec 32} (hr : r.toNat + 24 ≤ 2 ^ 64) :
    ((r ↦₆₄* [W]) ∗ ((r + 8#64) ↦₃₂ c) ∗ memRegion (r + 12#64) 4 ∗ memRegion (r + 16#64) 4 ∗
        memRegion (r + 20#64) 4) ∗
      ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗ R) ⊢
    CM x t R ra img vi r := by
  unfold CM
  refine entails_trans (Q := memRegion r 24 ∗ _) (sepConj_mono_left ?_) ?_
  · rw [byc_split24 hr, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, X86WP.Heap.pointsTo64_halves,
      sepConj_assoc]
    exact sepConj_mono (hent_leaf (hpick_region_of_pts32 hpick_one)) (sepConj_mono
      (hent_leaf (hpick_region_of_pts32 hpick_one)) (sepConj_mono (hent_leaf (hpick_region_of_pts32 hpick_one))
        (entails_refl _)))
  · xent

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} {V : Tables2} (hk : XInfixAt code k) (n : Nat) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V n x R ra t).Region ((splitBelow V n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hv, hl, hlo, -, ⟨hl1, hl2⟩, hfn⟩, ⟨hacc, hvacc, hsa⟩, hstk, hdi,
    hsi, hcx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcs : cSlack = 1048576 := rfl
  have hrS : RdOK (s.regs.r14.toBitVec + 56#64) 8 := (RdOK.of_wr hacc.1).sub 56 8 (by omega)
  simp only [splitBelow, lvC, LCells, MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  xstep 2
  xstep 1
  · xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have ⟨hr56, hw56⟩ := StackArea.guard (slack := 56) hsa (by omega)
    rw [split56 (by omega)]
    have hbz : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = bud0 t := by
      show _ = t.regs.rcx.toBitVec.toNat % 2 ^ 32
      rw [← hcx, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      omega
    xrun hk
    xcut (.top x.σ x.img x.vi)
    · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hlo, by rw [← hsp]; exact hg, by rw [← hsp]; exact hsa, hr56, hw56⟩,
        ⟨LPost.refl hok hv (by rw [← h14]; exact hvacc) hl, by rw [← h14, ← h15]; exact hacc⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [hsp]; bv_omega
      · show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0
        bv_omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat ≤ bud0 t
        rw [hbz]; exact Nat.le_refl _
      · show t.regs.rcx.toBitVec.toNat % 2 ^ 32 < n
        rw [← hcx]; exact hfn
      · show LArg x.σ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))
        rw [byc_zext hl1.1]; exact hl1
      · show LArg x.σ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec))
        rw [byc_zext hl2.1]; exact hl2
      · show M0 x t = leqSplitLHF2 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat
          (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat x.σ
        rw [hbz, byc_zext hl1.1, byc_zext hl2.1, hdi, hsi]
    · simp only [CM, LCells]
      rw [← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15,
        show s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec by bv_omega,
        show s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega,
        show s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega,
        show s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 by bv_omega,
        show s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
      xsep hm
    · show 4 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 2 < 2 ^ 40
      have := (BitVec.setWidth 32 s.regs.rcx.toBitVec).isLt
      rw [BitVec.toNat_setWidth]; omega

/-! ## The loop head: the core, then the parameter -/

omit [XHost] in
theorem larg_ext {σ σ' : RState} (hx : σ.store.Ext σ'.store) {r : BitVec 64} (h : LArg σ r) : LArg σ' r := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨h.1, by rw [decodeL_ext hx hl]; rfl⟩

omit [XHost] in
/-- The answer of `lvl_pivot` in 32 bits is zero exactly for none. -/
theorem pivot_code {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {l : Level} {u : Handle} {m : Bool}
    (hd : st.decodeL u = some l) {w : BitVec 64} (hw : w = BitVec.ofNat 64 (pcode (pivotLH st m l u))) :
    (pivotLH st m l u = none ∧ BitVec.setWidth 32 w = 0#32) ∨
    ∃ q p : Nat, pivotLH st m l u = some q ∧ w.toNat = q ∧ q < 2 ^ 32 ∧ (BitVec.setWidth 32 w == 0#32) = false ∧
      st.viewL? q = some (.param p) ∧ (st.decodeL q).isSome := by
  cases hp : pivotLH st m l u with
  | none => left; refine ⟨rfl, ?_⟩; rw [hw, hp]; rfl
  | some q =>
    right
    obtain ⟨hq0, hqs⟩ := pcode_some hok.wf2 hok.arena hd hp
    obtain ⟨-, p, n, hv, hdq⟩ := pivot_some hd hp
    have hcap := hok.wf2.cap_le
    have hlen := hok.arena.len
    have hq0' : @LT.lt Nat instLTNat 0 q := hq0
    have hqs' : @LE.le Nat instLENat (q + 6) img.us.length := hqs
    have hwq : w.toNat = q := by
      rw [hw, hp]; simp only [pcode, BitVec.toNat_ofNat]; omega
    refine ⟨q, p, rfl, hwq, (show @LT.lt Nat instLTNat q (2 ^ 32) by omega), ?_, hv, by rw [hdq]; rfl⟩
    rw [beq_eq_false_iff_ne]
    intro h0
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, hwq, BitVec.toNat_ofNat] at h1
    omega

set_option maxHeartbeats 8000000 in
theorem r_top {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) (n : Nat) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V n x R ra t).Region ((splitBelow V n).Outcome 0 x R ra t) (.top σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, hM⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd, hwr⟩ := hfr
  obtain ⟨hP, hacc⟩ := hst
  obtain ⟨hbl, hfn, hlb, hrb⟩ := hlp
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hcs : cSlack = 1048576 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 := hsa.2.1
    have h2 := hlimt
    rw [hsp] at h1 h2 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
    omega
  have hr56 : s.regs.rsp.toBitVec.toNat + 56 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
  have h64 := StackArea.below (n := 64) hsa (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h64
  have hbud32 : bud0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [CM]
  rw [← h14, ← h15]
  xrun hk
  refine wpS_callL (F := ?F1) X86WP.tgt_label cs.core ⟨σ, img, vi, x.lo, x.lim⟩ ?hmem hok hvok hls hlim ?hneed ?hargs
    hacc hva h64 hal hdf ?hret ?hend
  case hmem => simp only [LAt]; xent
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hargs =>
    show LArg σ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)) ∧
      LArg σ (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)) ∧ (0 : Nat) + 1048576 % 2 ^ 32 < 2 ^ 63
    rw [byc_zext hlb.1, byc_zext hrb.1]
    exact ⟨hlb, hrb, by decide⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s1 σ1 img1 vi1 o hrun1 hres1 hpost1
    rw [callEntry_rdi, callEntry_rsi, callEntry_rdx, callEntry_rcx] at hrun1
    simp only [afterCall] at hres1
    dsimp only at hrun1 hres1 hpost1
    replace hrun1 : leqCoreLHF2 Level.defaultFuel (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat
      (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat 0 σ = .ok (o, σ1) := hrun1
    rw [byc_zext hlb.1, byc_zext hrb.1] at hrun1
    have hC1t : LPost V t.regs.r14.toBitVec σ σ1 img img1 vi1 := by rw [← h14]; exact hpost1
    have hacc1 := LPost.acc hpost1 hacc
    have hacc1t : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 := by rw [← h14, ← h15]; exact hacc1
    have hfr1 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
        s'.df = false → Kept t s' → Fr x t s' := by
      intro s' e1 e2 e3 e4 e5
      exact ⟨by rw [e1]; exact hsp, by rw [e1]; exact hal, e2.trans h14, e3.trans h15, e4, e5, hlim, hlimt, hsa,
        by rw [e1]; exact hrd, by rw [e1]; exact hwr⟩
    simp only [LAt]
    rcases o with _ | _ | _
    ·
      have hx2 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hres1]; rfl
      have hne : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false := by rw [hx2]; rfl
      have hgt : (1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = true := by rw [hx2]; rfl
      xrun hk
      any_goals try exact absurd (‹(1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = false›.symm.trans hgt) Bool.false_ne_true
      xend
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, h14, h15, rfl, hkept⟩,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
    ·
      have hx0 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hres1]; rfl
      have hne : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false := by rw [hx0]; rfl
      have hgt : (1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = false := by rw [hx0]; rfl
      obtain ⟨lU, hlU⟩ := Option.isSome_iff_exists.mp hlb.2
      obtain ⟨lV, hlV⟩ := Option.isSome_iff_exists.mp hrb.2
      have hlU1 := decodeL_ext hpost1.ext hlU
      have hlV1 := decodeL_ext hpost1.ext hlV
      have hpl : pivotAtLH σ1.store s.regs.rbx.toBitVec.toNat =
          pivotLH σ1.store false lU s.regs.rbx.toBitVec.toNat := by unfold pivotAtLH; rw [hlU1]
      have hpr : pivotAtLH σ1.store s.regs.rbp.toBitVec.toNat =
          pivotLH σ1.store false lV s.regs.rbp.toBitVec.toNat := by unfold pivotAtLH; rw [hlV1]
      have hub : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat % 2 ^ 32 =
          s.regs.rbx.toBitVec.toNat := by rw [byc_zext hlb.1, Nat.mod_eq_of_lt hlb.1]
      have huc : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat % 2 ^ 32 =
          s.regs.rbp.toBitVec.toNat := by rw [byc_zext hrb.1, Nat.mod_eq_of_lt hrb.1]
      xrun hk
      any_goals try exact absurd (hgt.symm.trans ‹(1#32).ult (BitVec.setWidth 32 s1.regs.rax.toBitVec) = true›) Bool.false_ne_true
      refine wpS_callP (F := ?F2) X86WP.tgt_label cs.pivot ⟨σ1, img1, vi1, x.lo, x.lim⟩ s.regs.rbx.toBitVec.toNat lU
        false ?hmem hpost1.imgOK hub rfl hlU1 hlim hlo8 hacc1 h64 hal rfl ?hret ?hend
      case hmem => simp only [LAt]; xent
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
      case hret =>
        intro s2 hr2
        simp only [afterCall] at hr2
        simp only [LAt]
        rcases pivot_code hpost1.imgOK hlU1 hr2 with ⟨hpn, hz2⟩ | ⟨q, p, hps, hwq, hq32, hnz, hvq, hdq⟩
        · xrun hk
          refine wpS_callP (F := ?F3) X86WP.tgt_label cs.pivot ⟨σ1, img1, vi1, x.lo, x.lim⟩
            s.regs.rbp.toBitVec.toNat lV false ?hmem hpost1.imgOK huc rfl hlV1 hlim hlo8 hacc1 h64 hal rfl ?hret ?hend
          case hmem => simp only [LAt]; xent
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
              ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
          case hret =>
            intro s3 hr3
            simp only [afterCall] at hr3
            simp only [LAt]
            rcases pivot_code hpost1.imgOK hlV1 hr3 with ⟨hpn3, hz3⟩ | ⟨q, p, hps, hwq, hq32, hnz, hvq, hdq⟩
            ·
              have hr30 : s3.regs.rax.toBitVec.toNat = ocode (some false) := by rw [hr3, hpn3]; rfl
              have hMn := hM.trans (split_none hrun1 (by rw [hpl, hpr, hpn, hpn3]; rfl))
              xrun hk stops ["lvl_leq_split__out"]
              intro m' hm'
              refine out_runs hk _ (hfr1 _ rfl rfl rfl rfl hkept) ⟨hP.trans hC1t, hacc1t⟩ hMn hr30 ?_
              simp only [CM]
              rw [← h14, ← h15]
              xsep hm'
            · xrun hk stops ["lvl_leq_split__do"]
              xcut (.dob σ1 img1 vi1)
              · refine ⟨hfr1 _ rfl rfl rfl rfl hkept, ⟨hP.trans hC1t, hacc1t⟩,
                  ⟨hbl, hfn, larg_ext hpost1.ext hlb, larg_ext hpost1.ext hrb⟩, p, ?_, ?_, ?_, ?_⟩
                · show s3.regs.rax.toBitVec.toNat < 2 ^ 32; omega
                · show σ1.store.viewL? s3.regs.rax.toBitVec.toNat = _; rw [hwq]; exact hvq
                · show (σ1.store.decodeL s3.regs.rax.toBitVec.toNat).isSome; rw [hwq]; exact hdq
                · intro f hf
                  show M0 x t = splitRest f s3.regs.rax.toBitVec.toNat p s.regs.rbx.toBitVec.toNat
                    s.regs.rbp.toBitVec.toNat σ1
                  rw [hwq, hM, show s.regs.r12.toBitVec.toNat = f + 1 from hf]
                  exact split_some hrun1 (by rw [hpl, hpr, hpn, hps]; rfl) hvq
              · simp only [CM]
                rw [← h14, ← h15]
                xsep hm
              · show 4 * s.regs.r12.toBitVec.toNat + 1 < 4 * s.regs.r12.toBitVec.toNat + 2
                omega
        · xrun hk stops ["lvl_leq_split__do"]
          xcut (.dob σ1 img1 vi1)
          · refine ⟨hfr1 _ rfl rfl rfl rfl hkept, ⟨hP.trans hC1t, hacc1t⟩,
              ⟨hbl, hfn, larg_ext hpost1.ext hlb, larg_ext hpost1.ext hrb⟩, p, ?_, ?_, ?_, ?_⟩
            · show s2.regs.rax.toBitVec.toNat < 2 ^ 32; omega
            · show σ1.store.viewL? s2.regs.rax.toBitVec.toNat = _; rw [hwq]; exact hvq
            · show (σ1.store.decodeL s2.regs.rax.toBitVec.toNat).isSome; rw [hwq]; exact hdq
            · intro f hf
              show M0 x t = splitRest f s2.regs.rax.toBitVec.toNat p s.regs.rbx.toBitVec.toNat
                s.regs.rbp.toBitVec.toNat σ1
              rw [hwq, hM, show s.regs.r12.toBitVec.toNat = f + 1 from hf]
              exact split_some hrun1 (by rw [hpl, hpr, hps]; rfl) hvq
          · simp only [CM]
            rw [← h14, ← h15]
            xsep hm
          · show 4 * s.regs.r12.toBitVec.toNat + 1 < 4 * s.regs.r12.toBitVec.toNat + 2
            omega
    ·
      have hx1 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hres1]; rfl
      have hMt := hM.trans (split_true hrun1)
      xrun hk stops ["lvl_leq_split__out"]
      intro m' hm'
      refine out_runs hk _ (hfr1 _ rfl rfl rfl rfl hkept) ⟨hP.trans hC1t, hacc1t⟩ hMt hres1 ?_
      simp only [CM]
      rw [← h14, ← h15]
      xsep hm'

/-! ## The two halves -/

set_option maxHeartbeats 8000000 in
theorem r_dob {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) (n : Nat)
    (hrec : (splitBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) (x : LArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) :
    (cuts V (n + 1) x R ra t).Region ((splitBelow V (n + 1)).Outcome 0 x R ra t) (.dob σ img vi) := by
  xenter hk
  obtain ⟨hfr, hst, hlp, p, hq32, hvq, hdq, hMf⟩ := hpre
  have hfr' := hfr
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hlim, hlimt, hsa, hrd, hwr⟩ := hfr
  obtain ⟨hP, hacc⟩ := hst
  obtain ⟨hbl, hfn, hlb, hrb⟩ := hlp
  have hok := hP.imgOK
  have hvok := hP.tabs
  have hva := hP.tacc
  have hls := hP.ls
  rw [← h14, ← h15] at hacc
  rw [← h14] at hva
  have hcs : cSlack = 1048576 := rfl
  have hsN : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 := hsa.2.1
    have h2 := hlimt
    rw [hsp] at h1 h2 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
    omega
  have hr56 : s.regs.rsp.toBitVec.toNat + 56 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
  have h64 := StackArea.below (n := 64) hsa (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h64
  have hbud32 : bud0 t < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨P, hpN, hpq, hqd⟩ := byc_param hvq hdq
  obtain ⟨hlenq, -, hfoq, -⟩ := lnodeI hok hvq
  replace hfoq : u64At img.us (s.regs.rax.toBitVec.toNat + 2) = pack p 0 := hfoq
  have hrB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := RdOK.of_wr hacc.2.1
  have hjq : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2 < img.us.length := by
    rw [byc_zext hq32]; omega
  have hp32 : @LT.lt Nat instLTNat p (2 ^ 32) := by
    have : @LT.lt Nat instLTNat p s.regs.rax.toBitVec.toNat := hpq
    omega
  have hpW : (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32).toNat = p := by
    rw [byc_zext hq32]
    exact ConLecheX86.Prove.Store.unit_nat (u64At_pack hfoq hp32 (by decide)).1 hp32
  simp only [CM, LCells, StoreCells2]
  rw [← h14, ← h15, byc_split24 (by omega)]
  have h12n : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = s.regs.r12.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  rcases hf : s.regs.r12.toBitVec.toNat with _ | f
  ·
    have hlt : (BitVec.setWidth 32 s.regs.r12.toBitVec).ult 1#32 = true := by
      simp only [BitVec.ult, h12n, hf]; decide
    xrun hk
    any_goals try exact absurd (‹(BitVec.setWidth 32 s.regs.r12.toBitVec).ult 1#32 = false›.symm.trans hlt) Bool.false_ne_true
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, h14, h15, hdf, hkept⟩,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm⟩
  have hM := hMf f hf
  have hlt : (BitVec.setWidth 32 s.regs.r12.toBitVec).ult 1#32 = false := by
    simp only [BitVec.ult, h12n, hf, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hb12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat = f := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, h12n, hf, BitVec.toNat_ofNat]; omega
  have hb12 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat % 2 ^ 32 = f := by
    rw [hb12']; omega
  xrun hk
  any_goals try exact absurd (hlt.symm.trans ‹(BitVec.setWidth 32 s.regs.r12.toBitVec).ult 1#32 = true›) Bool.false_ne_true
  have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  refine wpS_callMk (F := ?F1) X86WP.tgt_label cs.mkZero ⟨σ.store, img, vi⟩ x.lim x.lo ?hmem hok hvok trivial hlo8
    hacc hva h64 hal hdf ?hret ?hend
  case hmem =>
    simp only [LAt, LCells, StoreCells2]
    xent
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s1 st1 img1 vi1 hz1 hok1 hvok1 hva1 hg1 hfz1
    simp only [afterCall] at hz1 hfz1
    dsimp only at hva1 hg1
    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
    xrun hk
    obtain ⟨-, hx1, hdz1⟩ := ConLecheX86.Link.mkLZero2_spec hok.wf hz1
    have hP1 := LPost.intern (v := .zero) hls hok trivial hz1 hok1 hvok1 hva1 hg1 hfz1
    have hz32 := decodeL_lt32 hok1 hdz1
    obtain ⟨lU, hlU⟩ := Option.isSome_iff_exists.mp hlb.2
    have hlU1 := decodeL_ext hx1 hlU
    have hpN1 := decodeN_ext hx1 hpN
    have hzW : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = s1.regs.rax.toBitVec.toNat := by
      simp only [BitVec.toNat_setWidth]; omega
    refine wpS_callSub (F := ?F2) X86WP.tgt_label cs.subst
      ⟨st1, img1, vi1, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)],
        .ext 0, .ext 1, [p], [s1.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
      ?hmem hok1 hvok1 (byc_lists_ok rfl hpW hzW (by rw [hdz1]; rfl) (by omega)) (byc_regs rfl rfl) ?hu hlim
      ?hneed (LPost.acc hP1 hacc) hva1 ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
    case hmem =>
      simp only [LAt, LCells, StoreCells2]
      rw [← bycW_cells]
      xent
    case hu =>
      show (st1.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat).isSome
      rw [byc_zext hlb.1, hlU1]; rfl
    case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s2 st2 img2 vi2 hs2 hok2 hvok2 hva2 hst2
      simp only [afterCall] at hs2
      dsimp only at hs2 hva2 hst2
      rw [byc_zext hlb.1] at hs2
      obtain ⟨hP2', hd2'⟩ := LPost.subst (σ := { σ with store := st1 }) hP1.ls hP1.imgOK hpN1 hdz1 hlU1 hs2 hok2
        hvok2 hva2 hst2
      have hh132 := decodeL_lt32 hok2 hd2'
      have hC2' := hP1.trans hP2'
      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
      xrun hk
      refine wpS_callL (F := ?F3) X86WP.tgt_label cs.simp ⟨{ σ with store := st2 }, img2, vi2, x.lo, x.lim⟩ ?hmem
        hok2 hvok2 hP2'.ls hlim ?hneed ?hargs (LPost.acc hC2' hacc) hva2 h64 hal rfl ?hret ?hend
      case hmem =>
        simp only [LAt, LCells, StoreCells2]
        xent
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hargs =>
        show LArg { σ with store := st2 } (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec))
        rw [byc_zext hh132]
        exact ⟨hh132, by rw [hd2']; rfl⟩
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
      case hret =>
        intro s3 σ2 img3 vi3 v3 hrun3 hres3 hpost3
        rw [callEntry_rdi] at hrun3 hres3
        simp only [afterCall] at hres3
        dsimp only at hrun3 hres3 hpost3
        obtain ⟨hrax3, l1, -, hdl0⟩ := hres3
        rw [byc_zext hh132] at hrun3
        subst hrax3
        have hl032 := decodeL_lt32 hpost3.imgOK hdl0
        have hC2 := hC2'.trans hpost3
        simp only [LAt, LCells, StoreCells2, sepConj_assoc]
        xrun hk
        obtain ⟨lV, hlV⟩ := Option.isSome_iff_exists.mp hrb.2
        have hlV2 := decodeL_ext hC2.ext hlV
        have hpN2 := decodeN_ext hC2.ext hpN
        have hdz2 := decodeL_ext (hP2'.ext.trans hpost3.ext) hdz1
        refine wpS_callSub (F := ?F4) X86WP.tgt_label cs.subst
          ⟨σ2.store, img3, vi3, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec)], .ext 0, .ext 1, [p], [s1.regs.rax.toBitVec.toNat]⟩,
            x.lim, x.lo⟩
          ?hmem hpost3.imgOK hpost3.tabs (byc_lists_ok rfl hpW hzW (by rw [hdz2]; rfl) (by omega)) (byc_regs rfl rfl)
          ?hu hlim ?hneed (LPost.acc hC2 hacc) hpost3.tacc ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
        case hmem =>
          simp only [LAt, LCells, StoreCells2]
          xent
        case hu =>
          show (σ2.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat).isSome
          rw [byc_zext hrb.1, hlV2]; rfl
        case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
            ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
        case hret =>
          intro s4 st4 img4 vi4 hs4 hok4 hvok4 hva4 hst4
          simp only [afterCall] at hs4
          dsimp only at hs4 hva4 hst4
          rw [byc_zext hrb.1] at hs4
          obtain ⟨hP3', hd3'⟩ := LPost.subst (σ := σ2) hpost3.ls hpost3.imgOK hpN2 hdz2 hlV2 hs4 hok4
            hvok4 hva4 hst4
          have hh232 := decodeL_lt32 hok4 hd3'
          have hC3' := hC2.trans hP3'
          simp only [LAt, LCells, StoreCells2, sepConj_assoc]
          xrun hk
          refine wpS_callL (F := ?F5) X86WP.tgt_label cs.simp ⟨{ σ2 with store := st4 }, img4, vi4, x.lo, x.lim⟩
            ?hmem hok4 hvok4 hP3'.ls hlim ?hneed ?hargs (LPost.acc hC3' hacc) hva4 h64 hal rfl ?hret ?hend
          case hmem =>
            simp only [LAt, LCells, StoreCells2]
            xent
          case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hargs =>
            show LArg { σ2 with store := st4 } (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec))
            rw [byc_zext hh232]
            exact ⟨hh232, by rw [hd3']; rfl⟩
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
              ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
          case hret =>
            intro s5 σ3 img5 vi5 v5 hrun5 hres5 hpost5
            rw [callEntry_rdi] at hrun5 hres5
            simp only [afterCall] at hres5
            dsimp only at hrun5 hres5 hpost5
            obtain ⟨hrax5, l2, -, hdr0⟩ := hres5
            rw [byc_zext hh232] at hrun5
            subst hrax5
            have hr032 := decodeL_lt32 hpost5.imgOK hdr0
            have hC3 := hC3'.trans hpost5
            simp only [LAt, LCells, StoreCells2, sepConj_assoc]
            xrun hk
            have hdl03 := decodeL_ext (hP3'.ext.trans hpost5.ext) hdl0
            refine wpS_callL (F := ?F6) X86WP.tgt_label hrec ⟨σ3, img5, vi5, x.lo, x.lim⟩ ?hmem hpost5.imgOK
              hpost5.tabs hpost5.ls hlim ?hneed ?hargs (LPost.acc hC3 hacc) hpost5.tacc h64 hal rfl ?hret ?hend
            case hmem =>
              simp only [LAt, LCells, StoreCells2]
              xent
            case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
            case hargs =>
              show (LArg σ3 (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)) ∧
                LArg σ3 (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec))) ∧
                (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat % 2 ^ 32 < n
              rw [byc_zext hl032, byc_zext hr032, hb12]
              exact ⟨⟨⟨hl032, by rw [hdl03]; rfl⟩, ⟨hr032, by rw [hdr0]; rfl⟩⟩, by omega⟩
            case hend =>
              intro ra' a' s' hends hm'
              exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
            case hret =>
              intro s6 σ4 img6 vi6 o hrun6 hres6 hpost6
              rw [callEntry_rdi, callEntry_rsi, callEntry_rcx] at hrun6
              simp only [afterCall] at hres6
              dsimp only at hrun6 hres6 hpost6
              rw [byc_zext hl032, byc_zext hr032, hb12] at hrun6
              have hC4 := hC3.trans hpost6
              simp only [LAt, LCells, StoreCells2, sepConj_assoc]
              have hC4t : LPost V t.regs.r14.toBitVec σ σ4 img img6 vi6 := by rw [← h14]; exact hC4
              have hacc4 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img6 := by
                rw [← h14, ← h15]; exact LPost.acc hC4 hacc
              obtain ⟨b, rfl⟩ := split_isSome hrun6
              cases b with
              | false =>
                have hM4 := hM.trans (rest_stop (q := s.regs.rax.toBitVec.toNat) hz1 hs2 hrun3 hs4 hrun5 hrun6)
                have hax0 : BitVec.setWidth 32 s6.regs.rax.toBitVec = 0#32 := by
                  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hres6]; rfl
                xrun hk stops ["lvl_leq_split__out"]
                intro m' hm'
                refine out_runs hk _ ⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr⟩
                  ⟨hP.trans hC4t, hacc4⟩ hM4 hres6 ?_
                refine SepProp.Satisfies.mono (entails_trans ?_ (split_cm
                  (W := bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s1.regs.rax.toBitVec))
                  (r := s.regs.rsp.toBitVec) (c := BitVec.setWidth 32 s3.regs.rax.toBitVec) (by omega))) hm'
                simp only [LCells, StoreCells2]
                rw [← h14, ← h15]
                xent
              | true =>
              have hax1 : (BitVec.setWidth 32 s6.regs.rax.toBitVec == 0#32) = false := by
                rw [beq_eq_false_iff_ne]
                intro h0
                have h1 := congrArg BitVec.toNat h0
                rw [BitVec.toNat_setWidth, hres6] at h1
                exact absurd h1 (by decide)
              xrun hk
              have hq4 := decodeL_ext hC4.ext hqd
              refine wpS_callMk (F := ?F7) X86WP.tgt_label cs.mkSucc ⟨σ4.store, img6, vi6⟩ x.lim x.lo ?hmem
                hpost6.imgOK hpost6.tabs ?hneed hlo8 (LPost.acc hC4 hacc) hpost6.tacc h64 hal rfl ?hret ?hend
              case hmem =>
                simp only [LAt, LCells, StoreCells2]
                xent
              case hneed =>
                show (σ4.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat).isSome
                rw [byc_zext hq32, hq4]; rfl
              case hend =>
                intro ra' a' s' hends hm'
                exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                  ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
              case hret =>
                intro s7 st7 img7 vi7 hm7 hok7 hvok7 hva7 hg7 hf7
                rw [callEntry_rdi] at hm7
                simp only [afterCall] at hm7 hf7
                dsimp only at hm7 hva7 hg7 hf7
                rw [byc_zext hq32] at hm7
                obtain ⟨-, hx7, hdsq⟩ := ConLecheX86.Link.mkLSucc2_spec hpost6.imgOK.wf hq4 hm7
                have hP5 := LPost.intern (v := .succ s.regs.rax.toBitVec.toNat) hpost6.ls hpost6.imgOK
                  (by show (σ4.store.decodeL _).isSome; rw [hq4]; rfl) hm7 hok7 hvok7 hva7 hg7 hf7
                have hsq32 := decodeL_lt32 hok7 hdsq
                have hC5 := hC4.trans hP5
                have hx47 : σ.store.Ext st7 := hC4.ext.trans hx7
                have hlU7 := decodeL_ext hx47 hlU
                have hpN7 := decodeN_ext hx47 hpN
                have hsqW : (BitVec.setWidth 32 s7.regs.rax.toBitVec).toNat = s7.regs.rax.toBitVec.toNat := by
                  simp only [BitVec.toNat_setWidth]; omega
                simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                rw [← bycW_cells]
                simp only [sepConj_assoc]
                xrun hk
                refine wpS_callSub (F := ?F8) X86WP.tgt_label cs.subst
                  ⟨st7, img7, vi7, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec)], .ext 0, .ext 1, [p],
                    [s7.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
                  ?hmem hok7 hvok7 (byc_lists_ok rfl hpW hsqW (by rw [hdsq]; rfl) (by omega)) (byc_regs rfl rfl)
                  ?hu hlim ?hneed (LPost.acc hC5 hacc) hva7 ?hLacc h64 hal rfl ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
                case hmem =>
                  simp only [LAt, LCells, StoreCells2]
                  rw [← bycW_cells]
                  xent
                case hu =>
                  show (st7.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat).isSome
                  rw [byc_zext hlb.1, hlU7]; rfl
                case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
                case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
                case hend =>
                  intro ra' a' s' hends hm'
                  exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                    ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                case hret =>
                  intro s8 st8 img8 vi8 hs8 hok8 hvok8 hva8 hst8
                  simp only [afterCall] at hs8
                  dsimp only at hs8 hva8 hst8
                  rw [byc_zext hlb.1] at hs8
                  obtain ⟨hP6', hd6'⟩ := LPost.subst (σ := { σ4 with store := st7 }) hP5.ls hP5.imgOK hpN7 hdsq hlU7
                    hs8 hok8 hvok8 hva8 hst8
                  have hh332 := decodeL_lt32 hok8 hd6'
                  have hC6' := hC5.trans hP6'
                  simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                  xrun hk
                  refine wpS_callL (F := ?F9) X86WP.tgt_label cs.simp ⟨{ σ4 with store := st8 }, img8, vi8, x.lo, x.lim⟩
                    ?hmem hok8 hvok8 hP6'.ls hlim ?hneed ?hargs (LPost.acc hC6' hacc) hva8 h64 hal rfl ?hret ?hend
                  case hmem =>
                    simp only [LAt, LCells, StoreCells2]
                    xent
                  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
                  case hargs =>
                    show LArg { σ4 with store := st8 } (BitVec.setWidth 64 (BitVec.setWidth 32 s8.regs.rax.toBitVec))
                    rw [byc_zext hh332]
                    exact ⟨hh332, by rw [hd6']; rfl⟩
                  case hend =>
                    intro ra' a' s' hends hm'
                    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                  case hret =>
                    intro s9 σ6 img9 vi9 v9 hrun9 hres9 hpost9
                    rw [callEntry_rdi] at hrun9 hres9
                    simp only [afterCall] at hres9
                    dsimp only at hrun9 hres9 hpost9
                    obtain ⟨hrax9, l3, -, hdls⟩ := hres9
                    rw [byc_zext hh332] at hrun9
                    subst hrax9
                    have hls32 := decodeL_lt32 hpost9.imgOK hdls
                    have hC6 := hC6'.trans hpost9
                    simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                    xrun hk
                    have hlV6 := decodeL_ext hC6.ext hlV
                    have hpN6 := decodeN_ext hC6.ext hpN
                    have hdsq6 := decodeL_ext (hP6'.ext.trans hpost9.ext) hdsq
                    refine wpS_callSub (F := ?F10) X86WP.tgt_label cs.subst
                      ⟨σ6.store, img9, vi9, ⟨s.regs.rsp.toBitVec, [bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec)], .ext 0, .ext 1, [p],
                        [s7.regs.rax.toBitVec.toNat]⟩, x.lim, x.lo⟩
                      ?hmem hpost9.imgOK hpost9.tabs (byc_lists_ok rfl hpW hsqW (by rw [hdsq6]; rfl) (by omega))
                      (byc_regs rfl rfl) ?hu hlim ?hneed (LPost.acc hC6 hacc) hpost9.tacc ?hLacc h64 hal rfl
                      ?hret ?hend rfl rfl ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
                    case hmem =>
                      simp only [LAt, LCells, StoreCells2]
                      xent
                    case hu =>
                      show (σ6.store.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat).isSome
                      rw [byc_zext hrb.1, hlV6]; rfl
                    case hneed => show x.lo.toNat + 32 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
                    case hLacc => exact ⟨RdOK.within hrd (by simp), trivial, trivial⟩
                    case hend =>
                      intro ra' a' s' hends hm'
                      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                    case hret =>
                      intro s10 st10 img10 vi10 hs10 hok10 hvok10 hva10 hst10
                      simp only [afterCall] at hs10
                      dsimp only at hs10 hva10 hst10
                      rw [byc_zext hrb.1] at hs10
                      obtain ⟨hP7', hd7'⟩ := LPost.subst (σ := σ6) hpost9.ls hpost9.imgOK hpN6 hdsq6 hlV6 hs10 hok10
                        hvok10 hva10 hst10
                      have hh432 := decodeL_lt32 hok10 hd7'
                      have hC7' := hC6.trans hP7'
                      simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                      xrun hk
                      refine wpS_callL (F := ?F11) X86WP.tgt_label cs.simp
                        ⟨{ σ6 with store := st10 }, img10, vi10, x.lo, x.lim⟩
                        ?hmem hok10 hvok10 hP7'.ls hlim ?hneed ?hargs (LPost.acc hC7' hacc) hva10 h64 hal rfl ?hret ?hend
                      case hmem =>
                        simp only [LAt, LCells, StoreCells2]
                        xent
                      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
                      case hargs =>
                        show LArg { σ6 with store := st10 } (BitVec.setWidth 64 (BitVec.setWidth 32 s10.regs.rax.toBitVec))
                        rw [byc_zext hh432]
                        exact ⟨hh432, by rw [hd7']; rfl⟩
                      case hend =>
                        intro ra' a' s' hends hm'
                        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
                          ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
                      case hret =>
                        intro s11 σ7 img11 vi11 v11 hrun11 hres11 hpost11
                        rw [callEntry_rdi] at hrun11 hres11
                        simp only [afterCall] at hres11
                        dsimp only at hrun11 hres11 hpost11
                        obtain ⟨hrax11, l4, -, hdrs⟩ := hres11
                        rw [byc_zext hh432] at hrun11
                        subst hrax11
                        have hrs32 := decodeL_lt32 hpost11.imgOK hdrs
                        have hC7 := hC7'.trans hpost11
                        simp only [LAt, LCells, StoreCells2, sepConj_assoc]
                        xrun hk
                        have hM7 := hM.trans (rest_go (q := s.regs.rax.toBitVec.toNat) hz1 hs2 hrun3 hs4 hrun5 hrun6
                          hm7 hs8 hrun9 hs10 hrun11)
                        have hC7t : LPost V t.regs.r14.toBitVec σ σ7 img img11 vi11 := by rw [← h14]; exact hC7
                        have hacc7 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img11 := by
                          rw [← h14, ← h15]; exact LPost.acc hC7 hacc
                        have hdls7 := decodeL_ext (hP7'.ext.trans hpost11.ext) hdls
                        xcut (.top σ7 img11 vi11)
                        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hlim, hlimt, hsa, hrd, hwr⟩,
                            ⟨hP.trans hC7t, hacc7⟩, ?_, ?_⟩
                          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat ≤ bud0 t ∧
                              bud0 t < n + 1 ∧
                              LArg σ7 (BitVec.setWidth 64 (BitVec.setWidth 32 s9.regs.rax.toBitVec)) ∧
                              LArg σ7 (BitVec.setWidth 64 (BitVec.setWidth 32 s11.regs.rax.toBitVec))
                            rw [byc_zext hls32, byc_zext hrs32, hb12']
                            exact ⟨by omega, hfn, ⟨hls32, by rw [hdls7]; rfl⟩, ⟨hrs32, by rw [hdrs]; rfl⟩⟩
                          · show M0 x t = leqSplitLHF2
                              (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat
                              (BitVec.setWidth 64 (BitVec.setWidth 32 s9.regs.rax.toBitVec)).toNat
                              (BitVec.setWidth 64 (BitVec.setWidth 32 s11.regs.rax.toBitVec)).toNat σ7
                            rw [byc_zext hls32, byc_zext hrs32, hb12']
                            exact hM7
                        · refine SepProp.Satisfies.mono (entails_trans ?_ (split_cm (r := s.regs.rsp.toBitVec)
                            (W := bycW (img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 2) 0#32) (BitVec.setWidth 32 s7.regs.rax.toBitVec))
                            (c := BitVec.setWidth 32 s9.regs.rax.toBitVec) (by omega))) hm
                          simp only [LCells, StoreCells2]
                          rw [← h14, ← h15]
                          xent
                        · show 4 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec - 1#32)).toNat + 2 <
                            4 * (f + 1) + 1
                          rw [hb12']; omega

/-! ## The whole function, by induction on the budget -/

theorem meets_below {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) :
    ∀ n, (splitBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_split")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2.2.2.2.2.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk cs n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V (n + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry hk (n + 1) x R ra t
        | .top σ img vi => r_top hk cs (n + 1) x R ra t σ img vi
        | .dob σ img vi => r_dob hk cs n hrec x R ra t σ img vi) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl, rfl⟩ hmem

/-- **`lvl_leq_split` meets `splitC`** wherever its code stands in a host program, given its callees' contracts. -/
theorem split_meets_code {k : Nat} {V : Tables2} (hk : XInfixAt code k) (cs : Callees V) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hargs
  exact meets_below hk cs (bud0 t.noMem + 1) x R ra t hcall ⟨h1, h2, h3, h4, h5, h6, Nat.lt_succ_self _⟩ hacc hstk

/-- **`lvl_leq_split` meets `splitC`** in a program that holds the whole file `lvl_leq_split.s` (`lvl_leq_split`, then
`lvl_pivot`), given the contracts of the functions the file calls into. -/
theorem split_meets_file {k : Nat} {V : Tables2} (hk : XInfixAt (code ++ Pivot.code) k)
    (hcore : (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core"))
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  split_meets_code hk.append_left ⟨hcore, Pivot.pC_meets_code hk.append_right, hsimp, hsubst, hzero, hsucc⟩

set_option maxRecDepth 16384 in
/-- The blocks are the reader's reading of `lvl_leq_split.s`. -/
theorem code_eq_text : code ++ Pivot.code = ConLecheX86.Text.Version14.fn.lvl_leq_split := by rfl

/-- `split_meets_file` for the code read from the pinned text. -/
theorem lvl_leq_split_meets_of {k : Nat} {V : Tables2} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_leq_split k)
    (hcore : (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core"))
    (hsimp : (simpC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hsubst : (lvlSubstMC V).Meets 0 (Kraken.Labels.label! "lvl_subst_m"))
    (hzero : (mkLZeroVC V).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) :
    (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split") :=
  split_meets_file (code_eq_text ▸ hk) hcore hsimp hsubst hzero hsucc

end ConLecheX86.F2.Prove.Lvl.Split
