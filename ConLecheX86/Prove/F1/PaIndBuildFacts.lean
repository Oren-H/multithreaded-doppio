import ConLecheX86.Prove.F1.LpsFacts
import ConLecheX86.F2.Prove.F1.OwnRec
import ConLecheX86.Prove.F1.Mixed
import ConLecheX86.Prove.F1.PaPush
import ConLecheX86.Prove.F1.Blocks

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

/-- `pa_ind_build:` (14 instructions). -/
def b_entry : Program := ⸨prog|
pa_ind_build:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %r13
  movq 24(%r13), %rax
  orq 40(%r13), %rax
  orq 56(%r13), %rax
  shrq $16, %rax
  jne cl_decline
  xorl %eax, %eax
  movq 48(%r13), %rcx
  movq 56(%r13), %rdx⸩

/-- `pa_ind_build__sum:` (10 instructions). -/
def b_sum : Program := ⸨prog|
pa_ind_build__sum:
  testq %rdx, %rdx
  je pa_ind_build__room
  movq 104(%rcx), %rsi
  movq %rsi, %rdi
  shrq $32, %rdi
  jne cl_decline
  addq %rsi, %rax
  addq $120, %rcx
  subq $1, %rdx
  jmp pa_ind_build__sum⸩

/-- `pa_ind_build__room:` (24 instructions). -/
def b_room : Program := ⸨prog|
pa_ind_build__room:
  movq 24(%r13), %rcx
  addq 40(%r13), %rcx
  addq 56(%r13), %rcx
  leaq (%rax,%rcx,2), %rax
  leaq 1(%rax,%rax), %rax
  movq 1120(%r14), %rcx
  movq %rcx, (%rsp)
  addq %rcx, %rax
  cmpq 1128(%r14), %rax
  ja cl_exhausted
  movq %rax, 1120(%r14)
  movq 1112(%r14), %rax
  leaq (%rax,%rcx,8), %r12
  movq 40(%r13), %rax
  shlq $16, %rax
  movq 56(%r13), %rcx
  shlq $32, %rcx
  orq %rcx, %rax
  orq 24(%r13), %rax
  movq %rax, (%r12)
  addq $8, %r12
  movq 16(%r13), %rbx
  movq 24(%r13), %rbp⸩

/-- `pa_ind_build__ty:` (26 instructions). -/
def b_ty : Program := ⸨prog|
pa_ind_build__ty:
  testq %rbp, %rbp
  je pa_ind_build__ct0
  movq 64(%rbx), %rdi
  movq 72(%rbx), %rsi
  callq pa_lps
  shlq $32, %rax
  orq 80(%rbx), %rax
  movq %rax, 8(%r12)
  movq 112(%rbx), %rax
  movq %rax, 16(%r12)
  movq $0, 24(%r12)
  movl $1, %eax
  movq 0(%rbx), %rcx
  andl $63488, %ecx
  cmpl $63488, %ecx
  jne pa_ind_build__tyw0
  orq $256, %rax
  imulq $512, 120(%rbx), %rcx
  orq %rcx, %rax
  imulq $1024, 128(%rbx), %rcx
  orq %rcx, %rax
  imulq $2048, 136(%rbx), %rcx
  orq %rcx, %rax
  imulq $4096, 144(%rbx), %rcx
  orq %rcx, %rax
  imulq $8192, 152(%rbx), %rcx
  orq %rcx, %rax⸩

/-- `pa_ind_build__tyw0:` (5 instructions). -/
def b_tyw0 : Program := ⸨prog|
pa_ind_build__tyw0:
  movq %rax, (%r12)
  addq $32, %r12
  addq $160, %rbx
  subq $1, %rbp
  jmp pa_ind_build__ty⸩

/-- `pa_ind_build__ct0:` (2 instructions). -/
def b_ct0 : Program := ⸨prog|
pa_ind_build__ct0:
  movq 824(%r14), %rbx
  movq 40(%r13), %rbp⸩

/-- `pa_ind_build__ct:` (27 instructions). -/
def b_ct : Program := ⸨prog|
pa_ind_build__ct:
  testq %rbp, %rbp
  je pa_ind_build__rc0
  movq 0(%rbx), %rcx
  movq 32(%rcx), %rdi
  movq 40(%rcx), %rsi
  callq pa_lps
  movq 0(%rbx), %rcx
  shlq $32, %rax
  orq 48(%rcx), %rax
  movq %rax, 8(%r12)
  movq 8(%rbx), %rax
  imulq $160, %rax, %rax
  addq 16(%r13), %rax
  movq 80(%rax), %rax
  shlq $32, %rax
  orq 72(%rcx), %rax
  movq %rax, 16(%r12)
  movq 56(%rcx), %rax
  shlq $32, %rax
  orq 64(%rcx), %rax
  movq %rax, 24(%r12)
  movq $2, (%r12)
  addq $32, %r12
  addq $16, %rbx
  subq $1, %rbp
  jmp pa_ind_build__ct⸩

/-- `pa_ind_build__rc0:` (2 instructions). -/
def b_rc0 : Program := ⸨prog|
pa_ind_build__rc0:
  movq 48(%r13), %rbx
  movq 56(%r13), %rbp⸩

/-- `pa_ind_build__rc:` (29 instructions). -/
def b_rc : Program := ⸨prog|
pa_ind_build__rc:
  testq %rbp, %rbp
  je pa_ind_build__decl
  movq 88(%rbx), %rax
  addq 80(%rbx), %rax
  addq 72(%rbx), %rax
  movq %rax, %rcx
  addq 64(%rbx), %rcx
  movq %rcx, %rdx
  shrq $32, %rdx
  jne cl_decline
  shlq $32, %rax
  orq %rcx, %rax
  movq %rax, 24(%r12)
  movq 40(%rbx), %rdi
  movq 48(%rbx), %rsi
  callq pa_lps
  shlq $32, %rax
  orq 56(%rbx), %rax
  movq %rax, 8(%r12)
  movq 104(%rbx), %rsi
  movq %rsi, %rax
  shlq $32, %rax
  orq 112(%rbx), %rax
  movq %rax, 16(%r12)
  imulq $256, 32(%rbx), %rax
  orq $3, %rax
  movq %rax, (%r12)
  addq $32, %r12
  movq 96(%rbx), %rdx⸩

/-- `pa_ind_build__ru:` (11 instructions). -/
def b_ru : Program := ⸨prog|
pa_ind_build__ru:
  testq %rsi, %rsi
  je pa_ind_build__rcn
  movq 16(%rdx), %rax
  shlq $32, %rax
  orq 8(%rdx), %rax
  movq %rax, (%r12)
  movq 24(%rdx), %rax
  movq %rax, 8(%r12)
  addq $16, %r12
  addq $32, %rdx
  subq $1, %rsi
  jmp pa_ind_build__ru⸩

/-- `pa_ind_build__rcn:` (3 instructions). -/
def b_rcn : Program := ⸨prog|
pa_ind_build__rcn:
  addq $120, %rbx
  subq $1, %rbp
  jmp pa_ind_build__rc⸩

/-- `pa_ind_build__decl:` (8 instructions). -/
def b_decl : Program := ⸨prog|
pa_ind_build__decl:
  cmpq $0, 24(%r13)
  je pa_ind_build__empty
  movq 16(%r13), %rax
  movq 104(%rax), %rdi
  movq (%rsp), %rcx
  movq 1112(%r14), %rdx
  movq 16(%rdx,%rcx,8), %rsi
  jmp pa_ind_build__push⸩

/-- `pa_ind_build__empty:` (10 instructions). -/
def b_empty : Program := ⸨prog|
pa_ind_build__empty:
  xorl %esi, %esi
  callq pa_lps
  movq %rax, %rsi
  shlq $32, %rsi
  movq 1024(%r14), %rax
  movl (%rax), %eax
  orq %rax, %rsi
  xorl %edi, %edi
  movq (%rsp), %rcx⸩

/-- `pa_ind_build__push:` (10 instructions). -/
def b_push : Program := ⸨prog|
pa_ind_build__push:
  shlq $32, %rdi
  orq $6, %rdi
  xorl %edx, %edx
  callq pa_push
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b_entry ++ b_sum ++ b_room ++ b_ty ++ b_tyw0 ++ b_ct0 ++ b_ct ++ b_rc0 ++ b_rc ++ b_ru ++
  b_rcn ++ b_decl ++ b_empty ++ b_push

/-- A TYPE member (`indBlockH`'s first map). -/
def tyInfo (p : PState) (w : Nat → Nat) (t : IndTypeRec) : Except Exit CInfoH := do
  pure (CInfoH.indInfo (← cvH p (lpCv w t.cv)) { flags := t.flags })

/-- A CTOR member, with its type's name (`indBlockH`'s second map). -/
def ctInfo (p : PState) (w : Nat → Nat) : IndCtorRec × Handle → Except Exit CInfoH := fun (c, T) => do
  pure (CInfoH.ctorInfo (← cvH p (lpCv w c.cv)) c.numParams c.numFields T)

/-- A rule of a recursor. -/
def ruInfo (p : PState) (ru : RuleRec) : Except Exit RecRuleH := do
  pure (RecRuleH.mk (← lk p.names ru.ctor) ru.nfields .plain (← lk p.exprs ru.rhs))

/-- A REC member (`indBlockH`'s third map). -/
def rcInfo (p : PState) (w : Nat → Nat) (r : IndRecRec) : Except Exit CInfoH := do
  let rules ← r.rules.mapM (ruInfo p)
  pure (CInfoH.recInfo (← cvH p (lpCv w r.cv))
    (r.numParams + r.numMotives + r.numMinors + r.numIndices)
    (r.numParams + r.numMotives + r.numMinors) r.k rules)

theorem indBlockH_eq (p : PState) (w : Nat → Nat) (tys : List IndTypeRec) (cts : List (IndCtorRec × Handle))
    (rcs : List IndRecRec) (nPd : Nat) :
    indBlockH p (tys.map (lpTy w)) (cts.map fun q => (lpCt w q.1, q.2)) (rcs.map (lpRc w)) nPd = (do
      let types ← tys.mapM (tyInfo p w)
      let ctors ← cts.mapM (ctInfo p w)
      let recs ← rcs.mapM (rcInfo p w)
      return .indDecl (types ++ ctors ++ recs) nPd) := by
  simp only [indBlockH, List.mapM_map]
  rfl

/-- validateIndH's `nPd`: the first type's numParams, 0 without a type. -/
def nPdOf (tys : List IndTypeRec) : Nat := (tys.map (·.numParams)).head?.getD 0

/-! ## The rules in RULEBUF -/

/-- A RULE block (4 words at offset `q` of RULEBUF's words `UW`; R0 rows `IU_*`): word 1 the ctor, word 2
nfields, word 3 the rhs. -/
structure RuAt (nm ex : Rsv) (UW : List (BitVec 64)) (q : Nat) (ru : RuleRec) : Prop where
  ctor : nm ru.ctor = some (wn UW (q + 1))
  nfields : wn UW (q + 2) = ru.nfields
  rhs : ex ru.rhs = some (wn UW (q + 3))

/-- The rules of the REC block at offset `o` of INDBUF (`IR_RULES` = words 12, 13): in RULEBUF (`ub ↦₆₄* UW`)
at word offset `q`, 4 words each. -/
def RusAt (nm ex : Rsv) (ub : BitVec 64) (UW IW : List (BitVec 64)) (o : Nat) (r : IndRecRec) : Prop :=
  wn IW (o + 13) = r.rules.length ∧ ∃ q, IW.getD (o + 12) 0#64 = ub + BitVec.ofNat 64 (8 * q) ∧
    q + 4 * r.rules.length ≤ UW.length ∧ ∀ j (hj : j < r.rules.length), RuAt nm ex UW (q + 4 * j) r.rules[j]

/-! ## The contract -/

/-- The ghost values of a call: the parse state, the id maps, the declaration area, LREC's words, INDBUF (base,
words, the TYPE / CTOR / REC blocks' word offsets), LISTBUF, RULEBUF, ORD (base, words), the line's records and
`pi_validate`'s `ordered`. -/
structure Args where
  p : PState
  m : IdImg
  d : DeclImg
  ds : Array DeclH
  LR : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  oc : Nat
  oR : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  ub : BitVec 64
  UW : List (BitVec 64)
  ob : BitVec 64
  OW : List (BitVec 64)
  tys : List IndTypeRec
  cts : List IndCtorRec
  rcs : List IndRecRec
  ord : List (IndCtorRec × Handle)
  /-- a name id's place (the stream's renumbering before the line) -/
  w : Nat → Nat

/-- ORD as `pi_validate`'s post leaves it: entry `k` = the CTOR block of `ord[k]` and the index of
its type, whose name word is `ord[k]`'s second part. -/
structure OrdAt (x : Args) : Prop where
  len : x.ord.length = x.cts.length
  owl : 2 * x.cts.length ≤ x.OW.length
  ent : ∀ k, k < x.cts.length → ∃ y i, ∃ (hy : y < x.cts.length), i < x.tys.length ∧
      x.ord[k]? = some (x.cts[y], wn x.IW (x.o + 20 * i + 10)) ∧
      x.OW.getD (2 * k) 0#64 = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) ∧
      x.OW.getD (2 * k + 1) 0#64 = BitVec.ofNat 64 i

/-- What the caller gives: LREC's words 2..7 the three groups (address, count), the blocks at the resolved maps,
the rules, every count below `2 ^ 32`, ORD, the buffers inside the address space, the maps, the area. -/
structure InOK (x : Args) : Prop where
  lrl : x.LR.length = 12
  w2 : x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o)
  w3 : x.LR.getD 3 0#64 = BitVec.ofNat 64 x.tys.length
  w4 : x.LR.getD 4 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oc)
  w5 : x.LR.getD 5 0#64 = BitVec.ofNat 64 x.cts.length
  w6 : x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oR)
  w7 : x.LR.getD 7 0#64 = BitVec.ofNat 64 x.rcs.length
  tys : TysAt (namesR x.p) (exprsR x.p) x.lb x.LW x.IW x.o x.tys
  cts : CtsAt (namesR x.p) (exprsR x.p) x.lb x.LW x.IW x.oc x.cts
  rcs : RcsAt (namesR x.p) (exprsR x.p) x.lb x.LW x.IW x.oR x.rcs
  rules : ∀ k (hk : k < x.rcs.length), RusAt (namesR x.p) (exprsR x.p) x.ub x.UW x.IW (x.oR + 15 * k) x.rcs[k]
  counts : CountsOK x.tys x.cts x.rcs
  ord : OrdAt x
  ib64 : x.ib.toNat + 8 * x.IW.length < 2 ^ 64
  lb64 : x.lb.toNat + 8 * x.LW.length < 2 ^ 64
  ub64 : x.ub.toNat + 8 * x.UW.length < 2 ^ 64
  ob64 : x.ob.toNat + 8 * x.OW.length < 2 ^ 64
  names : Look x.p.names x.w x.m.nm.cells x.m.cap
  /-- a handle is a word -/
  names32 : ∀ (k h : Nat), x.p.names[k]? = some h → h < 2 ^ 32
  exprs32 : ∀ (k h : Nat), x.p.exprs[k]? = some h → h < 2 ^ 32
  cap32 : x.m.cap ≤ 2 ^ 32
  cap0 : 0 < x.m.cap
  decls : DeclsOK x.ds x.d
  bb64 : x.d.bb.toNat + 8 * x.d.bcap < 2 ^ 64
  tab : x.m.tab.OK

/-- The result: the block of `indBlockH` and its record pushed; the areas' places and capacities unchanged; what the names bits of the records say stays. -/
def BuildOK (x : Args) (d' : DeclImg) : Prop :=
  ∃ dh, indBlockH x.p (x.tys.map (lpTy x.w)) (x.ord.map fun q => (lpCt x.w q.1, q.2)) (x.rcs.map (lpRc x.w)) (nPdOf x.tys) = .ok dh ∧ DeclsOK (x.ds.push dh) d' ∧
    d'.db = x.d.db ∧ d'.cap = x.d.cap ∧ d'.bb = x.d.bb ∧ d'.bcap = x.d.bcap ∧ ∀ st, ConLecheX86.F2.Prove.F1.Masks.OwnW st x.d → ConLecheX86.F2.Prove.F1.Masks.OwnW st d'

def Bufs (x : Args) (S L : BitVec 64) : SepProp :=
  (L ↦₆₄* x.LR) ∗ ((S + 824#64) ↦₆₄ x.ob) ∗ (x.ob ↦₆₄* x.OW) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW) ∗
    (x.ub ↦₆₄* x.UW) ∗ memRegion (S + 4040#64) 4

variable [XHost]

/-- **The contract of `pa_ind_build`.** -/
def buildC : Contract Args where
  pre x t := IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec x.d ∗
    Bufs x t.regs.r14.toBitVec t.regs.rdi.toBitVec
  args x _ := InOK x
  post x t _ := ∃∗ d' : DeclImg, ⌜BuildOK x d'⌝ ∗ (IdCells t.regs.r14.toBitVec x.m ∗
    DeclCells t.regs.r14.toBitVec d' ∗ Bufs x t.regs.r14.toBitVec t.regs.rdi.toBitVec)
  ends _ t a s := GiveUpAt t a s
  acc x t := DeclAcc t.regs.r14.toBitVec x.d ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧
    RdOK t.regs.rdi.toBitVec (8 * x.LR.length) ∧ RdOK x.ob (8 * x.OW.length) ∧ RdOK x.ib (8 * x.IW.length) ∧
    RdOK x.lb (8 * x.LW.length) ∧ RdOK x.ub (8 * x.UW.length) ∧ NamAcc t.regs.r14.toBitVec

omit [XHost] in
/-- An end: every part but the frame `R` dropped into `anyHeap` (any right-nested chain ending in `R`). -/
theorem give_mem {m : DataMem} {P R : SepProp} (hm : m ⊨ P ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- Left-associate a chain so that `give_mem` applies. -/
macro "xgive" h:ident : tactic => `(tactic| (simp only [← SepProp.sepConj_assoc] at $h:ident; exact give_mem $h))

omit [XHost] in
theorem or3_lt {a b c : BitVec 64} (h : (a ||| b ||| c) >>> 16 = 0#64) :
    a.toNat < 2 ^ 16 ∧ b.toNat < 2 ^ 16 ∧ c.toNat < 2 ^ 16 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_or, BitVec.toNat_ofNat] at this
  have h1 : a.toNat ≤ a.toNat ||| b.toNat ||| c.toNat := Nat.le_trans (Nat.left_le_or) Nat.left_le_or
  have h2 : b.toNat ≤ a.toNat ||| b.toNat ||| c.toNat := Nat.le_trans (Nat.right_le_or) Nat.left_le_or
  have h3 : c.toNat ≤ a.toNat ||| b.toNat ||| c.toNat := Nat.right_le_or
  omega

omit [XHost] in
/-- The three groups' counts fit 64 bits (their blocks lie in INDBUF). -/
theorem counts64 {x : Args} (h : InOK x) :
    x.tys.length < 2 ^ 64 ∧ x.cts.length < 2 ^ 64 ∧ x.rcs.length < 2 ^ 64 := by
  have := h.tys.1; have := h.cts.1; have := h.rcs.1; have := h.ib64
  omega

/-! ## Numbers of the block -/

/-- The rule counts of the first `j` recursors. -/
def rulesBefore (x : Args) (j : Nat) : Nat := ((x.rcs.take j).map (·.rules.length)).sum

/-- `W`: the block's words (header, 4 per member, 2 per rule). -/
def nW (x : Args) : Nat :=
  1 + 4 * (x.tys.length + x.cts.length + x.rcs.length) + 2 * rulesBefore x x.rcs.length

/-- The header word. -/
def hdr (x : Args) : BitVec 64 :=
  BitVec.ofNat 64 (x.tys.length + 2 ^ 16 * x.cts.length + 2 ^ 32 * x.rcs.length)

/-- The declaration area with BLOCK's words `ws` and top `tp`. -/
def dImg (x : Args) (ws : List (BitVec 64)) (tp : Nat) : DeclImg := { x.d with bw := ws, top := tp }

/-- The caller's frame: the return cell and the four pushed registers. -/
def Fr (t : MachineData) (ra : Int64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

/-- The facts every cut after the pushes keeps. -/
structure Com (x : Args) (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  stk : StackAt 48 t.regs.rsp.toBitVec
  inok : InOK x
  acc : buildC.acc x t.noMem
  nT16 : x.tys.length < 2 ^ 16
  nC16 : x.cts.length < 2 ^ 16
  nR16 : x.rcs.length < 2 ^ 16

def RulesLt (x : Args) : Prop := ∀ j (hj : j < x.rcs.length), x.rcs[j].rules.length < 2 ^ 32

/-! ## Lists of results -/

omit [XHost] in
theorem mapM_take_succ {α β ε : Type} {f : α → Except ε β} {l : List α} {i : Nat} {r : List β} {b : β}
    (hi : i < l.length) (h1 : (l.take i).mapM f = .ok r) (h2 : f l[i] = .ok b) :
    (l.take (i + 1)).mapM f = .ok (r ++ [b]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mapM_append, h1]
  simp [h2]
  rfl

omit [XHost] in
theorem mapM_ok_get {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
      r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = .ok r[i]
  | [], r, h => by
    simp only [List.mapM_nil] at h
    cases h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => simp only [hl] at h; cases h
      | ok bs =>
        simp only [hl] at h
        cases h
        obtain ⟨h1, h2⟩ := mapM_ok_get hl
        refine ⟨by simp [h1], fun i hi hr => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using h2 i (by simpa using hi) (by simpa using hr)

omit [XHost] in
theorem rulesBefore_succ (x : Args) {j : Nat} (hj : j < x.rcs.length) :
    rulesBefore x (j + 1) = rulesBefore x j + x.rcs[j].rules.length := by
  simp only [rulesBefore, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

omit [XHost] in
theorem rulesBefore_le (x : Args) :
    ∀ j, (∀ j' (hj : j' < j) (hj' : j' < x.rcs.length), x.rcs[j'].rules.length < 2 ^ 32) →
      j ≤ x.rcs.length → rulesBefore x j ≤ 2 ^ 32 * j
  | 0, _, _ => by simp [rulesBefore]
  | j + 1, h, hj => by
    rw [rulesBefore_succ x (by omega)]
    have := rulesBefore_le x j (fun j' a b => h j' (by omega) b) (by omega)
    have := h j (by omega) (by omega)
    omega

/-! ## The words of BLOCK: what later stores keep -/

/-- The level-parameter lists of the members from word `p` lie at or above `lo`. -/
def LoAt (ws : List (BitVec 64)) (lo : Nat) : Nat → List CInfoH → Prop
  | _, [] => True
  | p, m :: ms => lo ≤ (ws.getD (p + 1) 0#64).toNat / 2 ^ 32 ∧ LoAt ws lo (p + ciWords m) ms

/-- `ws'` keeps the words of `ws` below `tp` that lie below `q` or at or above `lo` (the stores of a later
member go to `[q, lo)`, a later list to `[tp, ...)`). -/
def Agree (ws ws' : List (BitVec 64)) (tp q lo : Nat) : Prop :=
  ∀ j, j < tp → (j < q ∨ lo ≤ j) → ws'.getD j 0#64 = ws.getD j 0#64

omit [XHost] in
theorem Agree.refl (ws : List (BitVec 64)) (tp q lo : Nat) : Agree ws ws tp q lo := fun _ _ _ => rfl

omit [XHost] in
theorem Agree.trans {ws ws' ws'' : List (BitVec 64)} {tp tp' q q' lo : Nat} (h1 : Agree ws ws' tp q lo)
    (h2 : Agree ws' ws'' tp' q' lo) (htp : tp ≤ tp') (hq : q ≤ q') : Agree ws ws'' tp q lo :=
  fun j hj hc => (h2 j (by omega) (by omega)).trans (h1 j hj hc)

omit [XHost] in
theorem Agree.set {ws : List (BitVec 64)} {tp q lo j : Nat} (hqj : q ≤ j) (hjl : j < lo) (v : BitVec 64) :
    Agree ws (ws.set j v) tp q lo := fun i _ hc => by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show j ≠ i by omega)]

omit [XHost] in
theorem Agree.of_keep {ws ws' : List (BitVec 64)} {tp q lo : Nat} (h : BlkKeep ws ws' tp) :
    Agree ws ws' tp q lo := fun j hj _ => h.2 j hj

omit [XHost] in
theorem LpsAt.agree {ws ws' : List (BitVec 64)} {tp tp' q lo L : Nat} {l : List Handle}
    (h : LpsAt ws tp L l) (hL : lo ≤ L) (hA : Agree ws ws' tp q lo) (htp : tp ≤ tp') : LpsAt ws' tp' L l := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ j, j ≤ l.length → u32At ws' L j = u32At ws L j := by
    intro j hj
    simp only [u32At]
    rw [hA (L + j / 2) (by simp only [lpsWords] at h1; omega) (Or.inr (by omega))]
  refine ⟨by omega, ?_, fun i hi => ?_⟩
  · rw [key 0 (Nat.zero_le _)]; exact h2
  · rw [key (i + 1) (by omega)]; exact h3 i hi

omit [XHost] in
theorem CVAt.agree {ws ws' : List (BitVec 64)} {tp tp' q lo : Nat} {w1 : BitVec 64} {ty : Nat} {cv : CValH}
    (h : CVAt ws tp w1 ty cv) (hlo : lo ≤ w1.toNat / 2 ^ 32) (hA : Agree ws ws' tp q lo) (htp : tp ≤ tp') :
    CVAt ws' tp' w1 ty cv :=
  ⟨h.1, LpsAt.agree h.2.1 hlo hA htp, h.2.2⟩

omit [XHost] in
theorem RulesAt.agree {ws ws' : List (BitVec 64)} {p : Nat} {rus : List RecRuleH}
    (h : RulesAt ws p rus) (hA : ∀ j, p ≤ j → j < p + 2 * rus.length → ws'.getD j 0#64 = ws.getD j 0#64) :
    RulesAt ws' p rus := by
  induction rus generalizing p with
  | nil => trivial
  | cons ru rs ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [List.length_cons] at hA
    exact ⟨by rw [hA p (by omega) (by omega)]; exact h1, h2, by rw [hA (p + 1) (by omega) (by omega)]; exact h3,
      h4, ih h5 (fun j hj hj' => hA j (by omega) (by omega))⟩

omit [XHost] in
theorem MemberAt.agree {ws ws' : List (BitVec 64)} {tp tp' q lo p : Nat} {m : CInfoH}
    (h : MemberAt ws tp p m) (hlo : lo ≤ (ws.getD (p + 1) 0#64).toNat / 2 ^ 32) (hq : p + ciWords m ≤ q)
    (hqt : q ≤ tp) (hA : Agree ws ws' tp q lo) (htp : tp ≤ tp') :
    MemberAt ws' tp' p m ∧ lo ≤ (ws'.getD (p + 1) 0#64).toNat / 2 ^ 32 := by
  have hw4 : 4 ≤ ciWords m := by cases m <;> simp [ciWords]
  have e : ∀ i, i < ciWords m → ws'.getD (p + i) 0#64 = ws.getD (p + i) 0#64 :=
    fun i hi => hA (p + i) (by omega) (Or.inl (by omega))
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  simp only [Nat.add_zero] at e0
  refine ⟨?_, by rw [e1]; exact hlo⟩
  cases m with
  | indInfo cv caps =>
    obtain ⟨a, b, c, d⟩ := h
    exact ⟨by rw [e0]; exact a, b, by rw [e1, e2]; exact CVAt.agree c hlo hA htp, by rw [e3]; exact d⟩
  | ctorInfo cv nP nF T =>
    obtain ⟨a, c, b, d, f⟩ := h
    exact ⟨by rw [e0]; exact a, by rw [e1, e2]; exact CVAt.agree c hlo hA htp, by rw [e2]; exact b,
      by rw [e3]; exact d, f⟩
  | recInfo cv major pre isK rules =>
    obtain ⟨a, c, b, d, f, g⟩ := h
    simp only [ciWords] at hq
    exact ⟨by rw [e0]; exact a, by rw [e1, e2]; exact CVAt.agree c hlo hA htp, by rw [e2]; exact b,
      by rw [e3]; exact d, f, RulesAt.agree g (fun j hj hj' => hA j (by omega) (Or.inl (by omega)))⟩
  | axiomInfo _ => exact h.elim
  | defnInfo _ _ _ => exact h.elim
  | thmInfo _ => exact h.elim

omit [XHost] in
theorem membersWords_append (a b : List CInfoH) : membersWords (a ++ b) = membersWords a + membersWords b := by
  induction a with
  | nil => simp [membersWords]
  | cons m ms ih => simp only [List.cons_append, membersWords, ih]; omega

omit [XHost] in
theorem MembersAt.agree {ws ws' : List (BitVec 64)} {tp tp' q lo : Nat} :
    ∀ {p : Nat} {ms : List CInfoH}, MembersAt ws tp p ms → LoAt ws lo p ms → p + membersWords ms ≤ q →
      q ≤ tp → Agree ws ws' tp q lo → tp ≤ tp' → MembersAt ws' tp' p ms ∧ LoAt ws' lo p ms
  | _, [], _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | p, m :: ms, h, hl, hq, hqt, hA, htp => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨l1, l2⟩ := hl
    simp only [membersWords] at hq
    obtain ⟨a, b⟩ := MemberAt.agree (m := m) h1 l1 (by omega) hqt hA htp
    obtain ⟨c, d⟩ := MembersAt.agree h2 l2 (by omega) hqt hA htp
    exact ⟨⟨a, c⟩, ⟨b, d⟩⟩

omit [XHost] in
theorem MembersAt.snoc {ws : List (BitVec 64)} {tp : Nat} :
    ∀ {p : Nat} {ms : List CInfoH} {m : CInfoH}, MembersAt ws tp p ms →
      MemberAt ws tp (p + membersWords ms) m → MembersAt ws tp p (ms ++ [m])
  | p, [], m, _, h => ⟨by simpa [membersWords] using h, trivial⟩
  | p, a :: ms, m, h, hm => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, MembersAt.snoc h2 ?_⟩
    simp only [membersWords] at hm
    rwa [Nat.add_assoc]

omit [XHost] in
theorem LoAt.snoc {ws : List (BitVec 64)} {lo : Nat} :
    ∀ {p : Nat} {ms : List CInfoH} {m : CInfoH}, LoAt ws lo p ms →
      lo ≤ (ws.getD (p + membersWords ms + 1) 0#64).toNat / 2 ^ 32 → LoAt ws lo p (ms ++ [m])
  | p, [], m, _, h => ⟨by simpa [membersWords] using h, trivial⟩
  | p, a :: ms, m, h, hm => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, LoAt.snoc h2 ?_⟩
    simp only [membersWords] at hm
    rw [show p + (ciWords a + membersWords ms) + 1 = p + ciWords a + membersWords ms + 1 by omega] at hm
    exact hm

/-! ## The words of a member -/

omit [XHost] in
/-- `name | L << 32`. -/
theorem w1_toNat {a w : BitVec 64} {tp : Nat} (ha : a.toNat = tp) (htp : tp < 2 ^ 32) (hw : w.toNat < 2 ^ 32) :
    (a <<< 32 ||| w).toNat = w.toNat + 2 ^ 32 * tp := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ha, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt hw, Nat.shiftLeft_eq]
  omega

/-! ## The cuts -/

def Blk (x : Args) (ws : List (BitVec 64)) (tp : Nat) (done : List CInfoH) : Prop :=
  ws.length = x.d.bcap ∧ BlkKeep x.d.bw ws x.d.top ∧ ws.getD x.d.top 0#64 = hdr x ∧ x.d.top + nW x ≤ tp ∧
    tp ≤ x.d.bcap ∧ MembersAt ws tp (x.d.top + 1) done ∧ LoAt ws (x.d.top + nW x) (x.d.top + 1) done

/-- The first four words of a REC member at `q0`, before its rules. -/
def RecHd (x : Args) (ws : List (BitVec 64)) (tp q0 : Nat) (r : IndRecRec) (cv : CValH) : Prop :=
  (ws.getD q0 0#64).toNat = 3 + 256 * r.k.toNat ∧
    CVAt ws tp (ws.getD (q0 + 1) 0#64) ((ws.getD (q0 + 2) 0#64).toNat % 2 ^ 32) cv ∧
    (ws.getD (q0 + 2) 0#64).toNat / 2 ^ 32 = r.rules.length ∧
    (ws.getD (q0 + 3) 0#64).toNat = (r.numParams + r.numMotives + r.numMinors + r.numIndices) +
      2 ^ 32 * (r.numParams + r.numMotives + r.numMinors) ∧
    r.numParams + r.numMotives + r.numMinors + r.numIndices < 2 ^ 32 ∧
    x.d.top + nW x ≤ (ws.getD (q0 + 1) 0#64).toNat / 2 ^ 32

/-- The word of BLOCK where member `n` of the block starts when `rr` rules came before it. -/
def mpos (x : Args) (n rr : Nat) : Nat := x.d.top + 1 + 4 * n + 2 * rr

/-- The slot `(rsp)`: the old top, and the callee's return cell below it. -/
def Slot (x : Args) (t : MachineData) : SepProp :=
  ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 x.d.top) ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 8

/-- The function's memory at a cut of the member loops. -/
def LMem (x : Args) (t : MachineData) (ra : Int64) (ws : List (BitVec 64)) (tp : Nat) (R : SepProp) : SepProp :=
  Fr t ra ∗ Slot x t ∗ ((IdCells t.regs.r14.toBitVec x.m ∗ DeclCells t.regs.r14.toBitVec (dImg x ws tp) ∗
    Bufs x t.regs.r14.toBitVec t.regs.rdi.toBitVec) ∗ R)

inductive Cut
  | entry
  | sum (j : Nat)
  | ty (i : Nat) (ws : List (BitVec 64)) (tp : Nat)
  | ct (k : Nat) (ws : List (BitVec 64)) (tp : Nat)
  | rc (j : Nat) (ws : List (BitVec 64)) (tp : Nat)
  | ru (j l q : Nat) (ws : List (BitVec 64)) (tp : Nat)
  | decl (ws : List (BitVec 64)) (tp : Nat)
  | push (ws : List (BitVec 64)) (tp : Nat)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pa_ind_build" | .sum _ => "pa_ind_build__sum" | .ty .. => "pa_ind_build__ty"
    | .ct .. => "pa_ind_build__ct" | .rc .. => "pa_ind_build__rc" | .ru .. => "pa_ind_build__ru"
    | .decl .. => "pa_ind_build__decl" | .push .. => "pa_ind_build__push"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        buildC.args x s ∧ buildC.acc x s ∧ StackAt 48 s.regs.rsp.toBitVec
    | .sum j => fun s => Com x t s ∧ j ≤ x.rcs.length ∧ s.regs.rax.toBitVec.toNat = rulesBefore x j ∧
        s.regs.rcx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oR + 15 * j)) ∧
        s.regs.rdx.toBitVec.toNat = x.rcs.length - j ∧
        ∀ j' (hj : j' < j) (hj' : j' < x.rcs.length), x.rcs[j'].rules.length < 2 ^ 32
    | .ty i ws tp => fun s => Com x t s ∧ RulesLt x ∧ i ≤ x.tys.length ∧
        s.regs.rbp.toBitVec.toNat = x.tys.length - i ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
        s.regs.r12.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * mpos x i 0) ∧
        ∃ done, (x.tys.take i).mapM (tyInfo x.p x.w) = .ok done ∧ membersWords done = 4 * i ∧ Blk x ws tp done
    | .ct k ws tp => fun s => Com x t s ∧ RulesLt x ∧ k ≤ x.cts.length ∧
        s.regs.rbp.toBitVec.toNat = x.cts.length - k ∧
        s.regs.rbx.toBitVec = x.ob + BitVec.ofNat 64 (16 * k) ∧
        s.regs.r12.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * mpos x (x.tys.length + k) 0) ∧
        ∃ types cs, x.tys.mapM (tyInfo x.p x.w) = .ok types ∧ (x.ord.take k).mapM (ctInfo x.p x.w) = .ok cs ∧
          membersWords (types ++ cs) = 4 * (x.tys.length + k) ∧ Blk x ws tp (types ++ cs)
    | .rc j ws tp => fun s => Com x t s ∧ RulesLt x ∧ j ≤ x.rcs.length ∧
        s.regs.rbp.toBitVec.toNat = x.rcs.length - j ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oR + 15 * j)) ∧
        s.regs.r12.toBitVec = x.d.bb +
          BitVec.ofNat 64 (8 * mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j)) ∧
        ∃ types ctors rs, x.tys.mapM (tyInfo x.p x.w) = .ok types ∧ x.ord.mapM (ctInfo x.p x.w) = .ok ctors ∧
          (x.rcs.take j).mapM (rcInfo x.p x.w) = .ok rs ∧
          membersWords (types ++ ctors ++ rs) = 4 * (x.tys.length + x.cts.length + j) + 2 * rulesBefore x j ∧
          Blk x ws tp (types ++ ctors ++ rs)
    | .ru j l q ws tp => fun s => Com x t s ∧ RulesLt x ∧ ∃ (hj : j < x.rcs.length),
        l ≤ x.rcs[j].rules.length ∧
        s.regs.rbp.toBitVec.toNat = x.rcs.length - j ∧
        s.regs.rbx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.oR + 15 * j)) ∧
        s.regs.rsi.toBitVec.toNat = x.rcs[j].rules.length - l ∧
        s.regs.rdx.toBitVec = x.ub + BitVec.ofNat 64 (8 * (q + 4 * l)) ∧
        q + 4 * x.rcs[j].rules.length ≤ x.UW.length ∧
        (∀ l' (hl : l' < x.rcs[j].rules.length), RuAt (namesR x.p) (exprsR x.p) x.UW (q + 4 * l')
          x.rcs[j].rules[l']) ∧
        s.regs.r12.toBitVec = x.d.bb +
          BitVec.ofNat 64 (8 * (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l)) ∧
        ∃ types ctors rs cv rus, x.tys.mapM (tyInfo x.p x.w) = .ok types ∧ x.ord.mapM (ctInfo x.p x.w) = .ok ctors ∧
          (x.rcs.take j).mapM (rcInfo x.p x.w) = .ok rs ∧ cvH x.p (lpCv x.w x.rcs[j].cv) = .ok cv ∧
          (x.rcs[j].rules.take l).mapM (ruInfo x.p) = .ok rus ∧
          membersWords (types ++ ctors ++ rs) = 4 * (x.tys.length + x.cts.length + j) + 2 * rulesBefore x j ∧
          Blk x ws tp (types ++ ctors ++ rs) ∧
          RecHd x ws tp (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j)) x.rcs[j] cv ∧
          RulesAt ws (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4) rus
    | .decl ws tp => fun s => Com x t s ∧ RulesLt x ∧
        ∃ types ctors recs, x.tys.mapM (tyInfo x.p x.w) = .ok types ∧ x.ord.mapM (ctInfo x.p x.w) = .ok ctors ∧
          x.rcs.mapM (rcInfo x.p x.w) = .ok recs ∧ membersWords (types ++ ctors ++ recs) + 1 = nW x ∧
          Blk x ws tp (types ++ ctors ++ recs)
    | .push ws tp => fun s => Com x t s ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.d.top ∧
        s.regs.rdi.toBitVec.toNat = nPdOf x.tys ∧ nPdOf x.tys < 2 ^ 32 ∧ ws.length = x.d.bcap ∧
        BlkKeep x.d.bw ws x.d.top ∧ x.d.top ≤ tp ∧ tp ≤ x.d.bcap ∧
        ∃ dh, indBlockH x.p (x.tys.map (lpTy x.w)) (x.ord.map fun q => (lpCt x.w q.1, q.2)) (x.rcs.map (lpRc x.w)) (nPdOf x.tys) = .ok dh ∧
          DeclAt ws tp (BitVec.ofNat 64 (6 + 2 ^ 32 * nPdOf x.tys)) s.regs.rsi.toBitVec 0#64
            (BitVec.ofNat 64 x.d.top) dh
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 48) 48 ∗ (buildC.pre x t.noMem ∗ R))
    | .sum _ => fun _ => SepProp.Satisfies (Fr t ra ∗ memRegion (t.regs.rsp.toBitVec - 48#64) 16 ∗
        (buildC.pre x t.noMem ∗ R))
    | .ty _ ws tp | .ct _ ws tp | .rc _ ws tp | .ru _ _ _ ws tp | .decl ws tp | .push ws tp =>
        fun _ => SepProp.Satisfies (LMem x t ra ws tp R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .sum j => fun _ => 2 ^ 60 + (x.rcs.length - j)
    | .ty i _ _ => fun _ => 2 ^ 59 + (x.tys.length - i)
    | .ct k _ _ => fun _ => 2 ^ 58 + (x.cts.length - k)
    | .rc j _ _ => fun _ => 2 ^ 56 + 2 ^ 34 * (x.rcs.length - j)
    | .ru j l _ _ _ => fun _ => 2 ^ 56 + 2 ^ 34 * (x.rcs.length - j - 1) +
        ((x.rcs[j]?.map (·.rules.length)).getD 0 - l) + 1
    | .decl _ _ => fun _ => 2
    | .push _ _ => fun _ => 1

end ConLecheX86.Prove.F1.PaIndBuild
