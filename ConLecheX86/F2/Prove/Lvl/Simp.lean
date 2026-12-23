import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Lvl.LvlIntern
import ConLecheX86.F2.Prove.Lvl.SimpModel
import ConLecheX86.F2.Prove.Store.MakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC

namespace ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

/-- `lvl_simplify:` (12 instructions). -/
def s0 : Program := ⸨prog|
lvl_simplify:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne lvl_simplify__hit
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movl %edi, %ebx
  xorl %r12d, %r12d⸩

/-- `lvl_simplify__peel:` (5 instructions). -/
def s1 : Program := ⸨prog|
lvl_simplify__peel:
  cmpb $17, 0(%r15,%rdi,4)
  jne lvl_simplify__base
  movl 8(%r15,%rdi,4), %edi
  addq $1, %r12
  jmp lvl_simplify__peel⸩

/-- `lvl_simplify__base:` (10 instructions). -/
def s2 : Program := ⸨prog|
lvl_simplify__base:
  movl %edi, %r13d
  movzbl 0(%r15,%rdi,4), %ecx
  cmpl $18, %ecx
  je lvl_simplify__bin
  cmpl $19, %ecx
  je lvl_simplify__bin
  cmpl $16, %ecx
  je lvl_simplify__leaf
  cmpl $20, %ecx
  jne cl_exhausted⸩

/-- `lvl_simplify__leaf:` (2 instructions). -/
def s3 : Program := ⸨prog|
lvl_simplify__leaf:
  movl %edi, %eax
  jmp lvl_simplify__wrapq⸩

/-- `lvl_simplify__bin:` (11 instructions). -/
def s4 : Program := ⸨prog|
lvl_simplify__bin:
  movl 8(%r15,%r13,4), %edi
  callq lvl_simplify
  movl %eax, %ebp
  movl 12(%r15,%r13,4), %edi
  callq lvl_simplify
  movl %eax, %esi
  cmpb $18, 0(%r15,%r13,4)
  jne lvl_simplify__imax
  movl %ebp, %edi
  callq lvl_combining
  jmp lvl_simplify__wrapq⸩

/-- `lvl_simplify__imax:` (7 instructions). -/
def s5 : Program := ⸨prog|
lvl_simplify__imax:
  cmpb $16, 0(%r15,%rbp,4)
  je lvl_simplify__sb
  cmpb $17, 0(%r15,%rbp,4)
  jne lvl_simplify__imax2
  movl 8(%r15,%rbp,4), %eax
  cmpb $16, 0(%r15,%rax,4)
  je lvl_simplify__sb⸩

/-- `lvl_simplify__imax2:` (7 instructions). -/
def s6 : Program := ⸨prog|
lvl_simplify__imax2:
  cmpb $16, 0(%r15,%rsi,4)
  je lvl_simplify__sb
  cmpb $17, 0(%r15,%rsi,4)
  jne lvl_simplify__mkimax
  movl %ebp, %edi
  callq lvl_combining
  jmp lvl_simplify__wrapq⸩

/-- `lvl_simplify__mkimax:` (6 instructions). -/
def s7 : Program := ⸨prog|
lvl_simplify__mkimax:
  cmpl 8(%r15,%r13,4), %ebp
  jne lvl_simplify__mk2
  cmpl 12(%r15,%r13,4), %esi
  jne lvl_simplify__mk2
  movl %r13d, %eax
  jmp lvl_simplify__wrapq⸩

/-- `lvl_simplify__mk2:` (3 instructions). -/
def s8 : Program := ⸨prog|
lvl_simplify__mk2:
  movl %ebp, %edi
  callq st_mk_limax
  jmp lvl_simplify__wrapq⸩

/-- `lvl_simplify__sb:` (1 instructions). -/
def s9 : Program := ⸨prog|
lvl_simplify__sb:
  movl %esi, %eax⸩

/-- `lvl_simplify__wrapq:` (6 instructions). -/
def s10 : Program := ⸨prog|
lvl_simplify__wrapq:
  testq %r12, %r12
  je lvl_simplify__put
  cmpl %r13d, %eax
  jne lvl_simplify__wrap
  movl %ebx, %eax
  jmp lvl_simplify__put⸩

/-- `lvl_simplify__wrap:` (4 instructions). -/
def s11 : Program := ⸨prog|
lvl_simplify__wrap:
  movl %eax, %edi
  callq st_mk_lsucc
  subq $1, %r12
  jne lvl_simplify__wrap⸩

/-- `lvl_simplify__put:` (6 instructions). -/
def s12 : Program := ⸨prog|
lvl_simplify__put:
  movl %eax, 16(%r15,%rbx,4)
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx⸩

/-- `lvl_simplify__hit:` (1 instructions). -/
def s13 : Program := ⸨prog|
lvl_simplify__hit:
  retq⸩

/-- `lvl_combining:` (2 instructions). -/
def s14 : Program := ⸨prog|
lvl_combining:
  pushq %rbx
  xorl %ebx, %ebx⸩

/-- `lvl_combining__loop:` (4 instructions). -/
def s15 : Program := ⸨prog|
lvl_combining__loop:
  cmpb $16, 0(%r15,%rdi,4)
  jne lvl_combining__n1
  movl %esi, %eax
  jmp lvl_combining__wrap⸩

/-- `lvl_combining__n1:` (4 instructions). -/
def s16 : Program := ⸨prog|
lvl_combining__n1:
  cmpb $16, 0(%r15,%rsi,4)
  jne lvl_combining__n2
  movl %edi, %eax
  jmp lvl_combining__wrap⸩

/-- `lvl_combining__n2:` (8 instructions). -/
def s17 : Program := ⸨prog|
lvl_combining__n2:
  cmpb $17, 0(%r15,%rdi,4)
  jne lvl_combining__mk
  cmpb $17, 0(%r15,%rsi,4)
  jne lvl_combining__mk
  movl 8(%r15,%rdi,4), %edi
  movl 8(%r15,%rsi,4), %esi
  addq $1, %rbx
  jmp lvl_combining__loop⸩

/-- `lvl_combining__mk:` (1 instructions). -/
def s18 : Program := ⸨prog|
lvl_combining__mk:
  callq st_mk_lmax⸩

/-- `lvl_combining__wrap:` (6 instructions). -/
def s19 : Program := ⸨prog|
lvl_combining__wrap:
  testq %rbx, %rbx
  je lvl_combining__out
  movl %eax, %edi
  callq st_mk_lsucc
  subq $1, %rbx
  jmp lvl_combining__wrap⸩

/-- `lvl_combining__out:` (2 instructions). -/
def s20 : Program := ⸨prog|
lvl_combining__out:
  popq %rbx
  retq⸩

def code : Program := s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10 ++ s11 ++ s12 ++ s13 ++
  s14 ++ s15 ++ s16 ++ s17 ++ s18 ++ s19 ++ s20

theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.lvl_simplify := by rfl

/-! ## Common pieces of the two proofs -/

open ConLecheX86.F2.Prove.Lvl.SimpM

/-- Three ghost values and their fact opened. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- **The return of a level function** (`lvC`, reservation 0): the System V registers, the return cell, the cells
of the new image and the whole stack area, and the model's run. -/
theorem lv_ret {V : Tables2} {need : Nat} {ok : LArgs V → MachineData → Prop} {α : Type}
    {run : MachineData → RM α} {res : MachineData → RState → RState → α → MachineData → Prop}
    {x : LArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} (σ' : RState) (img' : StoreImg2) (vi' : V.Img)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : ∃ v, run t.noMem x.σ = .ok (v, σ') ∧ res t.noMem x.σ σ' v st.noMem ∧
      LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (lvC V need ok run res).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) hm
  refine Satisfies.mono (sepConj_mono_right ?_) hm'
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right σ'
    (Entails.sepExists_right img' (Entails.sepExists_right vi' (SepProp.pure_intro hφ))))))
  rw [SepProp.emp_sepConj]
  exact Entails.refl _

/-- **A give-up of a level function** at `cl_exhausted`. -/
theorem lv_exh {V : Tables2} {need : Nat} {ok : LArgs V → MachineData → Prop} {α : Type}
    {run : MachineData → RM α} {res : MachineData → RState → RState → α → MachineData → Prop}
    {x : LArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} {a : Int64} (ha : ConLecheX86.Prove.Exit.GiveUp a)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : s.dmem ⊨ anyHeap ∗ R) :
    (lvC V need ok run res).Outcome 0 x R ra t ⟨s, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hk⟩, hm⟩

/-! ## `lvl_combining` -/

/-- The cuts of `lvl_combining`: the entry, the loop head, the maker call of a `max`, and the wrap loop at each
state `σj` the base left (its image `imgj`, `vij`: ghost values of the cut). -/
inductive CCut (V : Tables2) | entry | loop | mk | wrap (σj : RState) (imgj : StoreImg2) (vij : V.Img)

/-- The frame of `lvl_combining` at its loop and its wrap (`rsp` = the entry's `rsp - 8`, `rbx` pushed), and the
call's static facts. -/
def CFrame (V : Tables2) (x : LArgs V) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
  s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ (combC V).args x t.noMem ∧ (combC V).acc x t.noMem

def CLoop (V : Tables2) (x : LArgs V) (t s : MachineData) (mk : Bool) : Prop :=
  CFrame V x t s ∧ ∃ (l r k : Nat) (ll lr la0 lb0 : Level),
    s.regs.rdi.toBitVec.toNat = l ∧ s.regs.rsi.toBitVec.toNat = r ∧ s.regs.rbx.toBitVec.toNat = k ∧
    k + l ≤ t.regs.rdi.toBitVec.toNat ∧ r < 2 ^ 32 ∧
    x.σ.store.decodeL l = some ll ∧ x.σ.store.decodeL r = some lr ∧
    x.σ.store.decodeL t.regs.rdi.toBitVec.toNat = some la0 ∧ x.σ.store.decodeL t.regs.rsi.toBitVec.toNat = some lb0 ∧
    Level.combining la0 lb0 = lsuccN k (Level.combining ll lr) ∧
    (∀ c σ₁ h σ₂, combLH l r x.σ = .ok (c, σ₁) → sucN k c σ₁ = .ok (h, σ₂) →
      combLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (h, σ₂)) ∧
    (mk = true → combLH l r x.σ = internLHF2 (.max l r) x.σ ∧ Level.combining ll lr = .max ll lr)

/-- The wrap: the state `σj` after the base (its image `imgj`, `vij`), `rbx = j` interns of `succ` still to make on
`eax = c`, `combining la0 lb0 = succ^j lc`. -/
def CWrap (V : Tables2) (x : LArgs V) (t s : MachineData) (σj : RState) (imgj : StoreImg2) (vij : V.Img) : Prop :=
  CFrame V x t s ∧ LPost V t.regs.r14.toBitVec x.σ σj x.img imgj vij ∧ ∃ (j c : Nat) (lc la0 lb0 : Level),
    s.regs.rbx.toBitVec.toNat = j ∧ j < 2 ^ 32 ∧ s.regs.rax.toBitVec.toNat = c ∧ c < 2 ^ 32 ∧
    σj.store.decodeL c = some lc ∧
    x.σ.store.decodeL t.regs.rdi.toBitVec.toNat = some la0 ∧ x.σ.store.decodeL t.regs.rsi.toBitVec.toNat = some lb0 ∧
    Level.combining la0 lb0 = lsuccN j lc ∧
    ∀ h σ₂, sucN j c σj = .ok (h, σ₂) →
      combLH t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (h, σ₂)

/-- The memory at the loop and the wrap: the return cell, `rbx`'s saved word, the cells of the image, the stack
area below. -/
def CMem (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (img : StoreImg2) (vi : V.Img) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def ccuts (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (CCut V) where
  lab
    | .entry => "lvl_combining" | .loop => "lvl_combining__loop" | .mk => "lvl_combining__mk"
    | .wrap _ _ _ => "lvl_combining__wrap"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (combC V).args x t.noMem ∧ (combC V).acc x t.noMem ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => CLoop V x t s false
    | .mk => fun s => CLoop V x t s true
    | .wrap σj imgj vij => fun s => CWrap V x t s σj imgj vij
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((combC V).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (CMem V x R ra t s x.img x.vi)
    | .mk => fun s => SepProp.Satisfies (CMem V x R ra t s x.img x.vi)
    | .wrap _ imgj vij => fun s => SepProp.Satisfies (CMem V x R ra t s imgj vij)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => 2 ^ 33 + s.regs.rdi.toBitVec.toNat
    | .mk => fun _ => 2 ^ 32 + 1
    | .wrap _ _ _ => fun s => s.regs.rbx.toBitVec.toNat

omit [XHost] in
/-- The tag byte (`cmpb $c, 0(%r15,%rdi,4)`: the low byte of the header unit `h`), as WordsAt2's unit rule writes it. -/
theorem tag8 {us : List (BitVec 32)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (ht : fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD r.toNat 0#32) = BitVec.ofNat 8 c := by
  rw [hr]
  have h1 := tag32u us h
  rw [ht] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
  omega

omit [XHost] in
/-- The first child field of a level node (`movl 8(%r15,%rdi,4)`: unit `h + 2`), as the unit rule leaves it. -/
theorem lo_half2 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = a := by
  rw [hr]; exact unit_val (u64At_pack hf ha hb).1 ha

omit [XHost] in
/-- The second child field (`movl 12(%r15,%rdi,4)`: unit `h + 3`). -/
theorem hi_half2 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32)).toNat = b := by
  rw [hr]; exact unit_val (u64At_pack hf ha hb).2 hb

omit [XHost] in
/-- A level handle of an image is below `2^32`. -/
theorem lt32L {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {l : Level}
    (hd : st.decodeL h = some l) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := viewL_some_of_decodeL hd
  obtain ⟨hlen, -, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hv
  have := hok.wf2.cap_le; have := hok.arena.len; omega

omit [XHost] in
theorem zext32 {w : BitVec 64} {n : Nat} (h : w.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

theorem r_centry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (ccuts V x R ra t).Region ((combC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, hneed, hl, hr⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [combC, lvC, MachineData.noMem] at hneed hst hl hr ⊢
  rw [← hsp] at hneed hst
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hst (by omega)
  rw [← hsp, Zeroness.split8 (by omega)]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xcut .loop
  · obtain ⟨hl32, hld⟩ := hl
    obtain ⟨hr32, hrd⟩ := hr
    obtain ⟨la0, hla⟩ := Option.isSome_iff_exists.1 hld
    obtain ⟨lb0, hlb⟩ := Option.isSome_iff_exists.1 hrd
    refine ⟨⟨?_, ?_, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, s.regs.rdi.toBitVec.toNat,
      s.regs.rsi.toBitVec.toNat, 0, la0, lb0, la0, lb0, rfl, rfl, rfl, ?_, by rw [hsi]; exact hr32,
      by rw [hdi]; exact hla, by rw [hsi]; exact hlb, hla, hlb, rfl, fun c σ₁ h σ₂ h1 h2 => ?_, fun h => nomatch h⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64
      rw [hsp]; bv_omega
    · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      bv_omega
    · rw [hdi]; omega
    · simp only [sucN_zero, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [← hdi, ← hsi]; exact h1
  · simp only [CMem]
    rw [show s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec by bv_omega, ← hbx]
    xsep hm
  · have := hl.1
    show 2 ^ 33 + s.regs.rdi.toBitVec.toNat < 2 ^ 64
    rw [hdi]; omega

set_option maxHeartbeats 4000000 in
theorem r_cloop {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (ccuts V x R ra t).Region ((combC V).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs, hacc⟩, l, r, kk, ll, lr, la0, lb0, hdi, hsi, hbx,
    hkl, hr32, hdl, hdr, hla, hlb, hlev, hmod, -⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, hneed, hl0, hr0⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [combC, lvC, MachineData.noMem] at hneed hst hl0 hr0 hsa hva
  simp only [CMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hsa.2.1
  have hwf := hok.wf2
  have har := hok.arena
  obtain ⟨vl, hvl⟩ := viewL_some_of_decodeL hdl
  obtain ⟨vr, hvr⟩ := viewL_some_of_decodeL hdr
  obtain ⟨hlenl, htagl, hfol⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf har hvl
  obtain ⟨hlenr, htagr, hfor⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf har hvr
  have hjl : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hjr : s.regs.rsi.toBitVec.toNat < x.img.us.length := by omega
  have hl32 : l < 2 ^ 32 := by have := hl0.1; omega
  have hk32 : kk < 2 ^ 32 := by have := hl0.1; omega
  have hXl := tag8 (us := x.img.us) hdi hl32 htagl
  have hXr := tag8 (us := x.img.us) hsi hr32 htagr
  xrun hk
  ·
    rename_i h16
    rw [hXl] at h16
    have e := tag_16 h16; subst e
    have ell := dec_zero hdl hvl; subst ell
    xcut (.wrap x.σ x.img x.vi)
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, LPost.refl hok hvok hacc'.2.1 hls,
        kk, r, lr, la0, lb0, hbx, hk32, zext32 hsi hr32, hr32, hdr, hla, hlb, by rw [hlev, lcomb_zero_l],
        fun h σ₂ hs => hmod r x.σ h σ₂ ?_ hs⟩
      rw [combLH_eq hdl]; exact comb_zero_l hvl hvr
    · simp only [CMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · rw [hbx]; omega
  ·
    rename_i hn16 h16
    rw [hXl] at hn16
    rw [hXr] at h16
    have hvl0 := tag_n16 hn16
    have e := tag_16 h16; subst e
    have elr := dec_zero hdr hvr; subst elr
    have hll0 := dec_nz hdl hvl hvl0
    xcut (.wrap x.σ x.img x.vi)
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, LPost.refl hok hvok hacc'.2.1 hls,
        kk, l, ll, la0, lb0, hbx, hk32, zext32 hdi hl32, hl32, hdl, hla, hlb, by rw [hlev, lcomb_zero_r hll0],
        fun h σ₂ hs => hmod l x.σ h σ₂ ?_ hs⟩
      rw [combLH_eq hdl]; exact comb_zero_r hvl hvl0 hvr
    · simp only [CMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · rw [hbx]; omega
  ·
    rename_i hn16 hn16r hn17
    rw [hXl] at hn16 hn17
    rw [hXr] at hn16r
    have hvl0 := tag_n16 hn16
    have hvr0 := tag_n16 hn16r
    have hvl1 := tag_n17 hn17
    xcut .mk
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, l, r, kk, ll, lr, la0, lb0, hdi, hsi,
        hbx, hkl, hr32, hdl, hdr, hla, hlb, hlev, hmod, fun _ => ⟨?_, ?_⟩⟩
      · rw [combLH_eq hdl]; exact comb_max hvl hvr hvl0 hvr0 (fun ⟨⟨c, hc⟩, _⟩ => hvl1 c hc)
      · exact lcomb_max (dec_nz hdl hvl hvl0) (dec_nz hdr hvr hvr0)
          (fun ⟨⟨c, hc⟩, _⟩ => dec_nsucc hdl hvl hvl1 c hc)
    · simp only [CMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · omega
  ·
    rename_i hn16 hn16r h17 hn17r
    rw [hXl] at hn16
    rw [hXr] at hn16r hn17r
    have hvl0 := tag_n16 hn16
    have hvr0 := tag_n16 hn16r
    have hvr1 := tag_n17 hn17r
    xcut .mk
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, l, r, kk, ll, lr, la0, lb0, hdi, hsi,
        hbx, hkl, hr32, hdl, hdr, hla, hlb, hlev, hmod, fun _ => ⟨?_, ?_⟩⟩
      · rw [combLH_eq hdl]; exact comb_max hvl hvr hvl0 hvr0 (fun ⟨_, ⟨c, hc⟩⟩ => hvr1 c hc)
      · exact lcomb_max (dec_nz hdl hvl hvl0) (dec_nz hdr hvr hvr0)
          (fun ⟨_, ⟨c, hc⟩⟩ => dec_nsucc hdr hvr hvr1 c hc)
    · simp only [CMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · omega
  ·
    rename_i hn16 hn16r h17 h17r
    rw [hXl] at hn16 h17
    rw [hXr] at hn16r h17r
    obtain ⟨c1, e1⟩ := tag_17 h17; subst e1
    obtain ⟨c2, e2⟩ := tag_17 h17r; subst e2
    obtain ⟨ll', ell, hc1, hd1⟩ := dec_succ hdl hvl
    obtain ⟨lr', elr, hc2, hd2⟩ := dec_succ hdr hvr
    subst ell; subst elr
    have hc1 : @LT.lt Nat instLTNat c1 l := hc1
    have hc2 : @LT.lt Nat instLTNat c2 r := hc2
    replace hfol : u64At x.img.us (l + 2) = pack c1 0 := hfol
    replace hfor : u64At x.img.us (r + 2) = pack c2 0 := hfor
    have hrdi := lo_half2 hdi hfol (by omega) (by omega)
    have hrsi := lo_half2 hsi hfor (by omega) (by omega)
    xcut .loop
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs', hacc'⟩, c1, c2, kk + 1, ll', lr', la0, lb0,
        hrdi, hrsi, ?_, by omega, by omega, hd1, hd2, hla, hlb, by rw [hlev, lcomb_succ, lsuccN_succ],
        fun c σ₁ h σ₂ h1 h2 => ?_, fun h => nomatch h⟩
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbx]; omega
      · obtain ⟨c', σ', hi, hs⟩ := sucN_head_inv h2
        refine hmod c' σ' h σ₂ ?_ hs
        rw [combLH_eq hdl]
        exact comb_succ hvl hvr (by rw [← combLH_eq hd1]; exact h1) hi
    · simp only [CMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · rw [hrdi, hdi]; omega

set_option maxHeartbeats 4000000 in
theorem r_cmk {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (ccuts V x R ra t).Region ((combC V).Outcome 0 x R ra t) .mk := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs, hacc⟩, l, r, kk, ll, lr, la0, lb0, hdi, hsi, hbx,
    hkl, hr32, hdl, hdr, hla, hlb, hlev, hmod, hmkf⟩ := hpre
  obtain ⟨hcm, hlm⟩ := hmkf rfl
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, hneed, hl0, hr0⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [combC, lvC, MachineData.noMem] at hneed hst hl0 hr0 hsa hva
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hst (by omega)
  have hl32 : l < 2 ^ 32 := by have := hl0.1; omega
  have hk32 : kk < 2 ^ 32 := by have := hl0.1; omega
  have hsN : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by
    have := hst.2.1; rw [hsp] at this ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢; omega
  simp only [CMem]
  rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by omega)]
  xrun hk
  xcallHe hmax with (⟨x.σ.store, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells]
    rw [memRegion_zero, h14, h15]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok, ?_, ?_⟩
    · rw [hdi, hdl]; rfl
    · rw [hsi, hdr]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hsa, hva, trivial⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - 16#64) = 0#64 := by
      rw [hsp]; bv_omega
    refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> rw [e] <;> simp
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (lv_exh (hends.1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted)
      (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
      (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2) (Zeroness.any_of (by xent) hm')))
  case hret =>
    intro s' _
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, hfresh, -⟩ := hφ
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [hdi, hsi] at hmk
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLMax2_spec_WF2 hok.wf2 hdl hdr hmk
    have hi : x.σ.store.intern2 (.l (.max l r)) = some (s'.regs.rax.toBitVec.toNat, st') := hmk
    have hc32 := lt32L hok' hdec
    have hva2 : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hva'
    have hP : LPost V t.regs.r14.toBitVec x.σ { x.σ with store := st' } x.img img' vi' :=
      LPost.intern hls hok (by simp only [KidsOK, hdl, hdr, Option.isSome_some, and_self]) hi hok' hvok' hva2 hgr
        (hfresh 2 (by simp))
    xrun hk
    xcut (.wrap { x.σ with store := st' } img' vi')
    · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, rfl, hkept, hargs', hacc'⟩, hP, kk,
        s'.regs.rax.toBitVec.toNat, .max ll lr, la0, lb0, hbx, hk32, rfl, hc32, hdec, hla, hlb, by rw [hlev, hlm],
        fun h σ₂ hs => hmod _ _ h σ₂ ?_ hs⟩
      rw [hcm]; exact ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hi
    · simp only [CMem, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hm ⊢
      rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by omega)]
      rw [h14, h15] at hm
      xsep hm
    · rw [hbx]; omega

set_option maxHeartbeats 4000000 in
theorem r_cwrap {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) (σj : RState) (imgj : StoreImg2) (vij : V.Img) :
    (ccuts V x R ra t).Region ((combC V).Outcome 0 x R ra t) (.wrap σj imgj vij) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, hdf, hkept, hargs, hacc⟩, hP, j, c, lc, la0, lb0, hbx, hj32, hax,
    hc32, hdc, hla, hlb, hlev, hmod⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, hneed, hl0, hr0⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [combC, lvC, MachineData.noMem] at hneed hst hl0 hr0 hsa hva
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hst (by omega)
  have hsN : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by
    have := hst.2.1; rw [hsp] at this ⊢; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢; omega
  simp only [CMem]
  xrun hk
  ·
    rename_i hnz
    have hj1 : j ≠ 0 := by
      intro h0; rw [← hbx] at h0
      have : s.regs.rbx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [LCells]
    rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by omega)]
    xcallHe hsucc with (⟨σj.store, imgj, vij⟩ : MkArgs2 V) (frame := F)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, h14, h15]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hP.imgOK, hP.tabs, ?_⟩
      rw [zext32 hax hc32, hdc]; rfl
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨StoreAcc2.of_geom hsa hP.grow.len hP.grow.tabs, hP.tacc, trivial⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - 16#64) = 0#64 := by
        rw [hsp]; bv_omega
      refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> rw [e] <;> simp
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (lv_exh (hends.1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted)
        (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
        (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2) (Zeroness.any_of (by xent) hm')))
    case hret =>
      intro s' _
      refine wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk, hok', hvok', hva', hgr, hfresh, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
      rw [zext32 hax hc32] at hmk
      obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLSucc2_spec_WF2 hP.imgOK.wf2 hdc hmk
      have hi : σj.store.intern2 (.l (.succ c)) = some (s'.regs.rax.toBitVec.toNat, st') := hmk
      have hc32' := lt32L hok' hdec
      have hva2 : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hva'
      have hP2 : LPost V t.regs.r14.toBitVec σj { σj with store := st' } imgj img' vi' :=
        LPost.intern hP.ls hP.imgOK (by simp only [KidsOK, hdc, Option.isSome_some]) hi hok' hvok' hva2 hgr
          (hfresh 2 (by simp))
      xrun hk
      xcut (.wrap { σj with store := st' } img' vi')
      · refine ⟨⟨hsp, hal, hbp, h12, h13, h14, h15, rfl, hkept, hargs', hacc'⟩, hP.trans hP2, j',
          s'.regs.rax.toBitVec.toNat, .succ lc, la0, lb0, ?_, by omega, rfl, hc32', hdec, hla, hlb,
          by rw [hlev, lsuccN_succ], fun h σ₂ hs => hmod h σ₂ (sucN_head (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hi) hs)⟩
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hbx]; omega
      · simp only [CMem, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hm ⊢
        rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by omega)]
        rw [h14, h15] at hm
        xsep hm
      · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hbx]; omega
  ·
    rename_i hz
    have hj0 : j = 0 := by rw [← hbx, hz]; rfl
    subst hj0
    xend
    refine lv_ret σj imgj vij ?_ hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
      ⟨c, hmod c σj rfl, ⟨hax, la0, lb0, hla, hlb, by rw [hlev]; exact hdc⟩, hP⟩ ?_
    · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; bv_omega
    · rw [hsp, Zeroness.split8 (r := s.regs.rsp.toBitVec + 8#64) (by rw [← hsp]; omega)]
      rw [show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by bv_omega]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left
        (pointsTo64_memRegion _ t.regs.rbx.toBitVec))) hm
      xsep hm'

theorem combC_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")) :
    (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ccuts V x R ra t).runs_label
    (fun
      | .entry => r_centry hk V x R ra t
      | .loop => r_cloop hk V x R ra t
      | .mk => r_cmk hk V hmax x R ra t
      | .wrap σj imgj vij => r_cwrap hk V hsucc x R ra t σj imgj vij) .entry rfl
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem lvl_combining_meets {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.lvl_simplify k)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")) :
    (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining") :=
  combC_meets_code (code_eq_text2 ▸ hk) V hsucc hmax

end ConLecheX86.F2.Prove.Lvl.Simp
