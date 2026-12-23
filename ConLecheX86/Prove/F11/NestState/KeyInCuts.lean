import ConLecheX86.Prove.F11.NestState.Code
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.NestState.KeyLemmas
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.NestSt.KeyIn

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open ConLecheX86.Prove.F11.Nest (KeyRO KChain)
open ConLecheX86.Prove.F11.NestState.Code (code)

/-- A KEY's three words and its ds cells, opened. -/
structure KV where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  vs : List (BitVec 32)

/-- What the opened words say of the key `k` (`KeyRO`'s facts, the access facts apart). -/
def KV.Facts (g : KV) (k : NestKey) : Prop :=
  (g.w0.setWidth 32).toNat = k.cname ∧ ((g.w0 >>> 32).setWidth 32).toNat = k.lvls ∧
    (g.w2.setWidth 32).toNat = k.ds.length ∧ g.vs.map BitVec.toNat = k.ds

/-- A chain cell, opened: its next cell and its inline KEY. -/
structure CV where
  nx : BitVec 64
  key : KV

inductive Cut
  | entry
  | cell (g : KV) (pre post : List NestKey)
  | ds (g : KV) (pre : List NestKey) (k' : NestKey) (post' : List NestKey) (cv : CV)

variable [XHost]

/-- What holds at every cut besides the walk: the System V registers, the return cell, `rsi = K`. -/
def Base (x : KIArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.rsi.toBitVec = x.K ∧ RdOK s.regs.rsi.toBitVec 24

/-- `r8`, `r9`, `r10`: K's cname, lvls, nds. -/
def KRegs (g : KV) (s : MachineData) : Prop :=
  s.regs.r8.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 g.w0) ∧
    s.regs.r9.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (g.w0 >>> 32)) ∧
    s.regs.r10.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 g.w2)

/-- The measure's unit per cell: more than any ds loop. -/
def U : Nat := 2 ^ 32 + 2

def cuts (x : KIArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_key_in" | .cell .. => "ib_key_in__cell" | .ds .. => "ib_key_in__ds"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        keyInC.args x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .cell g pre post => fun s => Base x t s ∧ KRegs g s ∧ g.Facts x.k ∧ RdOK g.w1 (4 * g.vs.length) ∧
        x.ks = pre ++ post ∧ pre.contains x.k = false
    | .ds g pre k' post' cv => fun s => Base x t s ∧ KRegs g s ∧ g.Facts x.k ∧ cv.key.Facts k' ∧
        RdOK s.regs.rdx.toBitVec (4 * g.vs.length) ∧ RdOK s.regs.rdi.toBitVec 32 ∧
        RdOK s.regs.rax.toBitVec (4 * cv.key.vs.length) ∧ s.regs.rdi.toBitVec ≠ 0#64 ∧
        s.regs.rdx.toBitVec = g.w1 ∧ s.regs.rax.toBitVec = cv.key.w1 ∧
        x.ks = pre ++ k' :: post' ∧ pre.contains x.k = false ∧ k'.cname = x.k.cname ∧ k'.lvls = x.k.lvls ∧
        cv.key.vs.length = g.vs.length ∧ s.regs.rcx.toBitVec.toNat ≤ g.vs.length ∧
        g.vs.take s.regs.rcx.toBitVec.toNat = cv.key.vs.take s.regs.rcx.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (keyInC.pre x t.noMem ∗ R))
    | .cell g _ post => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (KChain s.regs.rdi.toBitVec post ∗
          ((s.regs.rsi.toBitVec ↦₆₄ᵣ g.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ᵣ g.w1) ∗
            ((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ g.w2) ∗ (g.w1 ↦₃₂ᵣ* g.vs)) ∗
          ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R)))
    | .ds g _ _ post' cv => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ cv.nx) ∗ ((s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ cv.key.w0) ∗
            ((s.regs.rdi.toBitVec + 16#64) ↦₆₄ᵣ cv.key.w1) ∗ ((s.regs.rdi.toBitVec + 24#64) ↦₆₄ᵣ cv.key.w2) ∗
            (s.regs.rax.toBitVec ↦₃₂ᵣ* cv.key.vs) ∗ KChain cv.nx post') ∗
          ((s.regs.rsi.toBitVec ↦₆₄ᵣ g.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ᵣ g.w1) ∗
            ((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ g.w2) ∗ (s.regs.rdx.toBitVec ↦₃₂ᵣ* g.vs)) ∗
          ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R)))
  meas
    | .entry => fun _ => U * (x.ks.length + 1)
    | .cell _ _ post => fun _ => U * post.length + 1
    | .ds g _ _ post' _ => fun s => U * post'.length + 2 + (g.vs.length - s.regs.rcx.toBitVec.toNat)

theorem wpS_open {α : Type} {φ : α → Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {M' : α → DataMem → Prop}
    (hM : ∀ m, M m → ∃ a, φ a ∧ M' a m) (h : ∀ a, φ a → wpS p Q E s (M' a)) : wpS p Q E s M :=
  fun m hm => let ⟨a, ha, hm'⟩ := hM m hm; h a ha m hm'

omit [XHost] in
/-- Keep `Q` of a memory that holds `Q` and something else `D` (read-only leftovers of the walk). -/
theorem sat_keep {P Q D : SepProp} {m : Mem 64} (hm : m ⊨ P) (h : P ⊢ Q ∗ D) : m ⊨ Q :=
  X86WP.Heap.SepProp.Satisfies.drop_left
    (SepProp.Satisfies.mono (X86WP.Heap.Entails.trans h (X86WP.Heap.Entails.of_eq (SepProp.sepConj_comm Q D))) hm)

/-- A return of `ib_key_in`: the contract's outcome from the answer and the memory handed back. -/
theorem ki_ret {x : KIArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if x.ks.contains x.k then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((KChain x.c x.ks ∗ KeyRO x.K x.k) ∗ R)) :
    keyInC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [keyInC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

end ConLecheX86.Prove.F11.NestSt.KeyIn
