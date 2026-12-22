import ConLecheX86.F2.Prove.F7.UnfoldWhnfTail2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfLam2
import ConLecheX86.F2.Prove.F7.UnfoldWhnfM2

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc rmC whnfCoreC Geom)
open ConLecheX86.Prove.F7 (HD HFD LiveE KnotWords resH fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The model facts of the head once `const_val_at` answered `v`: the entry's term `x.a.i` has a constant head
`hd` naming a definition whose level count matches, and the value at `hd` is `v`, reached from the entry's state
`x.σ` at `σ1` (the first five hypotheses of `uwc_some`, `uwc_k0`, `uwc_nonlam`, `uwc_lam`). -/
def HeadM (x : KArgs V HD) (v : Handle) (σ1 : RState) : Prop :=
  ∃ (hd n us : Handle) (cv : CValH) (xv : Handle) (b : ReducibilityHint),
    Red.appFnS x.σ.store x.a.i = some hd ∧ x.σ.store.viewE? hd = some (.const n us) ∧
    x.fe.findV x.σ.store n = some (.defnInfo cv xv b) ∧ x.σ.store.lsLen? us = some cv.lps.length ∧
    constValAtFH x.fe (constValMissHF2 x.fe) hd x.σ = .ok (v, σ1)

/-- What holds at every label after the head, in a call entered at `t` with the ghost `x`: `TailPre`'s facts
but `rax`, `a` and the model fact (the frame in place, DF clear, `Kept`, `r14`/`r15`, the entry's alignment,
`uwcC2`'s `args`/`acc` at the entry, the image `x1` for `σ1` reached by knot calls, the fuel not risen). -/
def MidPre (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  (uwcC2 V K n nu).args x t.noMem ∧ (uwcC2 V K n nu).acc x t.noMem ∧
  KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img

/-- At `unfold_whnf_c__buf`: the value `v` (`rbp`) is not a λ, the term `x.a.i` (`rbx`) has `kk ≥ 1` arguments
(`r12`), `rcx` is the buffer's size and the room test passed (`rsp - lim` without a borrow, `rcx` not above it). -/
def BufPre (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (v kk : Nat) (s : MachineData) : Prop :=
  MidPre V K n nu x t σ1 x1 φ1 s ∧ HeadM V x v σ1 ∧
  s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = kk ∧
  1 ≤ kk ∧ Red.numArgsS σ1.store x.a.i 0 = some kk ∧ (σ1.store.viewE? x.a.i).isSome ∧ LiveE σ1.store v ∧
  (∃ w, σ1.store.viewE? v = some w ∧ ∀ ty b, w ≠ .lam ty b) ∧
  s.regs.rcx.toBitVec.toNat = bufSz kk ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧
  bufSz kk ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat

/-- At `unfold_whnf_c__lam`: the value `v` (`rbp`) is the λ `.lam ty b`, the term `x.a.i` (`rbx`) has
`kk ≥ 1` arguments (`r12`). -/
def LamPre (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (v kk ty b : Nat) (s : MachineData) : Prop :=
  MidPre V K n nu x t σ1 x1 φ1 s ∧ HeadM V x v σ1 ∧
  s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.rbp.toBitVec.toNat = v ∧ s.regs.r12.toBitVec.toNat = kk ∧
  1 ≤ kk ∧ Red.numArgsS σ1.store x.a.i 0 = some kk ∧ (σ1.store.viewE? x.a.i).isSome ∧ LiveE σ1.store v ∧
  σ1.store.viewE? v = some (.lam ty b)

/-- The end of a piece that reaches the tail: `tail_runs`'s hypotheses for some image, fuel and handle. -/
def AtTail (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "unfold_whnf_c__tail_v" ∧
  ∃ (σ1 : RState) (x1 : KImg V) (φ1 : Nat) (a : Handle), TailPre V K n nu x t σ1 x1 φ1 a st.data ∧
    SepProp.Satisfies (TailMem V x R ra t x1 φ1 st.data.regs.rsp.toBitVec) st.data.dmem

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
