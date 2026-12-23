import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.ClTop
import AsmRead
import ConLecheX86.Prove.F0.ExitsRet
import ConLecheX86.Prove.F0.StateBlock

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.ClCheck

def b1 : Program := ⸨prog|
cl_check__small:
  movl $3, %eax
  retq⸩

/-! ## Zero bytes -/

/-- `n` zero bytes at `a`. A plain definition (not an `abbrev`): the simplifier's procedures would otherwise see
`List.replicate n 0` and write out the list (n is up to 2^37 here). -/
def zbytes (a : BitVec 64) (n : Nat) : SepProp := a ↦ₛ List.replicate n 0#8

theorem zbytes_split (a : BitVec 64) (m n : Nat) :
    zbytes a (m + n) = zbytes a m ∗ zbytes (a + BitVec.ofNat 64 m) n := by
  unfold zbytes
  rw [← List.replicate_append_replicate, pointsToBytes_append, List.length_replicate]

/-! ## The boot check's numbers -/

/-- The pad of the boot check: `(-work) mod 2^21`, as `negq; andl $2097151, %eax` leave it. -/
abbrev padOf (w : BitVec 64) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 (-w) &&& 2097151#32)

theorem padOf_toNat (w : BitVec 64) : (padOf w).toNat = (2 ^ 64 - w.toNat) % 2 ^ 21 := by
  simp only [padOf, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (2097151#32).toNat = 2 ^ 21 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_neg]
  have hw := w.isLt
  omega

theorem padOf_lt (w : BitVec 64) : (padOf w).toNat < 2 ^ 21 := by
  rw [padOf_toNat]; exact Nat.mod_lt _ (by decide)

/-- W' = work + pad is 2 MiB aligned and does not wrap when the region holds the pad. -/
theorem wbase_aligned (w : BitVec 64) (L : Nat) (hw : w.toNat + L ≤ 2 ^ 64) (hL : (padOf w).toNat < L) :
    (w + padOf w).toNat = w.toNat + (padOf w).toNat ∧ (w + padOf w).toNat % 2 ^ 21 = 0 := by
  have h1 := padOf_toNat w
  have hw' := w.isLt
  constructor
  · rw [BitVec.toNat_add]; omega
  · rw [BitVec.toNat_add]; omega

theorem zb_region (a : BitVec 64) (n : Nat) : zbytes a n ⊢ memRegion a n := by
  have h := pointsToBytes_memRegion a (List.replicate n 0#8)
  rwa [List.length_replicate] at h

/-- A callee's pre with its frame part, and the caller's frame after it. -/
theorem pre_frame {Q A B F : SepProp} (h : Q ⊢ A ∗ B) : Q ∗ F ⊢ A ∗ (B ∗ F) := by
  rw [← sepConj_assoc]; exact sepConj_mono_left h

theorem pre_frame2 {P Q A B F : SepProp} (h : P ∗ Q ⊢ A ∗ B) : P ∗ (Q ∗ F) ⊢ A ∗ (B ∗ F) := by
  rw [← sepConj_assoc, ← sepConj_assoc]; exact sepConj_mono_left h

/-- Keep the saved words, the return cell and the caller's frame of a run's end; the rest goes to `anyHeap`. -/
theorem keep_tail {A B C D EC CR Y R : SepProp} :
    A ∗ (B ∗ (C ∗ (D ∗ (EC ∗ (CR ∗ (Y ∗ R)))))) ⊢ EC ∗ (CR ∗ (anyHeap ∗ R)) := by
  have h : A ∗ (B ∗ (C ∗ (D ∗ (EC ∗ (CR ∗ (Y ∗ R)))))) ⊢ EC ∗ (CR ∗ ((A ∗ (B ∗ (C ∗ (D ∗ Y)))) ∗ R)) := by
    xent
  exact entails_trans h (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))

/-- The return's memory: the return cell and the caller's frame; the saved words go to `anyHeap`. -/
theorem ret_tail {C1 C2 C3 C4 C5 C6 C7 CR H R : SepProp} :
    C1 ∗ (C2 ∗ (C3 ∗ (C4 ∗ (C5 ∗ (C6 ∗ (C7 ∗ (CR ∗ (H ∗ R)))))))) ⊢ CR ∗ (anyHeap ∗ R) := by
  have h : C1 ∗ (C2 ∗ (C3 ∗ (C4 ∗ (C5 ∗ (C6 ∗ (C7 ∗ (CR ∗ (H ∗ R)))))))) ⊢
      CR ∗ ((C1 ∗ (C2 ∗ (C3 ∗ (C4 ∗ (C5 ∗ (C6 ∗ (C7 ∗ H))))))) ∗ R) := by
    xent
  exact entails_trans h (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _)))

theorem drop_two {A B C : SepProp} : A ∗ (B ∗ C) ⊢ anyHeap ∗ C := by
  rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- A writable span inside a writable fact, at an address written as base plus offset. -/
theorem wr_at [XHost] {b : BitVec 64} {N : Nat} (h : WrOK b N) (o n : Nat) (ho : o + n ≤ N) {ea : BitVec 64}
    (he : ea = b + BitVec.ofNat 64 o) : WrOK ea n := he ▸ h.sub o n ho

theorem addr_boot (a : BitVec 64) : a + 2097152#64 - 8 - BitVec.ofNat 64 0 = a + BitVec.ofNat 64 2097144 := by
  bv_omega

theorem addr_zero (a : BitVec 64) : a = a + BitVec.ofNat 64 0 := by simp

/-! ## The state block at the call: fourteen words and the zero gaps -/

open ConLecheX86.Prove.Exit (Saved ExitCells)

def ArgCells (S : BitVec 64) (f W il L ip pp pl : BitVec 64) : SepProp :=
  ((S + 64#64) ↦₆₄ f) ∗ ((S + 512#64) ↦₆₄ W) ∗ ((S + 520#64) ↦₆₄ il) ∗ ((S + 1208#64) ↦₆₄ L) ∗
    ((S + 1408#64) ↦₆₄ ip) ∗ ((S + 1416#64) ↦₆₄ pp) ∗ ((S + 1424#64) ↦₆₄ pl)

/-- The words of the state block's 4096 bytes that none of the fourteen words covers, zero: the words
`entry_layout` writes and every other word (`zeroOffs`). -/
def Gaps (S : BitVec 64) : SepProp :=
  ConLecheX86.Prove.F0.Layout.cellsAt S (ConLecheX86.Prove.F0.Layout.offs.map (·, 0#64)) ∗
    ConLecheX86.Prove.F0.Layout.cellsAt S (ConLecheX86.Prove.F0.Layout.zeroOffs.map (·, 0#64))

/-- The saved words all zero. -/
def saved0 : Saved := ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem exitCells_def (S : BitVec 64) (w : Saved) : ExitCells S w =
    ((S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗ ((S + 24#64) ↦₆₄ w.r12) ∗
      ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15)) := rfl

/-- The saved words' cells, opened in front of a frame. -/
theorem exit_cells_open (S : BitVec 64) (w : Saved) (X : SepProp) :
    ExitCells S w ∗ X ⊢ (S ↦₆₄ w.ersp) ∗ ((S + 8#64) ↦₆₄ w.rbx) ∗ ((S + 16#64) ↦₆₄ w.rbp) ∗
      ((S + 24#64) ↦₆₄ w.r12) ∗ ((S + 32#64) ↦₆₄ w.r13) ∗ ((S + 40#64) ↦₆₄ w.r14) ∗ ((S + 48#64) ↦₆₄ w.r15) ∗ X := by
  rw [exitCells_def]; xent

theorem zsplit (a : BitVec 64) (o m n N o' : Nat) (h : m + n = N) (h' : o + m = o') :
    zbytes (a + BitVec.ofNat 64 o) N = zbytes (a + BitVec.ofNat 64 o) m ∗ zbytes (a + BitVec.ofNat 64 o') n := by
  subst h h'
  rw [zbytes_split, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The zero state block** is the fourteen words (zero) and the gaps. -/
theorem block0 (S : BitVec 64) :
    zbytes S 4096 ⊢ ExitCells S saved0 ∗ ArgCells S 0 0 0 0 0 0 0 ∗ Gaps S := by
  have e0 : ConLecheX86.Prove.F0.Layout.at' S ConLecheX86.Model.Layout.W_S = S := by
    simp [ConLecheX86.Prove.F0.Layout.at', ConLecheX86.Model.Layout.W_S]
  have hz : S + BitVec.ofNat 64 0 = S := by simp
  have h := ConLecheX86.Prove.F0.Layout.state_block_cells S
  rw [e0] at h
  unfold zbytes
  rw [show (4096 : Nat) = ConLecheX86.Model.Layout.S_SIZE from rfl, show (0#8 : BitVec 8) = 0 from rfl, h]
  simp only [ConLecheX86.Prove.F0.Layout.clOffs, List.map_cons, List.map_nil, ConLecheX86.Prove.F0.Layout.cellsAt,
    sepConj_emp, ConLecheX86.Model.Layout.S_FUEL, ConLecheX86.Model.Layout.S_WBASE, ConLecheX86.Model.Layout.S_IN,
    ConLecheX86.Model.Layout.S_IN_LEN, ConLecheX86.Model.Layout.S_PINS, ConLecheX86.Model.Layout.S_PINS_LEN,
    ConLecheX86.Model.Layout.S_WORK_LEN, hz, exitCells_def, ArgCells, Gaps, saved0]
  xent

/-- **The work region at the boot check not taken** (`pad + 2 MiB ≤ n`): the pad, the state block (4096 bytes at
`W' = w + pad`), the boot stack below its return cell, the boot return cell at `W' + 2 MiB - 8`, the rest. -/
theorem carve (w : BitVec 64) (n : Nat) (hb : (padOf w).toNat + 2097152 ≤ n) :
    zbytes w n = zbytes w (padOf w).toNat ∗ (zbytes (w + padOf w) 4096 ∗
      zbytes (w + padOf w + 4096#64) 2093048 ∗ zbytes (w + padOf w + 2097144#64) 8 ∗
      zbytes (w + padOf w + 2097152#64) (n - (padOf w).toNat - 2097152)) := by
  have e1 : n = (padOf w).toNat + (n - (padOf w).toNat) := by omega
  rw [e1, zbytes_split, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left]
  congr 1
  have e0 : w + padOf w = w + padOf w + BitVec.ofNat 64 0 := by simp
  rw [e0, zsplit (w + padOf w) 0 4096 (n - (padOf w).toNat - 4096) _ 4096 (by omega) rfl,
    zsplit (w + padOf w) 4096 2093048 (n - (padOf w).toNat - 2097144) _ 2097144 (by omega) rfl,
    zsplit (w + padOf w) 2097144 8 (n - (padOf w).toNat - 2097152) _ 2097152 (by omega) rfl, ← e0]

/-- The boot check not taken, as numbers. -/
theorem boot_of_ult (w v : BitVec 64) (h : v.ult (padOf w + 2097152#64) = false) :
    (padOf w).toNat + 2097152 ≤ v.toNat := by
  have hp := padOf_lt w
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  have e : (padOf w + 2097152#64).toNat = (padOf w).toNat + 2097152 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e] at h
  exact h

/-- The writable bytes from `W'` on. -/
theorem wr_from [XHost] (w : BitVec 64) {n : Nat} (h : WrOK w n) (hb : (padOf w).toNat ≤ n) :
    WrOK (w + padOf w) (n - (padOf w).toNat) := by
  have := h.sub (padOf w).toNat (n - (padOf w).toNat) (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-! ## The region of `cl_check` -/

open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top

/-- `callPre` written out (an rfl lemma). -/
theorem callPre_def [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : callPre code ro k0 k1 a =
    (pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗
      pointsToBytes a.work (List.replicate a.wlen 0#8) ∗ ConLecheX86.Check.textImage code ro k0 k1) := rfl

/-! ## What `cl_check`'s proof takes of its callees (`entry_layout`, `fr_main`, `drv_fold`) -/

variable [XHost]

open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl (foldC room StackCells)

/-- The boot check not taken: the pad and the 2 MiB boot area fit in the work region. -/
abbrev BootOK (a : CallArgs) : Prop := (padOf a.work).toNat + 2097152 ≤ a.wlen

/-- `W'`, the 2 MiB aligned base (the state block `S = W'`). -/
abbrev Wof (a : CallArgs) : BitVec 64 := a.work + padOf a.work

/-- The work length from `W'` (S_WORK_LEN). -/
abbrev Lof (a : CallArgs) : Nat := a.wlen - (padOf a.work).toNat

/-- `B = W' + 2^37` (r15: the arena's base, W_ARENA). -/
abbrev Bof (a : CallArgs) : BitVec 64 := Wof a + 137438953472#64

/-- The state words the prologue stores, with the call's values. -/
abbrev ArgCellsOf (a : CallArgs) : SepProp :=
  ArgCells (Wof a) 4611686018427387904#64 (Wof a) (BitVec.ofNat 64 a.b.size) (BitVec.ofNat 64 (Lof a)) a.inp
    a.pins (BitVec.ofNat 64 a.pb.size)

/-- The read-only parts of the call: the input, the pins, the text's image. -/
def RO3 [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗
    ConLecheX86.Check.textImage code ro k0 k1

/-- The access facts of the call that a callee may be handed (`CallAcc` without the return cell). -/
def GrantAcc (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : Prop :=
  RdOK a.inp a.b.size ∧ RdOK a.pins a.pb.size ∧ RdOK a.work a.wlen ∧ WrOK a.work a.wlen ∧
    ∀ x, ConLecheX86.Check.V2.ImageSet code ro k0 k1 x → XHost.rd x

inductive Cut | entry

/-- The one cut: `cl_check`'s entry. -/
def cuts (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "cl_check"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (clC code ro k0 k1).args x s ∧ (clC code ro k0 k1).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (callPre code ro k0 k1 x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- The exits' placement on the host. -/
structure ExitsAt where
  kr : Nat
  kd : Nat
  ke : Nat
  hr : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_reject kr
  hd : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_decline kd
  he : XInfixAt ConLecheX86.Text.F0Exits.fn.cl_exhausted ke

/-- **A callee's give-up continues through the exits to `cl_check`'s return** with the answer 1, 2 or 3: the
callee was entered at `e` with `r14 = S`, the saved words at `S` are the call's (`w.Of t`), the frame holds them, the
return cell and `R`. -/
theorem exit_cont (X : ExitsAt) {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {R : SepProp} {ra : Int64}
    {t e s' : MachineData} {a' : Int64} {S : BitVec 64} {w : Saved} {A Y : SepProp} {n : Nat}
    (hg : GiveUpAt e a' s') (hS : e.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hw : w.Of t) (hkept : Kept t e)
    (hm : s'.dmem ⊨ anyHeap ∗ (A ∗ (ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (Y ∗ R))))) :
    Runs a' s' ((cuts code ro k0 k1 x R ra t).Tgt ((clC code ro k0 k1).Outcome 0 x R ra t) n) := by
  have hm' : s'.dmem ⊨ ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ ((anyHeap ∗ A) ∗ (Y ∗ R))) := by
    refine Satisfies.mono ?_ hm
    xent
  refine (ConLecheX86.Prove.Exit.GiveUpAt.runs X.hr X.hd X.he hg hS hrS hrR hm').mono fun st ⟨v, hv, hp⟩ => ?_
  have hkept' : Kept t s' := ConLecheX86.Prove.Exit.kept_trans hkept hg.2.2.2.2
  obtain ⟨hpc, hret, hk, hax⟩ := ConLecheX86.Prove.Exit.ExitPost.ret hp hw hg.2.2.2.1 hkept'
    (Q := anyHeap ∗ R) (by
      rw [← sepConj_assoc, ← sepConj_assoc]
      exact sepConj_mono (entails_anyHeap _) (entails_refl _))
  rw [Int64.ofBitVec_toBitVec] at hpc hret
  have hc := ConLecheX86.Prove.Exit.exit_claim x hv
  rw [← hax] at hc
  exact Or.inl (Or.inl ⟨hpc, hret, hk, hc.1, hc.2⟩)

end ConLecheX86.Prove.F9.ClCheck
