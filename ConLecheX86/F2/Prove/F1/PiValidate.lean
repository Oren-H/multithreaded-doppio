import ConLecheX86.Prove.F1.PiValidate
import ConLecheX86.F2.Prove.F1.PvCtors
import ConLecheX86.F2.Prove.F1.PvRecs
import ConLecheX86.F2.Prove.F1.PvRecsRun
import ConLecheX86.F2.Prove.F1.PvUnsafe
import ConLecheX86.F2.Prove.F1.PvFlags
import ConLecheX86.F2.Prove.F1.PvNParams
import ConLecheX86.F2.Prove.F1.PvAlls
import ConLecheX86.F2.Prove.F1.PvFlat

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F1.PiValidate

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.ValLink
open ConLecheX86.Prove.F1.PiValidate (HandlesOK)

def b0 : Program := ⸨prog|
pi_validate:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq %rdi, %rbx
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  call pv_unsafe
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  call pv_flags
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  call pv_nparams
  movq %rax, %rbp
  movq 16(%rbx), %rdi
  movq 24(%rbx), %rsi
  movl $160, %edx
  movq %rbx, %rcx
  call pv_alls
  movq 48(%rbx), %rdi
  movq 56(%rbx), %rsi
  movl $120, %edx
  movq %rbx, %rcx
  call pv_alls
  movq %rbx, %rdi
  call pv_flat
  movq %rbx, %rdi
  movq %rbp, %rsi
  call pv_ctors
  movq %rbx, %rdi
  movq %rbp, %rsi
  call pv_recs
  movq %rbp, %rax
  addq $8, %rsp
  popq %rbp
  popq %rbx
  ret⸩

def code : Program := b0

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.pi_validate := by rfl

/-- The ghost values of a call: LREC (address, words), the state block `S`, ORD (base, words), INDBUF (base, words)
with the TYPE, CTOR and REC blocks at word offsets `o`, `oc`, `or`, LISTBUF (base, words), the arena (base, words),
the parser's state `p` (its store, its id maps) and the line's records. -/
structure Args where
  lr : BitVec 64
  LR : List (BitVec 64)
  S : BitVec 64
  ob : BitVec 64
  OW : List (BitVec 64)
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  oc : Nat
  or : Nat
  lb : BitVec 64
  LW : List (BitVec 64)
  B : BitVec 64
  us : List (BitVec 32)
  p : PState
  tys : List IndTypeRec
  cts : List IndCtorRec
  rcs : List IndRecRec

/-- The LISTBUF word offset a list pointer word stands for. -/
def offOf (x : Args) (ptr : BitVec 64) : Nat := (ptr - x.lb).toNat / 8

/-- The offsets of the types' `all` lists, the types' `ctors` lists, the recursors' `all` lists. -/
def olsT (x : Args) : List Nat := (List.range x.tys.length).map fun i => offOf x (x.IW.getD (x.o + 20 * i + 1) 0#64)
def olsC (x : Args) : List Nat := (List.range x.tys.length).map fun i => offOf x (x.IW.getD (x.o + 20 * i + 3) 0#64)
def olsR (x : Args) : List Nat := (List.range x.rcs.length).map fun r => offOf x (x.IW.getD (x.or + 15 * r + 1) 0#64)

/-- `pv_flat`'s ghost record at the call. -/
def xf (x : Args) : PvFlat.Args :=
  xFlat x.lr x.LR x.S x.ob x.OW x.ib x.IW x.o x.tys.length x.cts.length x.lb x.LW (olsC x)

/-- `pv_ctors`'s ghost record at the call: ORD as `pv_flat` leaves it. -/
def xc (x : Args) : ConLecheX86.F2.Prove.F1.PvCtors.Args :=
  ⟨x.lr, x.LR, x.S, x.ob, PvFlat.ordOut (xf x), x.ib, x.IW, x.o, x.tys.length, x.oc, x.cts.length, x.B, x.us,
    x.p.st, nPdOf x.tys⟩

/-- ORD on a return: `pv_ctors`'s output over `pv_flat`'s. -/
def finalOrd (x : Args) : List (BitVec 64) := ConLecheX86.F2.Prove.F1.PvCtors.ctorsOut (xc x)

/-- What the caller gives (`pa_ind_build`'s state after `pa_ind_res`): `rdi` LREC, `r14` the state block, `r15` the
arena; LREC's words 2..7 the TYPE, CTOR and REC blocks with their numbers; the records stand in INDBUF at the
resolved maps; INDBUF not at address 0 and inside the address space; ORD inside the address space; the store
well-formed, its arena words standing for it (STR nodes included), every handle of the maps decoding. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.lr ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.tys.length ∧ x.LR.getD 4 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oc) ∧
  x.LR.getD 5 0#64 = BitVec.ofNat 64 x.cts.length ∧ x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * x.or) ∧
  x.LR.getD 7 0#64 = BitVec.ofNat 64 x.rcs.length ∧
  View x.p x.tys x.cts x.rcs x.ib x.IW x.o x.oc x.or x.lb x.LW ∧
  0 < x.ib.toNat ∧ x.ib.toNat + 8 * x.IW.length < 2 ^ 64 ∧ x.ob.toNat + 8 * x.OW.length < 2 ^ 64 ∧
  x.p.st.WF2 ∧ ArenaOK2 x.p.st x.us ∧ ConLecheX86.F2.Prove.F1.PvRecs.StrOK x.p.st x.us ∧ HandlesOK x.p

/-- The memory of a call, with ORD's words `W`. -/
def Cells (x : Args) (W : List (BitVec 64)) : SepProp :=
  (x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗ ((x.S + 832#64) ↦₆₄ (x.ob + BitVec.ofNat 64 (8 * x.OW.length))) ∗
    (x.ob ↦₆₄* W) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us)

/-- On a return: validateIndH passes with `nPd` in `rax`, and ORD's entry `k` is the CTOR block address and the
type index of `ordered[k]`. -/
def Res (x : Args) (rax : BitVec 64) : Prop :=
  rax.toNat = nPdOf x.tys ∧
  ∃ ordered, validateIndH x.p x.tys x.cts x.rcs = .ok (ordered, nPdOf x.tys) ∧ ordered.length = x.cts.length ∧
    2 * x.cts.length ≤ x.OW.length ∧
    ∀ k, k < x.cts.length → ∃ y i, ∃ (hy : y < x.cts.length), i < x.tys.length ∧
      ordered[k]? = some (x.cts[y], wn x.IW (x.o + 20 * i + 10)) ∧
      (finalOrd x).getD (2 * k) 0#64 = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) ∧
      (finalOrd x).getD (2 * k + 1) 0#64 = BitVec.ofNat 64 i

variable [XHost]

def piValidateC : Contract Args where
  pre x _ := Cells x x.OW
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lr (8 * x.LR.length) ∧ X86WP.RdOK (x.S + 824#64) 16 ∧
    X86WP.WrOK x.ob (8 * x.OW.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length) ∧
    X86WP.RdOK x.lb (8 * x.LW.length) ∧ X86WP.RdOK x.B (4 * x.us.length)
  post x _ _ := Cells x (finalOrd x)
  res x _ s := Res x s.regs.rax.toBitVec
  ends _ t a s := GiveUpAt t a s

/-- The reservation: the two pushed words and the slot (24), the call's return cell (8), the deepest callee's 64
(`pv_ctors`, `pv_recs`). -/
abbrev D : Nat := 96

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pi_validate"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ piValidateC.args x s ∧ piValidateC.acc x s ∧
        StackAt 96 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 96) 96 ∗
        (((x.lr ↦₆₄* x.LR) ∗ ((x.S + 824#64) ↦₆₄ x.ob) ∗
          ((x.S + 832#64) ↦₆₄ (x.ob + BitVec.ofNat 64 (8 * x.OW.length))) ∗
          (x.ob ↦₆₄* x.OW) ∗ (x.ib ↦₆₄* x.IW) ∗ (x.lb ↦₆₄* x.LW) ∗ (X86WP.Heap.pointsToWords32 x.B x.us)) ∗ R))
  meas
    | .entry => fun _ => 0

/-! ### Pure facts of the call arguments -/

omit [XHost] in
/-- A list field's pointer word is LISTBUF's base plus 8 times the word offset `offOf` reads back. -/
theorem listAt_off {f : Rsv} {lb : BitVec 64} {LW : List (BitVec 64)} {ptr cnt : BitVec 64} {xs : List Nat}
    (h : ListAt f lb LW ptr cnt xs) (h64 : 8 * LW.length < 2 ^ 64) :
    ptr = lb + BitVec.ofNat 64 (8 * ((ptr - lb).toNat / 8)) ∧ (ptr - lb).toNat / 8 + cnt.toNat ≤ LW.length := by
  obtain ⟨hc, off, hp, hb, _⟩ := h
  have e : (ptr - lb).toNat / 8 = off := by
    rw [hp, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [e]; exact ⟨hp, by omega⟩

omit [XHost] in
theorem getD_rmap {f : Nat → Nat} {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

omit [XHost] in
/-- The offsets of the lists the steps walk, from the view. -/
theorem offs_of {x : Args} (hv : View x.p x.tys x.cts x.rcs x.ib x.IW x.o x.oc x.or x.lb x.LW) :
    Offs x.tys x.rcs x.IW x.o x.or x.lb x.LW (olsT x) (olsC x) (olsR x) where
  lenT := by simp [olsT]
  lenC := by simp [olsC]
  lenR := by simp [olsR]
  allT i hi := by
    rw [olsT, getD_rmap hi]; exact listAt_off (hv.tys.2 i hi).all hv.lw64
  ctorsT i hi := by
    rw [olsC, getD_rmap hi]; exact listAt_off (hv.tys.2 i hi).ctors hv.lw64
  allR r hr := by
    rw [olsR, getD_rmap hr]; exact listAt_off (hv.rcs.2 r hr).all hv.lw64

omit [XHost] in
/-- The flattened lists' length: the counts' sum, when every list lies inside LISTBUF. -/
theorem flat_len {LW : List (BitVec 64)} {ols : List Nat} {cnt : Nat → Nat} :
    ∀ n, (∀ i, i < n → ols.getD i 0 + cnt i ≤ LW.length) →
      ((List.range n).flatMap fun i => (LW.drop (ols.getD i 0)).take (cnt i)).length = ((List.range n).map cnt).sum
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, List.length_append,
      flat_len n (fun i hi => h i (by omega))]
    have := h n (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_take, List.length_drop,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

omit [XHost] in
theorem pairs_len (a b : Nat → BitVec 64) :
    ∀ c, ((List.range c).flatMap fun k => [a k, b k]).length = 2 * c
  | 0 => rfl
  | c + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pairs_len a b c]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    omega

omit [XHost] in
theorem pairs_get (a b : Nat → BitVec 64) :
    ∀ c k, k < c → ((List.range c).flatMap fun k => [a k, b k])[2 * k]? = some (a k) ∧
      ((List.range c).flatMap fun k => [a k, b k])[2 * k + 1]? = some (b k)
  | 0, k, h => absurd h (Nat.not_lt_zero _)
  | c + 1, k, h => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [List.getElem?_append_left (by rw [pairs_len]; omega),
        List.getElem?_append_left (by rw [pairs_len]; omega)]
      exact pairs_get a b c k h
    · subst h
      rw [List.getElem?_append_right (by rw [pairs_len]; omega),
        List.getElem?_append_right (by rw [pairs_len]; omega), pairs_len]
      simp

omit [XHost] in
theorem ordOut_len {y : PvFlat.Args} (h : 2 * y.c ≤ y.OW.length) : (PvFlat.ordOut y).length = y.OW.length := by
  unfold PvFlat.ordOut
  rw [List.length_append, pairs_len, List.length_drop]; omega

omit [XHost] in
theorem ordOut_get {y : PvFlat.Args} {k : Nat} (hk : k < y.c) :
    (PvFlat.ordOut y)[2 * k]? = some ((PvFlat.flatW y).getD k 0#64) ∧
      (PvFlat.ordOut y)[2 * k + 1]? = some (BitVec.ofNat 64 ((PvFlat.tix y).getD k 0)) := by
  unfold PvFlat.ordOut
  rw [List.getElem?_append_left (by rw [pairs_len]; omega), List.getElem?_append_left (by rw [pairs_len]; omega)]
  exact pairs_get _ _ y.c k hk

omit [XHost] in
/-- ORD's entry `k` on a return: the CTOR block the name picks, and the type index. -/
theorem final_get {x : Args} {k y : Nat} (hk : k < x.cts.length)
    (hy : ConLecheX86.F2.Prove.F1.PvCtors.lastName (xc x) ((PvFlat.flatW (xf x)).getD k 0#64) = some y) :
    (finalOrd x).getD (2 * k) 0#64 = x.ib + BitVec.ofNat 64 (8 * (x.oc + 10 * y)) ∧
      (finalOrd x).getD (2 * k + 1) 0#64 = BitVec.ofNat 64 ((PvFlat.tix (xf x)).getD k 0) := by
  have ⟨e0, e1⟩ := ordOut_get (y := xf x) hk
  have m0 : (2 * k) % 2 = 0 := by omega
  have d0 : (2 * k) / 2 = k := by omega
  have m1 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  simp only [finalOrd, ConLecheX86.F2.Prove.F1.PvCtors.ctorsOut, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  show ((PvFlat.ordOut (xf x))[2 * k]?.map _).getD 0#64 = _ ∧ ((PvFlat.ordOut (xf x))[2 * k + 1]?.map _).getD 0#64 = _
  have hk' : k < (xc x).c := hk
  rw [e0, e1]
  simp only [Option.map_some, Option.getD_some, m0, d0, m1, hk', and_self, false_and, ↓reduceIte, hy]
  exact ⟨rfl, rfl⟩

omit [XHost] in
theorem handE {p : PState} (hh : HandlesOK p) {e w : Nat} (h : exprsR p e = some w) :
    w < 2 ^ 32 ∧ (p.st.viewE? w).isSome := hh.2 e w h

omit [XHost] in
theorem handN {p : PState} (hh : HandlesOK p) {e w : Nat} (h : namesR p e = some w) :
    w < 2 ^ 32 ∧ (p.st.viewN? w).isSome := hh.1 e w h

omit [XHost] in
/-- The fields of `pv_flat`'s ghost record that its memory names (`ordOut (xf x)` stays folded). -/
theorem xf_fields (x : Args) : (xf x).lr = x.lr ∧ (xf x).LR = x.LR ∧ (xf x).S = x.S ∧ (xf x).ob = x.ob ∧
    (xf x).OW = x.OW ∧ (xf x).ib = x.ib ∧ (xf x).IW = x.IW ∧ (xf x).lb = x.lb ∧ (xf x).LW = x.LW :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [XHost] in
/-- The function's grant of 96 bytes below its entry `rsp`, as the frame holds it at the return: the deepest
callee's 64, the calls' return cell, the slot, the two pushed words. -/
theorem grant96 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 D) D =
      memRegion (r - 96#64) 64 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8))) := by
  calc memRegion (r - BitVec.ofNat 64 D) D
      = memRegion (r - 96#64) (64 + 32) := rfl
    _ = memRegion (r - 96#64) 64 ∗ memRegion (r - 96#64 + BitVec.ofNat 64 64) (8 + 24) :=
        memRegion_split _ 64 32 (by decide)
    _ = memRegion (r - 96#64) 64 ∗ (memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 + BitVec.ofNat 64 8) (8 + 16)) := by
        rw [show r - 96#64 + BitVec.ofNat 64 64 = r - 32#64 by bv_omega, memRegion_split _ 8 24 (by decide)]
    _ = memRegion (r - 96#64) 64 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
          memRegion (r - 24#64 + BitVec.ofNat 64 8) (8 + 8))) := by
        rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega, memRegion_split _ 8 16 (by decide)]
    _ = _ := by
        rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by bv_omega, memRegion_split _ 8 8 (by decide),
          show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]

omit [XHost] in
/-- The 48 bytes `pv_alls` reserves at each of its two calls. -/
theorem grant48 (r : BitVec 64) :
    memRegion (r - 32#64 - BitVec.ofNat 64 PvAlls.D) PvAlls.D = memRegion (r - 80#64) 48 := by
  rw [show r - 32#64 - BitVec.ofNat 64 PvAlls.D = r - 80#64 by simp only [PvAlls.D]; bv_omega]

omit [XHost] in
/-- The 64 bytes `pv_ctors` and `pv_recs` reserve. -/
theorem grant64c (r : BitVec 64) :
    memRegion (r - 32#64 - BitVec.ofNat 64 ConLecheX86.F2.Prove.F1.PvCtors.D) ConLecheX86.F2.Prove.F1.PvCtors.D = memRegion (r - 96#64) 64 := by
  rw [show r - 32#64 - BitVec.ofNat 64 ConLecheX86.F2.Prove.F1.PvCtors.D = r - 96#64 by simp only [ConLecheX86.F2.Prove.F1.PvCtors.D]; bv_omega]

omit [XHost] in
theorem grant64r (r : BitVec 64) :
    memRegion (r - 32#64 - BitVec.ofNat 64 ConLecheX86.Prove.F1.PvRecs.D) ConLecheX86.Prove.F1.PvRecs.D = memRegion (r - 96#64) 64 := by
  rw [show r - 32#64 - BitVec.ofNat 64 ConLecheX86.Prove.F1.PvRecs.D = r - 96#64 by simp only [ConLecheX86.Prove.F1.PvRecs.D]; bv_omega]

omit [XHost] in
/-- The two pushed words' region below them: the deepest callee's 64 bytes, the call's return cell, the slot. -/
theorem split80 (r : BitVec 64) :
    memRegion (r - 96#64) 80 = memRegion (r - 96#64) 64 ∗ (memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8) := by
  rw [(memRegion_split _ 64 16 (by decide) : memRegion (r - 96#64) 80 = _),
    (memRegion_split _ 8 8 (by decide) : memRegion (r - 96#64 + BitVec.ofNat 64 64) 16 = _),
    show r - 96#64 + BitVec.ofNat 64 64 = r - 32#64 by bv_omega,
    show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by bv_omega]

omit [XHost] in
/-- The deepest callee's 64 bytes as `pv_alls`'s 48 and the 16 below them. -/
theorem split64 (r : BitVec 64) :
    memRegion (r - 96#64) 64 = memRegion (r - 96#64) 16 ∗ memRegion (r - 80#64) 48 := by
  rw [(memRegion_split _ 16 48 (by decide) : memRegion (r - 96#64) 64 = _),
    show r - 96#64 + BitVec.ofNat 64 16 = r - 80#64 by bv_omega]

/-- A callee's stack at every call of `pi_validate` (`rsp` = the entry's `- 24`): its reservation `d ≤ 64` and its
return cell, inside the entry's 96 bytes. -/
theorem stk_at {r : BitVec 64} {d : Nat} (hsr : X86WP.RdOK (r - BitVec.ofNat 64 96) (96 + 8))
    (hsw : X86WP.WrOK (r - BitVec.ofNat 64 96) (96 + 8)) (hd : d ≤ 64) : StackAt d (r - 24#64 - 8#64) := by
  have e : ((r - 24#64 - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 96)).toNat = 64 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨hsr.within (by rw [e]; omega), hsw.within (by rw [e]; omega)⟩

omit [XHost] in
/-- A give-up's memory: any heap, the caller's frame `R` kept. -/
theorem any_fr {fr Q R : SepProp} {m : DataMem} (hfr : fr ⊢ R ∗ Q) (hm : m ⊨ anyHeap ∗ fr) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (SepProp.sepConj_mono (SepProp.entails_refl _) hfr) hm
  rw [SepProp.sepConj_comm R Q, ← SepProp.sepConj_assoc] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A callee's give-up is `pi_validate`'s: `r14`, `r15`, DF and the machine constants are the entry's at the call. -/
theorem giveup_end {x : Args} {R : SepProp} {ra : Int64} {t s0 : MachineData} {n : Nat} {fr Q : SepProp}
    {ra' a' : Int64} {s' : MachineData}
    (hg : GiveUpAt (callEntry s0 ra').noMem a' s'.noMem) (hm : s'.dmem ⊨ anyHeap ∗ fr)
    (h14 : s0.regs.r14 = t.regs.r14) (h15 : s0.regs.r15 = t.regs.r15) (hk : Kept t s0)
    (hfr : fr ⊢ R ∗ Q) :
    X86WP.Runs a' s' ((cuts x R ra t).Tgt (piValidateC.Outcome D x R ra t) n) :=
  X86WP.Runs.done (Or.inl (Or.inr ⟨⟨hg.1, hg.2.1.trans h14, hg.2.2.1.trans h15, hg.2.2.2.1,
    hg.2.2.2.2.1.trans hk.1, hg.2.2.2.2.2.1.trans hk.2.1, hg.2.2.2.2.2.2.1.trans hk.2.2.1,
    hg.2.2.2.2.2.2.2.trans hk.2.2.2⟩, any_fr hfr hm⟩))

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hu : PvUnsafe.pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe"))
    (hf : PvFlags.pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags"))
    (hn : PvNParams.pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams"))
    (ha : PvAlls.pvAllsC.Meets PvAlls.D (Kraken.Labels.label! "pv_alls"))
    (hl : PvFlat.pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat"))
    (hc : ConLecheX86.F2.Prove.F1.PvCtors.pvCtorsC.Meets ConLecheX86.F2.Prove.F1.PvCtors.D (Kraken.Labels.label! "pv_ctors"))
    (hr : ConLecheX86.F2.Prove.F1.PvRecs.pvRecsC.Meets ConLecheX86.Prove.F1.PvRecs.D (Kraken.Labels.label! "pv_recs"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (piValidateC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hsr, hsw⟩ := hpre
  obtain ⟨hdi, h14, h15, hLR, hL2, hL3, hL4, hL5, hL6, hL7, hv, hib0, hib64, hob64, hwf, harena, hstr, hhd⟩ := hargs
  obtain ⟨har, has, haw, hai, hab, haB⟩ := hacc
  have har' : X86WP.RdOK x.lr 96 := by rw [hLR] at har; exact har
  have hdi' : s.regs.rdi = { toBitVec := x.lr } := UInt64.toBitVec_inj.mp hdi
  obtain ⟨hbx, hbp, h12, h13, h14s, h15s⟩ := hsaved
  xrun hk
  rw [hdi']
  xrun hk
  rw [split80]
  xcallHe hu with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvUnsafe.Args) (frame := fr1)
  case hd => decide
  case hmem =>
    simp only [PvUnsafe.pvUnsafeC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    show PvUnsafe.ArgsOK _ _ _
    unfold PvUnsafe.ArgsOK
    exact ⟨hL2, hL3, hv.tys.1, hv.iw64, fun i hi => (hv.tys.2 i hi).isUnsafe⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact hai
  case hstk => exact stk_at hsr hsw (by decide)
  intro s1 hU
  xrun hk
  xcallHe hf with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvFlags.Args) (frame := fr2)
  case hd => decide
  case hmem =>
    simp only [PvUnsafe.pvUnsafeC, PvFlags.pvFlagsC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show PvFlags.ArgsOK _ _ _
    unfold PvFlags.ArgsOK
    exact ⟨hL2, hL3, hv.tys.1, hv.iw64, fun i hi => (hv.tys.2 i hi).flags⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact hai
  case hstk => exact stk_at hsr hsw (by decide)
  intro s2 hF
  xrun hk
  xcallHe hn with (⟨x.ib, x.IW, x.o, x.tys⟩ : PvNParams.Args) (frame := fr3)
  case hd => decide
  case hmem =>
    simp only [PvFlags.pvFlagsC, PvNParams.pvNParamsC]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show PvNParams.ArgsOK _ _ _
    unfold PvNParams.ArgsOK
    exact ⟨hL2, hL3, hv.tys.1, hv.iw64, fun i hi => (hv.tys.2 i hi).numParams⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact hai
  case hstk => exact stk_at hsr hsw (by decide)
  intro s3 hN
  have hN' : s3.regs.rax.toBitVec.toNat = nPdOf x.tys := hN.1
  have hof := offs_of hv
  xrun hk
  rw [split64]
  xcallHe ha with (⟨x.lr, x.LR, x.ib, x.IW, x.o, x.tys.length, 20, x.lb, x.LW, olsT x, x.o, x.tys.length⟩ :
    PvAlls.Args) (frame := fr4)
  case hd => decide
  case hmem =>
    simp only [PvNParams.pvNParamsC, PvAlls.pvAllsC]
    xnormt
    rw [grant48]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show PvAlls.ArgsOK _ _
    unfold PvAlls.ArgsOK
    exact ⟨hL2, hL3, rfl, rfl, hLR, hL2, hL3, (by show 3 ≤ 20; omega), hv.tys.1, hv.tys.1, hv.iw64, hv.lw64, hof.lenT, hof.allT⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact ⟨har, hai, hab⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s4 hA1
  simp only [PvAlls.D, PvAlls.pvAllsC]
  xrun hk
  xcallHe ha with (⟨x.lr, x.LR, x.ib, x.IW, x.or, x.rcs.length, 15, x.lb, x.LW, olsR x, x.o, x.tys.length⟩ :
    PvAlls.Args) (frame := fr5)
  case hd => decide
  case hmem =>
    simp only [PvAlls.pvAllsC]
    xnormt
    rw [grant48]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show PvAlls.ArgsOK _ _
    unfold PvAlls.ArgsOK
    exact ⟨hL6, hL7, rfl, rfl, hLR, hL2, hL3, (by show 3 ≤ 15; omega), hv.rcs.1, hv.tys.1, hv.iw64, hv.lw64,
      hof.lenR, hof.allR⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact ⟨har, hai, hab⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s5 hA2
  simp only [PvAlls.D, PvAlls.pvAllsC]
  xrun hk
  xcallHe hl with (xf x) (frame := fr6)
  case hd => decide
  case hmem =>
    simp only [PvFlat.pvFlatC, PvFlat.Cells, xf, xFlat]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show PvFlat.ArgsOK _ _
    unfold PvFlat.ArgsOK
    have := hv.cts.1
    have := hv.iw64
    exact ⟨rfl, h14, hLR, hL2, hL3, hL5, by show x.cts.length < 2 ^ 64; omega, hv.tys.1, hv.iw64, hv.lw64, hob64,
      hof.lenC, fun i hi => hof.ctorsT i hi⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact ⟨har, has, haw, hai, hab⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s6 hFl
  have hFl' : (PvFlat.flatW (xf x)).length = x.cts.length ∧ (PvFlat.flatW (xf x)).Nodup ∧
      2 * x.cts.length ≤ x.OW.length := hFl
  have ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := xf_fields x
  simp only [PvFlat.pvFlatC, PvFlat.Cells, f1, f2, f3, f4, f5, f6, f7, f8, f9]
  xrun hk
  have hrbp : s3.regs.rax.toBitVec = BitVec.ofNat 64 (nPdOf x.tys) := by
    rw [← hN', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnpd : nPdOf x.tys < 2 ^ 64 := by rw [← hN']; exact BitVec.isLt _
  have hOL : (PvFlat.ordOut (xf x)).length = x.OW.length := ordOut_len hFl'.2.2
  have hpre : ConLecheX86.F2.Prove.F1.PvCtors.pre (xc x) x.tys.length = x.cts.length := by
    have := flat_len (LW := x.LW) (ols := olsC x) (cnt := PvFlat.cnt (xf x)) x.tys.length
      (fun i hi => (hof.ctorsT i hi).2)
    rw [← hFl'.1]; exact this.symm
  have has8 : X86WP.RdOK (x.S + 824#64) 8 := has.within (by rw [BitVec.sub_self]; decide)
  xcallHe hc with (xc x) (frame := fr7)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F1.PvCtors.pvCtorsC, ConLecheX86.F2.Prove.F1.PvCtors.Cells, xc]
    xnormt
    rw [grant64c, split64]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show ConLecheX86.F2.Prove.F1.PvCtors.ArgsOK _ _
    unfold ConLecheX86.F2.Prove.F1.PvCtors.ArgsOK
    exact ⟨rfl, hrbp, h14, h15, hLR, hL2, hL3, hL4, hL5, hv.tys.1, hv.cts.1, hib0, hib64,
      (by show 2 * x.cts.length ≤ (PvFlat.ordOut (xf x)).length; rw [hOL]; exact hFl'.2.2),
      (by show x.ob.toNat + 8 * (PvFlat.ordOut (xf x)).length < 2 ^ 64; rw [hOL]; exact hob64),
      hpre, hnpd, hwf, harena, fun y hy => handE hhd (hv.cts.2 y hy).type⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc =>
    exact ⟨har, has8, (by show X86WP.WrOK x.ob (8 * (PvFlat.ordOut (xf x)).length); rw [hOL]; exact haw), hai,
      haB⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s7 hC
  simp only [ConLecheX86.F2.Prove.F1.PvCtors.D, ConLecheX86.F2.Prove.F1.PvCtors.pvCtorsC, ConLecheX86.F2.Prove.F1.PvCtors.Cells, xc]
  xrun hk
  xcallHe hr with (⟨x.lr, x.LR, x.ib, x.IW, x.o, x.tys.length, x.cts.length, x.or, x.rcs.length, x.B, x.us,
    x.p.st, nPdOf x.tys⟩ : ConLecheX86.F2.Prove.F1.PvRecs.Args) (frame := fr8)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F1.PvRecs.pvRecsC, ConLecheX86.F2.Prove.F1.PvRecs.Cells]
    xnormt
    rw [grant64r]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => rfl
  case hargs =>
    show ConLecheX86.F2.Prove.F1.PvRecs.ArgsOK _ _
    unfold ConLecheX86.F2.Prove.F1.PvRecs.ArgsOK
    have := hv.cts.1
    have := hv.iw64
    exact ⟨rfl, hrbp, h15, hLR, hL2, hL3, hL5, hL6, hL7, hv.tys.1, hv.rcs.1, hv.iw64,
      by show x.cts.length < 2 ^ 64; omega, hnpd, hwf, harena, hstr,
      fun r hr => handN hhd (hv.rcs.2 r hr).name, fun i hi => handE hhd (hv.tys.2 i hi).type⟩
  case hend =>
    intro ra' a' s' hg hm'
    exact giveup_end hg hm' h14s h15s hkept (by xent)
  case hacc => exact ⟨har, hai, haB⟩
  case hstk => exact stk_at hsr hsw (by decide)
  intro s8 hR
  simp only [ConLecheX86.Prove.F1.PvRecs.D, ConLecheX86.F2.Prove.F1.PvRecs.pvRecsC, ConLecheX86.F2.Prove.F1.PvRecs.Cells]
  xrun hk
  xend
  obtain ⟨ordered, hval, hlen, hks⟩ := validate_link (lr := x.lr) (LR := x.LR) (S := x.S) (ob := x.ob) (OW := x.OW)
    (B := x.B) (AW := []) hv hof hU hF hN.2 hA1 hA2 ⟨hFl'.1, hFl'.2.1⟩ hC hR
  refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14s, h15s⟩, sysv_ret_mem (by decide) ?_⟩, hkept, ?_⟩
  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]
  · rw [← hsp, grant96]
    simp only [piValidateC, Cells, finalOrd, xc]
    xsep hm
  · refine ⟨hN', ordered, hval, hlen, hFl'.2.2, fun k hk' => ?_⟩
    obtain ⟨y, hy, hyc, hti, hord⟩ := hks k hk'
    have ⟨e0, e1⟩ := final_get hk' hy
    exact ⟨y, (PvFlat.tix (xf x)).getD k 0, hyc, hti, hord, e0, e1⟩

/-- **`pi_validate` meets its contract** on every host that holds its code and its steps', at every placement:
the steps are used only through their contracts. -/
theorem piValidate_meets_code {k : Nat} (hk : XInfixAt code k)
    (hu : PvUnsafe.pvUnsafeC.Meets 0 (Kraken.Labels.label! "pv_unsafe"))
    (hf : PvFlags.pvFlagsC.Meets 0 (Kraken.Labels.label! "pv_flags"))
    (hn : PvNParams.pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams"))
    (ha : PvAlls.pvAllsC.Meets PvAlls.D (Kraken.Labels.label! "pv_alls"))
    (hl : PvFlat.pvFlatC.Meets 0 (Kraken.Labels.label! "pv_flat"))
    (hc : ConLecheX86.F2.Prove.F1.PvCtors.pvCtorsC.Meets ConLecheX86.F2.Prove.F1.PvCtors.D (Kraken.Labels.label! "pv_ctors"))
    (hr : ConLecheX86.F2.Prove.F1.PvRecs.pvRecsC.Meets ConLecheX86.Prove.F1.PvRecs.D (Kraken.Labels.label! "pv_recs")) :
    piValidateC.Meets D (Kraken.Labels.label! "pi_validate") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hu hf hn ha hl hc hr x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pi_validate_meets {k ku kf kn ka ke kl kc kt kr : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.pi_validate k)
    (hku : XInfixAt ConLecheX86.Text.F2.fn.pv_unsafe ku)
    (hkf : XInfixAt ConLecheX86.Text.F2.fn.pv_flags kf)
    (hkn : XInfixAt ConLecheX86.Text.F2.fn.pv_nparams kn)
    (hka : XInfixAt ConLecheX86.Text.F2.fn.pv_alls ka)
    (hke : XInfixAt ConLecheX86.Text.F2.fn.pv_names_eq ke)
    (hkl : XInfixAt ConLecheX86.Text.F2.fn.pv_flat kl)
    (hkc : XInfixAt ConLecheX86.Text.F2.fn.pv_ctors kc)
    (hkt : XInfixAt ConLecheX86.Text.F2.fn.pv_tele kt)
    (hkr : XInfixAt ConLecheX86.Text.F2.fn.pv_recs kr) :
    piValidateC.Meets D (Kraken.Labels.label! "pi_validate") :=
  piValidate_meets_code (code_eq_text ▸ hk) (ConLecheX86.F2.Prove.F1.PvUnsafe.pv_unsafe_meets hku)
    (ConLecheX86.F2.Prove.F1.PvFlags.pv_flags_meets hkf) (ConLecheX86.F2.Prove.F1.PvNParams.pv_nparams_meets hkn)
    (ConLecheX86.F2.Prove.F1.PvAlls.pv_alls_meets hka hke) (ConLecheX86.F2.Prove.F1.PvFlat.pv_flat_meets hkl)
    (ConLecheX86.F2.Prove.F1.PvCtors.pv_ctors_meets hkc hkt) (ConLecheX86.F2.Prove.F1.PvRecs.pv_recs_meets hkr hkt)

end ConLecheX86.F2.Prove.F1.PiValidate
