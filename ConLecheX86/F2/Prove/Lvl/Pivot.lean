import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.WordsSub

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.Pivot

open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (Args Cells Stat lnode)

/-! ## The code -/

/-- `lvl_pivot:` (7 instructions). -/
def b0 : Program := ⸨prog|
lvl_pivot:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl %esi, %ebp⸩

/-- `lvl_pivot__top:` (13 instructions). -/
def b1 : Program := ⸨prog|
lvl_pivot__top:
  movzbl 0(%r15,%rbx,4), %eax
  cmpl $18, %eax
  je lvl_pivot__max
  cmpl $19, %eax
  je lvl_pivot__imax
  cmpl $17, %eax
  je lvl_pivot__succ
  cmpl $20, %eax
  jne lvl_pivot__none
  testl %ebp, %ebp
  je lvl_pivot__none
  movl %ebx, %eax
  jmp lvl_pivot__out⸩

/-- `lvl_pivot__succ:` (3 instructions). -/
def b2 : Program := ⸨prog|
lvl_pivot__succ:
  movl 8(%r15,%rbx,4), %ebx
  xorl %ebp, %ebp
  jmp lvl_pivot__top⸩

/-- `lvl_pivot__max:` (7 instructions). -/
def b3 : Program := ⸨prog|
lvl_pivot__max:
  movl 8(%r15,%rbx,4), %edi
  movl %ebp, %esi
  callq lvl_pivot
  testl %eax, %eax
  jne lvl_pivot__out
  movl 12(%r15,%rbx,4), %ebx
  jmp lvl_pivot__top⸩

/-- `lvl_pivot__imax:` (7 instructions). -/
def b4 : Program := ⸨prog|
lvl_pivot__imax:
  movl 12(%r15,%rbx,4), %edi
  movl $1, %esi
  callq lvl_pivot
  testl %eax, %eax
  jne lvl_pivot__out
  movl 8(%r15,%rbx,4), %ebx
  jmp lvl_pivot__top⸩

/-- `lvl_pivot__none:` (1 instruction). -/
def b5 : Program := ⸨prog|
lvl_pivot__none:
  xorl %eax, %eax⸩

/-- `lvl_pivot__out:` (4 instructions). -/
def b6 : Program := ⸨prog|
lvl_pivot__out:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-- The blocks of `lvl_pivot`, in order. -/
def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## The value -/

/-- The register form of an answer: 0 for none, else the handle. -/
def pcode : Option Handle → Nat
  | none => 0
  | some q => q

/-- An answer of `pivotLH` is a `param` node, not above the handle asked. -/
theorem pivot_some {st : Store} : ∀ {l : Level} {m : Bool} {u q : Handle}, st.decodeL u = some l →
    pivotLH st m l u = some q → q ≤ u ∧ ∃ p n, st.viewL? q = some (.param p) ∧ st.decodeL q = some (.param n) := by
  intro l
  induction l with
  | zero => intro m u q _ h; simp [pivotLH] at h
  | param n =>
    intro m u q hd h
    cases m with
    | false => simp [pivotLH] at h
    | true =>
      simp only [pivotLH, ↓reduceIte, Option.some.injEq] at h
      subst h
      obtain ⟨p, hv, -, -⟩ := decodeL_inv hd
      exact ⟨Nat.le_refl _, p, n, hv, hd⟩
  | succ l ih =>
    intro m u q hd h
    obtain ⟨a, hv, ha, hda⟩ := decodeL_inv hd
    simp only [pivotLH, hv] at h
    obtain ⟨h1, h2⟩ := ih hda h
    exact ⟨Nat.le_trans h1 (Nat.le_of_lt ha), h2⟩
  | max la lb iha ihb =>
    intro m u q hd h
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hd
    simp only [pivotLH, hv, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · obtain ⟨h1, h2⟩ := iha hda h
      exact ⟨Nat.le_trans h1 (Nat.le_of_lt ha), h2⟩
    · obtain ⟨h1, h2⟩ := ihb hdb h
      exact ⟨Nat.le_trans h1 (Nat.le_of_lt hb), h2⟩
  | imax la lb iha ihb =>
    intro m u q hd h
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hd
    simp only [pivotLH, hv, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · obtain ⟨h1, h2⟩ := ihb hdb h
      exact ⟨Nat.le_trans h1 (Nat.le_of_lt hb), h2⟩
    · obtain ⟨h1, h2⟩ := iha hda h
      exact ⟨Nat.le_trans h1 (Nat.le_of_lt ha), h2⟩

/-- The two children of a `max` / `imax` node at units `h + 2`, `h + 3` (`FieldsOK2`'s packed word), each below
`2 ^ 32`, read whole into a 64-bit register. -/
theorem kids_units {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a ∧ (BitVec.setWidth 64 (us.getD (h + 3) 0#32)).toNat = b := by
  obtain ⟨h1, h2⟩ := u64At_pack hf ha hb
  exact ⟨unit_val h1 ha, unit_val h2 hb⟩

/-- An answer is a nonzero handle below `2 ^ 32`. -/
theorem pcode_some {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {l : Level} {m : Bool}
    {u q : Handle} (hd : st.decodeL u = some l) (h : pivotLH st m l u = some q) : 0 < q ∧ q + 6 ≤ us.length := by
  obtain ⟨-, p, n, hv, -⟩ := pivot_some hd h
  refine ⟨?_, (lnode hwf har hv).1⟩
  delta Store.viewL? Store.node? at hv
  rcases he : st.nodes[q]? with _ | ent
  · rw [he] at hv; simp at hv
  · have := (hwf.span q ent he).1
    exact Nat.lt_of_lt_of_le (by decide) this

/-! ## The contract -/

/-- The arguments of a call: those of a reader of a level node (`Zeroness.Args`) and the position flag. -/
structure PArgs where
  z : Args
  m : Bool

variable [XHost]

/-- **The contract of `lvl_pivot`** (System V, reservation 0): `edi` a level handle of the store, `esi` nonzero
exactly when `m`, `r14 = S`, `r15 = B`; the call returns `rax = pcode (pivotLH st m (decodeL u) u)` with the memory
as it was (the stack area's contents any), or gives up (`cl_exhausted`: the stack guard). -/
def pC : Contract PArgs where
  pre x t := Cells x.z t.regs.rsp.toBitVec
  args x t := t.regs.r14.toBitVec = x.z.S ∧ t.regs.r15.toBitVec = x.z.B ∧
    t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.z.u ∧ (BitVec.setWidth 32 t.regs.rsi.toBitVec == 0#32) = !x.m ∧ Stat x.z
  post x t _ := Cells x.z t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (pcode (pivotLH x.z.st x.m x.z.l x.z.u))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := RdOK x.z.B (4 * x.z.us.length) ∧ RdOK (x.z.S + 56#64) 8 ∧ StackArea x.z.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def pBelow (n : Nat) : Contract PArgs :=
  { pC with args := fun x t => pC.args x t ∧ x.z.u < n }

/-! ## The exits -/

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : PArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (pBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- The return of the function (`addq $8, %rsp; popq %rbp; popq %rbx; ret`), from the loop's frame at `r` (the
entry's `rsp - 24`): the System V return with the stack area whole again. -/
theorem p_ret {n : Nat} {x : PArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (pcode (pivotLH x.z.st x.m x.z.l x.z.u)))
    (hlo : x.z.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗
        (((X86WP.Heap.pointsToWords32 x.z.B x.z.us) ∗ ((x.z.S + 56#64) ↦₆₄ x.z.lim) ∗
          memRegion x.z.lo (r.toNat - x.z.lo.toNat)) ∗ R)) :
    (pBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [pBelow, pC, Cells, MachineData.noMem]
  rw [memRegion_zero, split24 (by lia), hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  xsep hm

/-! ## The cut table -/

inductive Cut | entry | loop

/-- At the loop head (`rsp` = the entry's `rsp - 24`): the handle `h` in `rbx` with its level `lh`, the flag `m` in
`ebp`, and the call's answer is the answer at `h` with that flag. -/
def LoopRegs (n : Nat) (x : PArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.z.S ∧ s.regs.r15.toBitVec = x.z.B ∧ Stat x.z ∧ x.z.u < n ∧
  RdOK x.z.B (4 * x.z.us.length) ∧ RdOK (x.z.S + 56#64) 8 ∧ StackArea x.z.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  x.z.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
  ∃ (h : Nat) (lh : Level) (m : Bool), s.regs.rbx.toBitVec.toNat = h ∧
    (BitVec.setWidth 32 s.regs.rbp.toBitVec == 0#32) = !m ∧ h ≤ x.z.u ∧ x.z.st.decodeL h = some lh ∧
    pivotLH x.z.st x.m x.z.l x.z.u = pivotLH x.z.st m lh h

def cuts (n : Nat) (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_pivot" | .loop => "lvl_pivot__top"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pBelow n).args x s ∧ (pBelow n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((pBelow n).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ (Cells x.z s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rbx.toBitVec.toNat

omit [XHost] in
theorem z32 (w : BitVec 64) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w)) = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : PArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((pBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hsi, hst⟩, hun⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [pBelow, pC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.z.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.z.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    obtain ⟨hwf, har, hdl, hlim⟩ := hst
    have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
    rw [← hsp, split24 (by lia)]
    xrun hk
    xcut .loop
    · obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
      unfold LoopRegs
      refine ⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, ⟨hwf, har, hdl, hlim⟩, hun, hrB, h14 ▸ hrS,
        hsp ▸ hsa, ?_, ?_, ?_, x.z.u, x.z.l, x.m, ?_, ?_, Nat.le_refl _, hdl, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hr32
      · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hw32
      · rw [← hsp]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.z.u
        simp only [BitVec.toNat_setWidth]
        rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by lia)]
        exact hdi
      · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)) == 0#32) = _
        rw [z32]; exact hsi
    · obtain ⟨hbx, hbp, -, -, -, -⟩ := hsaved
      simp only [Cells]
      rw [← hbx, ← hbp, ← h14, ← h15]
      xsep hm
    · have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
      lia

/-! ## The loop -/

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hrec : (pBelow n).Meets 0 (Kraken.Labels.label! "lvl_pivot")) (x : PArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((pBelow (n + 1)).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, h, lh, fl, hbx, hm0, hhu, hdh, hinv⟩ := hpre
  simp only [Cells]
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  have hcap := hwf.cap_le
  have hlenc := har.len
  rcases lh with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | p
  ·
    have hv := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.z.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.z.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 16#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    xrun hk
    xend
    refine p_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · rw [hinv]; simp only [pivotLH, pcode]
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, hv, ha, hda⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.z.us s.regs.rbx.toBitVec.toNat) 0 8 = 17 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.z.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 17#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n20 := tagNe hX 20
    replace hfo : u64At x.z.us (h + 2) = pack a 0 := hfo
    have hh : h < 2 ^ 32 := by lia
    obtain ⟨han, -⟩ := kids_units hfo (by lia) (by decide)
    rw [← hbx] at han
    xrun hk
    xcut .loop
    · unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB, hS ▸ hrS,
        hsa, hr40, hw40, hlo32, a, l1, false, han, rfl, by lia, hda, by rw [hinv]; simp only [pivotLH, hv]⟩
    · simp only [Cells]; rw [← hS, ← hB]; xsep hm
    · rw [han, hbx]; exact ha
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.z.us s.regs.rbx.toBitVec.toNat) 0 8 = 18 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.z.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 18#32 :=
      tagXu htag
    have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    replace hfo : u64At x.z.us (h + 2) = pack a b := hfo
    have hh : h < 2 ^ 32 := by lia
    obtain ⟨han, hbn⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at han hbn
    have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hsa.2.1; rw [hsp] at hlo32 this ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; lia
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with (⟨⟨x.z.S, x.z.B, x.z.st, x.z.us, x.z.lo, x.z.lim, a, l1⟩, fl⟩ : PArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [pBelow, pC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [pBelow, pC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hS, hB, ?_, by rw [z32]; exact hm0, hwf, har, hda, hlim⟩, by lia⟩
      rw [han]; lia
    case hacc =>
      simp only [pBelow, pC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [pBelow, pC, afterCall, MachineData.noMem] at hres
      simp only [pBelow, pC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      cases hpv : pivotLH x.z.st fl l1 a with
      | none =>
        rw [hpv] at hres
        have hax0 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hres]; rfl
        xrun hk
        xcut .loop
        · unfold LoopRegs
          exact ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB,
            hS ▸ hrS, hsa, hr40, hw40, hlo32, b, l2, fl, hbn, hm0, by lia, hdb,
            by rw [hinv]; simp only [pivotLH, hv, hpv, Option.none_or]⟩
        · simp only [Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.z.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
        · rw [hbn, hbx]; exact hb
      | some q =>
        rw [hpv] at hres
        obtain ⟨hq0, hqs⟩ := pcode_some hwf har hda hpv
        have hq0' : @LT.lt Nat instLTNat 0 q := hq0
        have hqs' : @LE.le Nat instLENat (q + 6) x.z.us.length := hqs
        have hax1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro h0
          have h1 := congrArg BitVec.toNat h0
          rw [hres] at h1
          simp only [pcode, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
          lia
        xrun hk
        xend
        refine p_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = _
          rw [hres, hinv]
          simp only [pivotLH, hv, hpv, Option.some_or]
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.z.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.z.us s.regs.rbx.toBitVec.toNat) 0 8 = 19 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.z.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 19#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    replace hfo : u64At x.z.us (h + 2) = pack a b := hfo
    have hh : h < 2 ^ 32 := by lia
    obtain ⟨han, hbn⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at han hbn
    have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hsa.2.1; rw [hsp] at hlo32 this ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; lia
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with (⟨⟨x.z.S, x.z.B, x.z.st, x.z.us, x.z.lo, x.z.lim, b, l2⟩, true⟩ : PArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [pBelow, pC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [pBelow, pC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hS, hB, ?_, rfl, hwf, har, hdb, hlim⟩, by lia⟩
      rw [hbn]; lia
    case hacc =>
      simp only [pBelow, pC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [pBelow, pC, afterCall, MachineData.noMem] at hres
      simp only [pBelow, pC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      cases hpv : pivotLH x.z.st true l2 b with
      | none =>
        rw [hpv] at hres
        have hax0 : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by rw [hres]; rfl
        xrun hk
        xcut .loop
        · unfold LoopRegs
          exact ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB,
            hS ▸ hrS, hsa, hr40, hw40, hlo32, a, l1, fl, han, hm0, by lia, hda,
            by rw [hinv]; simp only [pivotLH, hv, hpv, Option.none_or]⟩
        · simp only [Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.z.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
        · rw [han, hbx]; exact ha
      | some q =>
        rw [hpv] at hres
        obtain ⟨hq0, hqs⟩ := pcode_some hwf har hdb hpv
        have hq0' : @LT.lt Nat instLTNat 0 q := hq0
        have hqs' : @LE.le Nat instLENat (q + 6) x.z.us.length := hqs
        have hax1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
          rw [beq_eq_false_iff_ne]
          intro h0
          have h1 := congrArg BitVec.toNat h0
          rw [hres] at h1
          simp only [pcode, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
          lia
        xrun hk
        xend
        refine p_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = _
          rw [hres, hinv]
          simp only [pivotLH, hv, hpv, Option.some_or]
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.z.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.z.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.z.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 20#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17
    cases fl with
    | false =>
      have hz : BitVec.setWidth 32 s.regs.rbp.toBitVec = 0#32 := by simpa using hm0
      xrun hk
      xend
      refine p_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
      · rw [hinv]; simp [pivotLH, pcode]
      · rw [← hS, ← hB]; exact hm
    | true =>
      have hz : (BitVec.setWidth 32 s.regs.rbp.toBitVec == 0#32) = false := hm0
      xrun hk
      xend
      refine p_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
      · rw [hinv]
        simp only [pivotLH, pcode, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = _
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbx]
        lia
      · rw [← hS, ← hB]; exact hm

/-! ## The whole function, by induction on the handle -/

theorem meets_below {k : Nat} (hk : XInfixAt code k) :
    ∀ n, (pBelow n).Meets 0 (Kraken.Labels.label! "lvl_pivot")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun | .entry => r_entry hk (n + 1) x R ra t | .loop => r_loop hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`lvl_pivot` meets its contract** wherever its code stands in a host program. -/
theorem pC_meets_code {k : Nat} (hk : XInfixAt code k) : pC.Meets 0 (Kraken.Labels.label! "lvl_pivot") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk (x.z.u + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.Lvl.Pivot
