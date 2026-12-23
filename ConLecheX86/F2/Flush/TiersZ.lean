import ConLecheX86.F2.Flush.Tiers2
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.F2.Flush.Tiers

/-- `Args` with the arena's units. -/
structure ArgsZ extends Args where
  /-- The arena's units at the call, from `r15` on. -/
  ws : List (BitVec 32)

/-- The arena's units at a return: the units at the old top and behind it are 0 in the small map. -/
def outUnits (x : ArgsZ) : List (BitVec 32) := if x.small = 0 then x.ws else (x.ws.set x.P 0#32).set (x.P + 1) 0#32

/-- **The contract of `cap_tiers`** (reservation 0: a leaf, no push). pre: the two words it reads and the seven it may
write, at `S = r14`, and the arena's units at `r15`. A return: the read words unchanged, the seven at `outWords`, the
units at `outUnits`; it returns in the full map and whenever the promotion zone fits. An end: the jump to
`cl_exhausted` when the zone does not fit. acc: the state block and the units are writable. -/
def capTiersZC [XHost] : Contract ArgsZ where
  pre x t := (reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (inWords x.toArgs)) ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (x.ws))
  args x _ := (x.small < 2 ^ 64 ∧ x.P ≤ x.A ∧ x.A ≤ C_ARENA_WORDS) ∧
    (x.small ≠ 0 → scrBase x.P ≤ x.A → x.P + 1 < x.ws.length)
  post x t _ := (reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (outWords x.toArgs)) ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x))
  res x _ _ := x.small = 0 ∨ scrBase x.P ≤ x.A
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.small ≠ 0 ∧ x.A < scrBase x.P ∧ s.regs.rsp = t.regs.rsp
  acc x t := WrOK t.regs.r14.toBitVec S_SIZE ∧ WrOK t.regs.r15.toBitVec (4 * x.ws.length)

/-- **The claim about the text**: `cap_tiers` meets `capTiersZC` at reservation 0. -/
def CapTiersZMeets [XHost] : Prop := capTiersZC.Meets 0 (Kraken.Labels.label! "cap_tiers")

namespace Z

section Region

variable [XHost]

theorem pre_eq (x : ArgsZ) (t : MachineData) :
    capTiersZC.pre x t = ((reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (inWords x.toArgs)) ∗
      (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (x.ws))) := rfl

theorem post_eq (x : ArgsZ) (t s : MachineData) :
    capTiersZC.post x t s = ((reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (outWords x.toArgs)) ∗
      (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x))) := rfl

/-- The regions' conditions and memory: `Tiers.cuts` with the arena's units. -/
def cuts (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "cap_tiers"
    | .ret => "cap_tiers__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        capTiersZC.args x s ∧ capTiersZC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .ret => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (x.small = 0 ∨ scrBase x.P ≤ x.A) ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (capTiersZC.pre x t.noMem ∗ R))
    | .ret => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((reads s.regs.r14.toBitVec x.toArgs ∗ cellsAt s.regs.r14.toBitVec (outWords x.toArgs)) ∗
            (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec (outUnits x))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .ret => fun _ => 0

/-- **The return**: what the contract's outcome asks. -/
theorem ct_ret {x : ArgsZ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.small = 0 ∨ scrBase x.P ≤ x.A)
    (hm : st.dmem ⊨ cellsAt t.regs.r14.toBitVec (outWords x.toArgs) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (reads t.regs.r14.toBitVec x.toArgs ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x)) ∗ R)))) :
    capTiersZC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [post_eq, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
    ((reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (outWords x.toArgs)) ∗
      (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x))) ∗ R
  exact SepProp.Satisfies.mono (Entails.trans (Entails.of_eq (by ac_rfl))
    (SepProp.sepConj_mono (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec) (SepProp.entails_refl _))) hm

/-- **The end** (`ja cl_exhausted`, the zone that does not fit). -/
theorem ct_exh {x : ArgsZ} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hsm : x.small ≠ 0) (hfit : x.A < scrBase x.P)
    (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    capTiersZC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl, hsm, hfit, hsp⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

end Region

section Proof

variable [XHost]

/-- The body, from the entry label to the last store. -/
def b0 : Program := ⸨prog|
cap_tiers:
    cmpq $0, 2184(%r14)
    je cap_tiers__ret
    movq 72(%r14), %rax
    leaq 67108864(%rax), %rcx
    movq 2192(%r14), %rdx
    cmpq %rdx, %rcx
    ja cl_exhausted
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, %r9
    shrq $2, %r9
    subq %r9, %r8
    movabsq $1099511627776, %r9
    cmpq %r9, %r8
    cmovaq %r9, %r8
    addq %rcx, %r8
    movq %rax, 2104(%r14)
    movl $0, (%r15,%rax,4)
    movl $0, 4(%r15,%rax,4)
    movq %rcx, 2048(%r14)
    movq %rcx, 2112(%r14)
    movq %r8, 2056(%r14)
    movq %rcx, 72(%r14)
    movq %rdx, 80(%r14)
    movq %rdx, 88(%r14)
    subq $3, 88(%r14)⸩

/-- The two blocks, in the text's order. -/
def code : Program := b0 ++ b1

/-- **The blocks are the text**, checked by the kernel. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.cap_tiers := by rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨⟨hsm, hPA, hAc⟩, hlen⟩ := hargs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hB : WrOK s.regs.r15.toBitVec (4 * x.ws.length) := hacc.2
  have hPn : (nb x.P).toNat = x.P := by
    have h64 : x.P < 2 ^ 64 := lt_bound (Nat.le_trans hPA hAc)
    simp only [nb, BitVec.toNat_ofNat]; omega
  clear hacc
  simp only [pre_eq, pre_num, MachineData.noMem] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  ·
    rename_i hz
    have hz0 : x.small = 0 := (nb_eq_zero_iff hsm).1 hz
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inl hz0, hrs⟩
    · rw [outWords_full x.toArgs hz0, pre_num, outUnits, ite_eq_left hz0]
      xsep hm
  ·
    rename_i hnz hja
    xend
    exact ct_exh hsp h14 h15 hdf hkept (small_ne_zero hnz) (ja_cond hPA hAc hja) hm
  ·
    rename_i hnz hja _ _
    have hne : x.small ≠ 0 := small_ne_zero hnz
    have hfit : scrBase x.P ≤ x.A := ja_cond' hPA hAc hja
    have hl2 : x.P + 1 < x.ws.length := hlen hne hfit
    have hlt : (nb x.P).toNat < x.ws.length := by rw [hPn]; omega
    have hlt1 : (nb x.P).toNat + 1 < (x.ws.set (nb x.P).toNat 0#32).length := by
      rw [List.length_set, hPn]; exact hl2
    have hbv : nb x.P + 67108864#64 = nb (scrBase x.P) := by
      apply nb_add; simp only [scrBase, R0CAP16.C_PROMO_Z, C_ARENA_WORDS] at *; omega
    have happ : nb x.A - 3#64 = nb (x.A - 3) :=
      nb_sub (by simp only [scrBase, R0CAP16.C_PROMO_Z] at hfit; omega) (lt_bound hAc)
    xrun hk
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inr hfit, hrs⟩
    · rw [mark_bv hfit hAc, hbv, happ, hPn] at hm
      simp only [outUnits, outWords, hne, ↓reduceIte, cellsAt, reads, SepProp.sepConj_emp, S_ARENA_TOP,
        S_ARENA_LIMIT, R0CAP16.S_ARENA_LIMIT_APP, S_PROMO_TOP, S_PROMO_LIMIT, S_SCR_BASE, S_SCR_MARK, R0CAP16.S_SMALL,
        R0CAP16.S_ARENA_END]
      xsep hm

/-- **The region at `cap_tiers__ret`**. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hres, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  xend
  refine ct_ret (by rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hres ?_
  rw [← h14, ← h15, ← hsp]
  xsep hm

/-- **`cap_tiers` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem cap_tiers_meets_code {k : Nat} (hk : XInfixAt code k) : CapTiersZMeets := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .ret => r_ret hk x R ra t)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

/-- **`cap_tiers` meets its contract**, for the text. -/
theorem cap_tiers_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.cap_tiers k) : CapTiersZMeets :=
  cap_tiers_meets_code (code_eq_text ▸ hk)

end Proof

end Z

end ConLecheX86.F2.Flush.Tiers
