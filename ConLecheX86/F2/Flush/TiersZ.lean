import ConLecheX86.F2.Flush.Tiers2
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.F2.Flush.Tiers

variable [SecondRun]

/-- `Args` with the arena's units. -/
structure ArgsZ extends Args where
  /-- The arena's units at the call, from `r15` on. -/
  ws : List (BitVec 32)

/-- The arena's units at a return: the units at the old top and behind it are 0 in the small map. -/
def outUnits (x : ArgsZ) : List (BitVec 32) := if x.small = 0 then x.ws else (x.ws.set x.P 0#32).set (x.P + 1) 0#32

/-- **The contract of `cap_tiers`** (reservation 0: a leaf, no push). pre: the two words it reads and the seven it may
write, at `S = r14`, and the arena's units at `r15`. A return: the read words unchanged, the seven at `outWords`, the
units at `outUnits`; it returns in the full map and whenever the promotion zone fits. An end: the jump to
`cl_exhausted` when the zone does not fit. acc: the state block is writable, and where the two zero units are written, they are. -/
def capTiersZC [XHost] : Contract ArgsZ where
  pre x t := (reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (inWords x.toArgs)) ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (x.ws))
  args x t := (x.small < 2 ^ 64 ∧ x.P ≤ x.A ∧ x.A ≤ C_ARENA_WORDS) ∧
    (x.small ≠ 0 → scrBase x.P ≤ x.A → x.P + 1 < x.ws.length)
  post x t _ := (reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (outWords x.toArgs)) ∗
    (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x))
  res x _ _ := x.small = 0 ∨ scrBase x.P ≤ x.A
  ends x t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    x.small ≠ 0 ∧ x.A < scrBase x.P ∧ s.regs.rsp = t.regs.rsp
  acc x t := WrOK t.regs.r14.toBitVec S_SIZE ∧ (x.small ≠ 0 → scrBase x.P ≤ x.A → WrOK (t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.P)) 8)

def CapTiersZMeets [XHost] : Prop := capTiersZC.Meets 0 (Kraken.Labels.label! tiersLab)

namespace Z

section Region

variable [XHost]

theorem pre_eq (x : ArgsZ) (t : MachineData) :
    capTiersZC.pre x t = ((reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (inWords x.toArgs)) ∗
      (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (x.ws))) := rfl

theorem post_eq (x : ArgsZ) (t s : MachineData) :
    capTiersZC.post x t s = ((reads t.regs.r14.toBitVec x.toArgs ∗ cellsAt t.regs.r14.toBitVec (outWords x.toArgs)) ∗
      (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (outUnits x))) := rfl

/-- The body and the shared return. -/
inductive CutZ | entry | ret

/-- The regions' conditions and memory: `Tiers.cuts` with the arena's units, for the routine at the labels `l`, `lr`. -/
def cuts (l lr : String) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutZ where
  lab
    | .entry => l
    | .ret => lr
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        ((x.small < 2 ^ 64 ∧ x.P ≤ x.A ∧ x.A ≤ C_ARENA_WORDS) ∧ (x.small ≠ 0 → scrBase x.P ≤ x.A → x.P + 1 < x.ws.length)) ∧
        capTiersZC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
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
    | .entry => fun _ => 1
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

/-- The body of `cap_tiers`. -/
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

/-- The body of `cap_tiers_2`: the same with a larger promotion zone and an earlier mark. -/
def b2 : Program := ⸨prog|
cap_tiers_2:
    cmpq $0, 2184(%r14)
    je cap_tiers_2__ret
    movq 72(%r14), %rax
    leaq 268435456(%rax), %rcx
    movq 2192(%r14), %rdx
    cmpq %rdx, %rcx
    ja cl_exhausted
    movq %rdx, %r8
    subq %rcx, %r8
    movq %r8, %r9
    shrq $2, %r9
    subq %r9, %r8
    movl $4194304, %r9d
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

/-- The return of `cap_tiers_2`. -/
def b3 : Program := ⸨prog|
cap_tiers_2__ret:
    retq⸩

/-- The routine of the fold once more. -/
def code2 : Program := b2 ++ b3

omit [XHost] in
theorem zoneU_off (h : SecondRun.on = false) : nb zoneU = 67108864#64 := by simp [zoneU, h, R0CAP16.C_PROMO_Z, nb]

omit [XHost] in
theorem zoneU_on (h : SecondRun.on = true) : nb zoneU = 268435456#64 := by simp [zoneU, h, R0CAP16.C_PROMO_Z2, nb]

omit [XHost] in
theorem capU_off (h : SecondRun.on = false) : nb capU = 1099511627776#64 := by simp [capU, h, R0CAP16.C_SCR_MARK_CAP, nb]

omit [XHost] in
theorem capU_on (h : SecondRun.on = true) : nb capU = 4194304#64 := by simp [capU, h, R0CAP16.C_SCR_USE2, nb]

omit [XHost] [SecondRun] in
theorem top_num {P A : Nat} (hPA : P ≤ A) (hAc : A ≤ C_ARENA_WORDS) : (nb P).toNat = P := by
  have h64 : P < 2 ^ 64 := lt_bound (Nat.le_trans hPA hAc)
  simp only [nb, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem three_le {P A : Nat} (hfit : scrBase P ≤ A) : 3 ≤ A := by
  have hge := zoneU_ge
  simp only [scrBase, R0CAP16.C_PROMO_Z] at *; omega

omit [XHost] in
/-- The old top is a unit's number. -/
theorem top_lt {P A : Nat} (hfit : scrBase P ≤ A) (hAc : A ≤ C_ARENA_WORDS) : (nb P).toNat < 2 ^ 32 := by
  have hP : P ≤ A := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hge := zoneU_ge
  rw [top_num hP hAc]; simp only [C_ARENA_WORDS, scrBase, R0CAP16.C_PROMO_Z] at *; omega

omit [XHost] [SecondRun] in
theorem top_off {P A : Nat} (hPA : P ≤ A) (hAc : A ≤ C_ARENA_WORDS) : nb P * 4#64 = BitVec.ofNat 64 (4 * P) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, top_num hPA hAc, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [SecondRun] in
/-- The first of the two zero units may be written. -/
theorem unit0 {P A : Nat} {B : BitVec 64} (hPA : P ≤ A) (hAc : A ≤ C_ARENA_WORDS) (h : WrOK (B + BitVec.ofNat 64 (4 * P)) 8) : WrOK (B + nb P * 4#64) 4 := by
  rw [top_off hPA hAc]; exact h.within (by rw [BitVec.sub_self]; exact (by decide : 0 + 4 ≤ 8))

omit [SecondRun] in
/-- The second. -/
theorem unit1 {P A : Nat} {B : BitVec 64} (hPA : P ≤ A) (hAc : A ≤ C_ARENA_WORDS) (h : WrOK (B + BitVec.ofNat 64 (4 * P)) 8) : WrOK (B + nb P * 4#64 + 4#64) 4 := by
  rw [top_off hPA hAc]; exact h.within (by rw [X86WP.bv_add_sub_cancel_left]; exact (by decide : 4 + 4 ≤ 8))

theorem r_entry {k : Nat} (hk : XInfixAt code k) (hrun : SecondRun.on = false) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "cap_tiers" "cap_tiers__ret" x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨⟨hsm, hPA, hAc⟩, hlen⟩ := hargs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hB := hacc.2
  have hPn := top_num hPA hAc
  have hbase : nb x.P + 67108864#64 = nb (scrBase x.P) := by
    rw [← base_bv (Nat.le_trans hPA hAc), zoneU_off hrun]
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
    rw [hbase] at hja
    xend
    exact ct_exh hsp h14 h15 hdf hkept (small_ne_zero hnz) (ja_cond hPA hAc hja) hm
  ·
    rename_i hnz hja _ _
    rw [hbase] at hja
    have hne : x.small ≠ 0 := small_ne_zero hnz
    have hfit : scrBase x.P ≤ x.A := ja_cond' hPA hAc hja
    have hl2 : x.P + 1 < x.ws.length := hlen hne hfit
    have hlt : (nb x.P).toNat < x.ws.length := by rw [hPn]; omega
    have hlt1 : (nb x.P).toNat + 1 < (x.ws.set (nb x.P).toNat 0#32).length := by
      rw [List.length_set, hPn]; exact hl2
    have hr4 := top_lt hfit hAc
    have hW0 := unit0 hPA hAc (hB hne hfit)
    have hW1 := unit1 hPA hAc (hB hne hfit)
    have happ : nb x.A - 3#64 = nb (x.A - 3) :=
      nb_sub (three_le hfit) (lt_bound hAc)
    xrun hk
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inr hfit, hrs⟩
    · have hmk := mark_bv hfit hAc
      rw [capU_off hrun] at hmk
      rw [hbase, happ, hPn] at hm
      rw [hmk] at hm
      simp only [outUnits, outWords, hne, ↓reduceIte, cellsAt, reads, SepProp.sepConj_emp, S_ARENA_TOP,
        S_ARENA_LIMIT, R0CAP16.S_ARENA_LIMIT_APP, S_PROMO_TOP, S_PROMO_LIMIT, S_SCR_BASE, S_SCR_MARK, R0CAP16.S_SMALL,
        R0CAP16.S_ARENA_END]
      xsep hm

/-- **The region at `cap_tiers__ret`**. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "cap_tiers" "cap_tiers__ret" x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hres, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  xend
  refine ct_ret (by rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hres ?_
  rw [← h14, ← h15, ← hsp]
  xsep hm

/-- **`cap_tiers` meets the contract** in its run, on every host that holds its code, at every placement `k`. -/
theorem cap_tiers_meets_code {k : Nat} (hk : XInfixAt code k) (hrun : SecondRun.on = false) : CapTiersZMeets := by
  unfold CapTiersZMeets tiersLab
  rw [hrun]
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts "cap_tiers" "cap_tiers__ret" x R ra t).runs_label (fun | .entry => r_entry hk hrun x R ra t | .ret => r_ret hk x R ra t)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

theorem r_entry2 {k : Nat} (hk : XInfixAt code2 k) (hrun : SecondRun.on = true) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "cap_tiers_2" "cap_tiers_2__ret" x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨⟨hsm, hPA, hAc⟩, hlen⟩ := hargs
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hB := hacc.2
  have hPn := top_num hPA hAc
  have hbase : nb x.P + 268435456#64 = nb (scrBase x.P) := by
    rw [← base_bv (Nat.le_trans hPA hAc), zoneU_on hrun]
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
    rw [hbase] at hja
    xend
    exact ct_exh hsp h14 h15 hdf hkept (small_ne_zero hnz) (ja_cond hPA hAc hja) hm
  ·
    rename_i hnz hja _ _
    rw [hbase] at hja
    have hne : x.small ≠ 0 := small_ne_zero hnz
    have hfit : scrBase x.P ≤ x.A := ja_cond' hPA hAc hja
    have hl2 : x.P + 1 < x.ws.length := hlen hne hfit
    have hlt : (nb x.P).toNat < x.ws.length := by rw [hPn]; omega
    have hlt1 : (nb x.P).toNat + 1 < (x.ws.set (nb x.P).toNat 0#32).length := by
      rw [List.length_set, hPn]; exact hl2
    have hr4 := top_lt hfit hAc
    have hW0 := unit0 hPA hAc (hB hne hfit)
    have hW1 := unit1 hPA hAc (hB hne hfit)
    have happ : nb x.A - 3#64 = nb (x.A - 3) :=
      nb_sub (three_le hfit) (lt_bound hAc)
    xrun hk
    xcut .ret
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, Or.inr hfit, hrs⟩
    · have hmk := mark_bv hfit hAc
      rw [capU_on hrun] at hmk
      rw [hbase, happ, hPn] at hm
      rw [hmk] at hm
      simp only [outUnits, outWords, hne, ↓reduceIte, cellsAt, reads, SepProp.sepConj_emp, S_ARENA_TOP,
        S_ARENA_LIMIT, R0CAP16.S_ARENA_LIMIT_APP, S_PROMO_TOP, S_PROMO_LIMIT, S_SCR_BASE, S_SCR_MARK, R0CAP16.S_SMALL,
        R0CAP16.S_ARENA_END]
      xsep hm

/-- **The region at `cap_tiers_2__ret`**. -/
theorem r_ret2 {k : Nat} (hk : XInfixAt code2 k) (x : ArgsZ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts "cap_tiers_2" "cap_tiers_2__ret" x R ra t).Region (capTiersZC.Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hres, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  xrun hk
  xend
  refine ct_ret (by rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hres ?_
  rw [← h14, ← h15, ← hsp]
  xsep hm

/-- **`cap_tiers_2` meets the contract** in its run, on every host that holds its code, at every placement `k`. -/
theorem cap_tiers_2_meets_code {k : Nat} (hk : XInfixAt code2 k) (hrun : SecondRun.on = true) : CapTiersZMeets := by
  unfold CapTiersZMeets tiersLab
  rw [hrun]
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts "cap_tiers_2" "cap_tiers_2__ret" x R ra t).runs_label (fun | .entry => r_entry2 hk hrun x R ra t | .ret => r_ret2 hk x R ra t)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end Proof

end Z

end ConLecheX86.F2.Flush.Tiers
