import ConLecheX86.F2.Prove.F9.CrFind
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Env
open ConLecheX86.F2.Prove.F9.CrCode

namespace ConLecheX86.F2.Prove.F9.Cr.Names
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr ConLecheX86.F2.Prove.F9.Cr.Find

/-! ## A list of 32-bit cells has at most `2^62` cells (its cells are disjoint modulo `2^64`) -/

/-- `P` owns the byte `b` read-write in every heap it holds of. -/
def OwnsB (P : SepProp) (b : BitVec 64) : Prop := ∀ h, P.holds h → ∃ c, h.phys b = some (.rw c)

theorem ownsB_pt8 (a : BitVec 64) (v : BitVec 8) : OwnsB (a ↦₈ v) a := by
  intro h hh
  have e : h = Heap.singleton a v := hh
  subst e
  exact ⟨v, by simp [Heap.singleton]⟩

theorem OwnsB.left {P Q : SepProp} {b : BitVec 64} (hP : OwnsB P b) : OwnsB (P ∗ Q) b := by
  intro h ⟨h1, h2, _, he, hp, _⟩
  obtain ⟨c, hc⟩ := hP h1 hp
  exact ⟨c, by rw [he]; simp [Heap.union, hc]⟩

theorem OwnsB.false {P Q : SepProp} {b : BitVec 64} (hP : OwnsB P b) (hQ : OwnsB Q b) {h : Heap}
    (hh : (P ∗ Q).holds h) : False := by
  obtain ⟨h1, h2, hd, -, hp, hq⟩ := hh
  obtain ⟨c1, hc1⟩ := hP h1 hp
  obtain ⟨c2, hc2⟩ := hQ h2 hq
  rcases hd.1 b with h0 | h0 | ⟨b', h01, -⟩
  · rw [hc1] at h0; cases h0
  · rw [hc2] at h0; cases h0
  · rw [hc1] at h01; cases h01

theorem ownsB_pt32 (a : BitVec 64) (v : BitVec 32) : OwnsB (a ↦₃₂ v) (a + 0#64) :=
  (ownsB_pt8 _ _).left

/-- **A list of 32-bit cells holds of a heap only if it has at most `2^62` cells** (cell `2^62` would sit on cell 0). -/
theorem words32_len {a : BitVec 64} {vs : List (BitVec 32)} {h : Heap}
    (hh : (ConLecheX86.Prove.Store.pointsToWords32 a vs).holds h) :
    vs.length ≤ 2 ^ 62 := by
  refine Nat.le_of_not_lt fun hlt => ?_
  match vs, hlt, hh with
  | v0 :: rest, hlt, hh =>
    have hl : 2 ^ 62 - 1 < rest.length := by simp at hlt; lia
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, words32_cell (a + 4#64) rest (2 ^ 62 - 1) hl] at hh
    have e : a + 4#64 + BitVec.ofNat 64 (4 * (2 ^ 62 - 1)) = a := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e] at hh
    exact OwnsB.false (ownsB_pt32 a v0) (ownsB_pt32 a _).left hh

/-- The bound read off `cr_names`' entry memory. -/
theorem names_len {x : CArgs} {f : Nat} {r : BitVec 64} {A B R : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ (NamesCells x f r ∗ R)) : x.hs.length ≤ 2 ^ 62 := by
  obtain ⟨h, hh, -⟩ := hm
  obtain ⟨_, h2, -, -, -, hh⟩ := hh
  obtain ⟨_, h3, -, -, -, hh⟩ := hh
  obtain ⟨h4, _, -, -, hh, -⟩ := hh
  obtain ⟨_, h5, -, -, -, hh⟩ := hh
  obtain ⟨_, h6, -, -, -, hh⟩ := hh
  obtain ⟨_, h7, -, -, -, hh⟩ := hh
  obtain ⟨h8, _, -, -, hh, -⟩ := hh
  exact words32_len hh

/-! ## The stack -/

/-- The stack area up to `r` is the three words below `r` and the area below them. -/
theorem split3 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by lia)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8)]

/-- The stack area up to `r` is the word below `r` and the area below it. -/
theorem split1 {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) hlo, e8]

/-! ## The cut table -/

inductive NCut | entry | loop (j f : Nat)

variable [XHost]

/-- The entry's facts, kept at every cut (with the bound on the H list read off the entry memory). -/
def NEnt (x : CArgs) (t : MachineData) : Prop :=
  crNamesX.args x t ∧ crNamesX.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧
    x.hs.length ≤ 2 ^ 62

/-- The registers at the loop head after `j` names found, the fuel word at `f`. -/
def NRegs (x : CArgs) (t s : MachineData) (j f : Nat) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (8192 + 4 * (x.h + j)) ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 (x.c - j) ∧
    j < x.c ∧ f ≤ x.f ∧ (∀ i, i < j → findB x.st x.V (x.hs.getD (x.h + i) 0#32).toNat = true)

/-- The memory at the loop head: the caller's `rbp` and `r13` pushed, a pad, the cells with the fuel at `f`. -/
def NMem (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    (NamesCells x f (t.regs.rsp.toBitVec - 24#64) ∗ R)

def ncuts (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts NCut where
  lab | .entry => "cr_names" | .loop .. => "cr_names__loop"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ NEnt x t
    | .loop j f => fun s => NRegs x t s j f ∧ NEnt x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (crNamesX.pre x t.noMem ∗ R))
    | .loop _ f => fun _ => SepProp.Satisfies (NMem x R ra t f)
  meas
    | .entry => fun _ => x.c + 1
    | .loop j _ => fun _ => x.c - j

set_option maxHeartbeats 4000000 in
theorem rn_entry {k : Nat} (hk : XInfixAt code k) (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ncuts x R ra t).Region (crNamesX.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hent⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, h12, hdi, hsi, hc1, hhc, hok, hrep, hnm, hf64, hlo⟩, ⟨hsacc, heacc, hrH, hsa⟩, hal16, hretT,
    hlen⟩ := hent0
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [← hsp] at this; exact this
  have hspl := split3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by rw [hsp]; lia)
  rw [show crNamesX.pre x t.noMem = NamesCells x x.f t.regs.rsp.toBitVec from rfl]
  simp only [NamesCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
  rw [← h14s, ← h15s, ← hsp, hspl]
  have hdiT := t.regs.rdi.toBitVec.isLt
  xrun hk
  xcut (.loop 0 x.f)
  · refine ⟨⟨by rw [hsp], by rw [hregs], by rw [hregs], by rw [hregs], by rw [hregs], hdf, hkept, ?_, ?_, hc1,
      Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hent⟩
    · apply BitVec.eq_of_toNat_eq; rw [hregs, hdi, BitVec.toNat_ofNat]; lia
    · apply BitVec.eq_of_toNat_eq; rw [hregs, hsi, BitVec.toNat_ofNat]
      have := t.regs.rsi.toBitVec.isLt; lia
  · simp only [NMem, NamesCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [← hregs, ← h14s, ← h15s]
    xsep hm
  · lia

/-! ## The answers of the loop -/

omit [XHost] in
theorem allF_of {st : Store} {V : EnvV} {hs : List (BitVec 32)} {i c : Nat}
    (h : ∀ j, j < c → findB st V (hs.getD (i + j) 0#32).toNat = true) : allF st V hs i c = true := by
  unfold allF; rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj; exact h j hj

omit [XHost] in
theorem allF_false {st : Store} {V : EnvV} {hs : List (BitVec 32)} {i c j : Nat} (hj : j < c)
    (h : findB st V (hs.getD (i + j) 0#32).toNat = false) : allF st V hs i c = false := by
  unfold allF; rw [List.all_eq_false]; exact ⟨j, List.mem_range.2 hj, by rw [h]; decide⟩

/-! ## The call of `cr_find` and the return -/

omit [XHost] in
theorem nm_ce_rsp (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- **`cr_find` called from `cr_names`** (its contract `crFindX`, reservation 0): the caller's memory holds the
store's cells, the environment's, the fuel word at `y.f`, the callee's return cell `memRegion (rsp - 8) 8`, the
stack area below it (the callee's) and a frame `F`. After the return: the fuel at some `f' ≤ y.f`, `rax` the
answer, the memory as before with the fuel at `f'`; a give-up of the callee is passed to `hend`. -/
theorem wpS_callCF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : crFindX.Meets 0 f) (y : CArgs)
    (hmem : P ⊢ (StoreCells2 y.B y.S y.img ∗ EnvCells y.S y.e ∗ FuelCell y.S y.f) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (h12 : s.regs.r12.toBitVec = baseW y.e)
    (hdi : s.regs.rdi.toBitVec.toNat = y.h) (hok : StoreImgOK2 y.st y.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep y.st y.V y.img y.e)
    (hnv : ∃ v, y.st.node? y.h = some (.n v)) (hf : y.f < 2 ^ 64)
    (hlo : y.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8#64).toNat)
    (hsacc : StoreAcc2 y.B y.S y.img) (heacc : EnvAcc y.e) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (f' : Nat), f' ≤ y.f →
      (afterCall s s').regs.rax.toBitVec = (if findB y.st y.V y.h then 1#64 else 0#64) →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies ((StoreCells2 y.B y.S y.img ∗ EnvCells y.S y.e ∗
        FuelCell y.S f') ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      GiveUpAt (callEntry s ra).noMem a' s'.noMem ∧ a' = Kraken.Labels.label! "cl_exhausted" →
        (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := nm_ce_rsp s 0
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (FindCells y y.f (callEntry s 0).noMem.regs.rsp.toBitVec ∗ F)
    rw [hsp]
    simp only [FindCells]
    xent
  ·
    refine ⟨?_, ?_, ?_, ?_, hok, hrep, hnv, hf, ?_⟩
    · show (callEntry s 0).regs.r14.toBitVec = y.S
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14
    · show (callEntry s 0).regs.r15.toBitVec = y.B
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15
    · show (callEntry s 0).regs.r12.toBitVec = baseW y.e
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using h12
    · show (callEntry s 0).regs.rdi.toBitVec.toNat = y.h
      simpa [callEntry, Reg64s.get64, Reg64s.set64] using hdi
    · show y.lo.toNat + 16 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [hsp]; exact hlo
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [crFindX, crFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨f', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hf', hh1⟩ := hh1
    refine hret s' f' hf' hres mm ⟨hh, ?_, hh2⟩
    rw [hsp] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [FindCells, Reg64s.get64]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hsacc, heacc, ?_⟩
    show StackArea y.lo (callEntry s 0).noMem.regs.rsp.toBitVec
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by lia)

omit [XHost] in
/-- The two pushed words, the pad, the callee's return cell and the area below are the area up to `r + 24`. -/
theorem nm_merge {lo r : BitVec 64} (hrr : (r + 24#64).toNat = r.toNat + 24) (hlo : lo.toNat + 32 ≤ r.toNat + 24)
    (a b : BitVec 64) :
    ((r + 16#64) ↦₆₄ a) ∗ ((r + 8#64) ↦₆₄ b) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 8#64).toNat - lo.toNat) ⊢ memRegion lo ((r + 24#64).toNat - lo.toNat) := by
  rw [split3 (lo := lo) (r := r + 24#64) (by lia)]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, split1 (lo := lo) (r := r) (by lia)]
  refine SepProp.entails_trans (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _))) ?_
  xent

/-- **A return of `cr_names`** (`cr_names__done`): the two pushed words and the pad go back into the stack area
(`r` = the loop's `rsp`, `t.rsp = r + 24`). -/
theorem rn_ret {x : CArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64} (f' : Nat)
    (hf' : f' ≤ x.f) (hT : t.regs.rsp.toBitVec = r + 24#64) (hrr : (r + 24#64).toNat = r.toNat + 24)
    (hlo : x.lo.toNat + 32 ≤ r.toNat + 24)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if allF x.st x.V x.hs x.h x.c then 1#64 else 0#64)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((((r + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
        memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) ∗
        ((StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f' ∗
          ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ R))) :
    crNamesX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [crNamesX, crNamesC, NamesCells, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  have hmg := nm_merge (lo := x.lo) (r := r) hrr hlo t.regs.rbp.toBitVec t.regs.r13.toBitVec
  rw [← hT] at hmg
  refine SepProp.Satisfies.mono ?_ hm
  rw [← hT]
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono_left hmg) ?_
  refine SepProp.entails_trans (Q := ((StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ FuelCell x.S f' ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs ∗
    memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  exact SepProp.sepConj_mono_left (Entails.sepExists_right f' (SepProp.pure_intro hf'))

set_option maxHeartbeats 4000000 in
theorem rn_loop {k : Nat} (hk : XInfixAt code k) (hcf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j f : Nat) :
    (ncuts x R ra t).Region (crNamesX.Outcome 0 x R ra t) (.loop j f) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h123, h143, h153, hdf, hkept, hbp, hr13, hjc, hff, hall⟩, hent⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, h12, hdi, hsi, hc1, hhc, hok, hrep, hnm, hf64, hlo⟩, ⟨hsacc, heacc, hrH, hsa⟩, hal16, hretT,
    hlen⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [h123]; exact h12
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hspl := split1 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)
  have hret : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [e3] at this
    exact this.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  rw [← h14s] at hrH
  simp only [NMem, NamesCells, StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, hspl]
  have hhcN := hhc
  simp only [Handle] at hhcN
  have hhj : x.h + j < 2 ^ 62 := by simp only [Handle] at *; lia
  have hbpN : s.regs.rbp.toBitVec.toNat = (8192 + 4 * (x.h + j)) % 2 ^ 64 := by
    rw [hbp, BitVec.toNat_ofNat]
  have hR32 : RdOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).1
    rw [e3] at this; exact this
  have hjh : x.h + j < x.hs.length := by simp only [Handle] at *; lia
  have hoff : (s.regs.r14.toBitVec + s.regs.rbp.toBitVec - (s.regs.r14.toBitVec + 8192#64)).toNat = 4 * (x.h + j) := by
    have e : s.regs.r14.toBitVec + s.regs.rbp.toBitVec - (s.regs.r14.toBitVec + 8192#64) =
        s.regs.rbp.toBitVec - 8192#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_sub, hbpN]; simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hoff2 : (s.regs.rbp.toBitVec - 8192#64).toNat = 4 * (x.h + j) := by
    rw [BitVec.toNat_sub, hbpN]; simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
  have hhN : (x.hs.getD (x.h + j) 0#32).toNat < 2 ^ 64 := by
    have := (x.hs.getD (x.h + j) 0#32).isLt; lia
  have hsp8 : t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs8N : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hrr : (s.regs.rsp.toBitVec + 24#64).toNat = s.regs.rsp.toBitVec.toNat + 24 := by rw [← e0]; lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [hsp8] at this; exact this
  xrun hk
  refine wpS_callCF (by xtgt) hcf { x with h := (x.hs.getD (x.h + j) 0#32).toNat, f := f }
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs ∗ R)
    ?_ h14s h15s h12s ?_ hok hrep (hnm j hjc) (by show f < 2 ^ 64; lia) (by show x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia)
    hsacc heacc harea (by show s.regs.rsp.toBitVec.toNat % 16 = 0; lia) hdf ?_ ?_
  · simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [← h14s, ← h15s]
    xent
  · show (BitVec.setWidth 64 (x.hs.getD ((s.regs.rbp.toBitVec - 8192#64).toNat / 4) 0#32)).toNat = _
    rw [hoff2, Nat.mul_div_cancel_left _ (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt hhN]
  · intro s' f' hf' hrax
    dsimp only at hf' hrax ⊢
    have hrax' : s'.regs.rax.toBitVec = if findB x.st x.V (x.hs.getD (x.h + j) 0#32).toNat then 1#64 else 0#64 :=
      hrax
    cases hfb : findB x.st x.V (x.hs.getD (x.h + j) 0#32).toNat
    ·
      have hr0 : s'.regs.rax.toBitVec = 0#64 := by rw [hrax', hfb]; rfl
      xrun hk
      all_goals try (exfalso; have h : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
                     rw [hr0] at h; exact absurd h (by decide))
      xend
      refine rn_ret (r := s.regs.rsp.toBitVec) f' (by lia) e0 hrr (by lia)
        (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩ hkept ?_ ?_
      · show s'.regs.rax.toBitVec = _
        rw [hr0, allF_false hjc hfb]; rfl
      · show m ⊨ _
        xsep hm
    ·
      have hr1 : s'.regs.rax.toBitVec = 1#64 := by rw [hrax', hfb]; rfl
      xrun hk
      all_goals try (exfalso; have h : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
                     rw [hr1] at h; exact absurd h (by decide))
      ·
        have hne : (s.regs.r13.toBitVec == 1#64) = false := by assumption
        have hj1 : j + 1 < x.c := by
          refine Nat.lt_of_not_le fun hcon => ?_
          have h1 : x.c - j = 1 := by lia
          rw [hr13, h1] at hne; exact absurd hne (by decide)
        xcut (.loop (j + 1) f')
        · refine ⟨⟨hrs, hbx3, h123, h143, h153, rfl, hkept, ?_, ?_, hj1, by lia, ?_⟩, hent⟩
          · rw [hbp]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Handle] at *; lia
          · rw [hr13]; apply BitVec.eq_of_toNat_eq
            have := t.regs.rsi.toBitVec.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          · intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · exact hall i h
            · subst h; exact hfb
        · simp only [NMem, NamesCells]
          rw [e1, e2, e3, e0, hspl]
          xsep hm
        · lia
      ·
        have h13 : s.regs.r13.toBitVec = 1#64 := by assumption
        have hcj : x.c = j + 1 := by
          rw [hr13] at h13
          have hc1 := congrArg BitVec.toNat h13
          have := t.regs.rsi.toBitVec.isLt
          simp only [BitVec.toNat_ofNat] at hc1; lia
        have hallc : allF x.st x.V x.hs x.h x.c = true := by
          refine allF_of fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 (hcj ▸ hi) with h | h
          · exact hall i h
          · subst h; exact hfb
        xend
        refine rn_ret (r := s.regs.rsp.toBitVec) f' (by lia) e0 hrr (by lia)
          (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨hbx3, rfl, h123, rfl, h143, h153⟩ hkept ?_ ?_
        · show s'.regs.rax.toBitVec = _
          rw [hr1, hallc]; rfl
        · show m ⊨ _
          xsep hm
  · intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg.1 h143 h153 hkept, hg.2⟩,
      anyAbs (anyAbs (anyAbs (anyAbs (anyAbs hm')))) ⟩))

end ConLecheX86.F2.Prove.F9.Cr.Names

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.Cr.Names

variable [XHost]

/-- `cr_names` meets `crNamesX` when `cr_find` meets `crFindX`: the two regions composed. -/
theorem cr_names_meets_of {k : Nat} (hk : XInfixAt code k)
    (hcf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find")) :
    crNamesX.Meets 0 (Kraken.Labels.label! "cr_names") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hlen : x.hs.length ≤ 2 ^ 62 := names_len (x := x) (f := x.f) (r := t.regs.rsp.toBitVec) hmem
  exact (ncuts x R ra t).runs_label
    (fun | .entry => rn_entry hk x R ra t | .loop j f => rn_loop hk hcf x R ra t j f)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide), hlen⟩ hmem

/-- **`cr_names` meets `crNamesX`** on every host that holds the code of `consts_resolve.s` (`CrCode.code`) at any
placement `k`, given that `env_find` meets `envFindXL`: for `rdi = 8192 + 4 i`, `rsi = c ≥ 1` and H slots
`i .. i + c - 1` that hold name nodes, the call returns with `rax = 1` iff all `c` names are found at the view
(`allF`), the System V registers kept, the memory as at the call but the fuel word (not above its value at the call)
and the stack area below `rsp` (any contents); or it ends at `cl_exhausted` in the give-up form (`env_find`'s fuel). -/
theorem cr_names_meets_code {k : Nat} (hk : XInfixAt code k)
    (hef : envFindXL.Meets 0 (Kraken.Labels.label! "env_find")) :
    crNamesX.Meets 0 (Kraken.Labels.label! "cr_names") :=
  cr_names_meets_of hk (cr_find_meets_code hk hef)

end ConLecheX86.F2.Prove.F9.Cr
