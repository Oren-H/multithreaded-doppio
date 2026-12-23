import ConLecheX86.F2.Prove.Nat.ViewCode
import ConLecheX86.Prove.Nat.View
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.Pilot.Words
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Nat.View (limbList_length natOfWords_limbList natOfWords_limbs canonical_limbs bit11_set
  bit11_clr)

namespace ConLecheX86.F2.Prove.Nat.View

/-! ## The limbs as 64-bit words over the units -/

/-- The `k` 64-bit words at units `i, i + 2, ..., i + 2 (k - 1)` of a unit list. -/
def limbsAt (us : List (BitVec 32)) (i k : Nat) : List (BitVec 64) :=
  (List.range k).map (fun j => u64At us (i + 2 * j))

theorem limbsAt_length (us : List (BitVec 32)) (i k : Nat) : (limbsAt us i k).length = k := by
  simp [limbsAt]

theorem limbsAt_zero (us : List (BitVec 32)) (i : Nat) : limbsAt us i 0 = [] := rfl

theorem limbsAt_one (us : List (BitVec 32)) (i : Nat) : limbsAt us i 1 = [u64At us i] := by
  simp [limbsAt]

/-- A run of `L.length` 64-bit words from unit `a` that agree with `L` word by word is `L`. -/
theorem limbsAt_of_u64At {us : List (BitVec 32)} {L : List (BitVec 64)} {a : Nat}
    (h : ∀ j, j < L.length → u64At us (a + 2 * j) = L.getD j 0#64) : limbsAt us a L.length = L := by
  apply List.ext_getElem
  · simp [limbsAt]
  · intro j h1 h2
    have e := h j h2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at e
    simp only [limbsAt, List.getElem_map, List.getElem_range]
    exact e

/-! ## The header bit in the 32-bit form the stepper leaves -/

theorem sw32_hdr (u : BitVec 32) : BitVec.setWidth 32 (u.setWidth 64) = u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  omega

theorem bit11_set32 {u : BitVec 32} (h : (u &&& 2048#32 == 0#32) = false) : fld (u.setWidth 64) 11 1 = 1 :=
  bit11_set (by rw [sw32_hdr]; exact h)

theorem bit11_clr32 {u : BitVec 32} (h : u &&& 2048#32 = 0#32) : fld (u.setWidth 64) 11 1 ≠ 1 :=
  bit11_clr (by rw [sw32_hdr]; exact h)

/-- An address at a 4-scaled index plus a displacement is the base plus `4 n`. -/
theorem addr4_eq (B i c : BitVec 64) (n : Nat) (h : 4 * i.toNat + c.toNat = 4 * n) :
    B + i * 4#64 + c = B + BitVec.ofNat 64 (4 * n) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-! ## The contract -/

/-- The ghost values of a call: the abstract store, its machine image (second form), the handle and the
literal's value. -/
structure Args where
  st : Store
  img : StoreImg2
  h : Nat
  n : Nat

def ViewRes (B : BitVec 64) (us : List (BitVec 32)) (n : Nat) (rax rdx : BitVec 64) : Prop :=
  ∃ i, rax = B + BitVec.ofNat 64 (4 * i) ∧ i + 2 * rdx.toNat ≤ us.length ∧
    natOfWords (limbsAt us i rdx.toNat) = n ∧ Canonical (limbsAt us i rdx.toNat)

variable [XHost]

def viewC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK2 x.st x.img ∧ PayloadOK2 x.st x.img.us ∧ x.st.node? x.h = some (.e (.natLit x.n)) ∧
    t.regs.rdi.toBitVec.toNat = x.h
  post x t s := ⌜ViewRes t.regs.r15.toBitVec x.img.us x.n s.regs.rax.toBitVec s.regs.rdx.toBitVec⌝ ∗
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_view"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        viewC.args x s ∧ viewC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (viewC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return of `nat_view`: what the contract's outcome asks, from the result and the memory. -/
theorem vw_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ViewRes t.regs.r15.toBitVec x.img.us x.n st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ R)) :
    viewC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [viewC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)
  exact SepProp.pure_intro hres

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (viewC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hpay, hnode, hdi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnode
  have hspan := hok.wf2.span _ ent hent
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  rw [hev] at hspan
  obtain ⟨hs1, hs2⟩ := hspan
  replace hs2 : x.h + (Node.e (.natLit x.n)).units ≤ x.st.top := hs2
  replace htop : x.st.top ≤ x.st.cap := htop
  have hw6 : 6 ≤ (Node.e (.natLit x.n)).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    split <;> omega
  have hfld := (hok.arena.node x.h ent hent).2
  rw [hev] at hfld
  have hnb : (fld (hdrAt x.img.us x.h) 11 1 = 1) = (2 ^ 64 ≤ x.n) := hpay.natBit2 _ _ hnode
  have hhw : x.h + 6 ≤ x.img.us.length := by omega
  have hws : x.img.us.length ≤ 2 ^ 32 := by omega
  have hret : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]
  simp only [viewC, StoreCells2, HotCells, HotCellsApp2]
  rw [← h14, ← h15]
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hwB
  have hj : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  xrun hk
  ·
    have hbit : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 == 0#32) = false := by assumption
    rw [hdi] at hbit
    have hbig : 2 ^ 64 ≤ x.n := by rw [← hnb]; exact bit11_set32 hbit
    obtain ⟨hl1, hl3⟩ := hpay.bigLink2 _ _ hnode hbig
    have hwb : (Node.e (.natLit x.n)).units = 2 * (5 + limbs x.n) := by
      have e : (Node.e (.natLit x.n)).words = 5 + limbs x.n := by
        show (if x.n < 2 ^ 64 then 3 else 5 + limbs x.n) = _
        simp only [show ¬ x.n < 2 ^ 64 by omega, ↓reduceIte]
      simp only [Node.units, Node.small, Bool.false_eq_true, ite_false, e]
    have hw10 : x.h + 10 + 2 * limbs x.n ≤ x.img.us.length := by omega
    have hh6 : (BitVec.ofNat 64 (x.h + 6)).toNat = x.h + 6 := by rw [BitVec.toNat_ofNat]; omega
    rw [hdi, hl1]
    xrun hk
    xend
    have hkey : ChunkKeyAt2 x.img.us x.h (.e (.natLit x.n)) :=
      hpay.key2 _ _ hnode (by simp only [genVar, decide_eq_true_eq]; exact hbig)
    have hk0 : u64At x.img.us (x.h + 8) = BitVec.ofNat 64 (limbs x.n) := by
      have h0 := hkey 0 (by simp only [genKeyWords, List.length_cons]; omega)
      have e : x.h + 2 * (genOff (.e (.natLit x.n)) + 1 + 0) = x.h + 8 := by simp only [genOff]
      rw [e] at h0
      simpa only [genKeyWords, List.getD_cons_zero] using h0
    have hkl : limbsAt x.img.us (x.h + 10) (limbs x.n) = limbList (limbs x.n) x.n := by
      have h := limbsAt_of_u64At (us := x.img.us) (L := limbList (limbs x.n) x.n) (a := x.h + 10) (by
        intro j hj
        rw [limbList_length] at hj
        have h1 := hkey (j + 1) (by simp only [genKeyWords, List.length_cons, limbList_length]; omega)
        have e : x.h + 2 * (genOff (.e (.natLit x.n)) + 1 + (j + 1)) = x.h + 10 + 2 * j := by
          simp only [genOff]; omega
        rw [e] at h1
        simpa only [genKeyWords, List.getD_cons_succ] using h1)
      rwa [limbList_length] at h
    have ea : s.regs.r15.toBitVec + BitVec.ofNat 64 (x.h + 6) * 4#64 + 16#64 =
        t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.h + 10)) := by
      rw [h15]; exact addr4_eq _ _ _ _ (by rw [hh6]; rfl)
    have hrdx : (BitVec.ofNat 64 (limbs x.n)).toNat = limbs x.n := by rw [BitVec.toNat_ofNat]; omega
    refine vw_ret hret hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show ViewRes _ _ _ (s.regs.r15.toBitVec + BitVec.ofNat 64 (x.h + 6) * 4#64 + 16#64)
        (u64At x.img.us ((BitVec.ofNat 64 (x.h + 6)).toNat + 2))
      rw [hh6, show x.h + 6 + 2 = x.h + 8 by omega, hk0, ea]
      refine ⟨x.h + 10, rfl, ?_, ?_, ?_⟩ <;> rw [hrdx]
      · omega
      · rw [hkl]; exact natOfWords_limbs x.n
      · rw [hkl]; exact canonical_limbs x.n
    · simp only [StoreCells2, HotCells, HotCellsApp2]
      rw [← hsp, ← h14, ← h15]
      xsep hm
  ·
    have hbit : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by assumption
    have hz : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = 0#64 := by assumption
    rw [hdi] at hbit hz
    have hsmall : x.n < 2 ^ 64 := by
      have h : ¬ (fld (hdrAt x.img.us x.h) 11 1 = 1) := bit11_clr32 hbit
      rw [hnb] at h
      omega
    have hv : u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n :=
      (hfld : x.n < 2 ^ 64 → u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n) hsmall
    have hn0 : x.n = 0 := by
      rw [hv] at hz
      have h := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall] at h
      exact h
    have ea : s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64 =
        t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.h + 2)) := by
      rw [h15]; exact addr4_eq _ _ _ _ (by rw [hdi]; rfl)
    xend
    refine vw_ret hret hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show ViewRes _ _ _ (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) 0#64
      rw [ea]
      refine ⟨x.h + 2, rfl, ?_, ?_, Or.inl ?_⟩
      · show x.h + 2 + 2 * 0 ≤ _; omega
      · show natOfWords (limbsAt x.img.us (x.h + 2) 0) = x.n; simp [limbsAt_zero, hn0]
      · show limbsAt x.img.us (x.h + 2) 0 = []; rfl
    · simp only [StoreCells2, HotCells, HotCellsApp2]
      rw [← hsp, ← h14, ← h15]
      xsep hm
  ·
    have hbit : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 2048#32 = 0#32 := by assumption
    have hz : (u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) == 0#64) = false := by assumption
    rw [hdi] at hbit hz
    have hsmall : x.n < 2 ^ 64 := by
      have h : ¬ (fld (hdrAt x.img.us x.h) 11 1 = 1) := bit11_clr32 hbit
      rw [hnb] at h
      omega
    have hv : u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n :=
      (hfld : x.n < 2 ^ 64 → u64At x.img.us (x.h + 2) = BitVec.ofNat 64 x.n) hsmall
    rw [hv] at hz
    have hne : BitVec.ofNat 64 x.n ≠ 0#64 := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have ht1 : limbsAt x.img.us (x.h + 2) 1 = [BitVec.ofNat 64 x.n] := by rw [limbsAt_one, hv]
    have ea : s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64 =
        t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.h + 2)) := by
      rw [h15]; exact addr4_eq _ _ _ _ (by rw [hdi]; rfl)
    xend
    refine vw_ret hret hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show ViewRes _ _ _ (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) 1#64
      rw [ea]
      refine ⟨x.h + 2, rfl, ?_, ?_, Or.inr ?_⟩
      · show x.h + 2 + 2 * 1 ≤ _; omega
      · show natOfWords (limbsAt x.img.us (x.h + 2) 1) = x.n
        rw [ht1]; simp only [natOfWords, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]; omega
      · show (limbsAt x.img.us (x.h + 2) 1).getLast? ≠ some 0#64
        rw [ht1]; simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]; exact hne
    · simp only [StoreCells2, HotCells, HotCellsApp2]
      rw [← hsp, ← h14, ← h15]
      xsep hm

/-- **`nat_view` meets `viewC`** on every host that holds its code, at every placement `k`: a leaf of one region. -/
theorem view_meets_code {k : Nat} (hk : XInfixAt code k) :
    viewC.Meets 0 (Kraken.Labels.label! "nat_view") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`nat_view` meets `viewC`**: for the handle `h` of a live natural literal
`n` of a store whose image is in memory (`StoreImgOK2`, `PayloadOK2`), it returns with `rax = B + 4 i`, `rdx = k`
such that the `k` 64-bit words at units `i, i + 2, ...` are the canonical limbs of `n` (`ViewRes`), the System V
registers kept, the store's cells unchanged. -/
theorem nat_view_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_view k) :
    viewC.Meets 0 (Kraken.Labels.label! "nat_view") :=
  view_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.View
