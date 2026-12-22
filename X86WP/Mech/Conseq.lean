module

public import X86WP.Mech.Frame
public import X86WP.Heap.Bridge
import all Kraken.Separation

@[expose] public section

namespace X86WP.Mech

open X86WP.Heap X86WP.Heap.SepProp
open Kraken.Stack (Owned Reserve)
open Std Std.ExtHashMap

variable {α β : Type}

/-- **A consequence rule for `Contract.Meets`**. -/
theorem Contract.Meets.refine [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧ (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- A reservation of `d'` bytes is the lower `d' - d` bytes and a reservation of `d` bytes. -/
theorem reserve_split_low {d d' : Nat} (hdd : d ≤ d') (hd' : d' < 2 ^ 64) (r : BitVec 64) :
    Reserve d' r = Owned (d' - d) (r - BitVec.ofNat 64 d') ⋆ Reserve d r := by
  unfold Reserve
  have h := Owned.split (d' - d) d (r - BitVec.ofNat 64 d') (by omega)
  rw [show d' - d + d = d' by omega] at h
  rw [h]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Contract.Meets.mono_room [XHost] {c : Contract α} {d d' : Nat} {entry : Int64}
    (h : c.Meets d entry) (hdd : d ≤ d') (hd' : d' < 2 ^ 64) : c.Meets d' entry := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  rw [reserve_split_low hdd hd'] at hm
  have hm' : t.dmem =⋆ Kraken.X64.Stack.RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve d t.regs.rsp.toBitVec ⋆ SepProp.Satisfies (c.pre x t.noMem ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d') (d' - d) ∗ R))) := by
    refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hm
    rw [sep_assoc, sep_comm_l] at h2
    refine sep_mono (fun _ h => h) (fun m3 h3 => ?_) h2
    have := sat_join_owned (by omega) h3
    rw [sepConj_left_comm] at this
    exact this
  refine h.use (x := x) (R := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d') (d' - d) ∗ R) ⟨hal, hdf, hm'⟩ hargs hacc
    (StackAt.mono hstk hdd hd') ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, ?_⟩, hk, hr⟩
    refine sep_mono (fun _ h => h) (fun m2 h2 => ?_) hmem
    rw [reserve_split_low hdd hd', sep_assoc]
    have h2' : (Reserve d t.regs.rsp.toBitVec ⋆
        (Owned (d' - d) (t.regs.rsp.toBitVec - BitVec.ofNat 64 d') ⋆
          SepProp.Satisfies (c.post x t.noMem st.data.noMem ∗ R))) m2 := by
      refine sep_mono (fun _ h => h) (fun m3 h3 => ?_) h2
      rw [sepConj_left_comm] at h3
      exact sat_split_region (by omega) h3
    rw [sep_comm_l] at h2'
    exact h2'
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- No entry state admits a stack reservation of `2^64` bytes or more beside the return cell: the reservation's
bytes cover every address, the return cell's address among them. -/
theorem not_call_of_large {d : Nat} (hd : 2 ^ 64 ≤ d) {G : MemP} {ra : Int64} {t : MachineData} :
    ¬ Kraken.X64.SysV.Call d G ra t := by
  rintro ⟨-, -, hm⟩
  unfold Std.ExtHashMap.sep at hm
  obtain ⟨a, b, hu, hdisj, ha, hb⟩ := hm
  obtain ⟨b1, b2, hu2, -, hr, -⟩ := hb
  obtain ⟨bs, hbs, hb1⟩ := hr
  have hka : t.regs.rsp.toBitVec ∈ a := by
    rw [← ha, _root_.mem_At_iff]
    exact ⟨0, by rw [Int.toBytes_length]; decide, by simp⟩
  have hkb1 : t.regs.rsp.toBitVec ∈ b1 := by
    rw [← hb1, _root_.mem_At_iff]
    refine ⟨d % 2 ^ 64, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hkb : t.regs.rsp.toBitVec ∈ b := by
    rw [← hu2, union_eq, mem_union_iff]; exact Or.inl hkb1
  have : t.regs.rsp.toBitVec ∈ a.inter b := by rw [inter_eq, mem_inter_iff]; exact ⟨hka, hkb⟩
  rw [hdisj] at this
  exact not_mem_empty this

/-- **A reservation of `2^64` bytes or more**: every contract is met (no entry state admits it). A proof for a
reservation that grows without bound (a recursion's depth) splits on `d < 2 ^ 64` and closes the other case with
this lemma. -/
theorem Contract.Meets.of_large [XHost] {c : Contract α} {d : Nat} (hd : 2 ^ 64 ≤ d) (entry : Int64) :
    c.Meets d entry := by
  intro x R ra t hcall _
  exact absurd hcall (not_call_of_large hd)

/-- **The reservation at an entry is below `2^64`**, read from the entry memory (w-g49's request: the bound a
proof needs for `sysv_call_heap` when the reservation grows with a depth). The proof of the examples' `reserve_lt`, taken into the layer. -/
theorem reserve_lt {m : Mem 64} {ra : Int64} {r : BitVec 64} {d : Nat} {R : MemP}
    (h : m =⋆ Kraken.X64.Stack.RetCell ra r ⋆ (Kraken.Stack.Reserve d r ⋆ R)) : d < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hd => ?_
  obtain ⟨a, b, -, hab, ha, hb⟩ := h
  obtain ⟨b1, b2, hb12, -, ⟨bs, hbs, hb1⟩, -⟩ := hb
  have hra : r ∈ a := by
    rw [← ha, _root_.mem_At_iff]
    exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hrb1 : r ∈ b1 := by
    rw [← hb1, _root_.mem_At_iff]
    refine ⟨d % 2 ^ 64, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hrb : r ∈ b := by
    rw [← hb12, union_eq, mem_union_iff]; exact Or.inl hrb1
  exact (eq_empty_iff_forall_not_mem.mp hab r) (by rw [inter_eq, mem_inter_iff]; exact ⟨hra, hrb⟩)

/-- The reservation of a System V entry is below `2^64`. -/
theorem Call.reserve_lt {d : Nat} {G : MemP} {ra : Int64} {t : MachineData}
    (h : Kraken.X64.SysV.Call d G ra t) : d < 2 ^ 64 :=
  X86WP.Mech.reserve_lt h.2.2

end X86WP.Mech
