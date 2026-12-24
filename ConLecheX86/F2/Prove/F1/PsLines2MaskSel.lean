import ConLecheX86.F2.Prove.F1.PsLines2MaskMem

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.F1.PsLines2

section
variable [XHost] {asz w : Width} {cc : CondCode} {l : String} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
  {M M' : DataMem → Prop} {a b : BitVec 64}

/-- A jump whose two ways meet at its label, in one of the states `st i` with the memory `M'`. -/
theorem wpS_jcc_join {ι : Type} (st : ι → MachineData) (ht : cc.interp s.status = true → ∃ i, s = st i ∧ ∀ m, M m → M' m)
    (hf : (∀ i, ExitS E (Kraken.Labels.label! l) (st i) M') → cc.interp s.status = false → wpS rest Q E s M)
    (h : ∀ i, ExitS E (Kraken.Labels.label! l) (st i) M') : wpS (.instr (.regular asz w (.jcc cc l)) :: rest) Q E s M := by
  refine wpS_jcc (fun hc m hm => ?_) (hf h)
  obtain ⟨i, e, hM⟩ := ht hc
  rw [e]; exact h i m (hM m hm)

/-- An exit from a stronger memory. -/
theorem exitS_mono {a : Int64} (h : ExitS E a s M') (hM : ∀ m, M m → M' m) : ExitS E a s M := fun m hm => h m (hM m hm)

theorem nc_sub (a b : BitVec 64) : CondCode.nc.interp (Flags.sub a b) = !a.ult b := X86WP.Cond.ae_sub (w := .W64) a b

/-- What the compare with the length `m` of the masks' list says of the number `n`. -/
theorem ult_ge {n m : Nat} (ha : a.toNat = n) (hm : m ≤ 2 ^ 28) (h : a.ult (BitVec.ofNat 64 m) = false) : m ≤ n := by
  simp only [BitVec.ult, ha, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega

theorem ult_lt {n m : Nat} (ha : a.toNat = n) (hm : m ≤ 2 ^ 28) (h : a.ult (BitVec.ofNat 64 m) = true) : n < m := by
  simp only [BitVec.ult, ha, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega

/-- **The mask of a child in `ecx`, the constant out of line**: the taken jump goes to a block that writes it and comes back to the label `l'`. -/
theorem wpS_jae_out {l' : String} (hs : s.status = Flags.sub a b) (c : BitVec 32)
    (ht : ExitS E (Kraken.Labels.label! l') { s with regs := { s.regs with rcx := ⟨c.setWidth 64⟩ } } M → a.ult b = false → ExitS E (Kraken.Labels.label! l) s M)
    (hf : ExitS E (Kraken.Labels.label! l') { s with regs := { s.regs with rcx := ⟨c.setWidth 64⟩ } } M → a.ult b = true → wpS rest Q E s M)
    (h : ExitS E (Kraken.Labels.label! l') { s with regs := { s.regs with rcx := ⟨c.setWidth 64⟩ } } M) :
    wpS (.instr (.regular asz w (.jcc .nc l)) :: rest) Q E s M := by
  refine wpS_jcc (fun hc => ht h ?_) (fun hc => hf h ?_)
  · rw [hs, nc_sub] at hc; simpa using hc
  · rw [hs, nc_sub] at hc; simpa using hc

/-- The same in `edi`. -/
theorem wpS_jae_edi (hs : s.status = Flags.sub a b) (c : BitVec 32) (ht : a.ult b = false → s.regs.rdi.toBitVec = c.setWidth 64)
    (hf : ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with rdi := ⟨c.setWidth 64⟩ } } M → a.ult b = true → wpS rest Q E s M)
    (h : ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with rdi := ⟨c.setWidth 64⟩ } } M) :
    wpS (.instr (.regular asz w (.jcc .nc l)) :: rest) Q E s M := by
  refine wpS_jcc_join (ι := Unit) (fun _ => { s with regs := { s.regs with rdi := ⟨c.setWidth 64⟩ } }) (fun hc => ⟨(), ?_, fun _ h => h⟩) (fun h' hc => hf (h' ()) ?_) (fun _ => h)
  · rw [hs, nc_sub] at hc
    rw [← ht (by simpa using hc)]
  · rw [hs, nc_sub] at hc; simpa using hc

/-- **The store of a made node's mask**, where it has a place: the memory `M'` behind it, whichever way, and any word in `r8`. -/
theorem wpS_jae_r8 (hs : s.status = Flags.sub a b) (M' : DataMem → Prop) (ht : a.ult b = false → ∀ m, M m → M' m)
    (hf : (∀ v, ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with r8 := v } } M') → a.ult b = true → wpS rest Q E s M)
    (h : ∀ v, ExitS E (Kraken.Labels.label! l) { s with regs := { s.regs with r8 := v } } M') :
    wpS (.instr (.regular asz w (.jcc .nc l)) :: rest) Q E s M := by
  refine wpS_jcc_join (fun v => { s with regs := { s.regs with r8 := v } }) (fun hc => ⟨s.regs.r8, rfl, ht ?_⟩) (fun h' hc => hf h' ?_) h
  · rw [hs, nc_sub] at hc; simpa using hc
  · rw [hs, nc_sub] at hc; simpa using hc

end

end ConLecheX86.F2.Prove.F1.PsLines2
