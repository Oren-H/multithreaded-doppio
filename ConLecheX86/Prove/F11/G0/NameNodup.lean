import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F9.LpsHas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F9

namespace ConLecheX86.Prove.F11.G0.NameNodup

open ConLecheX86.Prove.F11.G0 (NArgs nameNodupC StackMem)
open ConLecheX86.Prove.F11.G0.NameNodupCode (b0 b1 b2 b3 code)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)

/-! ## The model: `nameNodup` on the cells from `i` on -/

theorem nn_cons (n : Handle) (ns : List Handle) : nameNodup (n :: ns) = (!ns.contains n && nameNodup ns) := rfl

theorem contains_map_toNat (vs : List (BitVec 32)) (v : BitVec 32) :
    (vs.map BitVec.toNat).contains v.toNat = decide (v ∈ vs) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    rw [← BitVec.eq_of_toNat_eq he]; exact ha
  · intro h; exact ⟨v, h, rfl⟩

theorem drop_getD {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) :
    vs.drop i = vs.getD i 0#32 :: vs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- A cell that is not among the later ones: the answer is the answer on the later cells. -/
theorem nn_next {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) (hn : vs.getD i 0#32 ∉ vs.drop (i + 1)) :
    nameNodup ((vs.drop i).map BitVec.toNat) = nameNodup ((vs.drop (i + 1)).map BitVec.toNat) := by
  rw [drop_getD hi, List.map_cons, nn_cons, contains_map_toNat]
  simp only [hn, decide_false, Bool.not_false, Bool.true_and]

/-- A cell that is among the later ones: a duplicate. -/
theorem nn_dup {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) (hn : vs.getD i 0#32 ∈ vs.drop (i + 1)) :
    nameNodup ((vs.drop i).map BitVec.toNat) = false := by
  rw [drop_getD hi, List.map_cons, nn_cons, contains_map_toNat]
  simp only [hn, decide_true, Bool.not_true, Bool.false_and]

/-- At most one cell left: no duplicate. -/
theorem nn_short {vs : List (BitVec 32)} {i : Nat} (h : vs.length - i ≤ 1) :
    nameNodup ((vs.drop i).map BitVec.toNat) = true := by
  have hl : (vs.drop i).length ≤ 1 := by rw [List.length_drop]; exact h
  rcases hd : vs.drop i with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · rw [hd] at hl; simp at hl

/-! ## The list and the stack in pieces -/

/-- The read-only list around cell `i`, at the address `q = p + 4 i` (`r8`). -/
theorem words32RO_at (p q : BitVec 64) (vs : List (BitVec 32)) (i : Nat) (hi : i < vs.length)
    (hq : q = p + BitVec.ofNat 64 (4 * i)) :
    (p ↦₃₂ᵣ* vs) = (p ↦₃₂ᵣ* vs.take i) ∗ (q ↦₃₂ᵣ vs.getD i 0#32) ∗ ((q + 4#64) ↦₃₂ᵣ* vs.drop (i + 1)) := by
  rw [words32RO_split p vs i hi, ofNat_mul4, ← hq]

/-- The stack area's two top words (the alignment word at `T - 8`, the callee's return cell at `T - 16`). -/
theorem split16 {lo T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion lo ((T - 16#64).toNat - lo.toNat) := by
  have hT := T.isLt
  rw [split8 (by lia), split8 (r := T - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

inductive Cut | entry | loop

variable [XHost]

/-- At the loop head (`rsp` = the entry's `rsp - 8`): `r8 = p + 4 i`, `r9 = n - i`, and the answer is the
answer on the cells from `i` on. -/
def LoopRegs (x : NArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.vs.length < 2 ^ 60 ∧ x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat ∧
  RdOK x.p (4 * x.vs.length) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  ∃ i, i ≤ x.vs.length ∧ s.regs.r8.toBitVec = x.p + BitVec.ofNat 64 (4 * i) ∧
    s.regs.r9.toBitVec.toNat = x.vs.length - i ∧
    nameNodup (x.vs.map BitVec.toNat) = nameNodup ((x.vs.drop i).map BitVec.toNat)

def cuts (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_name_nodup" | .loop => "ib_name_nodup__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nameNodupC.args x s ∧ nameNodupC.acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (nameNodupC.pre x t.noMem ∗ R))
    | .loop => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((x.p ↦₃₂ᵣ* x.vs) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.r9.toBitVec.toNat

/-- A return of `ib_name_nodup`. -/
theorem nn_ret {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = (nameNodup (x.vs.map BitVec.toNat)).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((x.p ↦₃₂ᵣ* x.vs) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R)) :
    nameNodupC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  simp only [nameNodupC, StackMem, MachineData.noMem, memRegion_zero, emp_sepConj, sepConj_assoc]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k)
    (hlh : LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has"))
    (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (nameNodupC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, h60, hlo, hrA, hsa, i, hi, hr8, hr9, hinv⟩ := hpre
  have hT := t.regs.rsp.toBitVec.isLt
  have e1 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsN : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [split16 hlo, e1, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hsa hlo
  have hrR : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hr16.within (by rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  · rename_i hgt
    have h1 : 1 < s.regs.r9.toBitVec.toNat := by simpa [BitVec.ult] using hgt
    have hlt : i + 1 < x.vs.length := by lia
    rw [words32RO_at x.p s.regs.r8.toBitVec x.vs i (by lia) hr8]
    have hrq : RdOK s.regs.r8.toBitVec 4 := by rw [hr8]; exact hrA.sub _ _ (by lia)
    xrun hk
    xcallHe hlh with (⟨s.regs.r8.toBitVec + 4#64, x.vs.drop (i + 1), x.vs.getD i 0#32⟩ : LpsHas.Args)
      (frame := F)
    case hd => decide
    case hmem =>
      simp only [LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      lia
    case hdf => exact hdf
    case hargs =>
      simp only [LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by trivial, ?_, ?_, ?_⟩
      · show s.regs.r9.toBitVec - 1#64 = BitVec.ofNat 64 (x.vs.drop (i + 1)).length
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, List.length_drop]
        lia
      · show BitVec.setWidth 32 (BitVec.setWidth 64 (x.vs.getD i 0#32)) = x.vs.getD i 0#32
        apply BitVec.eq_of_toNat_eq
        have := (x.vs.getD i 0#32).isLt
        simp only [BitVec.toNat_setWidth]
        lia
      · simp only [List.length_drop]; lia
    case hacc =>
      simp only [LpsHas.lpsHasC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e : s.regs.r8.toBitVec + 4#64 = x.p + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [hr8]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      rw [e]
      exact hrA.sub _ _ (by simp only [List.length_drop]; lia)
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> (rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      exact hends.elim
    case hret =>
      intro s' hres
      simp only [LpsHas.lpsHasC, LpsHas.Untouched, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64] at hres
      obtain ⟨hrax, -, -, -, h8', h9', -, -⟩ := hres
      simp only [LpsHas.lpsHasC]
      have hiv : i < x.vs.length := by lia
      xrun hk
      ·
        have hz := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
        have hnot : x.vs.getD i 0#32 ∉ x.vs.drop (i + 1) := by
          intro hin
          rw [hrax, ite_eq_left hin] at hz
          exact absurd hz (by decide)
        xcut .loop
        · unfold LoopRegs
          refine ⟨hsp, hsaved, rfl, hkept, hal, h60, hlo, hrA, hsa, i + 1, by lia, ?_, ?_, ?_⟩
          · show s'.regs.r8.toBitVec + 4#64 = x.p + BitVec.ofNat 64 (4 * (i + 1))
            rw [h8', hr8]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          · show (s'.regs.r9.toBitVec - 1#64).toNat = x.vs.length - (i + 1)
            rw [h9']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
          · rw [hinv, nn_next hiv hnot]
        · rw [split16 hlo, e1, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            words32RO_at x.p s.regs.r8.toBitVec x.vs i hiv hr8]
          xsep hm
        · show (s'.regs.r9.toBitVec - 1#64).toNat < s.regs.r9.toBitVec.toNat
          rw [h9']; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      ·
        have hnz := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
        have hin : x.vs.getD i 0#32 ∈ x.vs.drop (i + 1) := by
          refine Classical.byContradiction fun hn => ?_
          rw [hrax, ite_eq_right hn] at hnz
          exact absurd hnz (by decide)
        xend
        refine nn_ret ?_ rfl hsaved hkept ?_ ?_
        · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
          rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show (0#64 : BitVec 64).toNat = _
          rw [hinv, nn_dup hiv hin]; rfl
        · rw [split16 hlo, e1, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            words32RO_at x.p s.regs.r8.toBitVec x.vs i hiv hr8]
          xsep hm
  ·
    rename_i hle
    have h1 : s.regs.r9.toBitVec.toNat ≤ 1 := by simpa [BitVec.ult] using hle
    xend
    refine nn_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
      rw [e1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (1#64 : BitVec 64).toNat = _
      rw [hinv, nn_short (by lia)]; rfl
    · rw [split16 hlo, e1, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (nameNodupC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, h60, hlo⟩, ⟨hrA, hsa⟩, hstk⟩ := hpre
  simp only [nameNodupC, StackMem, MachineData.noMem]
  xrun hk
  xcut .loop
  · unfold LoopRegs
    have e : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
    refine ⟨by rw [e], hsp ▸ hsaved, hdf, hsp ▸ hkept, e ▸ hal, h60, e ▸ hlo, hdi ▸ hrA, e ▸ hsa, 0, Nat.zero_le _,
      ?_, ?_, rfl⟩
    · show s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 (4 * 0)
      rw [hdi]; simp
    · show s.regs.rsi.toBitVec.toNat = x.vs.length - 0
      rw [hsi]; rfl
  · rw [hsp] at hm
    xsep hm
  · show s.regs.rsi.toBitVec.toNat < 2 ^ 64
    exact s.regs.rsi.toBitVec.isLt

/-- **`ib_name_nodup` meets `nameNodupC`** relative to `lps_has`'s `lpsHasC`, on every host that holds the file's
code, at every placement `k`. -/
theorem nn_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlh : LpsHas.lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has")) :
    nameNodupC.Meets 0 (Kraken.Labels.label! "ib_name_nodup") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk hlh x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F11.G0.NameNodup
