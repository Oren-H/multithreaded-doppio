import ConLecheX86.Hand.Prove.Lpu.Out
import ConLecheX86.F2.Prove.F9.LpMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.F2.Prove.F9.Lp (slot_split2 slot_join2)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block. -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21

/-- The word `1 << j` that `movl $1,%eax; shlq %cl,%rax` makes with `ecx` the low half of `r9 = j < 63`. -/
theorem Scan.bit_toNat (r : BitVec 64) (hr : r.toNat < 63) :
    (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 r))).toNat &&& 63)).toNat =
      2 ^ r.toNat := by
  have e1 : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 r))).toNat = r.toNat := by
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
    omega
  have e2 : r.toNat &&& 63 = r.toNat := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hp : 2 ^ r.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [e1, e2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 1 % 2 ^ 64 = 1 by decide, Nat.one_mul, Nat.mod_eq_of_lt hp]

/-- The claim of a mask word `2^j` for the used names `[nm]`, where `nm` is a dictionary name whose mask is `2^j`. -/
theorem Scan.claim_bit {D : List Handle} {o : Option (List Handle)} {nm : Handle} {m : BitVec 64} {j : Nat}
    (ho : o = some [nm]) (hm : m.toNat = 2 ^ j) (hmask : maskOf D [nm] = 2 ^ j) (hmem : nm ∈ D) :
    Claim D o m :=
  fun _ => ⟨[nm], ho, by rw [hm, hmask], fun n hn => by
    simp only [List.mem_singleton] at hn
    rw [hn]; exact hmem⟩

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu_go__scan`** (with `lpu_go__new`, `lpu_go__bit` and `lpu_go__other`). -/
theorem r_scan {k : Nat} (hk : XInfixAt codeL k) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (nm j : Nat) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.scan nm j) := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hnm, hcx, hdx, hr8, hr9, hjD, hall⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, -, hspec, hinv, hdict, hwsl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hsaved.1]; exact hbx
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hDl : x.D.length ≤ 63 := hinv.length_le
  have hdwl : x.dw.length = 64 := hdict.1
  have hr9N : s.regs.r9.toBitVec.toNat = j := by rw [hr9, BitVec.toNat_ofNat]; omega
  have hr8N : s.regs.r8.toBitVec.toNat = x.D.length := by rw [hr8, BitVec.toNat_ofNat]; omega
  have hdx32 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 nm := by
    rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hU : x.U x.h = some [nm] := by rw [hspec.step hv trivial hlp]; rfl
  have hnode : x.st.nodes[s.regs.rdi.toBitVec.toNat]? ≠ none := by
    rw [hdis]
    intro hn
    simp [Store.node?, hn] at hv
  generalize hhh : t.regs.rdi.toBitVec = hh at hcx
  have hu := uslot_words hh
  have hT : 8 * tWords ≤ 2 ^ 64 := by omega
  have hk1 : s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot hh) := by
    rw [hcx, hbxs]; exact slot_key x hh
  have hk2 : s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff8 = (x.R + tOff) + BitVec.ofNat 64 (16 * uslot hh) + 8#64 := by
    rw [hcx, hbxs]; exact slot_mask x hh
  have hAw1 : WrOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff) 8 := by
    rw [hk1]
    refine hwT.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hAw2 : WrOK (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff8) 8 := by
    rw [hk2]
    refine hwT.within ?_
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hJ16 : (16 * uslot hh) % 16 = 0 := by omega
  have hJl : 16 * uslot hh / 8 + 1 < x.ws.length := by rw [hwsl]; omega
  have hJ8 : 16 * uslot hh / 8 = 2 * uslot hh := by omega
  have hEq : Mem0 x R ra t = Mem0 x R ra t := rfl
  conv at hEq =>
    rhs
    simp only [Mem0, UCells, RCells]
    rw [slot_split2 (x.R + tOff) x.ws hJ16 hJl, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp, memRegion_zero,
      emp_sepConj]
  have hmem0 : ∀ m, m ⊨ _ → m ⊨ Mem0 x R ra t := fun m hm => by rw [hEq]; exact hm
  rw [hEq]
  rw [← h14s] at hrL
  rw [← h15s] at hrB
  rw [← hbxs] at hwR
  have hret0 : ∀ (D' : List Handle) (dw' : List (BitVec 32)) (W : BitVec 64) (m : DataMem),
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec dw') ∗
          ((s.regs.rbx.toBitVec + 256#64) ↦₃₂ BitVec.ofNat 32 D'.length) ∗
          (((s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 8#64 + tOff8) ↦₆₄ W) ∗
            ConLecheX86.F2.Prove.F9.Lp.MarkRest (s.regs.rbx.toBitVec + tOff) x.ws (16 * uslot hh))) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (UCells x D' dw' ((x.ws.set (2 * uslot hh) s.regs.rdi.toBitVec).set (2 * uslot hh + 1) W)
          t.regs.rsp.toBitVec ∗ R) := by
    intro D' dw' W m hm
    simp only [UCells, RCells]
    rw [← hJ8, ← slot_join2 (x.R + tOff) x.ws hJ16 hJl, ← hk2, ← hk1, ← h14s, ← h15s, ← hbxs, ← hsp,
      memRegion_zero]
    xsep hm
  xrun hk
  · have hlt : j < x.D.length := by
      have h1 := ‹(s.regs.r9.toBitVec == s.regs.r8.toBitVec) = false›
      have h2 : s.regs.r9.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.r9.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      omega
    have hne : x.D[j] ≠ nm := by
      have h1 := ‹(x.dw.getD s.regs.r9.toBitVec.toNat 0#32 == BitVec.setWidth 32 s.regs.rdx.toBitVec) = false›
      have h2 : x.dw.getD j 0#32 ≠ BitVec.ofNat 32 nm := by
        rw [← hr9N, ← hdx32]; simpa using h1
      intro he
      apply h2
      apply BitVec.eq_of_toNat_eq
      rw [hdict.get hlt, he, BitVec.toNat_ofNat]
      omega
    xcut (.scan nm (j + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, hnm, ?_, hdx, hr8, ?_, by omega, ?_⟩
      · rw [← hhh] at hcx; exact hcx
      · rw [hr9]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro i hi hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact hall i h hi'
        · subst h; exact hne
    · exact hmem0 m hm
    · omega
  · xend
    exact u_ret0 (D := x.D) (dw := x.dw)
      (ws := (x.ws.set (2 * uslot hh) s.regs.rdi.toBitVec).set (2 * uslot hh + 1) 9223372036854775808#64)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict, by simp only [List.length_set]; exact hwsl,
        hinv.write (uslot hh) hnode (Claim.of_msb (by decide)),
        Claim.of_msb (by show (9223372036854775808#64 : BitVec 64).getMsbD 0 = true; decide)⟩
      (hret0 _ _ 9223372036854775808#64 m (by xsep hm))
  · have hjE : j = x.D.length := by
      have := congrArg BitVec.toNat ‹s.regs.r9.toBitVec = s.regs.r8.toBitVec›
      omega
    subst hjE
    have hj63 : x.D.length < 63 := by
      have h1 := ‹(BitVec.setWidth 32 s.regs.r9.toBitVec).ult 63#32 = true›
      unfold BitVec.ult at h1
      simp only [decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      omega
    have hn : nm ∉ x.D := fun hmem => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
      exact hall i hi hi he
    have hcnt : BitVec.setWidth 32 (s.regs.r9.toBitVec + 1#64) = BitVec.ofNat 32 (x.D ++ [nm]).length := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append,
        List.length_cons, List.length_nil, hr9N]
      omega
    xrun hk
    xend
    generalize hW : (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64
      (BitVec.setWidth 32 s.regs.r9.toBitVec))).toNat &&& 63)) = W at hm ⊢
    have hWn : W.toNat = 2 ^ x.D.length := by rw [← hW, Scan.bit_toNat _ (by omega), hr9N]
    rw [hcnt, hr9N, hdx32] at hm
    have hcl : Claim (x.D ++ [nm]) (x.U x.h) W :=
      Scan.claim_bit hU hWn (maskOf_new hn) (List.mem_append_right _ (List.mem_singleton_self nm))
    exact u_ret0 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_append _ _, hdict.add hnm (by omega), by simp only [List.length_set]; exact hwsl,
        (hinv.add hn hj63).write (uslot hh) hnode (by rw [hdis]; exact hcl), hcl⟩
      (hret0 _ _ W m (by xsep hm))
  · have hlt : j < x.D.length := by
      have h1 := ‹(s.regs.r9.toBitVec == s.regs.r8.toBitVec) = false›
      have h2 : s.regs.r9.toBitVec ≠ s.regs.r8.toBitVec := by simpa using h1
      have h3 : s.regs.r9.toBitVec.toNat ≠ s.regs.r8.toBitVec.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
      omega
    have heq : x.D[j] = nm := by
      have h1 := ‹x.dw.getD s.regs.r9.toBitVec.toNat 0#32 = BitVec.setWidth 32 s.regs.rdx.toBitVec›
      rw [hr9N, hdx32] at h1
      rw [← hdict.get hlt, h1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hnm
    xrun hk
    xend
    generalize hW : (1#64 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64
      (BitVec.setWidth 32 s.regs.r9.toBitVec))).toNat &&& 63)) = W at hm ⊢
    have hWn : W.toNat = 2 ^ j := by rw [← hW, Scan.bit_toNat _ (by omega), hr9N]
    have hcl : Claim x.D (x.U x.h) W :=
      Scan.claim_bit hU hWn (maskOf_single hinv.nodup hlt heq) (by rw [← heq]; exact List.getElem_mem hlt)
    exact u_ret0 (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨List.prefix_refl _, hdict, by simp only [List.length_set]; exact hwsl,
        hinv.write (uslot hh) hnode (by rw [hdis]; exact hcl), hcl⟩
      (hret0 _ _ W m (by xsep hm))

end ConLecheX86.Hand.Prove.Lpu
