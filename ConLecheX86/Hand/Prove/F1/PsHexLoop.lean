import ConLecheX86.Hand.Prove.F1.PsHexCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

variable [XHost]

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem h_ret {dg : Nat} {x : StrArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {buf' : List (BitVec 8)}
    (hdg : dg + 16 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : HexRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec buf')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
        ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄ x.base) ∗
        ((x.sl + 8#64) ↦₆₄ st.regs.rax.toBitVec) ∗ (x.base ↦ₛ buf')) ∗ R)) :
    psHexC.Outcome (dg + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  simp only [psHexC]
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro buf')
  refine SepProp.entails_trans ?_ (SepProp.pure_intro hres)
  rw [slot_eq]
  simp only [sepConj_assoc]
  exact SepProp.entails_refl _

omit [XHost] in
/-- A digit's byte in the string and its value. -/
theorem digit_bind {l : List UInt8} {j : Nat} {b : BitVec 8} {v : Nat} (hb : l[j]? = some (UInt8.ofBitVec b))
    (hv : Spec.hexDigit? (UInt8.ofBitVec b) = some v) : (l[j]?).bind Spec.hexDigit? = some v := by
  rw [hb]; exact hv

theorem r_pair {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (h : Hx) : (cuts dg x R ra t).Region (psHexC.Outcome (dg + 16) x R ra t) (.pair h) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩ := hpre
  have hm28 : h.m ≤ 2 ^ 28 := Nat.le_trans hi.room hi.c28
  have hvle := hi.vle
  rcases Nat.lt_or_ge h.v.length h.m with hlt | hge
  · obtain ⟨b, hrd, hrdok, hb⟩ := hi.byte (j := 2 * h.v.length) (Nat.le_refl _) (by omega)
      (M := loopMem dg x h R ra s.regs.rsp.toBitVec) (by unfold loopMem; xent) (by unfold loopMem; xent) hrL hwB
      (addr := s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 2#64) (by
        rw [hdi, h9]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
    xrun hk
    · rename_i h1
      obtain ⟨v, hv, hd, hr⟩ := digit_num h1
      xcut (.lo h v)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, hv, hr, digit_bind hb hd⟩
      · exact hm
      · show (h.m - h.v.length) * 3 + 1 < (h.m - h.v.length) * 3 + 2; omega
    · xend
      exact l_end rej hsaved hdf hkept hm
    · rename_i h1 h2
      obtain ⟨v, hv, hd, hr⟩ := digit_alpha h1 h2
      xcut (.lo h v)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, hv, hr, digit_bind hb hd⟩
      · exact hm
      · show (h.m - h.v.length) * 3 + 1 < (h.m - h.v.length) * 3 + 2; omega
    · exfalso
      rename_i he
      have := congrArg BitVec.toNat he
      rw [hax, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
  · have heq : h.v.length = h.m := by omega
    unfold loopMem
    xrun hk
    · exfalso
      rename_i he
      rw [hax, h9, heq] at he
      simp at he
    · xend
      refine h_ret hdg (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (buf' := h.buf) ?_ ?_
      · show HexRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec h.buf
        rw [hax, hdx]; exact hi.done heq
      · show m ⊨ _
        rw [hsp] at hm
        rw [show ({ s with dmem := m } : MachineData).regs.rax.toBitVec = BitVec.ofNat 64 h.m from hax]
        exact hm

theorem r_lo {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (h : Hx) (a : Nat) :
    (cuts dg x R ra t).Region (psHexC.Outcome (dg + 16) x R ra t) (.lo h a) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, ha, hcx, hda⟩ := hpre
  have hm28 : h.m ≤ 2 ^ 28 := Nat.le_trans hi.room hi.c28
  obtain ⟨b, hrd, hrdok, hb⟩ := hi.byte (j := 2 * h.v.length + 1) (Nat.le_succ _) (by omega)
    (M := loopMem dg x h R ra s.regs.rsp.toBitVec) (by unfold loopMem; xent) (by unfold loopMem; xent) hrL hwB
    (addr := s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 2#64 + 1#64) (by
      rw [hdi, h9, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  xrun hk
  · rename_i h1
    obtain ⟨v, hv, hd, hr⟩ := digit_num h1
    xcut (.byte h a v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, ha, hv, hcx, hr, hda,
        digit_bind hb hd⟩
    · exact hm
    · show (h.m - h.v.length) * 3 < (h.m - h.v.length) * 3 + 1; omega
  · xend
    exact l_end rej hsaved hdf hkept hm
  · rename_i h1 h2
    obtain ⟨v, hv, hd, hr⟩ := digit_alpha h1 h2
    xcut (.byte h a v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, ha, hv, hcx, hr, hda,
        digit_bind hb hd⟩
    · exact hm
    · show (h.m - h.v.length) * 3 < (h.m - h.v.length) * 3 + 1; omega

end ConLecheX86.Hand.Prove.F1.PsHex
