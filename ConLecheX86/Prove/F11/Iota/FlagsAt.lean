import ConLecheX86.Prove.F11.Iota.LeavesC
import ConLecheX86.Prove.F11.Iota.FlagsAtCode
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLeche (IndFlags)

namespace ConLecheX86.Prove.F11.Iota.FlagsAt

open ConLecheX86.Prove.F11

/-! ## The model's side -/

/-- The derived flags' bits of the block (`isImpredicative = isProp`, `hasLargeElim = large`). -/
def dB (p : BlockShape) : Nat := 512 * p.isProp.toNat + 8192 * p.large.toNat

theorem cif_default : cifBits default = 0 := rfl

theorem cif_lt (f : IndFlags) : cifBits f < 2 ^ 32 := by
  unfold cifBits
  have := Bool.toNat_le f.isImpredicative; have := Bool.toNat_le f.isK
  have := Bool.toNat_le f.hasProjections; have := Bool.toNat_le f.hasEta; have := Bool.toNat_le f.hasLargeElim
  omega

theorem sw64_ofNat {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem mask_sub (X : BitVec 32) : (X &&& 16128#32) - (X &&& 256#32) = X &&& 15872#32 := by
  have e : (16128#32 : BitVec 32) = 15872#32 ||| 256#32 := by decide
  rw [e, BitVec.and_or_distrib_left]
  have hd : (X &&& 15872#32) &&& (X &&& 256#32) = 0#32 := by
    have e2 : (X &&& 15872#32) &&& (X &&& 256#32) = (X &&& X) &&& (15872#32 &&& 256#32) := by ac_rfl
    rw [e2, show (15872#32 &&& 256#32 : BitVec 32) = 0#32 by decide, BitVec.and_zero]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hd, BitVec.add_sub_cancel]

/-- Bit 9 (`CIF_IMPRED`) of a flags word whose CIF bits are `f`'s. -/
theorem impred_bit {X : BitVec 32} {f : IndFlags} (h : X &&& 15872#32 = BitVec.ofNat 32 (cifBits f)) :
    (X &&& 512#32 = 0#32) ↔ f.isImpredicative = false := by
  have e : X &&& 512#32 = (X &&& 15872#32) &&& 512#32 := by
    rw [BitVec.and_assoc, show (15872#32 &&& 512#32 : BitVec 32) = 512#32 by decide]
  rw [e, h]
  obtain ⟨a, b, c, d, g⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> decide

/-- Member `i`'s declared flags at `i ≥ k` are the default. -/
theorem fl_beyond {p : BlockShape} {fl : List IndFlags} (hF : p.flags = some fl) (hl : fl.length = p.k)
    {i : Nat} (hi : ¬ i < p.k) : p.flagsAt i = default := by
  simp only [BlockShape.flagsAt, hF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem fl_at {p : BlockShape} {fl : List IndFlags} (hF : p.flags = some fl) (i : Nat) :
    p.flagsAt i = fl.getD i default := by
  simp only [BlockShape.flagsAt, hF]

theorem nr_decl {p : BlockShape} {fl : List IndFlags} (hF : p.flags = some fl) :
    nrBits p = (!p.large).toNat + 2 * (p.isProp && !p.large && !(fl.getD 0 default).isImpredicative).toNat := by
  unfold nrBits BlockShape.noRules BlockShape.boundedProp
  rw [fl_at hF 0]; simp only [hF]
  cases p.isProp <;> cases p.large <;> cases (fl.getD 0 default).isImpredicative <;> rfl

theorem nr_derived {p : BlockShape} (hF : p.flags = none) : nrBits p = 0 := by
  unfold nrBits BlockShape.noRules BlockShape.boundedProp BlockShape.flagsAt BlockShape.derivedFlags
  simp only [hF]
  cases p.isProp <;> cases p.large <;> rfl

/-- The derived flags at a member index outside the block, or of a member without exactly one constructor. -/
theorem cif_derived_none {p : BlockShape} (hF : p.flags = none) {i : Nat}
    (h : p.members[i]? = none ∨ ∃ ms, p.members[i]? = some ms ∧ ms.ctors.length ≠ 1) :
    cifBits (p.flagsAt i) = dB p := by
  simp only [BlockShape.flagsAt, hF, BlockShape.derivedFlags]
  rcases h with h | ⟨ms, hm, hc⟩
  · rw [h]; unfold cifBits dB; cases p.isProp <;> cases p.large <;> simp
  · rw [hm]
    rcases hcs : ms.ctors with _ | ⟨c, _ | ⟨c2, rest⟩⟩
    · simp only [hcs]; unfold cifBits dB; cases p.isProp <;> cases p.large <;> simp
    · exact absurd (by simp [hcs]) hc
    · simp only [hcs]; unfold cifBits dB; cases p.isProp <;> cases p.large <;> simp

/-- The derived flags of member `i` with exactly one constructor `c`. -/
theorem cif_derived_one {p : BlockShape} (hF : p.flags = none) {i : Nat} {ms : MemberShape} {c : CValH × Nat}
    (hm : p.members[i]? = some ms) (hc : ms.ctors = [c]) :
    cifBits (p.flagsAt i) = dB p + 6144 * (ms.nIdx == 0).toNat +
      1024 * (p.members.length == 1 && p.isProp && c.2 == 0).toNat := by
  simp only [BlockShape.flagsAt, hF, BlockShape.derivedFlags, hm, hc]
  unfold cifBits dB
  cases p.isProp <;> cases p.large <;> cases (ms.nIdx == 0) <;> cases (p.members.length == 1) <;>
    cases (c.2 == 0) <;> simp <;> omega

variable [XHost]

/-! ## The cuts -/

/-- What holds at every cut: the frame, the SHAPE and its access facts, `rdi` the SHAPE. -/
def FlBase (x : FlCore) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi.toBitVec = x.a ∧ FlView x.p x.hdr x.mw x.cw ∧ FlAcc x.a x.hdr x.mw x.cw ∧
    StackAt 0 s.regs.rsp.toBitVec

/-- `r8` holds `SH_BITS` (the normaliser's form of the load). -/
abbrev bitsR (x : FlCore) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0))

inductive FlCut | entry | declN | dMember | dK

def cuts (x : FlCore) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FlCut where
  lab
    | .entry => "ib_flags_at"
    | .declN => "ib_flags_at__decl_n"
    | .dMember => "ib_flags_at__d_member"
    | .dK => "ib_flags_at__d_k"
  pre
    | .entry => fun s => FlBase x t s ∧ (BitVec.setWidth 32 s.regs.rsi.toBitVec).toNat = x.i
    | .declN => fun s => FlBase x t s ∧ x.p.flags.isSome ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (cifBits (x.p.flagsAt x.i)) ∧ s.regs.rdx.toBitVec = 0#64 ∧
        s.regs.r8.toBitVec = bitsR x
    | .dMember => fun s => FlBase x t s ∧ x.p.flags = none ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (dB x.p) ∧ s.regs.rdx.toBitVec = 0#64 ∧
        s.regs.r8.toBitVec = bitsR x ∧ s.regs.rsi.toBitVec.toNat = x.i ∧ x.i < 2 ^ 32
    | .dK => fun s => FlBase x t s ∧ x.p.flags = none ∧ x.i < x.p.k ∧ (msNCtors x.mw x.i).toNat = 1 ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (dB x.p + 6144 * (decide ((msNIdx x.mw x.i).toNat = 0)).toNat) ∧
        s.regs.rdx.toBitVec = 0#64 ∧ s.regs.r8.toBitVec = bitsR x ∧
        s.regs.rcx.toBitVec = x.hdr.getD 6 0#64 + BitVec.ofNat 64 (5 * x.i) * 8#64 ∧ x.i < 2 ^ 32
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (flCells x.a x.hdr x.mw x.cw ∗ R))
  meas
    | .entry => fun _ => 2
    | .declN => fun _ => 1
    | .dMember => fun _ => 1
    | .dK => fun _ => 0

/-- **The return** (`retq` at the entry's `rsp`) with the whole answer. -/
theorem fl_ret {x : FlCore} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : flRes x.p x.i st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (flCells x.a x.hdr x.mw x.cw ∗ R)) :
    flagsAtCoreC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [flagsAtCoreC]
  refine SepProp.Satisfies.mono ?_ hm
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left (pure_intro hres))

/-! ## Pruning facts -/

omit [XHost] in
theorem bit_clr {W c : BitVec 32} {j : Nat} (hc : c = BitVec.twoPow 32 j) {b : Bool} (h : W.getLsbD j = b)
    (hb : b = false) : W &&& c = 0#32 := by
  rw [hc, BitVec.and_twoPow, h, hb]; rfl

omit [XHost] in
theorem bit_set {W c : BitVec 32} {j : Nat} (hc : c = BitVec.twoPow 32 j) (hj : j < 32) {b : Bool}
    (h : W.getLsbD j = b) (hb : b = true) : W &&& c ≠ 0#32 := by
  rw [hc, BitVec.and_twoPow, h, hb]
  intro h0
  have := congrArg (fun v => v.getLsbD j) h0
  simp [hj] at this

omit [XHost] in
theorem ne_of_toNat {W : BitVec 32} {n c : Nat} (h : W.toNat = n) (hc : c < 2 ^ 32) (hn : n ≠ c) :
    W ≠ BitVec.ofNat 32 c := by
  intro e; apply hn; rw [← h, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [XHost] in
theorem eq_of_toNat {W : BitVec 32} {n c : Nat} (h : W.toNat = n) (hc : c < 2 ^ 32) (hn : n = c) :
    W = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, hn]

set_option hygiene false in
/-- `rax`, `rdx` and `r8` of the cut's state as their values (the state's registers taken apart). -/
macro "fl_regs" : tactic => `(tactic| (
  rcases s with ⟨⟨⟨raxv⟩, rbx, rcx, ⟨rdxv⟩, rsi, rdi, rsp, rbp, ⟨r8v⟩, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩
  simp only at hrax hrdx hR8
  subst hrax hrdx hR8))

set_option hygiene false in
/-- A return: `xend`, then `fl_ret` with the answer's `rax` by `rfl` or `trax`, `rdx` by `trdx`. -/
macro "fl_fin " trax:term:max trdx:term:max : tactic => `(tactic| (
  xend
  try simp only at hsp hdf hdi
  refine fl_ret ?_ hdf hsaved hkept ⟨$trax, $trdx⟩ ?_
  · rw [hsp]
  · rw [← hsp, ← hdi]; simp only [flCells, shMembers, shCtors]; exact hm))

set_option hygiene false in
/-- `rax`, `rcx`, `rdx` and `r8` of the cut's state as their values. -/
macro "fl_regs_cx" : tactic => `(tactic| (
  rcases s with ⟨⟨⟨raxv⟩, rbx, ⟨rcxv⟩, ⟨rdxv⟩, rsi, rdi, rsp, rbp, ⟨r8v⟩, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem⟩
  simp only at hrax hrdx hR8 hrcx
  subst hrax hrdx hR8 hrcx))

omit [XHost] in
theorem ult_ne_false {a b : BitVec 32} (h : a.ult b = true) : ¬ (a.ult b = false) := by simp [h]

set_option hygiene false in
/-- The base facts of a cut, and the bits of `SH_BITS` and `SH_K` in the loads' forms. -/
macro "fl_base" : tactic => `(tactic| (
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hv, ⟨hra, hrm, hrc⟩, hstk⟩ := hb
  rw [← hdi] at hra
  simp only [shMembers, shCtors] at hrm hrc
  have hl : x.hdr.length = 9 := hv.hlen
  have hml : x.mw.length = 5 * x.p.k := hv.nidx.1
  have hr8 := hstk.1
  simp at hr8
  have hW0 : (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0)).getLsbD 0 = x.p.large := by
    rw [BitVec.ushiftRight_zero]; exact hv.large
  have hW1 : (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0)).getLsbD 1 = x.p.isProp := by
    rw [BitVec.ushiftRight_zero]; exact hv.isProp
  have hW2 : (BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0)).getLsbD 2 = x.p.flags.isSome := by
    rw [BitVec.ushiftRight_zero]; exact hv.hasFlags
  have hK : (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)).toNat = x.p.k := by
    rw [BitVec.ushiftRight_zero]; exact hv.k
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hK]; exact BitVec.isLt _
  simp only [flCells, shMembers, shCtors]
  rw [← hdi]))

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : FlCore) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (flagsAtCoreC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, hsi⟩ := hpre
  have hb0 := hb
  fl_base
  have hi32 : x.i < 2 ^ 32 := by rw [← hsi]; exact (BitVec.setWidth 32 s.regs.rsi.toBitVec).isLt
  have hsi' : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.i := by
    rw [← hsi, BitVec.toNat_setWidth]
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.i := by
    rw [BitVec.toNat_setWidth, hsi, Nat.mod_eq_of_lt (by omega)]
  have h5 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) * 4#64).toNat = 5 * x.i := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, hA, BitVec.toNat_ofNat]; omega
  have hult : (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) =
      decide (x.i < x.p.k) := by
    simp only [BitVec.ult, hK, hsi]
  have hrsi : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.i := by
    apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hF : x.p.flags with _ | fl
  ·
    rw [hF] at hW2
    have e4 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 4#32 = 0#32 := bit_clr (by decide) hW2 rfl
    cases hP : x.p.isProp <;> cases hL : x.p.large
    all_goals (
      rw [hP] at hW1; rw [hL] at hW0
      first
        | have e1 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 = 0#32 := bit_clr (by decide) hW0 rfl
        | have n1 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 ≠ 0#32 :=
            bit_set (by decide) (by decide) hW0 rfl
      first
        | have e2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 = 0#32 := bit_clr (by decide) hW1 rfl
        | have n2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 ≠ 0#32 :=
            bit_set (by decide) (by decide) hW1 rfl
      xrun hk
      xcut .dMember
      · exact ⟨hb0, hF, by simp [dB, hP, hL], trivial, rfl, hA, hi32⟩
      · simp only [flCells, shMembers, shCtors]; rw [← hdi]; exact hm)
  ·
    rw [hF] at hW2
    have n4 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 4#32 ≠ 0#32 :=
      bit_set (by decide) (by decide) hW2 rfl
    have hfl := hv.flags
    simp only [MsFlags, hF] at hfl
    by_cases hik : x.i < x.p.k
    · have hu : ¬ ((BitVec.setWidth 32 s.regs.rsi.toBitVec).ult
          (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = false) := ult_ne_false (by rw [hult]; simp [hik])
      xrun hk
      xcut .declN
      · refine ⟨hb0, by rw [hF]; rfl, ?_, trivial, rfl⟩
        rw [mask_sub, h5, BitVec.ushiftRight_zero, fl_at hF]
        have hm4 := hfl.2 x.i (by unfold BlockShape.k at hik; exact hik)
        simp only [msFlags, lo32] at hm4
        rw [hm4]; exact sw64_ofNat (cif_lt _)
      · simp only [flCells, shMembers, shCtors]; rw [← hdi]; exact hm
    · have hu : (BitVec.setWidth 32 s.regs.rsi.toBitVec).ult
          (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = false := by rw [hult]; simp [hik]
      xrun hk
      all_goals try (
        exfalso
        have hh := ‹(BitVec.setWidth 32 s.regs.rsi.toBitVec).ult
          (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = true›
        rw [hu] at hh; exact Bool.false_ne_true hh)
      xcut .declN
      · refine ⟨hb0, by rw [hF]; rfl, ?_, trivial, rfl⟩
        rw [fl_beyond hF hfl.1 hik, cif_default]
      · simp only [flCells, shMembers, shCtors]; rw [← hdi]; exact hm

set_option maxHeartbeats 4000000 in
theorem r_declN {k : Nat} (hk : XInfixAt code k) (x : FlCore) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (flagsAtCoreC.Outcome 0 x R ra t) .declN := by
  xenter hk
  obtain ⟨hb, hsome, hrax, hrdx, hR8⟩ := hpre
  fl_regs
  fl_base
  obtain ⟨fl, hF⟩ := Option.isSome_iff_exists.mp hsome
  have hfl := hv.flags
  simp only [MsFlags, hF] at hfl
  cases hL : x.p.large
  · rw [hL] at hW0
    have e1 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 = 0#32 := bit_clr (by decide) hW0 rfl
    cases hP : x.p.isProp
    · rw [hP] at hW1
      have e2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 = 0#32 := bit_clr (by decide) hW1 rfl
      xrun hk
      fl_fin rfl (by rw [nr_decl hF]; simp [hL, hP])
    · rw [hP] at hW1
      have n2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 ≠ 0#32 :=
        bit_set (by decide) (by decide) hW1 rfl
      by_cases hk0 : x.p.k = 0
      · have e0 : BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 0#32 := eq_of_toNat hK (by decide) hk0
        have hfl0 : fl = [] := List.eq_nil_of_length_eq_zero (hfl.1.trans hk0)
        xrun hk
        fl_fin rfl (by rw [nr_decl hF, hfl0, List.getD_nil, hL, hP]; rfl)
      · have n0 : BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) ≠ 0#32 := ne_of_toNat hK (by decide) hk0
        have hk1 : 1 ≤ x.p.k := by omega
        have hm0 := hfl.2 0 (by unfold BlockShape.k at hk1; omega)
        simp only [msFlags, lo32] at hm0
        cases hI : (fl.getD 0 default).isImpredicative
        · have eI : BitVec.setWidth 32 (x.mw.getD 4 0#64 >>> 0) &&& 512#32 = 0#32 := by
            rw [BitVec.ushiftRight_zero]; exact (impred_bit hm0).mpr hI
          xrun hk
          fl_fin rfl (by rw [nr_decl hF, hI, hL, hP]; rfl)
        · have nI : BitVec.setWidth 32 (x.mw.getD 4 0#64 >>> 0) &&& 512#32 ≠ 0#32 := by
            rw [BitVec.ushiftRight_zero]; intro h; rw [(impred_bit hm0).mp h] at hI; exact Bool.false_ne_true hI
          xrun hk
          fl_fin rfl (by rw [nr_decl hF, hI, hL, hP]; rfl)
  · rw [hL] at hW0
    have n1 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 1#32 ≠ 0#32 :=
      bit_set (by decide) (by decide) hW0 rfl
    xrun hk
    fl_fin rfl (by rw [nr_decl hF]; simp [hL])

set_option maxHeartbeats 4000000 in
/-- **Region `dMember`** (derived flags: member `i`'s one constructor and its index count). The member
word's index `rsi * 5` is named after the first member load (`generalize`), and the second load's bound and
access fact are given by assumption: with the index as a sum, the load's side goals ran `omega` over nested
`2^64` remainders, which did not end. -/
theorem r_dMember {k : Nat} (hk : XInfixAt code k) (x : FlCore) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (flagsAtCoreC.Outcome 0 x R ra t) .dMember := by
  xenter hk
  obtain ⟨hb, hF, hrax, hrdx, hR8, hrsi, hi32⟩ := hpre
  have hb0 := hb
  fl_regs
  fl_base
  simp only at hrsi
  have hsi32 : (BitVec.setWidth 32 rsi.toBitVec).toNat = x.i := by
    rw [BitVec.toNat_setWidth, hrsi]; omega
  have hml2 : x.mw.length = 5 * x.p.members.length := hml
  clear hml hk32
  by_cases hik : x.i < x.p.members.length
  · have h5 : (rsi.toBitVec + rsi.toBitVec * 4#64).toNat = 5 * x.i := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrsi, BitVec.toNat_ofNat]; omega
    have hb1 : (rsi.toBitVec + rsi.toBitVec * 4#64).toNat + 1 < x.mw.length := by omega
    have hrd12 : RdOK (x.hdr.getD 6 0#64 + (rsi.toBitVec + rsi.toBitVec * 4#64) * 8#64 + 12#64) 4 := by
      refine RdOK.within hrm ?_
      rw [BitVec.add_assoc, bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, h5]
      simp only [BitVec.toNat_ofNat]; omega
    have hr9n : rsi.toBitVec + rsi.toBitVec * 4#64 = BitVec.ofNat 64 (5 * x.i) := by
      apply BitVec.eq_of_toNat_eq; rw [h5, BitVec.toNat_ofNat]; omega
    clear h5
    xstep 8
    all_goals (try (generalize hr9 : rsi.toBitVec + rsi.toBitVec * 4#64 = r9v at *))
    xrun hk
    all_goals (have h5 : r9v.toNat = 5 * x.i := by rw [hr9n, BitVec.toNat_ofNat]; omega)
    · have hkm : x.p.k = x.p.members.length := rfl
      have hult : (BitVec.setWidth 32 rsi.toBitVec).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = true := by
        simp only [BitVec.ult, hK, hsi32, hkm]; simp [hik]
      exact absurd ‹(BitVec.setWidth 32 rsi.toBitVec).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = false›
        (ult_ne_false hult)
    · have hbr := ‹(BitVec.setWidth 32 (x.mw.getD (r9v.toNat + 2) 0#64 >>> 32) == 1#32) = false›
      rw [h5] at hbr
      have hnc := hv.nctors.2 x.i hik
      have hne : (x.p.members[x.i]).ctors.length ≠ 1 := by
        intro h1
        have h1' : msNCtors x.mw x.i = BitVec.ofNat 32 1 := eq_of_toNat (hnc.trans h1) (by decide) rfl
        have h1'' : BitVec.setWidth 32 (x.mw.getD (5 * x.i + 2) 0#64 >>> 32) = BitVec.ofNat 32 1 := h1'
        rw [h1''] at hbr; exact absurd hbr (by decide)
      have hcif : cifBits (x.p.flagsAt x.i) = dB x.p :=
        cif_derived_none hF (Or.inr ⟨_, List.getElem?_eq_getElem hik, hne⟩)
      fl_fin (by rw [hcif]) (by rw [nr_derived hF])
    · have hbr1 := ‹BitVec.setWidth 32 (x.mw.getD (r9v.toNat + 2) 0#64 >>> 32) = 1#32›
      have hbr2 := ‹(BitVec.setWidth 32 (x.mw.getD (r9v.toNat + 1) 0#64 >>> 32) == 0#32) = false›
      rw [h5] at hbr1 hbr2
      have hn0 : (BitVec.setWidth 32 (x.mw.getD (5 * x.i + 1) 0#64 >>> 32)).toNat ≠ 0 := by
        intro h0
        have h0' : BitVec.setWidth 32 (x.mw.getD (5 * x.i + 1) 0#64 >>> 32) = 0#32 :=
          BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [h0'] at hbr2; exact absurd hbr2 (by decide)
      xcut .dK
      · refine ⟨hb0, hF, hik, by rw [hbr1]; rfl, ?_, trivial, rfl, by rw [hr9n], hi32⟩
        rw [decide_eq_false hn0, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      · simp only [flCells, shMembers, shCtors]; rw [← hdi]; exact hm
    · have hbr1 := ‹BitVec.setWidth 32 (x.mw.getD (r9v.toNat + 2) 0#64 >>> 32) = 1#32›
      have hbr2 := ‹BitVec.setWidth 32 (x.mw.getD (r9v.toNat + 1) 0#64 >>> 32) = 0#32›
      rw [h5] at hbr1 hbr2
      have h0 : (BitVec.setWidth 32 (x.mw.getD (5 * x.i + 1) 0#64 >>> 32)).toNat = 0 := by rw [hbr2]; rfl
      xcut .dK
      · refine ⟨hb0, hF, hik, by rw [hbr1]; rfl, ?_, trivial, rfl, by rw [hr9n], hi32⟩
        rw [h0]
        cases hP : x.p.isProp <;> cases hL : x.p.large <;> simp [dB, hP, hL]
      · simp only [flCells, shMembers, shCtors]; rw [← hdi]; exact hm
  · have hkm : x.p.k = x.p.members.length := rfl
    have hu : (BitVec.setWidth 32 rsi.toBitVec).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = false := by
      simp only [BitVec.ult, hK, hsi32, hkm]; simp [hik]
    xstep 3
    all_goals try (exfalso
                   have hh := ‹(BitVec.setWidth 32 rsi.toBitVec).ult (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = true›
                   rw [hu] at hh; exact Bool.false_ne_true hh)
    xrun hk
    have hcif : cifBits (x.p.flagsAt x.i) = dB x.p :=
      cif_derived_none hF (Or.inl (List.getElem?_eq_none (by omega)))
    fl_fin (by rw [hcif]) (by rw [nr_derived hF])

omit [XHost] in
theorem dB_or1024 (p : BlockShape) (b : Bool) :
    BitVec.ofNat 64 (dB p + 6144 * b.toNat) ||| 1024#64 =
      BitVec.ofNat 64 (dB p + 6144 * b.toNat + 1024) := by
  unfold dB
  cases p.isProp <;> cases p.large <;> cases b <;> decide

omit [XHost] in
/-- `leaq (%r9,%r9,2), %r9` on a zero-extended 32-bit word: three times it, with no wrap. -/
theorem j3 (Qv : BitVec 32) :
    (BitVec.setWidth 64 Qv + BitVec.setWidth 64 Qv * 2#64).toNat = 3 * Qv.toNat := by
  have h := Qv.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The `CS_NF` cell's offset from `SH_CTORS`: index, alignment and no wrap, for `8(%r10,%r9,8)`. -/
theorem j8 {J : BitVec 64} {m : Nat} (hJ : J.toNat = 3 * m) (hm : m < 2 ^ 32) :
    ((J * 8#64).toNat + 8) / 8 = 3 * m + 1 ∧ ((J * 8#64).toNat + 8) % 8 = 0 ∧
      (J * 8#64).toNat + 8 < 2 ^ 64 := by
  have h : (J * 8#64).toNat = 24 * m := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hJ]
    omega
  rw [h]
  omega

omit [XHost] in
/-- The `CS_NF` cell is inside the constructor words. -/
theorem cb1 {m L : Nat} (h : 3 * m + 3 ≤ L) : 3 * m + 1 < L := by omega

omit [XHost] in
/-- The same, as `orl` writes it: a 32-bit `or`, zero-extended into `rax`. -/
theorem dB_or1024' (p : BlockShape) (b : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (dB p + 6144 * b.toNat)) ||| 1024#32) =
      BitVec.ofNat 64 (dB p + 6144 * b.toNat + 1024) := by
  unfold dB
  cases p.isProp <;> cases p.large <;> cases b <;> decide

set_option maxHeartbeats 8000000 in
theorem r_dK {k : Nat} (hk : XInfixAt code k) (x : FlCore) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (flagsAtCoreC.Outcome 0 x R ra t) .dK := by
  xenter hk
  obtain ⟨hb, hF, hik, hnc, hrax, hrdx, hR8, hrcx, hi32⟩ := hpre
  have hb0 := hb
  fl_regs_cx
  fl_base
  have hikm : x.i < x.p.members.length := by unfold BlockShape.k at hik; exact hik
  have hnc1 : (x.p.members[x.i]).ctors.length = 1 := by
    have h := hv.nctors.2 x.i hikm; omega
  obtain ⟨c, hc⟩ : ∃ c, (x.p.members[x.i]).ctors = [c] := by
    rcases hcs : (x.p.members[x.i]).ctors with _ | ⟨c0, tl⟩
    · rw [hcs] at hnc1; simp at hnc1
    · cases tl with
      | nil => exact ⟨c0, rfl⟩
      | cons c1 tl2 => rw [hcs] at hnc1; simp at hnc1
  have hms? : x.p.members[x.i]? = some (x.p.members[x.i]) := List.getElem?_eq_getElem hikm
  have hnidx : (msNIdx x.mw x.i).toNat = (x.p.members[x.i]).nIdx := hv.nidx.2 x.i hikm
  have hdec : (decide ((msNIdx x.mw x.i).toNat = 0)) = ((x.p.members[x.i]).nIdx == 0) := by
    rw [hnidx]; rfl
  have hmodel : cifBits (x.p.flagsAt x.i) = dB x.p + 6144 * ((x.p.members[x.i]).nIdx == 0).toNat +
      1024 * (x.p.members.length == 1 && x.p.isProp && c.snd == 0).toNat := cif_derived_one hF hms? hc
  have hnf := hv.nf x.i hikm 0 (by rw [hc]; simp)
  have hcb : 3 * (msCtor0 x.mw x.i).toNat + 3 ≤ x.cw.length := hnf.1
  have hnfv : (lo32 x.cw (3 * (msCtor0 x.mw x.i).toNat + 1)).toNat = c.snd := by
    have h := hnf.2
    simp only [hc, List.getElem_cons_zero] at h
    exact h
  have hc032 := (msCtor0 x.mw x.i).isLt
  have hmb : 5 * x.i + 2 < x.mw.length := by omega
  have hraxv : dB x.p + 6144 * (decide ((msNIdx x.mw x.i).toNat = 0)).toNat =
      dB x.p + 6144 * ((x.p.members[x.i]).nIdx == 0).toNat := by rw [hdec]
  have hidxE : (BitVec.ofNat 64 (5 * x.i)).toNat + 2 = 5 * x.i + 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 5 * x.i < 2 ^ 64 by omega)]
  have hmsc : BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)
      = msCtor0 x.mw x.i := by
    rw [hidxE, BitVec.ushiftRight_zero]
  have hQ : (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)).toNat
      = (msCtor0 x.mw x.i).toNat := by rw [hmsc]
  have hcwv : BitVec.setWidth 32 (x.cw.getD (3 * (msCtor0 x.mw x.i).toNat + 1) 0#64 >>> 0) =
      lo32 x.cw (3 * (msCtor0 x.mw x.i).toNat + 1) := by
    rw [BitVec.ushiftRight_zero]
  have hm32 : (msCtor0 x.mw x.i).toNat = (x.mw.getD (5 * x.i + 2) 0#64).toNat % 2 ^ 32 := by
    simp only [msCtor0, lo32, BitVec.toNat_setWidth]
  have hrd16 : RdOK (x.hdr.getD 6 0#64 + BitVec.ofNat 64 (5 * x.i) * 8#64 + 16#64) 4 := by
    refine RdOK.within hrm ?_
    rw [BitVec.add_assoc, bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hrdcs : RdOK (x.hdr.getD 7 0#64 +
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) +
        BitVec.setWidth 64 (BitVec.setWidth 32
          (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) * 2#64) * 8#64 + 8#64) 4 := by
    rw [hmsc]
    refine RdOK.within hrc ?_
    rw [BitVec.add_assoc, bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hJn : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) + BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) * 2#64).toNat = 3 * (msCtor0 x.mw x.i).toNat := by rw [j3, hQ]
  obtain ⟨hj', ho', hw'⟩ := j8 hJn hc032
  have hb' := cb1 hcb
  clear hnf hnc hnidx
  by_cases hk1 : x.p.k = 1
  · have e1k : BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32 := by
      rw [BitVec.ushiftRight_zero]; exact eq_of_toNat hK (by decide) hk1
    have hlen1 : x.p.members.length = 1 := hk1
    cases hP : x.p.isProp
    ·
      rw [hP] at hW1
      have e2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 = 0#32 := bit_clr (by decide) hW1 rfl
      clear hrd16 hrdcs hm32 hQ hmsc hcwv hidxE hnfv hcb hc032 hmb hnc1 hms? hc hJn hj' ho' hw' hb'
      xrun hk
      fl_fin (by rw [hmodel, ← hraxv, hP]; simp) (by rw [nr_derived hF])
    ·
      rw [hP] at hW1
      have n2 : BitVec.setWidth 32 (x.hdr.getD 3 0#64 >>> 0) &&& 2#32 ≠ 0#32 :=
        bit_set (by decide) (by decide) hW1 rfl
      by_cases hz : c.snd = 0
      ·
        have enf : BitVec.setWidth 32 (x.cw.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) + BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) * 2#64).toNat + 1) 0#64 >>> 0) = 0#32 :=
          eq_of_toNat (by rw [hJn, hcwv]; exact hnfv) (by decide) hz
        xrun hk
        fl_fin (by
          rw [hmodel, ← hraxv, hlen1, hP, hz]
          first | rw [dB_or1024] | rw [dB_or1024']
          simp) (by rw [nr_derived hF])
      ·
        have nnf : BitVec.setWidth 32 (x.cw.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) + BitVec.setWidth 64 (BitVec.setWidth 32 (x.mw.getD ((BitVec.ofNat 64 (5 * x.i)).toNat + 2) 0#64 >>> 0)) * 2#64).toNat + 1) 0#64 >>> 0) ≠ 0#32 :=
          ne_of_toNat (by rw [hJn, hcwv]; exact hnfv) (by decide) hz
        xrun hk
        fl_fin (by
          rw [hmodel, ← hraxv, hP, show (c.snd == 0) = false from beq_eq_false_iff_ne.mpr hz]
          simp only [Bool.and_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]) (by rw [nr_derived hF])
  ·
    have n1k : BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) ≠ 1#32 := by
      rw [BitVec.ushiftRight_zero]; exact ne_of_toNat hK (by decide) hk1
    have hlen1 : (x.p.members.length == 1) = false := by
      have : x.p.members.length ≠ 1 := hk1
      simp [this]
    xrun hk
    all_goals first
      | exact absurd ‹BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32› n1k
      | exact absurd (beq_iff_eq.mp ‹(BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) == 1#32) = true›) n1k
      | fl_fin (by rw [hmodel, ← hraxv, hlen1]; simp) (by rw [nr_derived hF])

/-- **`ib_flags_at` meets its core contract** `flagsAtCoreC` (stack reservation 0), on every host that holds the
code, at every placement `k`. -/
theorem flags_at_core_meets {k : Nat} (hk : XInfixAt code k) :
    flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hmem2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (flCells x.a x.hdr x.mw x.cw ∗ R) := by
    rw [memRegion_zero, emp_sepConj] at hmem
    exact hmem
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .declN => r_declN hk x R ra t
         | .dMember => r_dMember hk x R ra t | .dK => r_dK hk x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs.1, hargs.2.2, hacc, hstk⟩, hargs.2.1⟩
    hmem2

end ConLecheX86.Prove.F11.Iota.FlagsAt
