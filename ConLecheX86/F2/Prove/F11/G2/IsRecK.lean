import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G2.IsRecR0
import ConLecheX86.F2.Prove.F11.G2.IsRecR1
import ConLecheX86.F2.Prove.F11.G2.IsRecR2
import ConLecheX86.F2.Prove.F11.G2.IsRecR3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11

section Contracts

variable (T : TierI) [XHost]

def isRecKC : Contract (IArgs T ConLecheX86.Prove.F11.G2.ShA) :=
  ConLecheX86.F2.Prove.F11.ibEC T ConLecheX86.Prove.F11.G2.isRecSig (fun x _ => @blockIsRec RState T.I x.p)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end Contracts

end ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

section OutEnd

variable [XHost] (T : TierI)

/-- **A give-up** of `ib_is_rec` in the keep form (the term of `ibC.out_end`: `ibEC`'s `ends` are `ibC`'s). -/
theorem isRecK_out_end {a : IArgs T ConLecheX86.Prove.F11.G2.ShA} {F : SepProp} {ra : Int64} {t st : MachineData}
    {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end OutEnd

/-! ## R0: the entry and the fill -/

private theorem frame_bodyK {lo b fb : BitVec 64} {c : Nat} (hfb : fb.toNat + 32 + 4 * c = b.toNat)
    (hlo : lo.toNat ≤ fb.toNat) :
    memRegion lo (b.toNat - lo.toNat) = memRegion fb 8 ∗ (memRegion (fb + 8#64) 8 ∗ (memRegion (fb + 16#64) 8 ∗
      (memRegion (fb + 24#64) 8 ∗ (memRegion (fb + 32#64) (4 * c) ∗ memRegion lo (fb.toNat - lo.toNat))))) := by
  have hb := b.isLt
  have e0 : b.toNat - lo.toNat = (fb.toNat - lo.toNat) + (8 + (8 + (8 + (8 + 4 * c)))) := by lia
  rw [e0, memRegion_split lo _ _ (by lia)]
  have e1 : lo + BitVec.ofNat 64 (fb.toNat - lo.toNat) = fb := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e1, memRegion_split fb 8 _ (by lia), memRegion_split (fb + BitVec.ofNat 64 8) 8 _ (by lia),
    memRegion_split (fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 _ (by lia),
    memRegion_split (fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 _ (by lia)]
  have e2 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 32#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e4, e3, e2, sepConj_comm (memRegion lo _)]
  simp only [sepConj_assoc]

/-- A record of the chunks held beside the chunks is the chunks. -/
private theorem ro_eqK {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ((a ↦₆₄ᵣ* rec) ∗ ROCells R) = ROCells R := by
  apply SepProp.ext; funext hh; apply propext; constructor
  · intro hx; rw [sepConj_comm] at hx; exact ro_give h hh hx
  · intro hx; have := ro_take h hh hx; rw [sepConj_comm] at this; exact this

/-- An owned region of `4 n` bytes is some `n` u32 cells. -/
private theorem region_words32K (n : Nat) : ∀ (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
    memRegion a (4 * n) ⊢ ∃∗ vs : List (BitVec 32), ⌜vs.length = n⌝ ∗ X86WP.Heap.pointsToWords32 a vs := by
  induction n with
  | zero =>
    intro a _
    rw [Nat.mul_zero, memRegion_zero]
    refine Entails.sepExists_right [] ?_
    rw [X86WP.Heap.pointsToWords32_nil, sepConj_emp]
    exact fun _ hh => ⟨hh, rfl⟩
  | succ n ih =>
    intro a hn
    rw [show 4 * (n + 1) = 4 + 4 * n by lia, memRegion_split a 4 (4 * n) (by lia), memRegion_four]
    refine SepProp.entails_trans (sepConj_mono_right (ih _ (by lia))) ?_
    rw [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun v => ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun vs => ?_
    refine Entails.sepExists_right (v :: vs) ?_
    rw [X86WP.Heap.pointsToWords32_cons, sepConj_left_comm, pure_sepConj, pure_sepConj]
    intro hh ⟨hl, hx⟩
    exact ⟨by rw [List.length_cons, hl], hx⟩

private theorem frF_ltK (k : Nat) (hk : k < 2 ^ 32) : frF k < 2 ^ 64 := by unfold frF; lia

private theorem take_set_succK {α : Type} (vs : List α) (j : Nat) (v : α) (hj : j < vs.length) :
    (vs.set j v).take (j + 1) = vs.take j ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl j), List.getElem?_set_self hj]
  rfl

private theorem end_anyK {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

section R0

variable [XHost] (T : TierI)

omit [XHost] in
/-- The buffer before the fill: the free slots of the frame. -/
private theorem fillbuf0K (a : IArgs T ShA) (b : BitVec 64) (hk : kk T a < 2 ^ 32) :
    memRegion (b + 32#64) (4 * capN (kk T a)) ⊢ FillBuf T a b 0 := by
  refine SepProp.entails_trans (region_words32K _ _ (by unfold capN; lia)) ?_
  refine Entails.sepExists_elim fun vs => ?_
  refine Entails.sepExists_right vs ?_
  rw [pure_sepConj, pure_sepConj]
  intro hh ⟨hl, hx⟩
  exact ⟨⟨hl, by simp⟩, hx⟩

omit [XHost] in
/-- The buffer of a block without members: the free slots of the frame. -/
private theorem buf_zeroK (a : IArgs T ShA) (b : BitVec 64) (hk0 : kk T a = 0) :
    Buf T a b = memRegion (b + 32#64) (4 * capN (kk T a)) := by
  have hnm : a.a.p.memberNames = [] := by
    unfold BlockShape.memberNames; rw [List.length_eq_zero_iff.mp hk0]; rfl
  unfold Buf
  rw [hnm, hk0]
  show X86WP.Heap.pointsToWords32 _ [] ∗ _ = _
  rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
  rfl

omit [XHost] in
private theorem fr_mono_bufK {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
    {c8 c16 A B : SepProp} (h : A ⊢ B) : Fr T a R ra t s g c8 c16 A ⊢ Fr T a R ra t s g c8 c16 B := by
  unfold Fr
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left h)))))

/-- The facts of the loop heads at the entry's exits (the frame `fb = rsp - 32 - frF k` taken). -/
private theorem com_entryK (a : IArgs T ShA) (t s s' : MachineData) (g : G T)
    (hrbp : s'.regs.rbp.toBitVec = s.regs.rsp.toBitVec - 32#64)
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (frF (kk T a)))
    (hsp : s.regs.rsp = t.regs.rsp) (hfit : a.lim.toNat + 32 + frF (kk T a) ≤ s.regs.rsp.toBitVec.toNat)
    (hk : kk T a < 2 ^ 32)
    (h14 : s'.regs.r14 = t.regs.r14) (h15 : s'.regs.r15 = t.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hS : t.regs.r14.toBitVec = a.S) (hB : t.regs.r15.toBitVec = a.B)
    (hs0 : ∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (isRecC T).args a s0 ∧ (isRecC T).acc a s0)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hin : InRO a.a.R a.a.pa g.hdr)
    (hH : ShapeHdr a.a.R a.a.b a.a.p g.hdr) (hrep : KRep T.V a.fe g.x g.σ) (hgeo : KGeom T.V a.x g.x)
    (hext : a.σ.store.Ext g.σ.store) (hφ : g.φ ≤ a.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img) : Com T a t s' g := by
  have hF := frF_ltK _ hk
  have hr := s.regs.rsp.toBitVec.isLt
  refine ⟨by rw [hrbp, hsp], by rw [hrbp, hrsp, BitVec.sub_add_cancel], ?_, ?_, h14, h15, hdf, hkept, hS, hB, hs0,
    hal, hin, hH, hrep, hgeo, hext, hφ, hext_pk⟩
  · rw [hrsp, ← hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  · rw [hrsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 4000000 in
theorem r_entry_pfK {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T a R ra t).Region ((ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, ⟨hdr, hin, hH⟩, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hRacc, harea⟩ := id hacc
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hK' : (lo32 hdr 0).toNat = kk T a := hK
  have hk32 : kk T a < 2 ^ 32 := by have := (lo32 hdr 0).isLt; lia
  have hkv : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) = BitVec.ofNat 64 (kk T a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ushiftRight_zero, u32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    exact hK'
  have hFx : (BitVec.ofNat 64 (kk T a) <<< 2 + 15#64) >>> 4 <<< 4 + 40#64 = BitVec.ofNat 64 (frF (kk T a)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    unfold frF; lia
  refine wpS_conseq (M' := SepProp.Satisfies ((s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗ ROCells a.a.R ∗
    (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ KCells T.V a.S a.B a.x ∗
    ((s.regs.r14.toBitVec + 56#64) ↦₆₄ a.lim) ∗ FuelCell a.S a.φ ∗ TowerCell a.S false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) (fun m hm => ?_) ?_
  · rw [hdi]
    refine take_sat hin ?_
    simp only [isRecC, isRecSig, ibC, MachineData.noMem] at hm
    rw [← hsp] at hm
    simp only [KnotWords, LimitCell] at hm
    rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14]] at hm
    xsep hm
  rw [← hdi] at hrh
  have hhl8 : 8 < hdr.length := by rw [hhl]; decide
  have hneed' : a.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32) hneed'
  have hS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  rw [frame4 hneed']
  xstep 13
  rw [hkv, hFx]
  by_cases hfit : a.lim.toNat + 32 + frF (kk T a) ≤ s.regs.rsp.toBitVec.toNat
  · have hfb : (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (frF (kk T a))).toNat + 32 + 4 * capN (kk T a) =
        (s.regs.rsp.toBitVec - 32#64).toNat := by
      have := frF_eq (kk T a)
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      lia
    have hlo : a.lo.toNat ≤ (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (frF (kk T a))).toNat := by
      have := frF_eq (kk T a)
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      unfold cStackSlack at hlim
      lia
    have hfw : WrOK (s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 (frF (kk T a))) (32 + frF (kk T a)) := by
      refine harea.2.2.within ?_
      have := frF_eq (kk T a)
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      unfold cStackSlack at hlim
      lia
    rw [frame_bodyK hfb hlo]
    simp only [sepConj_assoc]
    xrun hk
    · xend
      refine isRecK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_anyK hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    · xend
      refine isRecK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_anyK hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    ·
      rename_i hz
      have hz' : BitVec.ofNat 64 (kk T a) = 0#64 := by assumption
      have hk0 : kk T a = 0 := by
        have := congrArg BitVec.toNat hz'
        simp only [BitVec.toNat_ofNat] at this
        lia
      xcut (.mem ⟨hdr, a.σ, a.x, a.φ⟩ 0)
      · unfold MemR
        refine ⟨com_entryK T a t s _ _ rfl rfl hsp hfit hk32 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
          (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15) ⟨s, hsp, hargs, hacc⟩
          (by rw [← hsp]; exact hal) hin hH hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
          (Nat.le_refl _) (fun _ _ _ => rfl), Nat.zero_le _, ?_, rfl⟩
        show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
        simp
      · rw [buf_zeroK T a _ hk0, Nat.sub_zero]
        delta Fr Top
        dsimp only
        have e32 : s.regs.rsp.toBitVec - 32#64 + 32#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e24 : s.regs.rsp.toBitVec - 32#64 + 24#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 32#64 + 16#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 32#64 + 8#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e32, e24, e16, e8, ← ro_eqK hin, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [KnotWords, LimitCell, ConLecheX86.Prove.F11.G2.shCtors]
        rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14]]
        rw [hdi] at hm
        xsep hm
      · lia
    · rename_i hnz
      have hnz' : (BitVec.ofNat 64 (kk T a) == 0#64) = false := by assumption
      have hkpos : 0 < kk T a := by
        rcases Nat.eq_zero_or_pos (kk T a) with h | h
        · rw [h] at hnz'; exact absurd hnz' (by decide)
        · exact h
      xcut (.fill ⟨hdr, a.σ, a.x, a.φ⟩ 0)
      · unfold FillR
        refine ⟨com_entryK T a t s _ _ rfl rfl hsp hfit hk32 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
          (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15) ⟨s, hsp, hargs, hacc⟩
          (by rw [← hsp]; exact hal) hin hH hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
          (Nat.le_refl _) (fun _ _ _ => rfl), rfl, rfl, rfl, hkpos, rfl, ?_, ?_, ?_⟩
        · show (BitVec.ofNat 64 (kk T a)).toNat = _
          rw [BitVec.toNat_ofNat]; lia
        · show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
          simp
        · show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
          simp
      · refine Satisfies.mono (fr_mono_bufK T (fillbuf0K T a _ hk32)) ?_
        delta Fr Top
        dsimp only
        have e32 : s.regs.rsp.toBitVec - 32#64 + 32#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e24 : s.regs.rsp.toBitVec - 32#64 + 24#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 32#64 + 16#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 32#64 + 8#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e32, e24, e16, e8, ← ro_eqK hin, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [KnotWords, LimitCell, ConLecheX86.Prove.F11.G2.shCtors]
        rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14]]
        rw [hdi] at hm
        xsep hm
      · lia
  · xrun hk
    · xend
      refine isRecK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_anyK hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    · xend
      refine isRecK_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_anyK hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    ·
      exfalso
      rename_i h1 h2
      have hF64 : frF (kk T a) < 2 ^ 64 := by unfold frF; lia
      have h1' : ¬ (s.regs.rsp.toBitVec - 32#64).toNat < a.lim.toNat := by simpa [BitVec.ult] using h1
      have h2' : ¬ (s.regs.rsp.toBitVec - 32#64 - a.lim).toNat < (BitVec.ofNat 64 (frF (kk T a))).toNat := by
        simpa [BitVec.ult] using h2
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1' h2'
      have := s.regs.rsp.toBitVec.isLt
      have := a.lim.isLt
      lia

omit [XHost] in
/-- The fill buffer's existential, out of the loop head's memory. -/
private theorem fr_fillbuf_satK {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
    {c8 c16 : SepProp} {b : BitVec 64} {j : Nat} {m : Mem 64}
    (hm : m ⊨ Fr T a R ra t s g c8 c16 (FillBuf T a b j)) :
    ∃ vs : List (BitVec 32), (vs.length = capN (kk T a) ∧ vs.take j = u32s (a.a.p.memberNames.take j)) ∧
      m ⊨ Fr T a R ra t s g c8 c16 (X86WP.Heap.pointsToWords32 (b + 32#64) vs) := by
  unfold Fr FillBuf at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc, sepConj_pure_left_comm] at hm
  obtain ⟨h, ⟨vs, hv⟩, hk⟩ := hm
  dsimp only at hv
  rw [pure_sepConj] at hv
  obtain ⟨hφ, hW⟩ := hv
  exact ⟨vs, hφ, h, hW, hk⟩

omit [XHost] in
private theorem fillbuf_introK (a : IArgs T ShA) (b : BitVec 64) (j : Nat) (vs : List (BitVec 32))
    (hl : vs.length = capN (kk T a)) (ht : vs.take j = u32s (a.a.p.memberNames.take j)) :
    X86WP.Heap.pointsToWords32 (b + 32#64) vs ⊢ FillBuf T a b j := by
  refine Entails.sepExists_right vs ?_
  rw [pure_sepConj]
  exact fun _ hh => ⟨⟨hl, ht⟩, hh⟩

omit [XHost] in
private theorem buf_introK (a : IArgs T ShA) (b : BitVec 64) (vs : List (BitVec 32))
    (hl : vs.length = capN (kk T a)) (ht : vs.take (kk T a) = u32s a.a.p.memberNames) :
    X86WP.Heap.pointsToWords32 (b + 32#64) vs ⊢ Buf T a b := by
  have hkc := k_le_cap (kk T a)
  rw [← List.take_append_drop (kk T a) vs, X86WP.Heap.WordList.words32_append, ht]
  unfold Buf
  have hlt : (u32s a.a.p.memberNames).length = kk T a := by
    simp [u32s, BlockShape.memberNames]
  have hd : (vs.drop (kk T a)).length = capN (kk T a) - kk T a := by rw [List.length_drop, hl]
  have ha : b + 32#64 + BitVec.ofNat 64 (4 * (u32s a.a.p.memberNames).length) =
      b + BitVec.ofNat 64 (32 + 4 * kk T a) := by
    rw [hlt, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [ha]
  refine sepConj_mono_right ?_
  have := words32_memRegion (b + BitVec.ofNat 64 (32 + 4 * kk T a)) (vs.drop (kk T a))
    (by rw [hd]; unfold capN; lia)
  rwa [hd] at this

omit [XHost] in
/-- The name of member `j`, read from its MS entry. -/
private theorem name_u32K (e : List (BitVec 64)) (n : Nat) (h : (lo32 e 0).toNat = n) : lo32 e 0 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (lo32 e 0).isLt]

set_option maxHeartbeats 4000000 in
theorem r_fill_pfK {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (j : Nat) :
    (cuts T a R ra t).Region ((ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a R ra t) (.fill g j) := by
  xenter hk
  obtain ⟨hcom, hσ, hxg, hφg, hj, hax, hdx, hsi, h12⟩ := hpre
  obtain ⟨hbp1, hbp2, hspt, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0sp, hargs, hacc⟩, hal, hin, hH, hrep,
    hgeo, hext, hφ, hext_pk⟩ := id hcom
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  obtain ⟨e, hinE, he5, hname, -⟩ := hMs j hj
  obtain ⟨-, -, -, -, -, hlim, -, -⟩ := id hargs
  obtain ⟨-, -, hRacc, harea⟩ := id hacc
  have hrdE : RdOK s.regs.rsi.toBitVec (8 * e.length) := by rw [hsi]; exact ro_acc hRacc hinE
  rw [he5] at hrdE
  have hk32 : kk T a < 2 ^ 32 := by have := (lo32 g.hdr 0).isLt; have : (lo32 g.hdr 0).toNat = kk T a := hK; lia
  have hcap := k_le_cap (kk T a)
  have hfF := frF_eq (kk T a)
  have hfw : WrOK s.regs.rsp.toBitVec (32 + frF (kk T a)) := by
    refine harea.2.2.within ?_
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    rw [hs0sp] at *
    unfold cStackSlack at hlim
    simp only [BitVec.toNat_sub]
    lia
  refine wpS_conseq (M' := fun m => ∃ vs : {vs : List (BitVec 32) // vs.length = capN (kk T a) ∧
      vs.take j = u32s (a.a.p.memberNames.take j)},
      SepProp.Satisfies (Fr T a R ra t s g ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a))
        (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
        (X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec + 32#64) vs.1)) m) (fun m hm => ?_) ?_
  · obtain ⟨vs, hv, hm'⟩ := fr_fillbuf_satK T hm
    exact ⟨⟨vs, hv⟩, hm'⟩
  refine wpS_exists fun ⟨vs, hvl, hvt⟩ => ?_
  dsimp only
  refine wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsi.toBitVec ↦₆₄ᵣ* e) ∗ ROCells a.a.R ∗
    Top ra t s.regs.rbp.toBitVec ∗ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (kk T a)) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (kk T a)) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ConLecheX86.Prove.F11.G2.shCtors g.hdr) ∗
    X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec + 32#64) vs ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)) (fun m hm => ?_) ?_
  · rw [hsi]
    refine take_sat hinE ?_
    unfold Fr at hm
    xsep hm
  have hjc : j < vs.length := by rw [hvl]; lia
  have hinE' : InRO a.a.R s.regs.rsi.toBitVec e := by rw [hsi]; exact hinE
  have hjn : j < a.a.p.memberNames.length := by simp only [BlockShape.memberNames, List.length_map]; exact hj
  have hv : BitVec.setWidth 32 (e.getD 0 0#64 >>> 0) = BitVec.ofNat 32 a.a.p.memberNames[j] := by
    rw [BitVec.ushiftRight_zero]
    exact name_u32K e _ (by rw [hname]; simp [BlockShape.memberNames])
  have hl' : (vs.set j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).length = capN (kk T a) := by
    rw [List.length_set, hvl]
  have ht' : (vs.set j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).take (j + 1) =
      u32s (a.a.p.memberNames.take (j + 1)) := by
    rw [take_set_succK vs j _ hjc, hvt, List.take_add_one, List.getElem?_eq_getElem hjn, hv]
    simp only [u32s, List.map_append]
    rfl
  have hix : (s.regs.rsp.toBitVec + s.regs.rax.toBitVec * 4#64 + 32#64 - (s.regs.rsp.toBitVec + 32#64)).toNat / 4
      = j := by
    have e1 : s.regs.rsp.toBitVec + s.regs.rax.toBitVec * 4#64 + 32#64 - (s.regs.rsp.toBitVec + 32#64) =
        s.regs.rax.toBitVec * 4#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  have hax1 : (s.regs.rax.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hax]; lia
  xrun hk
  ·
    rename_i hne
    have hne' : s.regs.rax.toBitVec + 1#64 ≠ s.regs.rdx.toBitVec := by simpa using hne
    have hj1 : j + 1 < kk T a := by
      rcases Nat.lt_or_ge (j + 1) (kk T a) with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hax1, hdx]; lia)) hne'
    xcut (.fill g (j + 1))
    · unfold FillR
      refine ⟨hcom, hσ, hxg, hφg, hj1, hax1, hdx, ?_, h12⟩
      show s.regs.rsi.toBitVec + 40#64 = MsAddr g.hdr (j + 1)
      rw [hsi]
      unfold MsAddr
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    · refine Satisfies.mono (fr_mono_bufK T (fillbuf_introK T a _ (j + 1) _ hl' ht')) ?_
      unfold Fr
      dsimp only
      rw [← ro_eqK hinE']
      rw [hix] at hm
      xsep hm
    · lia
  ·
    rename_i heq
    have hjk : j + 1 = kk T a := by rw [← hax1, heq, hdx]
    have htk : (vs.set j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).take (kk T a) = u32s a.a.p.memberNames := by
      rw [← hjk, ht', List.take_of_length_le
        (by simp only [BlockShape.memberNames, List.length_map]; exact Nat.le_of_eq hjk.symm)]
    xcut (.mem g 0)
    · unfold MemR
      refine ⟨hcom, Nat.zero_le _, ?_, ?_⟩
      · show s.regs.r12.toBitVec = MsAddr g.hdr 0
        exact h12
      · rw [hσ]; rfl
    · rw [Nat.sub_zero]
      refine Satisfies.mono (fr_mono_bufK T (buf_introK T a _ _ hl' htk)) ?_
      unfold Fr
      dsimp only
      rw [← ro_eqK hinE']
      rw [hix] at hm
      xsep hm
    · lia

end R0

/-! ## R1: the member loop -/

section RegionsK1

variable [XHost] (T : TierI)

theorem r_mem_pfK {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (i : Nat) :
    (cuts T a R ra t).Region ((ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a R ra t) (.mem g i) := by
  xenter hk
  obtain ⟨⟨hbp, hbp2, hfr, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
    hgeo, hext, hφ, hext_pk⟩, hik, hr12, hmodel⟩ := hpre
  obtain ⟨-, -, -, -, -, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka, -, hRacc, harea⟩ := id hacc
  rw [hs0] at harea
  have hlim' : a.lo.toNat + 331776 ≤ a.lim.toNat := hlim
  have hfr8 := frF_mod (kk T a)
  have hfe := frF_eq (kk T a)
  have htlt := t.regs.rsp.toBitVec.isLt
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32 + frF (kk T a)) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hts] at hsr hsw
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + frF (kk T a) := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hbp2, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrbp : RdOK s.regs.rbp.toBitVec 40 := by
    have := hsr.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrbpw : WrOK s.regs.rbp.toBitVec 40 := by
    have := hsw.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrsp : RdOK s.regs.rsp.toBitVec 32 := hsr.within (by simp; lia)
  have hwsp : WrOK s.regs.rsp.toBitVec 32 := hsw.within (by simp; lia)
  clear hsr hsw
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  have hk32 : kk T a < 2 ^ 32 := by
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; lia
  delta Fr Top
  have hk' := r_mem_code hk
  xrun hk'
  case ht.h.h.h.h.h.h.h =>
    rename_i hz _
    have hiK : i = kk T a := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by lia)] at this
      lia
    xend
    have hres : @blockIsRec RState T.I a.a.p a.σ = .ok (false, g.σ) := by
      rw [hmodel]; exact restM_end T.I _ _ (by rw [hiK]; exact Nat.le_refl _) g.σ
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T false g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hres, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ hgeo.2.2.1 ?_
    · show s.regs.rbp.toBitVec + 40#64 = t.regs.rsp.toBitVec + 8#64
      rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ ⌜a.rt = a.rt⌝ ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [pure_sepConj_of_true rfl, r_mem_area (lo := a.lo) (sp := s.regs.rsp.toBitVec)
        (bp := s.regs.rbp.toBitVec) (n := kk T a) hbp hfr (by lia)]
      rw [show t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 32#64 by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_left (r_mem_bufR T a _ (by lia)))))))) hm
      xsep hm'
  case h.hf =>
    rename_i hnz
    have hpos : i < kk T a := by
      have h0 := beq_eq_false_iff_ne.1 hnz
      rcases Nat.lt_or_ge i (kk T a) with hc | hc
      · exact hc
      · exact absurd (by rw [show kk T a - i = 0 by lia]) h0
    obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs i hpos
    have heIn' : InRO a.a.R s.regs.r12.toBitVec e := by rw [hr12]; exact heIn
    have hrd : RdOK s.regs.r12.toBitVec (8 * e.length) := ro_acc hRacc heIn'
    have hel4 : 4 < e.length := by rw [hel]; decide
    refine wpS_conseq (fun m hm => r_mem_take T heIn' hm) ?_
    delta Fr Top
    xrun hk'
    have hrbx : ConLecheX86.Prove.F11.G2.shCtors g.hdr + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64 =
        CsAddr g.hdr e 0 := by
      rw [BitVec.ushiftRight_zero]; unfold CsAddr; apply BitVec.eq_of_toNat_eq
      have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, u32_toNat, lo32, ConLecheX86.Prove.F11.G2.shCtors]
      lia
    have hnC : nC T a i = (hi32 e 2).toNat := by
      unfold nC; rw [getD_of_lt hpos]; exact hnct.symm
    have hc16 : BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)) = BitVec.ofNat 64 (nC T a i - 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [u32_toNat, BitVec.toNat_ofNat, Nat.sub_zero, hnC,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    xcut (.ctor g i 0 e)
    · refine ⟨⟨hbp, hbp2, hfr, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hpos, hr12, ⟨heIn, hel, hnC.symm, ?_⟩, Nat.zero_le _, hrbx, ?_⟩
      · show ∀ j (hj : j < (a.a.p.members.getD i default).ctors.length),
          CsIn a.a.R a.a.b (CsAddr g.hdr e j) ((a.a.p.members.getD i default).ctors[j])
        rw [getD_of_lt hpos]; exact hcs
      · rw [hmodel, restM_step T.I a.a.p i hpos]
    · rw [hc16] at hm
      refine r_mem_give T heIn' ?_
      delta Fr Top
      dsimp only
      xnormt
      xsep hm
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - 0) * 2 ^ 34 + (2 ^ 34 - 1) < (kk T a - i) * 2 ^ 70
      have := (hi32 e 2).isLt
      have h1 : kk T a - i = (kk T a - i - 1) + 1 := by lia
      rw [h1, Nat.add_mul, hnC]
      lia

end RegionsK1

/-! ## R2: the constructor loop -/

section RegionsK2

variable [XHost] (T : TierI)

theorem r_ctor_pfK {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (i j : Nat) (e : List (BitVec 64)) :
    (cuts T a R ra t).Region ((ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a R ra t) (.ctor g i j e) := by
  xenter hk
  obtain ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep, hgeo,
    hext, hφ, hext_pk⟩, hik, hr12, ⟨heIn, hel, hnc, hcs⟩, hj, hrbx, hrest⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hlive⟩, -, -, hlo, -, -⟩ := id hargs
  obtain ⟨-, -, hRacc, harea⟩ := id hacc
  have hRacc' : ROAcc a.a.R := hRacc
  rw [hs0] at harea
  have hloS : a.lo.toNat + (32 + frF (kk T a)) ≤ t.regs.rsp.toBitVec.toNat := by
    have : a.lo.toNat ≤ a.lim.toNat := by lia
    lia
  obtain ⟨hsr, hsw⟩ := harea.guard hloS
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    lia
  rw [hts] at hsr hsw
  have hn32 := (hi32 e 2).isLt
  have hnc32 : nC T a i < 2 ^ 32 := by rw [← hnc]; exact hn32
  have hk32 : kk T a < 2 ^ 32 := by
    obtain ⟨-, hK, -⟩ := hH
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; lia
  delta Fr
  xrun hk
  case ht.h.h.h.h =>
    rename_i hz
    have hz' : BitVec.ofNat 64 (nC T a i - j) = 0#64 := by assumption
    have hjn : nC T a i ≤ j := by
      have h := congrArg BitVec.toNat hz'
      simp only [BitVec.toNat_ofNat] at h
      lia
    have hc8 : BitVec.ofNat 64 (kk T a - i) - 1#64 = BitVec.ofNat 64 (kk T a - (i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    xcut (.mem g (i + 1))
    · refine ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, by lia, ?_, ?_⟩
      · show s.regs.r12.toBitVec + 40#64 = MsAddr g.hdr (i + 1)
        rw [hr12]; unfold MsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · rw [hrest, restC_end T.I a.a.p i j hjn]
    · rw [hc8] at hm
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
      delta Fr
      xnormt
      xsep hm'
    · show (kk T a - (i + 1)) * 2 ^ 70 < (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + (2 ^ 34 - 1)
      lia
  case h.hf =>
    rename_i hnz
    have hne : (BitVec.ofNat 64 (nC T a i - j) == 0#64) = false := by assumption
    have hjn : j < nC T a i := by
      have h0 := beq_eq_false_iff_ne.1 hne
      have : nC T a i - j ≠ 0 := by
        intro h; apply h0; rw [h]
      lia
    obtain ⟨cw, hcwIn, hcwl, -, htype, -, -⟩ := hcs j hjn
    have hcwIn' : InRO a.a.R s.regs.rbx.toBitVec cw := by rw [hrbx]; exact hcwIn
    have hrd : RdOK s.regs.rbx.toBitVec (8 * cw.length) := ro_acc hRacc' hcwIn'
    have hcw0 : 0 < cw.length := by rw [hcwl]; decide
    refine wpS_conseq (fun m hm => r_ctor_take hcwIn' hm) ?_
    xrun hk
    have hjl : j < (a.a.p.members.getD i default).ctors.length := hjn
    have hty32 := (hi32 cw 0).isLt
    have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
        ((a.a.p.members.getD i default).ctors[j]'hjl).1.type := by
      rw [u32_toNat]; exact htype
    have hlivec : LiveE g.σ.store ((a.a.p.members.getD i default).ctors[j]'hjl).1.type := by
      have hms : a.a.p.members.getD i default ∈ a.a.p.members := by
        rw [getD_of_lt hik]; exact List.getElem_mem hik
      exact LiveE.ext hext ((hlive.1 _ hms).2.2 _ (List.getElem_mem hjl)).1.2
    xcut (.pi g i j coreWalkFuel ((a.a.p.members.getD i default).ctors[j]'hjl).1.type e)
    · refine ⟨⟨hbp1, hbp2, hsp, hlim, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hik, hr12, ⟨heIn, hel, hnc, hcs⟩, hjn, hrbx, hr13, hlivec, ?_, ?_⟩
      · rw [← htype]; unfold coreWalkFuel; lia
      · rw [hrest, restC_step T.I a.a.p i j hjl]
    · have hm' := r_ctor_give hcwIn' hm
      delta Fr
      xnormt
      xsep hm'
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + ((a.a.p.members.getD i default).ctors[j]'hjl).1.type <
        (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + (2 ^ 34 - 1)
      lia

end RegionsK2

/-! ## R3: the telescope loop -/

section RegionsK3

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_pi_pfK {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (i j f n : Nat)
    (e : List (BitVec 64)) :
    (cuts T a R ra t).Region ((ConLecheX86.F2.Prove.F11.G2.isRecKC T).Outcome 0 a R ra t) (.pi g i j f n e) := by
  xenter hk
  obtain ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
    hgeo, hext, hφ, hext_pk⟩, hik, hr12, hMs, hj, hrbx, hr13, hlive, hnf, hdone⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka0, -, hRacc, harea⟩ := id hacc
  rw [hs0] at harea
  have hlim' : a.lo.toNat + 331776 ≤ a.lim.toNat := hlim
  have hfr8 := frF_mod (kk T a)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32 + frF (kk T a)) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hts] at hsr hsw
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + frF (kk T a) := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hbp2, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrbp : RdOK s.regs.rbp.toBitVec 40 := by
    have := hsr.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrbpw : WrOK s.regs.rbp.toBitVec 40 := by
    have := hsw.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrsp : RdOK s.regs.rsp.toBitVec 32 := hsr.within (by simp; lia)
  have hwsp : WrOK s.regs.rsp.toBitVec 32 := hsw.within (by simp; lia)
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by lia⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have hok := hrep.1
  have hka := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka0 hgeo
  obtain ⟨hn3, hlen⟩ := r_pi_span hok hv
  obtain ⟨htag, hfld⟩ := r_pi_viewE_hdr hok.arena hv
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15, hB]; exact hka.1.2.1
  have ha0 : a.B + BitVec.ofNat 64 (4 * n) = s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [h15, hB]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]; lia
  delta Fr Top Buf
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [r_pi_split a.B _ g.x.img.us n (by lia) ha0]
  have hk' := r_pi_code hk
  xrun hk'
  ·
    rename_i heq7
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := (r_pi_tag7 htag).1 heq7
    obtain ⟨ty, b, rfl⟩ := r_pi_pi_of_tag h7
    obtain ⟨hw1, hw2⟩ : g.x.img.us.getD (n + 1) 0 = BitVec.ofNat 32 ty ∧
        g.x.img.us.getD (n + 2) 0 = BitVec.ofNat 32 b := hfld
    obtain ⟨hlty, hlb, hty3, hb3⟩ := r_pi_echild hok.wf2 hv
    have hty32 : @LT.lt Nat _ ty (2 ^ 32) := by lia
    have hb32 : @LT.lt Nat _ b (2 ^ 32) := by lia
    have hdx : (BitVec.setWidth 64 (g.x.img.us.getD (n + 1) 0#32)).toNat = ty := by
      rw [show (0#32 : BitVec 32) = 0 from rfl, hw1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (n + 2) 0#32)).toNat = b := by
      rw [show (0#32 : BitVec 32) = 0 from rfl, hw2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    obtain ⟨hhl, hK, -, -, -, -, hMsAll⟩ := id hH
    have hk32 : kk T a < 2 ^ 32 := by
      have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; lia
    have hnl : a.a.p.memberNames.length = kk T a := by simp [BlockShape.memberNames, kk]
    have hn32 : ∀ h ∈ a.a.p.memberNames, h < 2 ^ 32 := by
      intro h hh
      simp only [BlockShape.memberNames, List.mem_map] at hh
      obtain ⟨ms, hms, rfl⟩ := hh
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hms
      obtain ⟨e', -, -, hname, -⟩ := hMsAll i' hi'
      rw [← hname]; exact (lo32 e' 0).isLt
    have hfe := frF_eq (kk T a)
    have hkc := k_le_cap (kk T a)
    have hxacc : RdOK (s.regs.rsp.toBitVec + 32#64) (4 * a.a.p.memberNames.length) :=
      hsr.sub 32 _ (by rw [hnl]; lia)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 32 + frF (kk T a) + 8) (by unfold cStackSlack at hnd; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a) + 8) = s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq
        have := t.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
    xcallK hma with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨s.regs.rsp.toBitVec + 32#64, a.a.p.memberNames, ty⟩⟩ : KArgs T.V MaA) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [r_pi_split a.B _ g.x.img.us n (by lia) ha0]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, hdx, hlty, (show a.a.p.memberNames.length < 2 ^ 32 by lia), hn32⟩
      show (BitVec.ofNat 64 (kk T a)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), hnl]
    case hrep => exact hrep
    case hn => exact hφa
    case htop => exact hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hnd; lia
    case hacc => exact hka
    case hxacc => exact hxacc
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 8 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hM1' : @mentionsAnyConst RState T.I a.a.p.memberNames ty g.σ = .ok (v1, σ1) := hM1
      have hgeo' : KGeom T.V a.x x1 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo1
      have hext' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
      have hext'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hφ' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk'
      ·
        rename_i hz
        have hv1 : v1 = false := resB_false hres1 hz
        subst hv1
        xcut (.pi ⟨g.hdr, σ1, x1, φ1⟩ i j f b e)
        · refine ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
            hrep1, hgeo', hext', hφ', hext'_pk⟩, hik, hr12, hMs, hj, hrbx, hdb, LiveE.ext hext1 hlb, by lia, ?_⟩
          rw [hdone]
          exact restP_false T a.a.p i j f n ty b g.σ σ1 hv hM1'
        · delta Fr Top Buf
          dsimp only
          xnormt
          xsep hm
        · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + b <
            (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + n
          lia
      ·
        rename_i hnz
        have hv1 : v1 = true := resB_true hres1 hnz
        subst hv1
        xend
        have hres : @blockIsRec RState T.I a.a.p a.σ = .ok (true, σ1) := by
          rw [hdone]; exact restP_true T a.a.p i j f n ty b g.σ σ1 hv hM1'
        refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T true σ1 x1 φ1 a.rt ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hres, rfl, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo', ConLecheX86.F2.Prove.F7.KAcc.of_geom hka0 hgeo', hext', hφ', hext'_pk, Nat.le_refl _,
            hroom⟩ hgeo'.2.2.1 ?_
        · show s.regs.rbp.toBitVec + 40#64 = t.regs.rsp.toBitVec + 8#64
          rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · have hul : (u32s a.a.p.memberNames).length = kk T a := by rw [List.length_map, hnl]
          have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (words32_memRegion (s.regs.rsp.toBitVec + 32#64) (u32s a.a.p.memberNames) (by rw [hul]; lia)))))
            hm
          rw [hul] at hm2
          have htr : s.regs.rbp.toBitVec.toNat + 32 = t.regs.rsp.toBitVec.toNat := by lia
          have hsb : s.regs.rsp.toBitVec.toNat + 32 + 4 * capN (kk T a) = s.regs.rbp.toBitVec.toNat := by lia
          have hlo0 : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hnd; lia
          have htr' : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 32#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [r_pi_frame (k := kk T a) (c := capN (kk T a)) (by lia) hbp hsb hlo0 htr, htr']
          simp only [isRecSig, pure_sepConj_of_true]
          xsep hm2
  ·
    rename_i hne7
    have htag' : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7 := by
      intro h7
      exact beq_eq_false_iff_ne.1 hne7 ((r_pi_tag7 htag).2 h7)
    have hnpi : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl; exact htag' rfl
    have hmod := restP_other T a.a.p i j f n v g.σ hv hnpi
    xcut (.ctor g i (j + 1) e)
    · refine ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hik, hr12, hMs, by lia, ?_, ?_⟩
      · show s.regs.rbx.toBitVec + 24#64 = CsAddr g.hdr e (j + 1)
        rw [hrbx]; unfold CsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · rw [hdone, hmod]
    · have hc : BitVec.ofNat 64 (nC T a i - j) - 1#64 = BitVec.ofNat 64 (nC T a i - (j + 1)) := by
        have : nC T a i - j < 2 ^ 64 := by
          have := (hi32 e 2).isLt; have := hMs.2.2.1; lia
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        lia
      rw [hc, ← r_pi_split a.B _ g.x.img.us n (by lia) ha0] at hm
      delta Fr Top Buf
      dsimp only
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xnormt
      xsep hm
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - (j + 1)) * 2 ^ 34 + (2 ^ 34 - 1) <
        (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + n
      lia

end RegionsK3

/-! ## The join -/

section JoinK

variable [XHost] (T : TierI)

theorem isRec_meets_codeK {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (ConLecheX86.F2.Prove.F11.G2.isRecKC T).Meets 0 (Kraken.Labels.label! "ib_is_rec") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun
      | .entry => r_entry_pfK T hk x R ra t
      | .fill g j => r_fill_pfK T hk x R ra t g j
      | .mem g i => r_mem_pfK T hk x R ra t g i
      | .ctor g i j e => r_ctor_pfK T hk x R ra t g i j e
      | .pi g i j f n e => r_pi_pfK T hk nd hnd hma x R ra t g i j f n e)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end JoinK

end ConLecheX86.F2.Prove.F11.G2.IsRec
