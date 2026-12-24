import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-- **The frame below the pushes** (`[fb, b)`, `b = fb + 32 + 4 c`): the four words, the buffer, the area below. -/
private theorem frame_body {lo b fb : BitVec 64} {c : Nat} (hfb : fb.toNat + 32 + 4 * c = b.toNat)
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
private theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ((a ↦₆₄ᵣ* rec) ∗ ROCells R) = ROCells R := by
  apply SepProp.ext; funext hh; apply propext; constructor
  · intro hx; rw [sepConj_comm] at hx; exact ro_give h hh hx
  · intro hx; have := ro_take h hh hx; rw [sepConj_comm] at this; exact this

/-- An owned region of `4 n` bytes is some `n` u32 cells. -/
private theorem region_words32 (n : Nat) : ∀ (a : BitVec 64), 4 * n ≤ 2 ^ 64 →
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

private theorem frF_lt (k : Nat) (hk : k < 2 ^ 32) : frF k < 2 ^ 64 := by unfold frF; lia

private theorem take_set_succ {α : Type} (vs : List α) (j : Nat) (v : α) (hj : j < vs.length) :
    (vs.set j v).take (j + 1) = vs.take j ++ [v] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl j), List.getElem?_set_self hj]
  rfl

private theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

section R0

variable [XHost] (T : TierI)

omit [XHost] in
/-- The buffer before the fill: the free slots of the frame. -/
private theorem fillbuf0 (a : IArgs T ShA) (b : BitVec 64) (hk : kk T a < 2 ^ 32) :
    memRegion (b + 32#64) (4 * capN (kk T a)) ⊢ FillBuf T a b 0 := by
  refine SepProp.entails_trans (region_words32 _ _ (by unfold capN; lia)) ?_
  refine Entails.sepExists_elim fun vs => ?_
  refine Entails.sepExists_right vs ?_
  rw [pure_sepConj, pure_sepConj]
  intro hh ⟨hl, hx⟩
  exact ⟨⟨hl, by simp⟩, hx⟩

omit [XHost] in
/-- The buffer of a block without members: the free slots of the frame. -/
private theorem buf_zero (a : IArgs T ShA) (b : BitVec 64) (hk0 : kk T a = 0) :
    Buf T a b = memRegion (b + 32#64) (4 * capN (kk T a)) := by
  have hnm : a.a.p.memberNames = [] := by
    unfold BlockShape.memberNames; rw [List.length_eq_zero_iff.mp hk0]; rfl
  unfold Buf
  rw [hnm, hk0]
  show X86WP.Heap.pointsToWords32 _ [] ∗ _ = _
  rw [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
  rfl

omit [XHost] in
private theorem fr_mono_buf {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
    {c8 c16 A B : SepProp} (h : A ⊢ B) : Fr T a R ra t s g c8 c16 A ⊢ Fr T a R ra t s g c8 c16 B := by
  unfold Fr
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left h)))))

/-- The facts of the loop heads at the entry's exits (the frame `fb = rsp - 32 - frF k` taken). -/
private theorem com_entry (a : IArgs T ShA) (t s s' : MachineData) (g : G T)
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
  have hF := frF_lt _ hk
  have hr := s.regs.rsp.toBitVec.isLt
  refine ⟨by rw [hrbp, hsp], by rw [hrbp, hrsp, BitVec.sub_add_cancel], ?_, ?_, h14, h15, hdf, hkept, hS, hB, hs0,
    hal, hin, hH, hrep, hgeo, hext, hφ, hext_pk⟩
  · rw [hrsp, ← hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  · rw [hrsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 4000000 in
theorem r_entry_pf {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T a R ra t).Region ((isRecC T).Outcome 0 a R ra t) .entry := by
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
    rw [frame_body hfb hlo]
    simp only [sepConj_assoc]
    xrun hk
    · xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_any hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    · xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_any hm (by xent))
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
        refine ⟨com_entry T a t s _ _ rfl rfl hsp hfit hk32 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
          (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15) ⟨s, hsp, hargs, hacc⟩
          (by rw [← hsp]; exact hal) hin hH hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
          (Nat.le_refl _) (fun _ _ _ => rfl), Nat.zero_le _, ?_, rfl⟩
        show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
        simp
      · rw [buf_zero T a _ hk0, Nat.sub_zero]
        delta Fr Top
        dsimp only
        have e32 : s.regs.rsp.toBitVec - 32#64 + 32#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e24 : s.regs.rsp.toBitVec - 32#64 + 24#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 32#64 + 16#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 32#64 + 8#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e32, e24, e16, e8, ← ro_eq hin, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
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
        refine ⟨com_entry T a t s _ _ rfl rfl hsp hfit hk32 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
          (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15) ⟨s, hsp, hargs, hacc⟩
          (by rw [← hsp]; exact hal) hin hH hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
          (Nat.le_refl _) (fun _ _ _ => rfl), rfl, rfl, rfl, hkpos, rfl, ?_, ?_, ?_⟩
        · show (BitVec.ofNat 64 (kk T a)).toNat = _
          rw [BitVec.toNat_ofNat]; lia
        · show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
          simp
        · show hdr.getD 6 0#64 = ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0)
          simp
      · refine Satisfies.mono (fr_mono_buf T (fillbuf0 T a _ hk32)) ?_
        delta Fr Top
        dsimp only
        have e32 : s.regs.rsp.toBitVec - 32#64 + 32#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
        have e24 : s.regs.rsp.toBitVec - 32#64 + 24#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 32#64 + 16#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 32#64 + 8#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e32, e24, e16, e8, ← ro_eq hin, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        simp only [KnotWords, LimitCell, ConLecheX86.Prove.F11.G2.shCtors]
        rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14]]
        rw [hdi] at hm
        xsep hm
      · lia
  · xrun hk
    · xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_any hm (by xent))
      · exact hsaved.2.2.2.2.1
      · exact hsaved.2.2.2.2.2
      · exact hdf
      · exact hkept
    · xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted ?_ ?_ ?_ ?_ (end_any hm (by xent))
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
private theorem fr_fillbuf_sat {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t s : MachineData} {g : G T}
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
private theorem fillbuf_intro (a : IArgs T ShA) (b : BitVec 64) (j : Nat) (vs : List (BitVec 32))
    (hl : vs.length = capN (kk T a)) (ht : vs.take j = u32s (a.a.p.memberNames.take j)) :
    X86WP.Heap.pointsToWords32 (b + 32#64) vs ⊢ FillBuf T a b j := by
  refine Entails.sepExists_right vs ?_
  rw [pure_sepConj]
  exact fun _ hh => ⟨⟨hl, ht⟩, hh⟩

omit [XHost] in
private theorem buf_intro (a : IArgs T ShA) (b : BitVec 64) (vs : List (BitVec 32))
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
private theorem name_u32 (e : List (BitVec 64)) (n : Nat) (h : (lo32 e 0).toNat = n) : lo32 e 0 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (lo32 e 0).isLt]

set_option maxHeartbeats 4000000 in
theorem r_fill_pf {k : Nat} (hk : XInfixAt code k) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (j : Nat) :
    (cuts T a R ra t).Region ((isRecC T).Outcome 0 a R ra t) (.fill g j) := by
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
  · obtain ⟨vs, hv, hm'⟩ := fr_fillbuf_sat T hm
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
    exact name_u32 e _ (by rw [hname]; simp [BlockShape.memberNames])
  have hl' : (vs.set j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).length = capN (kk T a) := by
    rw [List.length_set, hvl]
  have ht' : (vs.set j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).take (j + 1) =
      u32s (a.a.p.memberNames.take (j + 1)) := by
    rw [take_set_succ vs j _ hjc, hvt, List.take_add_one, List.getElem?_eq_getElem hjn, hv]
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
    · refine Satisfies.mono (fr_mono_buf T (fillbuf_intro T a _ (j + 1) _ hl' ht')) ?_
      unfold Fr
      dsimp only
      rw [← ro_eq hinE']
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
      refine Satisfies.mono (fr_mono_buf T (buf_intro T a _ _ hl' htk)) ?_
      unfold Fr
      dsimp only
      rw [← ro_eq hinE']
      rw [hix] at hm
      xsep hm
    · lia

end R0

end ConLecheX86.F2.Prove.F11.G2.IsRec
