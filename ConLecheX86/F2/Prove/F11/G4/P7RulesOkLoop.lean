import ConLecheX86.F2.Prove.F11.G4.P7RulesOkCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.F2.Prove.F11.G4.P7.Code (code)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure wpS_sat_conv callEntry_r14' end_any'
  callEntry_rdi callEntry_rdi')

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOk
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- **The OUT record and the rooms behind it are `rulesOkSig.out` of the answer.** -/
theorem out_pack {nd : Nat} {a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA} {rt' : BitVec 64} {st : MachineData}
    {v : List (CValH × TargetMajor × List Handle)} {ras : List (BitVec 64)}
    (hrax : st.regs.rax.toBitVec = a.rt)
    (hlen : v.length = ras.length) (hn : v.length < 2 ^ 64)
    (hrhl : ∀ e ∈ v, e.2.2.length = e.2.1.ctors.length)
    (hle : a.rt.toNat + (8 + 32 * v.length) ≤ rt'.toNat) (hrd : RdOK a.rt (8 + 32 * v.length)) :
    ((a.rt ↦₆₄ BitVec.ofNat 64 v.length) ∗ ((a.rt + 8#64) ↦₆₄* entsW a.a 0 ras) ∗
        segsP ras (v.map (·.2.2)) (a.rt + BitVec.ofNat 64 (8 + 32 * v.length)) rt')
      ⊢ (ConLecheX86.Prove.F11.G4.P7.rulesOkSig nd).out a.a v st.noMem a.rt rt' := by
  have hok := outOK_of a.a v ras hlen hn
  have hall : ∀ j (hj : j < v.length), (v[j]).2.2.length = (v[j]).2.1.ctors.length :=
    fun j hj => hrhl v[j] (List.getElem_mem hj)
  refine entails_trans (sepConj_mono_right (sepConj_mono_right
    (segsP_rhs (BitVec.ofNat 64 v.length :: entsW a.a 0 ras) v ras 0 _ rt' hlen.symm
      (fun kk hkk => out_rhs a.a v.length ras kk (by omega))))) ?_
  simp only [ConLecheX86.Prove.F11.G4.P7.rulesOkSig]
  refine entails_trans (SepProp.pure_intro (show st.noMem.regs.rax.toBitVec = a.rt from hrax)) ?_
  refine sepConj_mono_right ?_
  refine Entails.sepExists_right (BitVec.ofNat 64 v.length :: entsW a.a 0 ras) ?_
  refine entails_trans (SepProp.pure_intro ⟨hok, hall, hle, hrd⟩) (sepConj_mono_right ?_)
  rw [pointsToWords64_cons]
  xent

theorem frame9s {lo r : BitVec 64} (h : lo.toNat + 72 ≤ (r + 72#64).toNat) :
    memRegion lo ((r + 72#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ (memRegion (r + 56#64) 8 ∗
          (memRegion (r + 64#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))))) := by
  rw [frame9 h]
  have e1 : r + 72#64 - 72#64 = r := by bv_omega
  have e2 : r + 72#64 - 64#64 = r + 8#64 := by bv_omega
  have e3 : r + 72#64 - 56#64 = r + 16#64 := by bv_omega
  have e4 : r + 72#64 - 48#64 = r + 24#64 := by bv_omega
  have e5 : r + 72#64 - 40#64 = r + 32#64 := by bv_omega
  have e6 : r + 72#64 - 32#64 = r + 40#64 := by bv_omega
  have e7 : r + 72#64 - 24#64 = r + 48#64 := by bv_omega
  have e8 : r + 72#64 - 16#64 = r + 56#64 := by bv_omega
  have e9 : r + 72#64 - 8#64 = r + 64#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- **The OUT record and the rooms behind it, state-free** (the `rax` fact of `rulesOkSig.out` left to the
caller), with a frame beside it. -/
theorem out_pack_fr {a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA} {rt' : BitVec 64}
    {v : List (CValH × TargetMajor × List Handle)} {ras : List (BitVec 64)} (F : SepProp) (n : Nat)
    (hnv : n = v.length)
    (hlen : v.length = ras.length) (hn : v.length < 2 ^ 64)
    (hrhl : ∀ e ∈ v, e.2.2.length = e.2.1.ctors.length)
    (hle : a.rt.toNat + (8 + 32 * v.length) ≤ rt'.toNat) (hrd : RdOK a.rt (8 + 32 * v.length)) :
    ((a.rt ↦₆₄ BitVec.ofNat 64 n) ∗ (((a.rt + 8#64) ↦₆₄* entsW a.a 0 ras) ∗
        (segsP ras (v.map (·.2.2)) (a.rt + BitVec.ofNat 64 (8 + 32 * n)) rt' ∗ F)))
      ⊢ (∃∗ ws : List (BitVec 64), ⌜ConLecheX86.Prove.F11.G4.P7.OutOK a.a.q.gw a.a.cvw a.a.q.rd.recCls v ws ∧
          (∀ j (hj : j < v.length), (v[j]).2.2.length = (v[j]).2.1.ctors.length) ∧
          a.rt.toNat + (8 + 32 * v.length) ≤ rt'.toNat ∧ RdOK a.rt (8 + 32 * v.length)⌝ ∗
            (a.rt ↦₆₄* ws) ∗ ConLecheX86.Prove.F11.G4.P7.rhsSegs ws v 0 (a.rt + BitVec.ofNat 64 (8 + 32 * v.length)) rt') ∗ F := by
  subst hnv
  have hok := outOK_of a.a v ras hlen hn
  have hall : ∀ j (hj : j < v.length), (v[j]).2.2.length = (v[j]).2.1.ctors.length :=
    fun j hj => hrhl v[j] (List.getElem_mem hj)
  rw [show ((a.rt ↦₆₄ BitVec.ofNat 64 v.length) ∗ (((a.rt + 8#64) ↦₆₄* entsW a.a 0 ras) ∗
      (segsP ras (v.map (·.2.2)) (a.rt + BitVec.ofNat 64 (8 + 32 * v.length)) rt' ∗ F))) =
      (((a.rt ↦₆₄ BitVec.ofNat 64 v.length) ∗ (((a.rt + 8#64) ↦₆₄* entsW a.a 0 ras) ∗
        segsP ras (v.map (·.2.2)) (a.rt + BitVec.ofNat 64 (8 + 32 * v.length)) rt')) ∗ F) from by
    rw [sepConj_assoc, sepConj_assoc]]
  refine sepConj_mono_left ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right
    (segsP_rhs (BitVec.ofNat 64 v.length :: entsW a.a 0 ras) v ras 0 _ rt' hlen.symm
      (fun kk hkk => out_rhs a.a v.length ras kk (by omega))))) ?_
  refine Entails.sepExists_right (BitVec.ofNat 64 v.length :: entsW a.a 0 ras) ?_
  refine entails_trans (SepProp.pure_intro ⟨hok, hall, hle, hrd⟩) (sepConj_mono_right ?_)
  rw [pointsToWords64_cons]
  xent

/-- A pure fact of a part of the memory, to the context. -/
theorem wpS_pullL {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P X J : SepProp} {φ : Prop} (hP : P ⊢ X ∗ J) (hX : X ⊢ ⌜φ⌝ ∗ X)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h2 := SepProp.Satisfies.mono (entails_trans hP (sepConj_mono_left hX)) hm
  rw [sepConj_assoc] at h2
  obtain ⟨hh, hp, -⟩ := h2
  rw [pure_sepConj] at hp
  exact h hp.1 m hm

/-- **The pure facts of a u32 handle line at word `i`**: the cell is readable and the handle fits in 32 bits. -/
theorem hs_pure (L : BitVec 64) (hs : List Handle) (i : Nat) (hi : i < hs.length) :
    HsRO L hs ⊢ ⌜RdOK (L + BitVec.ofNat 64 (4 * i)) 4 ∧ hs.getD i 0 < 2 ^ 32⌝ ∗ HsRO L hs := by
  unfold HsRO
  refine sepExists_elim (fun vs => pure_elim (fun hvs => ?_))
  obtain ⟨hmap, hrd⟩ := hvs
  have hl : i < vs.length := by rw [← List.length_map (f := BitVec.toNat), hmap]; exact hi
  have hv : (vs.getD i 0#32).toNat = hs.getD i 0 := by
    subst hmap
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  have h1 : RdOK (L + BitVec.ofNat 64 (4 * i)) 4 := RdOK.within hrd (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have h2 : hs.getD i 0 < 2 ^ 32 := by rw [← hv]; exact (vs.getD i 0#32).isLt
  refine entails_trans (SepProp.pure_intro ⟨h1, h2⟩) (sepConj_mono_right ?_)
  exact entails_trans (SepProp.pure_intro ⟨hmap, hrd⟩) (sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs)) vs)

/-- **The cell of a u32 handle line at word `i`, as a copy**, its value the handle itself, at an address
given by an equation (so that the cell carries the register the instruction reads through). -/
theorem hs_cell_at (L A : BitVec 64) (hs : List Handle) (i : Nat) (hi : i < hs.length)
    (h2 : hs.getD i 0 < 2 ^ 32) (hA : A = L + BitVec.ofNat 64 (4 * i)) :
    HsRO L hs ⊢ (A ↦₃₂ᵣ BitVec.ofNat 32 (hs.getD i 0)) ∗ HsRO L hs := by
  subst hA
  refine entails_trans (hs_cell L hs i hi) ?_
  refine sepExists_elim (fun v => pure_elim (fun hv => ?_))
  have hvv : v = BitVec.ofNat 32 (hs.getD i 0) := by
    apply BitVec.eq_of_toNat_eq
    rw [hv.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  rw [hvv]
  exact entails_refl _

/-- **The CVG entry `j`'s three cells** at an address given by an equation. -/
theorem cvg_cells_at {cA A : BitVec 64} {cvw : List (BitVec 64)} {j : Nat} (hj : 2 * j + 2 ≤ cvw.length)
    (hA : A = cA + BitVec.ofNat 64 (16 * j)) :
    (cA ↦₆₄ᵣ* cvw) ⊢ ((A ↦₃₂ᵣ (cvw.getD (2 * j) 0#64).extractLsb' 0 32) ∗
      ((A + 4#64) ↦₃₂ᵣ (cvw.getD (2 * j) 0#64).extractLsb' 32 32) ∗
      ((A + 8#64) ↦₆₄ᵣ cvw.getD (2 * j + 1) 0#64)) ∗ (cA ↦₆₄ᵣ* cvw) := by
  subst hA
  exact cvg_cells hj

theorem out_split (b : BitVec 64) (n : Nat) (h : 32 + 32 * n ≤ 2 ^ 64) :
    memRegion b (32 * (n + 1)) = memRegion b 4 ∗ (memRegion (b + 4#64) 4 ∗
      (memRegion (b + 8#64) 8 ∗ (memRegion (b + 16#64) 8 ∗
        (memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) (32 * n))))) := by
  have a1 : b + BitVec.ofNat 64 4 = b + 4#64 := rfl
  have a2 : b + 4#64 + BitVec.ofNat 64 4 = b + 8#64 := by bv_omega
  have a3 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by bv_omega
  have a4 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by bv_omega
  have a5 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by bv_omega
  rw [show 32 * (n + 1) = 4 + (4 + (8 + (8 + (8 + 32 * n)))) by omega,
    memRegion_split b 4 _ (by omega), a1,
    memRegion_split (b + 4#64) 4 _ (by omega), a2,
    memRegion_split (b + 8#64) 8 _ (by omega), a3,
    memRegion_split (b + 16#64) 8 _ (by omega), a4,
    memRegion_split (b + 24#64) 8 _ (by omega), a5]

theorem sat_left {P Q : SepProp} {m : Mem 64} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨-, ⟨h₁, h₂, -, rfl, hp, -⟩, hk⟩ := h
  refine ⟨h₁, hp, fun a c hc => hk a c ?_⟩
  show (h₁.phys a).or (h₂.phys a) = some c
  rw [hc]; rfl

theorem sat_drop {P Q R : SepProp} {m : Mem 64} (he : Q ⊢ P ∗ R) (h : m ⊨ Q) : m ⊨ P :=
  sat_left (SepProp.Satisfies.mono he h)

theorem satPure {φ : Prop} {P : SepProp} {m : Mem 64} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ m ⊨ P := by
  rw [pure_sepConj]
  exact ⟨fun ⟨h, ⟨hφ, hp⟩, hk⟩ => ⟨hφ, h, hp, hk⟩, fun ⟨hφ, h, hp, hk⟩ => ⟨h, ⟨hφ, hp⟩, hk⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hO : (rulesOfC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rules_of"))
    (a : IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T) :
    (cuts T mode nd a R ra t).Region ((rulesOkC T mode nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  unfold LoopRegs at hpre
  obtain ⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩, ht8, hGf, hn32,
    hfit, hile, hvl, hral, hdone, hgres, hrhl, hrep, hgeo, hka, hext, hφ, hext_pk, hrtle, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi0, hsi0, hdx0, hcx0, hh2, hnR, hC3, hC1, hC4, hcvg, hglive, hctl, hnames, hlps, hcvlive,
    htmlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hpa, hcA, hRa⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 400) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hrl := a.rl.isLt
  have hrtN : (top1 T a).toNat = a.rt.toNat + (8 + 32 * nR T a) := by
    show (a.rt + BitVec.ofNat 64 (8 + 32 * nR T a)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : a.rt.toNat + (8 + 32 * nR T a) ≤ a.rl.toNat := hfit
    show (a.rt.toNat + (8 + 32 * nR T a) % 2 ^ 64) % 2 ^ 64 = a.rt.toNat + (8 + 32 * nR T a)
    omega
  have hsp72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  have hsn : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hsp72] at hsr hsw
  have hn64 : nR T a < 2 ^ 64 := Nat.lt_trans hn32 (by omega)
  have hi64 : g.i < 2 ^ 64 := Nat.lt_of_le_of_lt hile hn64
  simp only [loopMem, frameMem]
  xrun hk
  case ht =>
    have hz' : s.regs.rbx.toBitVec = s.regs.r13.toBitVec := by assumption
    have hiN : g.i = nR T a := by
      have h := congrArg BitVec.toNat hz'
      rw [hbx, h13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
        Nat.mod_eq_of_lt hn64] at h
      exact h
    xend
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T g.v g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨MDone.last (Nat.le_of_eq hiN.symm) hdone, hgres, hrep, hgeo, hka, hext, hφ, hext_pk, (by omega), hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · rw [hiN, Nat.sub_self, Nat.mul_zero, memRegion_zero, emp_sepConj] at hm
      simp only [top1] at hm
      rw [htsp, frame9s (by rw [← htsp]; exact hlo)]
      simp only [ConLecheX86.Prove.F11.G4.P7.rulesOkSig]
      try dsimp only
      rw [pure_of_true (trivial : True), emp_sepConj]
      refine Satisfies.mono ?_ hm
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (out_pack_fr (T := T) (ras := g.ras)
          (memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
          (nR T a) (by rw [hvl, hiN]) (by rw [hvl, hral]) (by omega) hrhl
          (by rw [hvl, hiN]; omega)
          (by rw [hvl, hiN]; exact RdOK.of_wr (fun j hj => hra.2.2.2 j (by omega))))))))) ?_
      xent
  case h.hf =>
    have hne : (s.regs.rbx.toBitVec == s.regs.r13.toBitVec) = false := by assumption
    have hlt : g.i < nR T a := by
      rcases Nat.lt_or_ge g.i (nR T a) with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by
          rw [hbx, h13, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
            Nat.mod_eq_of_lt hn64]; omega)) (beq_eq_false_iff_ne.1 hne)
    have hclsl : g.i < a.a.q.rd.recCls.length := by rw [← hC3]; exact hlt
    have hcvl : g.i < a.a.cvGs.length := hlt
    xrun hk
    refine wpS_pullL (X := HsRO a.a.q.RC a.a.q.rd.recCls) (by xent) (hs_pure _ _ g.i hclsl) (fun hcf => ?_)
    obtain ⟨hrd12, hcl32⟩ := hcf
    rw [← h12] at hrd12
    refine wpS_sat_conv (dup_from (X := HsRO a.a.q.RC a.a.q.rd.recCls) (ROPlain.pointsTo32RO _ _) (by xent)
      (hs_cell_at a.a.q.RC s.regs.r12.toBitVec a.a.q.rd.recCls g.i hclsl hcl32 h12)) ?_
    xrun hk
    have hcl : a.a.q.rd.recCls[g.i] = a.a.q.rd.recCls.getD g.i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclsl, Option.getD_some]
    have hcmem : a.a.q.rd.recCls.getD g.i 0 ∈ a.a.q.rd.recCls := by
      rw [← hcl]; exact List.getElem_mem hclsl
    have hcrange : a.a.q.rd.recCls.getD g.i 0 < a.a.g.cls.length := hC1 _ hcmem
    have hctn : (a.a.g.ctors.getD (a.a.q.rd.recCls.getD g.i 0) []).length < 2 ^ 32 := (hC4 _ hcmem).1
    have hctl' : ∀ y ∈ a.a.g.ctors.getD (a.a.q.rd.recCls.getD g.i 0) [], P2.CctLive g.σ.store y := by
      intro y hy
      rcases Nat.lt_or_ge (a.a.q.rd.recCls.getD g.i 0) a.a.g.ctors.length with h | h
      · refine P2.CctLive.ext hext (hctl _ ?_ y hy)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
        exact List.getElem_mem h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 h] at hy
        simp only [Option.getD_none, List.not_mem_nil] at hy
    have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 80) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
        rw [htsp]; bv_omega] at h
    xcallI hO with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        (⟨a.a.G, a.a.g, a.a.q, a.a.cA, a.a.cvw, a.a.cvGs, a.a.R, a.a.nA, g.i, a.a.cvGs[g.i],
          a.a.q.rd.recCls.getD g.i 0⟩ : ConLecheX86.Prove.F11.G4.P7.RoA)⟩ : IArgs T ConLecheX86.Prove.F11.G4.P7.RoA) (frame := w241F1)
    case hmem => simp only [IAt, ConLecheX86.Prove.F11.G4.P7.rulesOfSig]; xent
    case h14 => rw [h14]; exact hS'
    case h15 => rw [h15]; exact hB'
    case hregs =>
      refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, List.getElem?_eq_getElem hcvl, hcvg, hcrange,
        Nat.le_of_eq hC3, hn32, hctn, P2.GLive.ext hext hglive, hctl',
        fun cvF2 hcv => P2.isSome_decodeN_ext hext (hnames cvF2 hcv),
        fun n hn => P2.isSome_decodeN_ext hext (hlps _ (List.getElem_mem hcvl) n hn)⟩
      · show s.regs.rbx.toBitVec.toNat = g.i
        rw [hbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.q.rd.recCls.getD g.i 0))).toNat = _
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hcl32, Nat.mod_eq_of_lt (Nat.lt_trans hcl32 (by decide))]
      · show s.regs.r13.toBitVec.toNat = _
        rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (nd + 320) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc =>
      refine IbRoomAcc.mono hra ?_ hroom.le2
      exact Nat.le_trans (by rw [hrtN]; exact Nat.le_add_right _ _) hrtle
    case hxacc => exact ⟨hcA, hRa⟩
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 rhs σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      simp only [IAt, ConLecheX86.Prove.F11.G4.P7.rulesOfSig]
      dsimp only at hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      xrun hk
      have hgwl : 2 < a.a.q.gw.length := by rw [hGf.1.len]; decide
      have hms0 : GRO a.a.G a.a.g a.a.q ⊢ ((a.a.G + 16#64) ↦₆₄ᵣ gMS a.a.q.gw) ∗
          ((a.a.G ↦₆₄ᵣ* a.a.q.gw.take 2) ∗ ((a.a.G + 16#64 + 8#64) ↦₆₄ᵣ* a.a.q.gw.drop 3) ∗
            ((gRD a.a.q.gw + 16#64) ↦₆₄ᵣ a.a.q.RC) ∗ GRO a.a.G a.a.g a.a.q) := by
        refine entails_trans (gro_pins rfl) ?_
        rw [words64RO_at a.a.G a.a.q.gw 2 hgwl,
          show a.a.G + BitVec.ofNat 64 (8 * 2) = a.a.G + 16#64 by bv_omega]
        xent
      have hms : GRO a.a.G a.a.g a.a.q ⊢ ((a.a.G + 16#64) ↦₆₄ᵣ gMS a.a.q.gw) ∗ GRO a.a.G a.a.g a.a.q :=
        dup_from (ROPlain.pointsTo64RO _ _) (Entails.of_eq (sepConj_emp _).symm) hms0
      have hrdG : RdOK (a.a.G + 16#64) 8 := RdOK.within hGf.2.1 (by
        rw [X86WP.bv_add_sub_cancel_left]; decide)
      refine wpS_sat_conv (dup_from (X := GRO a.a.G a.a.g a.a.q) (ROPlain.pointsTo64RO _ _) (by xent) hms) ?_
      xrun hk
      have hcvw2 : 2 * g.i + 2 ≤ a.a.cvw.length := by rw [hcvg.1]; omega
      have hi32 : g.i < 2 ^ 32 := Nat.lt_trans hlt hn32
      have hAcv : a.a.cA + s.regs.rbx.toBitVec * 16#64 = a.a.cA + BitVec.ofNat 64 (16 * g.i) := by
        rw [hbx]; bv_omega
      have hrdc1 : RdOK (a.a.cA + s.regs.rbx.toBitVec * 16#64) 4 := by
        rw [hAcv]
        exact RdOK.within hcA (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * g.i < 2 ^ 64)]; omega)
      have hrdc2 : RdOK (a.a.cA + s.regs.rbx.toBitVec * 16#64 + 4#64) 4 := by
        rw [hAcv]
        exact RdOK.within hcA (by
          rw [show a.a.cA + BitVec.ofNat 64 (16 * g.i) + 4#64 = a.a.cA + BitVec.ofNat 64 (16 * g.i + 4) by
            bv_omega, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * g.i + 4 < 2 ^ 64)]; omega)
      have hrdc3 : RdOK (a.a.cA + s.regs.rbx.toBitVec * 16#64 + 8#64) 8 := by
        rw [hAcv]
        exact RdOK.within hcA (by
          rw [show a.a.cA + BitVec.ofNat 64 (16 * g.i) + 8#64 = a.a.cA + BitVec.ofNat 64 (16 * g.i + 8) by
            bv_omega, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * g.i + 8 < 2 ^ 64)]; omega)
      refine wpS_sat_conv (dup_from (X := (a.a.cA ↦₆₄ᵣ* a.a.cvw))
        (ROPlain.sepConj (ROPlain.pointsTo32RO _ _)
          (ROPlain.sepConj (ROPlain.pointsTo32RO _ _) (ROPlain.pointsTo64RO _ _)))
        (by xent) (cvg_cells_at (A := a.a.cA + s.regs.rbx.toBitVec * 16#64) hcvw2 hAcv)) ?_
      xrun hk
      have hwr : ∀ (k n : Nat), 8 + 32 * g.i + k + n ≤ 8 + 32 * nR T a →
          WrOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 k) n := by
        intro k n hkn
        refine WrOK.within hra.2.2.2 ?_
        rw [hbp, show a.rt + BitVec.ofNat 64 (8 + 32 * g.i) + BitVec.ofNat 64 k
            = a.rt + BitVec.ofNat 64 (8 + 32 * g.i + k) by bv_omega,
          X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 8 + 32 * g.i + k < 2 ^ 64)]
        omega
      have hw0 : WrOK s.regs.rbp.toBitVec 4 := by
        have h := hwr 0 4 (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      have hw4 : WrOK (s.regs.rbp.toBitVec + 4#64) 4 := hwr 4 4 (by omega)
      have hw8 : WrOK (s.regs.rbp.toBitVec + 8#64) 8 := hwr 8 8 (by omega)
      have hw16 : WrOK (s.regs.rbp.toBitVec + 16#64) 8 := hwr 16 8 (by omega)
      have hw24 : WrOK (s.regs.rbp.toBitVec + 24#64) 8 := hwr 24 8 (by omega)
      rw [show 32 * (nR T a - g.i) = 32 * ((nR T a - g.i - 1) + 1) by omega,
        out_split (a.rt + BitVec.ofNat 64 (8 + 32 * g.i)) (nR T a - g.i - 1) (by omega), ← hbp]
      xrun hk
      have hc' : a.a.q.rd.recCls[g.i] < a.a.g.cls.length := by rw [hcl]; exact hcrange
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, rt1,
        g.v ++ [(a.a.cvGs[g.i], a.a.g.cls[a.a.q.rd.recCls[g.i]]'hc', rhs)], g.ras ++ [g.rt]⟩)
      ·
        have hcmem' : a.a.q.rd.recCls[g.i] ∈ a.a.q.rd.recCls := List.getElem_mem hclsl
        have hclsq : a.a.g.cls[a.a.q.rd.recCls[g.i]]'hc' ∈ a.a.g.cls[a.a.q.rd.recCls[g.i]]? :=
          List.getElem?_eq_getElem hc'
        have hcvlive1 : G2.CVLiveN σ1.store a.a.cvGs[g.i] :=
          G2.Ctors.CVLiveN.ext (hext.trans hext1) (hcvlive _ (List.getElem_mem hcvl))
        have hres1' : ∀ h ∈ rhs, F7.LiveE σ1.store h := hres1
        have hmodel : @classRulesOkMkF2 RState T.I mode a.fe (pushedOf T a) a.a.g a.a.q.rd.recCls a.a.cvGs
            a.a.cvGs[g.i] a.a.q.rd.recCls[g.i] (a.a.g.ctors.getD a.a.q.rd.recCls[g.i] []) g.σ
            = .ok (rhs, σ1) := by
          rw [hcl]; exact hm1
        have htm1 : Dgen.TmLiveG σ1.store (a.a.g.cls[a.a.q.rd.recCls[g.i]]'hc') :=
          TmLiveG.ext (hext.trans hext1) (htmlive _ hcmem' _ hclsq)
        have hrhsl : rhs.length = (a.a.g.cls[a.a.q.rd.recCls[g.i]]'hc').ctors.length := by
          rw [classRulesOk_length mode a.fe (pushedOf T a) a.a.g a.a.q.rd.recCls a.a.cvGs
            a.a.cvGs[g.i] a.a.q.rd.recCls[g.i] _ g.σ σ1 rhs hmodel]
          exact (hC4 _ hcmem').2 _ hclsq
        refine ⟨htsp, ?_, ?_, ?_, h13, h14, h15, ?_, ?_, hS', hB', ⟨s0, hs0, hargs, hacc⟩, ht8, hGf, hn32,
          hfit, hlt, by simp [hvl], by simp [hral],
          MDone.step hcvl hclsl hc' hdone hmodel, ?_, ?_, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1,
          hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans hrtle hrt1, hroom1⟩
        · show s.regs.rbx.toBitVec + 1#64 = BitVec.ofNat 64 (g.i + 1)
          rw [hbx]; bv_omega
        · show s.regs.rbp.toBitVec + 32#64 = a.rt + BitVec.ofNat 64 (8 + 32 * (g.i + 1))
          rw [hbp]; bv_omega
        · show s.regs.r12.toBitVec + 4#64 = a.a.q.RC + BitVec.ofNat 64 (4 * (g.i + 1))
          rw [h12]; bv_omega
        · first | rfl | exact hdf | assumption
        · first | exact hkept | assumption
        · intro e he
          rcases List.mem_append.1 he with h | h
          · exact genRes_ext hext1 hgres e h
          · rw [List.mem_singleton.1 h]
            exact ⟨hcvlive1, ⟨hcvlive1.1.2, hres1'⟩, htm1⟩
        · intro e he
          rcases List.mem_append.1 he with h | h
          · exact hrhl e h
          · rw [List.mem_singleton.1 h]; exact hrhsl
      ·
        obtain ⟨hrax, -⟩ := satPure.1 (sat_drop (by xent) hm)
        have htm : BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.q.rd.recCls.getD g.i 0)) * 64#64
            = BitVec.ofNat 64 (64 * a.a.q.rd.recCls.getD g.i 0) := by
          have hlt64 : a.a.q.rd.recCls.getD g.i 0 < 2 ^ 64 := Nat.lt_trans hcl32 (by omega)
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcl32, Nat.mod_eq_of_lt hlt64,
            Nat.mod_eq_of_lt (by omega : (64 : Nat) < 2 ^ 64), Nat.mul_comm]
        rw [hrax, htm] at hm
        have hent : entsW a.a 0 (g.ras ++ [g.rt]) = entsW a.a 0 g.ras ++ entW a.a g.i g.rt := by
          rw [entsW_snoc, hral, Nat.zero_add]
        have hvmap : (g.v ++ [(a.a.cvGs[g.i], a.a.g.cls[a.a.q.rd.recCls[g.i]]'hc', rhs)]).map (·.2.2)
            = g.v.map (·.2.2) ++ [rhs] := by simp
        have hsub : nR T a - (g.i + 1) = nR T a - g.i - 1 := by omega
        have hrbp32 : a.rt + BitVec.ofNat 64 (8 + 32 * (g.i + 1)) = s.regs.rbp.toBitVec + 32#64 := by
          rw [hbp]; bv_omega
        have hm1 : m ⊨ (segsP g.ras (g.v.map (·.2.2)) (top1 T a) g.rt ∗
            RoomWith g.rt rt1 g.rt (round8 (4 * rhs.length)) (ConLecheX86.Prove.F11.G4.P7.HsSeg g.rt rhs)) ∗
            (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗
              memRegion (s.regs.rsp.toBitVec + 32#64) 8 ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.rt) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.nA) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.cA) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.G) ∗
              KCells T.V a.S a.B x1 ∗
              KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb rt1 a.rl ∗
              GRO a.a.G a.a.g a.a.q ∗ (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗
              ROCells a.a.R ∗ HsRO a.a.nA (a.a.cvGs.map (·.name)) ∗ HsRO a.a.q.RC a.a.q.rd.recCls ∗
              (a.rt ↦₆₄ BitVec.ofNat 64 (nR T a)) ∗ ((a.rt + 8#64) ↦₆₄* entsW a.a 0 g.ras) ∗
              ((s.regs.rbp.toBitVec ↦₃₂ BitVec.extractLsb' 0 32 (a.a.cvw.getD (2 * g.i) 0#64)) ∗
                ((s.regs.rbp.toBitVec + 4#64) ↦₃₂ BitVec.extractLsb' 32 32 (a.a.cvw.getD (2 * g.i) 0#64))) ∗
              ((s.regs.rbp.toBitVec + 8#64) ↦₆₄ a.a.cvw.getD (2 * g.i + 1) 0#64) ∗
              ((s.regs.rbp.toBitVec + 16#64) ↦₆₄ (gMS a.a.q.gw +
                BitVec.ofNat 64 (64 * a.a.q.rd.recCls.getD g.i 0))) ∗
              ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ g.rt) ∗
              memRegion (s.regs.rbp.toBitVec + 32#64) (32 * (nR T a - g.i - 1)) ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) := sat_drop (by xent) hm
        rw [← ConLecheX86.Prove.F9.Pin.pts64_halves] at hm1
        have hm2 := Satisfies.mono (sepConj_mono_left (segsP_snoc g.rt rhs rt1 g.ras
          (g.v.map (·.2.2)) (top1 T a) g.rt (by rw [hral, List.length_map, hvl]))) hm1
        refine sat_drop (by
          simp only [loopMem, frameMem, xcOf, pushedOf, hent, hvmap, hsub, hrbp32]
          rw [ConLecheX86.WordArrays.pointsToWords64_append, entsW_length,
            show a.rt + 8#64 + BitVec.ofNat 64 (8 * (4 * g.ras.length)) = s.regs.rbp.toBitVec by
              rw [hbp, hral]; bv_omega]
          simp only [entW, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
            show s.regs.rbp.toBitVec + 8#64 + 8#64 = s.regs.rbp.toBitVec + 16#64 from by bv_omega,
            show s.regs.rbp.toBitVec + 16#64 + 8#64 = s.regs.rbp.toBitVec + 24#64 from by bv_omega]
          xent) hm2
      · omega

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOk
