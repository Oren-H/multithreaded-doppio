import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Nest.EnvLps
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsRoot
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)

variable [XHost] (T : TierI)

namespace Regions

set_option maxHeartbeats 4000000 in
theorem r_entry (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) : Stmt.r_entry T EL nd root Fb := by
  unfold Stmt.r_entry
  intro k hk x R ra t
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hroot, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hcs32, hnm32, hus32, hds32, hdsl, hhole, hvus, htyl, hkey, hsum, hsort, hhi63⟩, hrep, hφt, hlim,
    hneed, hroom⟩, ⟨hrb0, hnsr⟩, htie⟩ := id hargs
  obtain ⟨hka, hra, ⟨hnsa, hoa, hlka⟩, harea⟩ := id hacc
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      ((KCells T.V x.S x.B x.x ∗ FuelCell x.S x.φ ∗ TowerCell x.S false ∗ IbRoom x.S x.rb x.rt x.rl ∗
        ((ncsSig nd).xcells x.a ∗ (NsCells x.a.C x.a.ns ∗ memRegion x.a.O (16 * x.a.cs.length))) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [ncsC, ibKWC, ibWC, KnotWords, LimitCell]
    rw [hsp, h14]
    xent
  xstep 3
  ·
    xend
    rw [out_eq]
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  ·
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at h
      lia
    have hslack : cStackSlack = 331776 := rfl
    have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) h104
    rw [Frame.frame104 h104, slots3]
    xrun hk
    xcut (Cut.loop 0 ⟨x.σ, x.x, x.φ, x.rt, [BitVec.ofNat 64 x.a.cs.length, x.a.O, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64], [], x.a.ns⟩)
    · refine ⟨⟨⟨hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdi, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, hlim, hφt, hroot,
        hcs32, hnm32, hus32, hds32, hdsl, hhole, hrb0, hnsa, hoa, hvus, htyl, hkey, hsum, hsort, hhi63, hlka, htie⟩, ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hka, Nat.le_refl _, hroom, hra, hnsr, (fun _ h => by cases h), htie, rfl⟩, rfl, Nat.zero_le _, ?_, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
      · show s.regs.rsp.toBitVec - 104#64 = _; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; exact hneed
      · rw [← hsp]; exact hge
      · rw [← hsp]; exact harea
      · show s.regs.rsi.toBitVec = _; rw [hsi]; simp
      · show s.regs.rsp.toBitVec - 104#64 = _; rw [hsp]
    ·
      have hn : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.a.cs.length := by
        apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; lia
      rw [hsp, h14, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hn, hcx] at hm
      simp only [FrameL, Img, OutsPart, OutsCells, KnotWords, LimitCell, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero, emp_sepConj]
      show m ⊨ _
      rw [hsp]
      refine img_span0 x.rt ?_
      xsep hm
    · simp only [meas, Nat.sub_zero]; lia

omit [XHost] in
/-- The return slot of a call from the frame of 104 bytes, counted from the frame's base or from the stack pointer at
the entry. -/
theorem ret_slot {r t : BitVec 64} (h : r = t - 104#64) : r - 8#64 = t - BitVec.ofNat 64 112 := by
  subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem satPureL {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

omit [XHost] in
theorem viewLsExt {st st' : Store} (hx : st.Ext st') {h : Nat} {vs : List Handle} (hv : st.viewLs? h = some vs) :
    st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

omit [XHost] in
theorem frame11x (F : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 11) :
    (F ↦₆₄* fw) = ((F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗ ((F + 16#64) ↦₆₄ fw.getD 2 0#64) ∗
      ((F + 24#64) ↦₆₄ fw.getD 3 0#64) ∗ ((F + 32#64) ↦₆₄ fw.getD 4 0#64) ∗ ((F + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
      ((F + 48#64) ↦₆₄ fw.getD 6 0#64) ∗ ((F + 56#64) ↦₆₄ fw.getD 7 0#64) ∗ ((F + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
      ((F + 72#64) ↦₆₄ fw.getD 9 0#64) ∗ ((F + 80#64) ↦₆₄ fw.getD 10 0#64)) := by
  rcases fw with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | ⟨f8, _ | ⟨f9,
    _ | ⟨f10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h <;> lia))
  simp [BitVec.add_assoc]

omit [XHost] in
theorem entVia {X A A' Y Z : SepProp} (h : A ⊢ A') (h1 : X ⊢ A ∗ Y) (h2 : A' ∗ Y ⊢ Z) : X ⊢ Z :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h) h2)

/-! ## The level-parameter names as `ib_name_nodup` takes them -/

omit [XHost] in
theorem vs_ofNat_toNat : ∀ vs : List (BitVec 32), (vs.map BitVec.toNat).map (BitVec.ofNat 32) = vs
  | [] => rfl
  | v :: vs => by
    rw [List.map_cons, List.map_cons, vs_ofNat_toNat vs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

omit [XHost] in
theorem map_ofNat32 : ∀ {ks : List Nat}, (∀ k ∈ ks, k < 2 ^ 32) → (ks.map (BitVec.ofNat 32)).map BitVec.toNat = ks
  | [], _ => rfl
  | k :: ks, h => by
    rw [List.map_cons, List.map_cons, map_ofNat32 (fun k' hk' => h k' (by simp [hk'])),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h k (by simp))]

omit [XHost] in
/-- The names of a counted list on a word list are u32s. -/
theorem listAt_lt32 {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle}
    (h : ConLecheX86.Prove.Env.ListAt ws lim p ks) : ∀ k ∈ ks, k < 2 ^ 32 := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
  rw [← h.2.2 j hj]
  unfold ConLecheX86.Prove.Env.u32At ConLecheX86.Prove.Store.fld
  exact Nat.mod_lt _ (by decide)

/-- `LpsRO`'s names, read-only, beside its count cell (the names are unique: `vs.map toNat = ks`). -/
theorem lpsRO_names (A : BitVec 64) (ks : List Handle) :
    LpsRO A ks ⊢ ((A + 4#64) ↦₃₂ᵣ* ks.map (BitVec.ofNat 32)) ∗ (A ↦₃₂ᵣ BitVec.ofNat 32 ks.length) := by
  unfold LpsRO
  refine sepExists_elim (fun vs => pure_elim (fun hv => ?_))
  have e : ks.map (BitVec.ofNat 32) = vs := by rw [← hv.1]; exact vs_ofNat_toNat vs
  rw [e, ConLecheX86.Prove.F9.pointsToWords32RO_cons, sepConj_comm]
  exact SepProp.entails_refl _

/-- **`ib_name_nodup` with the names lent out of `C`** (`meets_lend`): at the arguments `p0`, `vs0` the caller holds
`C` and the stack; `C` comes back whole. Other arguments keep `nameNodupC`'s own `pre` (lend nothing). -/
theorem nn_lend {e : Int64} (hnn : G0.nameNodupC.Meets 0 e) {C : SepProp} {p0 : BitVec 64}
    {vs0 : List (BitVec 32)} (hl : Lends C (p0 ↦₃₂ᵣ* vs0)) :
    (lendC G0.nameNodupC (fun _ _ => C)
      (fun x t => if x.p = p0 ∧ x.vs = vs0 then G0.StackMem x.lo t else (x.p ↦₃₂ᵣ* x.vs) ∗ G0.StackMem x.lo t)
      (fun x t _ => G0.StackMem x.lo t)).Meets 0 e := by
  refine meets_lend hnn (fun _ _ => C)
    (fun x _ => if x.p = p0 ∧ x.vs = vs0 then x.p ↦₃₂ᵣ* x.vs else emp) _ _ ?_ ?_ ?_ ?_
  · intro x _
    by_cases h : x.p = p0 ∧ x.vs = vs0
    · rw [if_pos h, h.1, h.2]; exact hl
    · rw [if_neg h]; exact Lends.keep _
  · intro x t
    by_cases h : x.p = p0 ∧ x.vs = vs0
    · rw [if_pos h, if_pos h]; exact SepProp.entails_refl _
    · rw [if_neg h, if_neg h, emp_sepConj]; exact SepProp.entails_refl _
  · intro x t s
    simp only [G0.nameNodupC]
    rw [sepConj_comm]; exact sepConj_mono_right (entails_anyHeap _)
  · intro x t s
    exact SepProp.NoRO.memRegion _ _

/-- `LpsRO`'s cells opened in front of a memory assertion, the rest left as it is (its sub-structure kept for the
refold at the cut). -/
theorem open_lps {m : Mem 64} {A : BitVec 64} {ks : List Handle} {C Y : SepProp}
    (h : m ⊨ (LpsRO A ks ∗ C) ∗ Y) :
    ∃ vs : List (BitVec 32), (vs.map BitVec.toNat = ks ∧ ks.length < 2 ^ 32 ∧ RdOK A (4 * (ks.length + 1))) ∧
      m ⊨ ((A ↦₃₂ᵣ BitVec.ofNat 32 ks.length) ∗ ((A + 4#64) ↦₃₂ᵣ* vs)) ∗ (C ∗ Y) := by
  unfold LpsRO at h
  simp only [sepExists_sepConj_left] at h
  obtain ⟨vs, h⟩ := sat_ex h
  simp only [sepConj_assoc] at h
  obtain ⟨hp, h⟩ := satPureL h
  refine ⟨vs, hp, ?_⟩
  rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons] at h
  simp only [sepConj_assoc] at h ⊢
  exact h

set_option maxHeartbeats 8000000 in
theorem r_loop (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) : Stmt.r_loop T EL nd root Fb := by
  unfold Stmt.r_loop
  intro k hk hnn x R ra t i g
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hrun⟩ := hpre
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hslack : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  rw [FrameL_rel hb]
  simp only [FrameLb]
  xstep 3
  rotate_left 1
  ·
    have hi : i < x.a.cs.length := by
      have h : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.cs.length) = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      have := hcom.cs32; lia
    obtain ⟨⟨cvF2, nF⟩, hci⟩ : ∃ e, x.a.cs[i] = e := ⟨_, rfl⟩
    have hent : x.a.cs.drop i = (cvF2, nF) :: x.a.cs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hci]
    have hrun' : MS T x x.σ = (@runC RState T.I (px T x) ((cvF2, nF) :: x.a.cs.drop (i + 1)) g.ns g.outs) g.σc := by
      rw [← hent]; exact hrun
    have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := hfr
    have hr0 := t.regs.rsp.toBitVec.isLt
    have hsp8 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
      rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hal16 := hcom.al
    have hg0 := hcom.guard
    have hsl0 := hcom.slack
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have e8 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      rw [BitVec.toNat_sub]; have := s.regs.rsp.toBitVec.isLt
      show (2 ^ 64 - 8 % 2 ^ 64 + s.regs.rsp.toBitVec.toNat) % 2 ^ 64 = _
      lia
    have e112 : t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8 := (ret_slot hsp).symm
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
      rw [← e112]; exact hcom.area.below (by lia)
    have hus32 := hcom.us32
    obtain ⟨vsu, hvsu0⟩ := Option.isSome_iff_exists.mp hcom.vus
    have hvsu : g.σc.store.viewLs? x.a.fr.us = some vsu := viewLsExt hre.ext hvsu0
    obtain ⟨hlv2, hw1, hvl⟩ := EnvLps.ls_facts2 hre.rep.1 hvsu
    have hB : x.B = s.regs.r15.toBitVec := by rw [hregs.r15]; exact hcom.r15.symm
    have hB4 : RdOK s.regs.r15.toBitVec (4 * g.xc.img.us.length) := by
      rw [← hB]; exact hre.acc.1.2.1
    intro m hm
    simp only [Img, ncsSig, FrameCells, sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨fw, hm⟩ := sat_ex hm
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨⟨hfl, hf0, hf1, hf2, hf3, hf5, hf7, hhn, hf9, hf10, hF128⟩, hm⟩ := satPureL hm
    simp only [csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right] at hm
    obtain ⟨cw, hm⟩ := sat_ex hm
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hm
    obtain ⟨⟨hrep, hlps, hcsr⟩, hm⟩ := satPureL hm
    have hcw : 3 * i + 3 ≤ cw.length := by have := hrep.1; lia
    rw [cs_entry x.a.CS cw i hcw, frame11x x.a.F fw hfl, memRegion_split_below (n := 8) hlo8] at hm
    refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) m hm
    clear hm
    have hr13a : RdOK s.regs.r13.toBitVec 24 := by
      refine hcsr.within ?_
      have h32 := hcom.cs32
      have hl := hrep.1
      have e : s.regs.r13.toBitVec - x.a.CS = BitVec.ofNat 64 (24 * i) := by rw [hr13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      lia
    have hr13r : RdOK (s.regs.r13.toBitVec + 16#64) 8 := by
      refine hr13a.within ?_
      rw [show s.regs.r13.toBitVec + 16#64 - s.regs.r13.toBitVec = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
    have hrF24 : RdOK (s.regs.rbx.toBitVec + 24#64) 8 := by
      refine hF128.within ?_
      rw [show s.regs.rbx.toBitVec + 24#64 - x.a.F = 24#64 by rw [hregs.rbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
    have hu32 : (fw.getD 3 0#64).toNat < 2 ^ 32 := by rw [hf3]; exact hus32
    have hix : (fw.getD 3 0#64).toNat + 4 ≤ g.xc.img.us.length := by rw [hf3]; exact hlv2
    have hidx1b : (fw.getD 3 0#64).toNat + 8 / 4 < g.xc.img.us.length := by lia
    have hidx1c : (fw.getD 3 0#64).toNat + 2 < g.xc.img.us.length := by lia
    have hrdcx : RdOK (s.regs.r15.toBitVec + fw.getD 3 0#64 * 4#64 + 8#64) 4 := by
      refine hB4.within ?_
      have e1 : ((s.regs.r15.toBitVec + fw.getD 3 0#64 * 4#64 + 8#64) - s.regs.r15.toBitVec).toNat =
          4 * (fw.getD 3 0#64).toNat + 8 := by
        have := s.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      rw [e1]; lia
    have hlenv : (BitVec.setWidth 64 (g.xc.img.us.getD ((fw.getD 3 0#64).toNat + 8 / 4) 0#32)).toNat =
        vsu.length := by
      rw [show (fw.getD 3 0#64).toNat + 8 / 4 = x.a.fr.us + 2 by rw [hf3], hw1, G4T.CtorAt.zx32_toNat,
        BitVec.toNat_ofNat]; lia
    have hlenv2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.xc.img.us.getD ((fw.getD 3 0#64).toNat + 8 / 4) 0#32))).toNat =
        vsu.length := by
      rw [BitVec.setWidth_eq]; exact hlenv
    have hloc0 : nlkLoc x.a.lk (cw.getD (3 * i + 2) 0#64) cvF2.lps := by
      have := hlps i hi; rw [hci] at this; exact this
    have hlka := hcom.lkacc
    have htie := hre.tie
    have hFC : ((x.a.F ↦₆₄* fw) ∗ HsRO (fw.getD 4 0#64) x.a.fr.ds ∗ HsRO (fw.getD 6 0#64) x.a.fr.names ∗
        HsRO (fw.getD 8 0#64) x.a.fr.holes ∗ Rfv.FvOwn (x.a.F + 88#64) (.keyMap x.a.fr.ds x.a.fr.holes)) ⊢
        FrameCells x.a.F x.a.C x.a.P x.a.fr :=
      Entails.sepExists_right fw (pure_intro ⟨hfl, hf0, hf1, hf2, hf3, hf5, hf7, hhn, hf9, hf10, hF128⟩)
    have hCS : (x.a.CS ↦₆₄ᵣ* cw) ⊢ CsRO x.a.CS x.a.cs (nlkLoc x.a.lk) :=
      Entails.sepExists_right cw (pure_intro ⟨hrep, hlps, hcsr⟩)
    rcases hlk : x.a.lk with bk | E
    ·
      have hloc : bk.LpsL (cw.getD (3 * i + 2) 0#64) cvF2.lps := by have h := hloc0; rw [hlk] at h; exact h
      have hbacc : bk.acc ∧ bk.top ≤ bk.bw.length := by have h := hlka; rw [hlk] at h; exact ⟨h.1, h.2.1⟩
      have hdup : (bk.bb ↦₆₄ᵣ* bk.bw) ⊢ LpsRO (cw.getD (3 * i + 2) 0#64) cvF2.lps ∗ (bk.bb ↦₆₄ᵣ* bk.bw) :=
        blk_lpsRO hloc hbacc.1 hbacc.2
      have hKe : (X86WP.Heap.pointsToWords32 x.B g.xc.img.us ∗ EnvLps.KRest2 T.V x.S x.B g.xc) ⊢
          KCells T.V x.S x.B g.xc := by
        rw [EnvLps.kcells_eq2]; exact SepProp.entails_refl _
      have hX : nlkXc x.a.lk = (bk.bb ↦₆₄ᵣ* bk.bw) := by rw [hlk]; rfl
      rw [EnvLps.kcells_eq2, hB, ← hr13, ← hregs.rbx]
      simp only [nlkXc, Blk.cells]
      intro m hm
      have hm2 := SepProp.Satisfies.mono (entVia hdup (by xent) (SepProp.entails_refl _)) hm
      clear hm
      obtain ⟨vs, ⟨hvs, hks32, hrdA⟩, hm2⟩ := open_lps hm2
      refine (show wpS _ _ _ _ (SepProp.Satisfies _) from ?_) m hm2
      clear hm2
      have hvl' : vs.length = cvF2.lps.length := by rw [← hvs, List.length_map]
      have hrdA4 : RdOK (cw.getD (3 * i + 2) 0#64) 4 := fun j hj => hrdA j (by lia)
      have hrdW : RdOK (cw.getD (3 * i + 2) 0#64 + 4#64) (4 * vs.length) := hrdA.sub 4 (4 * vs.length) (by lia)
      have hcntB : (BitVec.setWidth 64 (BitVec.ofNat 32 cvF2.lps.length)).toNat = cvF2.lps.length :=
        G4T.CtorAt.cnt_toNat hks32
      xrun hk
      xcallHe hnn with (⟨cw.getD (3 * i + 2) 0#64 + 4#64, vs, x.lo⟩ : G0.NArgs) (frame := F)
      case hd => decide
      case hmem =>
        simp only [G0.nameNodupC, G0.StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, emp_sepConj, e8]
        xent
      case hal => exact hal'
      case hdf => exact hregs.df
      case hargs =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · first | rfl
        · first
            | (show (BitVec.setWidth 64 (BitVec.ofNat 32 cvF2.lps.length)).toNat = vs.length; rw [hcntB, hvl'])
           
        · show vs.length < 2 ^ 60; lia
        · show x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8).toNat; rw [e8]; lia
      case hacc => exact ⟨hrdW, harea'⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        exact harea'.guard (by rw [e8]; lia)
      case hend =>
        intro _ _ _ h
        exact h.elim
      case hret =>
        intro s' hres
        simp only [G0.nameNodupC, G0.StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          memRegion_zero, emp_sepConj]
        rw [e8]
        have hrx : s'.regs.rax.toBitVec.toNat = (nameNodup (vs.map BitVec.toNat)).toNat := hres
        rw [hvs] at hrx
        xrun hk
        all_goals first
          | (xend
             rw [out_eq]
             exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 rfl hregs.kept (end_any hm (by xent)))
          | skip
        all_goals (
          have hnz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
          have hnd : nameNodup cvF2.lps = true := by
            cases hbn : nameNodup cvF2.lps
            · exfalso
              rw [hbn] at hrx
              have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrx)
              rw [h0] at hnz
              exact absurd hnz (by decide)
            · rfl
          xcut (Cut.min i g cvF2 nF (x.a.cs.drop (i + 1)))
          · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩,
              hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hnd, ?_, ?_, ⟨vsu, hvsu, ?_⟩, hrun'⟩
            · first | exact hf3
            · first | exact ⟨cw.getD (3 * i + 2) 0#64, rfl, hloc0⟩
            · first
                | exact G4T.CtorAt.min_ult_false hlenv hcntB (by assumption)
                | exact G4T.CtorAt.min_ult_true hlenv hcntB (by assumption)
                | exact G4T.CtorAt.min_ult_false hlenv2 hcntB (by assumption)
                | exact G4T.CtorAt.min_ult_true hlenv2 hcntB (by assumption)
               
          · first
              | (rw [hregs.rbx, hr13, ← hB] at hm
                 rw [← frame11x x.a.F fw hfl, ← cs_entry x.a.CS cw i hcw] at hm
                 have hm2 := SepProp.Satisfies.mono (entVia hFC (by xent) (SepProp.entails_refl _)) hm
                 have hm3 := SepProp.Satisfies.mono (entVia hCS (by xent) (SepProp.entails_refl _)) hm2
                 have hm4 := SepProp.Satisfies.mono (entVia hKe (by xent) (SepProp.entails_refl _)) hm3
                 have hm5 := (SepProp.Satisfies.mono (show _ ⊢ (((cw.getD (3 * i + 2) 0#64 ↦₃₂ᵣ
                     BitVec.ofNat 32 cvF2.lps.length) ∗ ((cw.getD (3 * i + 2) 0#64 + 4#64) ↦₃₂ᵣ* vs)) ∗ _) by xent)
                   hm4).drop_left
                 simp only [Img, ncsSig, csLk_eq]
                 rw [hX]
                 rw [FrameL_rel hb]
                 simp only [FrameLb]
                 rw [memRegion_split_below (n := 8) hlo8]
                 xsep hm5)
             
          · simp only [meas]; lia)
    ·
      have htie' : EL.img g.xc.env = E := by have h := htie; rw [hlk] at h; exact h
      have hloc : ConLecheX86.Prove.F11.Nest.LpsEnv E (cw.getD (3 * i + 2) 0#64) cvF2.lps := by have h := hloc0; rw [hlk] at h; exact h
      have hER := EL.ok _ _ _ _ hre.rep.2.2.1
      have hEA := EL.acc _ _ _ hre.acc.2.2.1
      rw [htie'] at hER hEA
      obtain ⟨b, ws, lim, p, G, hA, hLA, hlimw, hb64, hbrd, hEC⟩ :=
        EnvLps.ct_env_list2 (S := x.S) hER hEA hloc
      have hcells : T.V.envCells x.S x.B g.xc.env = (b ↦₆₄* ws) ∗ G := by
        rw [EL.cells, htie']; exact hEC
      obtain ⟨Rest, hK⟩ := EnvLps.kcells_env2 T.V x.S x.B g.xc hcells
      have hpw := G4T.CtorAt.ct_list_lt hLA hlimw
      have hks32 := G4T.CtorAt.ct_list_len hLA
      have hrdA : RdOK (b + BitVec.ofNat 64 (8 * p)) 4 := hbrd.sub (8 * p) 4 (by lia)
      have hp8 : (BitVec.ofNat 64 (8 * p)).toNat / 8 = p := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
      have hcnt' : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 (8 * p)).toNat / 8) 0#64))).toNat =
          cvF2.lps.length := by
        rw [hp8]; have := G4T.CtorAt.ct_list_count hLA; rwa [BitVec.ushiftRight_zero] at this
      have hl : Lends (b ↦₆₄* ws) ((b + BitVec.ofNat 64 (8 * p) + 4#64) ↦₃₂ᵣ* cvF2.lps.map (BitVec.ofNat 32)) :=
        EnvLps.lends_drop (Lends.mono (Lends.mono (Lends.pointsToWords64 b ws)
          (envWords_lpsRO rfl hLA hlimw hbrd))
          (SepProp.entails_trans (sepConj_mono_left (lpsRO_names _ _)) (Entails.of_eq (sepConj_assoc _ _ _))))
      have hnn' := nn_lend hnn hl
      have hmap : (cvF2.lps.map (BitVec.ofNat 32)).map BitVec.toNat = cvF2.lps := map_ofNat32 (listAt_lt32 hLA)
      have hKe : (X86WP.Heap.pointsToWords32 x.B g.xc.img.us ∗ ((b ↦₆₄* ws) ∗ Rest)) ⊢ KCells T.V x.S x.B g.xc := by
        rw [hK]; exact SepProp.entails_refl _
      have hX : nlkXc x.a.lk = emp := by rw [hlk]; rfl
      rw [hK, hA, hB, ← hr13, ← hregs.rbx]
      simp only [nlkXc, sepConj_emp]
      xrun hk
      xcallHe hnn' with (⟨b + BitVec.ofNat 64 (8 * p) + 4#64, cvF2.lps.map (BitVec.ofNat 32), x.lo⟩ : G0.NArgs)
        (frame := F)
      case hd => decide
      case hmem =>
        simp only [lendC, G0.StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          eq_self_iff_true, and_self, and_true, true_and, ↓reduceIte]
        rw [memRegion_zero, emp_sepConj, e8]
        xent
      case hal => exact hal'
      case hdf => exact hregs.df
      case hargs =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · first | rfl
        · first
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 (8 * p)).toNat / 8) 0#64))).toNat =
                (cvF2.lps.map (BitVec.ofNat 32)).length
               rw [hcnt', List.length_map])
           
        · show (cvF2.lps.map (BitVec.ofNat 32)).length < 2 ^ 60; rw [List.length_map]; lia
        · show x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8).toNat; rw [e8]; lia
      case hacc =>
        refine ⟨?_, harea'⟩
        show RdOK (b + BitVec.ofNat 64 (8 * p) + 4#64) (4 * (cvF2.lps.map (BitVec.ofNat 32)).length)
        rw [List.length_map]
        have h1 : RdOK (b + BitVec.ofNat 64 (8 * p)) (4 * (cvF2.lps.length + 1)) := by
          refine hbrd.sub (8 * p) _ ?_
          have hlw := hLA.1
          unfold ConLecheX86.Prove.Env.listWords at hlw
          lia
        exact h1.sub 4 _ (by lia)
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8)
        exact harea'.guard (by rw [e8]; lia)
      case hend =>
        intro _ _ _ h
        exact h.elim
      case hret =>
        intro s' hres
        simp only [lendC, G0.StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          memRegion_zero, emp_sepConj]
        rw [e8]
        have hrx : s'.regs.rax.toBitVec.toNat =
            (nameNodup ((cvF2.lps.map (BitVec.ofNat 32)).map BitVec.toNat)).toNat := hres
        rw [hmap] at hrx
        xrun hk
        all_goals first
          | (xend
             rw [out_eq]
             exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 rfl hregs.kept (end_any hm (by xent)))
          | skip
        all_goals (
          have hnz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
          have hnd : nameNodup cvF2.lps = true := by
            cases hbn : nameNodup cvF2.lps
            · exfalso
              rw [hbn] at hrx
              have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrx)
              rw [h0] at hnz
              exact absurd hnz (by decide)
            · rfl
          xcut (Cut.min i g cvF2 nF (x.a.cs.drop (i + 1)))
          · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩,
              hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hnd, ?_, ?_, ⟨vsu, hvsu, ?_⟩, hrun'⟩
            · first | exact hf3
            · first | exact ⟨cw.getD (3 * i + 2) 0#64, by rw [hA], hloc0⟩
            · first
                | exact G4T.CtorAt.min_ult_false hlenv hcnt' (by assumption)
                | exact G4T.CtorAt.min_ult_true hlenv hcnt' (by assumption)
                | exact G4T.CtorAt.min_ult_false hlenv2 hcnt' (by assumption)
                | exact G4T.CtorAt.min_ult_true hlenv2 hcnt' (by assumption)
               
          · first
              | (rw [hregs.rbx, hr13, ← hB, ← hA] at hm
                 rw [← frame11x x.a.F fw hfl, ← cs_entry x.a.CS cw i hcw] at hm
                 have hm2 := SepProp.Satisfies.mono (entVia hFC (by xent) (SepProp.entails_refl _)) hm
                 have hm3 := SepProp.Satisfies.mono (entVia hCS (by xent) (SepProp.entails_refl _)) hm2
                 have hm4 := SepProp.Satisfies.mono (entVia hKe (by xent) (SepProp.entails_refl _)) hm3
                 simp only [Img, ncsSig, csLk_eq]
                 rw [hX, sepConj_emp]
                 rw [FrameL_rel hb]
                 simp only [FrameLb]
                 rw [memRegion_split_below (n := 8) hlo8]
                 xsep hm4)
             
          · simp only [meas]; lia)
  ·
    xrun hk
    have hge : ¬ (s.regs.r12.toBitVec.toNat < x.a.cs.length) := by
      have h : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 x.a.cs.length) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      have := hcom.cs32; lia
    have hin : i = x.a.cs.length := by lia
    subst hin
    xend
    rw [out_eq]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (g.outs, g.ns) g.σc g.xc g.φc g.rtc ?_ hregs.df
      ⟨rfl, rfl, rfl, rfl, hregs.r14, hregs.r15⟩ hregs.kept
      ⟨?_, hre.olive, hre.rep, hre.geom, hre.acc, hre.ext, hre.fuel, hre.ext_pk, hre.rtle, hre.roomOK⟩ hre.env ?_
    · show s.regs.rbp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
      rw [hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show MS T x x.σ = _
      rw [hrun, List.drop_length, @runC_nil RState T.I (px T x) g.ns g.outs]
      rfl
    · show m ⊨ _
      have hrr : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by
        have h1 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := hfr
        rw [h1, hregs.rbp]
      simp only [Img, OutsPart, ncsSig, Nat.sub_self, Nat.mul_zero, memRegion_zero, sepConj_emp, hrr] at hm
      simp only [ncsSig, sep_pure_of hre.nsroom, nsOutR_def]
      rw [hb]
      refine Frame.ret_mem_b104 (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
        (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (by rw [← hb]; exact h104) ?_
      rw [slots3b]
      xsep hm

/-- A pure fact out of the memory assertion (G4T/MajorNfs' `wpS_sat_pure`, the same text). -/
theorem wpS_satp {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem pure_out2 {m : Mem 64} {A K L I F N P W Y X R : SepProp} {φ : Prop}
    (h : m ⊨ A ∗ ((K ∗ L ∗ I ∗ ((F ∗ N ∗ P ∗ ((⌜φ⌝ ∗ W) ∗ Y)) ∗ X)) ∗ R)) :
    φ ∧ m ⊨ A ∗ ((K ∗ L ∗ I ∗ ((F ∗ N ∗ P ∗ (W ∗ Y)) ∗ X)) ∗ R) := by
  have e : A ∗ ((K ∗ L ∗ I ∗ ((F ∗ N ∗ P ∗ ((⌜φ⌝ ∗ W) ∗ Y)) ∗ X)) ∗ R) =
      ⌜φ⌝ ∗ (A ∗ ((K ∗ L ∗ I ∗ ((F ∗ N ∗ P ∗ (W ∗ Y)) ∗ X)) ∗ R)) := by
    simp only [sepConj_assoc, sepConj_pure_left_comm _ φ]
  rw [e, pure_sepConj] at h
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := h
  exact ⟨hφ, hh, hp, hk⟩

omit [XHost] in
/-- A call's entry keeps `rdi`. -/
theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- The room after an allocation of `n` bytes (G4T/MajorNfs' `roomOK_alloc`, the same text). -/
theorem room_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

omit [XHost] in
/-- A call's entry keeps `r14` (TblCuts' `callEntry_r14'`, the same text). -/
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

set_option maxHeartbeats 4000000 in
theorem r_fuel (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) : Stmt.r_fuel T EL nd c root Fb := by
  unfold Stmt.r_fuel
  intro k hk hndS hc hal hfd hct x R ra t i g cvF2 nF cs' crest f
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hrax, hfr0, hs2, hcr32,
    hlive, hrun⟩ := hpre
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hslack : cStackSlack = 331776 := rfl
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  rw [FrameC_rel hb]
  simp only [FrameCb]
  intro m hm
  simp only [Img, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨cw, hm⟩ := sat_ex hm
  obtain ⟨⟨hrep, hlps, hcsr⟩, hm⟩ := pure_out2 hm
  have hi : i < x.a.cs.length := by
    have h := congrArg List.length hent
    simp only [List.length_drop, List.length_cons] at h; lia
  have hcw : 3 * i + 3 ≤ cw.length := by have := hrep.1; lia
  rw [cs_entry x.a.CS cw i hcw] at hm
  refine (show wpS _ _ _ s (SepProp.Satisfies _) from ?_) m hm
  clear hm
  have hr13a : RdOK s.regs.r13.toBitVec 24 := by
    refine hcsr.within ?_
    have h32 := hcom.cs32
    have hl := hrep.1
    have e : s.regs.r13.toBitVec - x.a.CS = BitVec.ofNat 64 (24 * i) := by rw [hr13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  rw [← hr13]
  xrun hk
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := hfr
  have hr0 := t.regs.rsp.toBitVec.isLt
  have hsp8 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hal16 := hcom.al
  have hg0 := hcom.guard
  have hsl0 := hcom.slack
  have hrsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hrsp8]
  have hlo' : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) =
      x.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hrsp8]; lia
  have hlo2 : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - x.lo.toNat) = x.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := x.lo.isLt; lia
  xcallRe hal with (⟨x.rb, g.rtc, x.rl⟩ : AllocArgs)
  case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ce_r14]
    rw [hlo2, hregs.r14, hcom.r14]
    xent
  case hal => simp only [Reg64s.get64]; lia
  case hdf => exact hregs.df
  case hargs => exact hre.roomOK
  case hacc => show IbRoomAcc _ _ _; rw [ce_r14, hregs.r14, hcom.r14]; exact hre.racc
  case hstk =>
    have h1 := (hcom.area.below (n := 112) (by lia)).guard (slack := 0)
      (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 from ret_slot hsp]
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [out_eq]
    exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14) (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15)
      hregs.kept (end_any hm' (by xent))
  case hret =>
    intro s' hres
    obtain ⟨hrax1, hrdi1⟩ := hres
    refine wpS_satp (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact SepProp.entails_refl _) (fun hal1 => ?_)
    xrun hk
    have hci : x.a.cs[i] = (cvF2, nF) := by
      have h1 : (x.a.cs.drop i)[0]? = some (cvF2, nF) := by rw [hent]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi] at h1
      exact Option.some.inj h1
    have hw : (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64)).toNat = nF := by
      have := (hrep.2 i hi).2.2; rw [hci] at this; exact this
    have hw32 := (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64)).isLt
    have hN : ((BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))) <<< 2).toNat = 4 * nF := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hw, Nat.shiftLeft_eq]
      rw [hw] at hw32
      rw [Nat.mod_eq_of_lt (by lia : nF < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]
      lia
    simp only [hN] at hal1 ⊢
    have hrdiN : 4 * nF ≤ x.rl.toNat - g.rtc.toNat := by
      have := hal1.1; simp only [ce_rdi, hN] at this; exact this
    have h8 : round8 (4 * nF) ≤ x.rl.toNat - g.rtc.toNat := by
      have := hre.roomOK.al_top; have := hre.roomOK.al_lim; have := hre.roomOK.le2; unfold round8; lia
    obtain ⟨hroom1, ht1⟩ := room_alloc hre.roomOK h8 (by unfold round8; lia)
    xcallRe hal with (⟨x.rb, g.rtc + BitVec.ofNat 64 (round8 (4 * nF)), x.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ce_r14]
      rw [hlo2, hregs.r14, hcom.r14]
      xent
    case hal => simp only [Reg64s.get64]; lia
    case hdf => rfl
    case hargs => exact hroom1
    case hacc =>
      show IbRoomAcc _ _ _
      dsimp only
      rw [ce_r14, hregs.r14, hcom.r14]
      refine ⟨hre.racc.1, hre.racc.2.1, hre.racc.2.2.1, hre.racc.2.2.2.within ?_⟩
      rw [BitVec.toNat_sub, ht1]
      have := hre.roomOK.le2
      have := g.rtc.isLt
      lia
    case hstk =>
      have h1 := (hcom.area.below (n := 112) (by lia)).guard (slack := 0)
        (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
      simp only [Reg64s.get64]
      rwa [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 from ret_slot hsp]
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [out_eq]
      exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
        (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
    case hret =>
      intro s2 hres2
      obtain ⟨hrax2, hrdi2⟩ := hres2
      refine wpS_satp (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact SepProp.entails_refl _) (fun hal2 => ?_)
      xrun hk
      have hrdi2N : 4 * nF ≤ x.rl.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))).toNat := by
        have := hal2.1; simp only [ce_rdi, hN] at this; exact this
      have hK : s'.regs.rax.toBitVec = g.rtc := hal1.2
      have hNp : s2.regs.rax.toBitVec = g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) := hal2.2
      have hRm : round8 (4 * nF) % 8 = 0 := by unfold round8; lia
      have hR4 : 4 * nF ≤ round8 (4 * nF) := by unfold round8; lia
      have hR8 : round8 (4 * nF) < 4 * nF + 8 := by unfold round8; lia
      have h8b : round8 (4 * nF) ≤ x.rl.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))).toNat := by
        have := hroom1.al_top; have := hroom1.al_lim; lia
      obtain ⟨hroom2, ht2⟩ := room_alloc hroom1 h8b (by unfold round8; lia)
      obtain ⟨F, hFm, hfF⟩ : ∃ F, (nfdCf T nd F).Meets 0 (Kraken.Labels.label! "ib_nest_fields") ∧ f ≤ F := by
        by_cases hr : root = true
        · exact ⟨f, hfd f (Or.inl hr), Nat.le_refl _⟩
        · have hr' : root = false := by simpa using hr
          exact ⟨Fb, hfd Fb (Or.inr rfl), by rw [hfr0 hr']; exact hcom.rootP.2 hr'⟩
      have hrl := x.rl.isLt
      have hr8 : 4 * nF ≤ round8 (4 * nF) := by unfold round8; lia
      have hmK := ConLecheX86.Prove.F11.Nest.msplit g.rtc (i := 4 * nF) (j := round8 (4 * nF) - 4 * nF)
        (n := round8 (4 * nF)) (by lia) (by lia)
      have hmN := ConLecheX86.Prove.F11.Nest.msplit (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))) (i := 4 * nF)
        (j := round8 (4 * nF) - 4 * nF) (n := round8 (4 * nF)) (by lia) (by lia)
      have hnF32 : nF < 2 ^ 32 := by lia
      have hwK : WrOK g.rtc (4 * nF) := hre.racc.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
      have hwN : WrOK (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))) (4 * nF) := by
        refine hre.racc.2.2.2.within ?_
        rw [BitVec.toNat_sub, ht1]
        have := g.rtc.isLt
        lia
      simp only [hN]
      refine wpS_callKWC T (F := ?Ff) (by xtgt) (nfdCf_callable T nd F hFm)
        (⟨x.S, x.B, x.fe, g.xc, g.σc, g.φc, x.lo, x.lim, x.rb,
          g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF)), x.rl,
          ⟨x.a.mode, x.a.F, x.a.fr, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, f, nF, crest, g.rtc,
            g.rtc + BitVec.ofNat 64 (round8 (4 * nF)), g.ns⟩⟩ : IArgs T NFdA)
        ?hmem3 ?h143 ?h153 ?hregs3 ?hrep3 ?htop3 ?hlo3 ?hneed3 ?hroom3 ?hw3 ?hacc3 ?hracc3 ?hxacc3 ?harea3 ?hal3
        ?hdf3 ?hret3 ?hend3
      case hmem3 =>
        simp only [IAt, nfdSig]
        rw [hlo2, hregs.r14, hcom.r14, hmK, hmN]
        xent
      case h143 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hcom.r14
      case h153 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hcom.r15
      case hregs3 =>
        refine ⟨hregs.rbx, hrax, ?_, ?_, hK, hNp, hnF32, hlive, hcom.sum, Replace.FvMapOK.mono hre.ext hcom.hole,
          Leaf.LiveL.ext hre.ext hcom.sort, ?_⟩
        rotate_left 2
        · show x.a.fr.hi + nF < 2 ^ 64
          have h63 := hcom.hi63
          lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))).toNat = nF
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), hw]
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.sl.getD 2 0#64))).toNat = crest
          rw [hs2, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans hcr32 (by decide)), Nat.mod_eq_of_lt hcr32,
            Nat.mod_eq_of_lt (Nat.lt_trans hcr32 (by decide))]
      case hrep3 => exact hre.rep
      case htop3 => exact Nat.le_trans hre.fuel hcom.fuel
      case hlo3 => exact hcom.slack
      case hneed3 => show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom3 => exact hroom2
      case hw3 => exact ⟨⟨hcom.rb0, NsRoomOK.mono hre.nsroom (by rw [ht2, ht1]; lia)⟩, hfF⟩
      case hacc3 => exact hre.acc
      case hracc3 =>
        show IbRoomAcc x.S (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))) x.rl
        refine ⟨hre.racc.1, hre.racc.2.1, hre.racc.2.2.1, hre.racc.2.2.2.within ?_⟩
        have hle := hroom2.le2
        rw [ht2, ht1] at hle
        rw [BitVec.toNat_sub, ht2, ht1]
        have := g.rtc.isLt
        lia
      case hxacc3 =>
        show NsAcc x.a.C ∧ WrOK g.rtc (4 * nF) ∧ WrOK (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))) (4 * nF)
        exact ⟨hcom.nsacc, hwK, hwN⟩
      case harea3 =>
        show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
        have := hcom.area.below (n := 112) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 from (ret_slot hsp).symm]
          at this
      case hal3 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf3 => rfl
      case hend3 =>
        intro ra' a' s3 hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [out_eq]
        exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
          (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
      case hret3 =>
        rintro s3 ⟨ks, nds, cur, ns2⟩ σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henvF
        obtain ⟨hv3a, hv3b, hv3c⟩ := hres3
        have hrt3' : (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))).toNat ≤
            rt3.toNat := hrt3
        refine wpS_satp (by
          conv => lhs; simp only [IAt, nfdSig, nsOutR_def, sepConj_assoc, sepConj_pure_left_comm]
          exact SepProp.entails_refl _) (fun hnsr3 => ?_)
        rw [frame_hi_eq]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine wpS_ex fun w => ?_
        refine wpS_satp (by
          conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
          exact SepProp.entails_refl _) (fun hwF => ?_)
        obtain ⟨hwhi, hFrd⟩ := hwF
        rw [show x.a.F + 16#64 = s.regs.rbx.toBitVec + 16#64 by rw [hregs.rbx]]
        have hrbx : RdOK s.regs.rbx.toBitVec 128 := hregs.rbx ▸ hFrd
        xrun hk
        have hm3' : @nestFieldsF2 RState T.I x.a.mode x.fe x.a.ctx f x.a.prog x.a.fr.hi nF 0 crest g.ns [] [] g.σc =
            .ok ((ks, nds, cur, ns2), σ3) := hm3
        have hc3 : s3.regs.rax.toBitVec.toNat = cur := hv3a
        have hcur32 : cur < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hv3b
        obtain ⟨hlenK, hlenN⟩ : ks.length = nF ∧ nds.length = nF :=
          (letI : IndCtx RState := T.I; nestFields_len0 hm3')
        refine F2.Prove.F7.wpS_callK T.V (F := ?Fc) (by xtgt) hct
          (⟨x.S, x.B, x.fe, x3, σ3, φ3, false, x.lo, x.lim,
            (⟨g.rtc + BitVec.ofNat 64 (round8 (4 * nF)), nds, x.a.fr.hi, cur⟩ : Leaf.ClA)⟩ : KArgs T.V Leaf.ClA)
          ?hmem4 ?h144 ?h154 ?hregs4 ?hrep4 ?hn4 ?htop4 ?hlo4 ?hneed4 ?hacc4 ?hxacc4 ?harea4 ?hal4 ?hdf4 ?hret4
          ?hend4
        case hmem4 =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, IbList, Leaf.u32s]
          xent
        case h144 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hcom.r14
        case h154 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hcom.r15
        case hregs4 =>
          refine ⟨hNp, ?_, hwhi, ?_, hv3c, hv3b, by show nds.length < 2 ^ 61; lia⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))).toNat = nds.length
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), hw, hlenN]
          · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).toNat = cur
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hc3,
              Nat.mod_eq_of_lt hcur32, Nat.mod_eq_of_lt (Nat.lt_trans hcur32 (by decide)), Nat.mod_eq_of_lt hcur32]
        case hrep4 => exact hrep3
        case hn4 => exact Nat.le_trans hφ3 (Nat.le_trans hre.fuel hcom.fuel)
        case htop4 => exact Nat.le_trans hφ3 (Nat.le_trans hre.fuel hcom.fuel)
        case hlo4 => exact hcom.slack
        case hneed4 => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc4 => exact hka3
        case hxacc4 =>
          show RdOK (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))) (4 * nds.length)
          rw [hlenN]
          refine RdOK.within_wr hre.racc.2.2.2 ?_
          rw [BitVec.toNat_sub, ht1]
          have := g.rtc.isLt
          lia
        case harea4 =>
          show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
          have := hcom.area.below (n := 112) (by lia)
          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 from (ret_slot hsp).symm]
            at this
        case hal4 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf4 => rfl
        case hend4 =>
          intro ra' a' s4 hg' hm'
          refine Runs.done (Or.inl ?_)
          rw [out_eq]
          exact ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' (by rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14)
            (by rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15) hregs.kept (end_any hm' (by xent))
        case hret4 =>
          intro s4 v σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          obtain ⟨hv4a, hv4b⟩ := hres4
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xrun hk
          have hrtc2 : g.rtc.toNat ≤
              (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))).toNat := by
            rw [ht2, ht1]; lia
          have hs6 : BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) = BitVec.ofNat 64 cur := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hc3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur32]
          have hcl32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hv4b
          have hv4 : s4.regs.rax.toBitVec.toNat = v := hv4a
          have hs7 : BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) = BitVec.ofNat 64 v := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl32]
          have hm4' : @closeTelescopeF2 RState T.I nds x.a.fr.hi cur σ3 = .ok (v, σ4) := hm4
          have hMS : MS T x x.σ =
              (@u4Rest RState T.I ks v nF 0 >>= @kU RState T.I (px T x) cvF2 cs' g.outs ks cur ns2 v) σ4 := by
            rw [hrun]
            show (@nestFieldsF2 RState T.I x.a.mode x.fe x.a.ctx f x.a.prog x.a.fr.hi nF 0 crest g.ns [] [] >>=
              @afterF RState T.I (px T x) cvF2 nF cs' g.outs) g.σc = _
            rw [rm_bind_ok hm3']
            show (@closeTelescopeF2 RState T.I nds x.a.fr.hi cur >>= fun closed =>
              @afterC RState T.I (px T x) cvF2 nF cs' g.outs ks cur ns2 closed) σ3 = _
            rw [rm_bind_ok hm4']
            simp only [afterC]
            rw [@u4_all RState T.I]
          have henv3 : x3.env = g.xc.env := henvF
          have htie4 : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL x.a.lk x4 :=
            tie_of_env T (hgeo4.2.2.1.trans henv3) hre.tie
          xcut (Cut.u4 i 0 ⟨σ4, x4, φ4, rt3, [g.sl.getD 0 0#64, g.sl.getD 1 0#64, g.sl.getD 2 0#64,
              s.regs.rax.toBitVec, g.rtc, g.rtc + BitVec.ofNat 64 (round8 (4 * nF)),
              BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec),
              BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec), 0#64], g.outs, ns2⟩ cvF2 nF cs' ks cur ns2 v
              (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) (nds.map (BitVec.ofNat 32)))
          · refine ⟨⟨⟨rfl, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom,
              ⟨hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hre.geom hgeo3) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo4),
                Store.Ext.trans (Store.Ext.trans hre.ext hext3) hext4, Nat.le_trans hφ4 (Nat.le_trans hφ3 hre.fuel), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.trans hre.ext hext3) hext4 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hre.ext) hext3 hre.ext_pk hext3_pk) hext4_pk),
                ConLecheX86.F2.Prove.F7.KAcc.of_geom hka3 hgeo4, Nat.le_trans hre.rtle (Nat.le_trans hrtc2 hrt3), hroom3,
                hre.racc.mono (Nat.le_trans hrtc2 hrt3) hroom3.le2, hnsr3,
                fun o ho => (hre.olive o ho).ext (Store.Ext.trans hext3 hext4), htie4,
                (hgeo4.2.2.1.trans henv3).trans hre.env⟩,
              hr12, hile, hr13, houts, rfl, hs0, hs1⟩, hfr, hent, ⟨hs6, hs7⟩, hv3b.ext hext4, hv4b, rfl,
              Nat.zero_le _, ⟨rfl, hlenK, by rw [List.length_map, hlenN], hnF32⟩, ⟨hwK, hwN⟩, rfl, hMS⟩
          ·
            simp only [IbList, Leaf.u32s] at hm
            rw [hK, hNp, hregs.rbx, hr13] at hm
            have hNp4 : (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF)).toNat =
                (g.rtc + BitVec.ofNat 64 (round8 (4 * nF))).toNat + 4 * nF := by
              have := hroom3.le2; have := x.rl.isLt
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 4 * nF < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by lia)
            have hspan : (RoomBytes x.rt (g.rtc.toNat - x.rt.toNat) ∗
                RoomBytes (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF)))
                  (rt3.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) +
                    BitVec.ofNat 64 (round8 (4 * nF))).toNat) ∗
                memRegion (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF))
                  (round8 (4 * nF) - 4 * nF) ∗
                memRegion (g.rtc + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF)) ⊢
                SpanU T x ⟨σ4, x4, φ4, rt3, [g.sl.getD 0 0#64, g.sl.getD 1 0#64, g.sl.getD 2 0#64,
                  s.regs.rax.toBitVec, g.rtc, g.rtc + BitVec.ofNat 64 (round8 (4 * nF)),
                  BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec),
                  BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec), 0#64], g.outs, ns2⟩ nF := by
              simp only [SpanU, List.getD_cons_succ, List.getD_cons_zero]
              have hle1 : (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF)).toNat ≤
                  (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))).toNat := by
                rw [hNp4, ht2]; lia
              have hjoin := roomSpan_join hle1 hrt3'
              have hpad : round8 (4 * nF) - 4 * nF =
                  (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))).toNat -
                    (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF)).toNat := by
                rw [hNp4, ht2]; lia
              have hlen3 : rt3.toNat - ((g.rtc + BitVec.ofNat 64 (round8 (4 * nF))).toNat + 4 * nF) =
                  rt3.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF)).toNat := by
                rw [hNp4]
              refine SepProp.entails_trans ?_ (pure_intro ⟨hre.rtle, ht1, by lia⟩)
              rw [hlen3]
              refine SepProp.entails_trans (Q := RoomBytes x.rt (g.rtc.toNat - x.rt.toNat) ∗
                  RoomBytes (g.rtc + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF) ∗
                  (RoomBytes (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF))
                    ((g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF))).toNat -
                      (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF)).toNat) ∗
                   RoomBytes (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF)))
                    (rt3.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) +
                      BitVec.ofNat 64 (round8 (4 * nF))).toNat))) ?_ ?_
              · rw [← hpad]
                refine SepProp.entails_trans (Q := RoomBytes x.rt (g.rtc.toNat - x.rt.toNat) ∗
                    memRegion (g.rtc + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF) ∗
                    (memRegion (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF))
                      (round8 (4 * nF) - 4 * nF) ∗
                     RoomBytes (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF)))
                      (rt3.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) +
                        BitVec.ofNat 64 (round8 (4 * nF))).toNat))) (by xent) ?_
                exact sepConj_mono_right (sepConj_mono (roomSpan_of_mem _ _)
                  (sepConj_mono_left (roomSpan_of_mem _ _)))
              · exact sepConj_mono_right (sepConj_mono_right hjoin)
            have hA := SepProp.Satisfies.mono (Q := (RoomBytes x.rt (g.rtc.toNat - x.rt.toNat) ∗
                RoomBytes (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (round8 (4 * nF)))
                  (rt3.toNat - (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) +
                    BitVec.ofNat 64 (round8 (4 * nF))).toNat) ∗
                memRegion (g.rtc + BitVec.ofNat 64 (round8 (4 * nF)) + BitVec.ofNat 64 (4 * nF))
                  (round8 (4 * nF) - 4 * nF) ∗
                memRegion (g.rtc + BitVec.ofNat 64 (4 * nF)) (round8 (4 * nF) - 4 * nF)) ∗ _) (by xent) hm
            have hB := SepProp.Satisfies.mono (sepConj_mono_left hspan) hA
            have hC := SepProp.Satisfies.mono
              (Q := (((x.a.F + 16#64) ↦₆₄ w) ∗ FrameRest x.a.F x.a.C x.a.P x.a.fr w) ∗ _) (by xent) hB
            have hD := SepProp.Satisfies.mono (sepConj_mono_left (frame_close x.a.F x.a.C x.a.P x.a.fr w)) hC
            have hE := SepProp.Satisfies.mono (Q := ((x.a.CS ↦₆₄ᵣ* cw.take (3 * i)) ∗
                (((x.a.CS + BitVec.ofNat 64 (24 * i)) ↦₆₄ᵣ cw.getD (3 * i) 0#64) ∗
                  ((x.a.CS + BitVec.ofNat 64 (24 * i) + 8#64) ↦₆₄ᵣ cw.getD (3 * i + 1) 0#64) ∗
                  ((x.a.CS + BitVec.ofNat 64 (24 * i) + 16#64) ↦₆₄ᵣ cw.getD (3 * i + 2) 0#64)) ∗
                ((x.a.CS + BitVec.ofNat 64 (24 * i + 24)) ↦₆₄ᵣ* cw.drop (3 * i + 3))) ∗ _) (by xent) hD
            rw [← cs_entry x.a.CS cw i hcw] at hE
            have hF := SepProp.Satisfies.mono (sepConj_mono_left
              (show (x.a.CS ↦₆₄ᵣ* cw) ⊢ CsRO x.a.CS x.a.cs (nlkLoc x.a.lk) by
                unfold CsRO
                refine entails_trans ?_ (sepExists_intro cw)
                exact pure_intro ⟨hrep, hlps, hcsr⟩)) hE
            rw [FrameC_rel hb]
            simp only [FrameCb, ImgU, Arrays, ncsSig, csLk_eq, List.getD_cons_succ, List.getD_cons_zero]
            xsep hF
          · simp only [meas]; omega

end Regions

end ConLecheX86.F2.Prove.F11.Nest.CtorsRoot
