import ConLecheX86.F2.Prove.F11.DgenRFtMade
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenRFt
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RFt

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4T.ClassesCtors

/-! ## `RoomRecs` with the cells of each record chosen -/

def ftOC_RX (f : Nat → SepProp) : Nat → BitVec 64 → BitVec 64 → List (BitVec 64 × List (BitVec 64)) → SepProp
  | _, a, b, [] => memRegion a (b.toNat - a.toNat)
  | k, a, b, r :: rs => ⌜a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat⌝ ∗
      memRegion a (r.1.toNat - a.toNat) ∗ f k ∗ ftOC_RX f (k + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs

def ftOC_upd (f : Nat → SepProp) (i : Nat) (q : SepProp) (j : Nat) : SepProp := if j = i then q else f j

def ftOC_cells (rs : List (BitVec 64 × List (BitVec 64))) (i : Nat) : SepProp :=
  (rs.getD i (0#64, [])).1 ↦₆₄* (rs.getD i (0#64, [])).2

def ftOC_addr (rs : List (BitVec 64 × List (BitVec 64))) (i : Nat) : BitVec 64 := (rs.getD i (0#64, [])).1

theorem ftOC_cells_of (rs : List (BitVec 64 × List (BitVec 64))) (i : Nat) (hi : i < rs.length) :
    ftOC_cells rs i = (rs[i].1 ↦₆₄* rs[i].2) := by
  simp only [ftOC_cells, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem ftOC_addr_of (rs : List (BitVec 64 × List (BitVec 64))) (i : Nat) (hi : i < rs.length) :
    ftOC_addr rs i = rs[i].1 := by
  simp only [ftOC_addr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem ftOC_RX_recs (f : Nat → SepProp) (b : BitVec 64) :
    ∀ (rs : List (BitVec 64 × List (BitVec 64))) (k : Nat) (a : BitVec 64),
      (∀ i (hi : i < rs.length), f (k + i) = (rs[i].1 ↦₆₄* rs[i].2)) →
      RoomRecs a b rs = ftOC_RX f k a b rs
  | [], _, _, _ => rfl
  | r :: rs, k, a, hf => by
    have h0 : f k = (r.1 ↦₆₄* r.2) := hf 0 (by simp)
    have ih := ftOC_RX_recs f b rs (k + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length)) (fun i hi => by
      have e := hf (i + 1) (by simpa using hi)
      rw [show k + 1 + i = k + (i + 1) by omega, e]
      simp)
    simp only [RoomRecs, ftOC_RX, h0, ih]

theorem ftOC_RX_congr (f g : Nat → SepProp) (b : BitVec 64) :
    ∀ (rs : List (BitVec 64 × List (BitVec 64))) (k : Nat) (a : BitVec 64), (∀ i, k ≤ i → f i = g i) →
      ftOC_RX f k a b rs = ftOC_RX g k a b rs
  | [], _, _, _ => rfl
  | r :: rs, k, a, hfg => by
    have ih := ftOC_RX_congr f g b rs (k + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length))
      (fun i hi => hfg i (by omega))
    simp only [ftOC_RX, hfg k (Nat.le_refl k), ih]

theorem ftOC_RX_pull (b : BitVec 64) (X q : SepProp) (i : Nat) :
    ∀ (rs : List (BitVec 64 × List (BitVec 64))) (f : Nat → SepProp) (k : Nat) (a : BitVec 64),
      k ≤ i → i < k + rs.length → f i = X ∗ q →
      ftOC_RX f k a b rs = X ∗ ftOC_RX (ftOC_upd f i q) k a b rs
  | [], _, k, _, h1, h2, _ => by
    simp only [List.length_nil, Nat.add_zero] at h2
    omega
  | r :: rs, f, k, a, h1, h2, hf => by
    simp only [List.length_cons] at h2
    by_cases hik : i = k
    · subst hik
      have e : ftOC_RX (ftOC_upd f i q) (i + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs =
          ftOC_RX f (i + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length)) b rs :=
        ftOC_RX_congr _ _ b rs (i + 1) _ (fun j hj => by unfold ftOC_upd; exact if_neg (by omega))
      have hu : ftOC_upd f i q i = q := by unfold ftOC_upd; exact if_pos rfl
      simp only [ftOC_RX, e, hu, hf]
      ac_rfl
    · have ih := ftOC_RX_pull b X q i rs f (k + 1) (r.1 + BitVec.ofNat 64 (8 * r.2.length)) (by omega)
        (by omega) hf
      have hu : ftOC_upd f i q k = f k := by unfold ftOC_upd; exact if_neg (fun h => hik h.symm)
      simp only [ftOC_RX, ih, hu]
      ac_rfl

/-- **The count words pulled out**: one per address of `cs` (distinct), each the first word of a record. -/
theorem ftOC_RX_cctl (b a : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))) (k : Nat)
    (addr : Nat → BitVec 64) :
    ∀ (cs : List (BitVec 64)) (uu : List (List ClassCtor)) (f : Nat → SepProp), cs.Nodup →
      cs.length = uu.length →
      (∀ j (hj : j < cs.length) (hj' : j < uu.length), ∃ i q, k ≤ i ∧ i < k + rs.length ∧ addr i = cs[j] ∧
        f i = ((cs[j] ↦₆₄ BitVec.ofNat 64 uu[j].length) ∗ q)) →
      ∃ g : Nat → SepProp, ftOC_RX f k a b rs = ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cs uu ∗ ftOC_RX g k a b rs
  | [], _, f, _, _, _ => ⟨f, (emp_sepConj _).symm⟩
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: cs, ys :: uu, f, hnd, hl, hf => by
    obtain ⟨i, q, hk, hi, ha, hfi⟩ := hf 0 (by simp) (by simp)
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨g, hg⟩ := ftOC_RX_cctl b a rs k addr cs uu (ftOC_upd f i q) hnd'.2 (by simpa using hl)
      (fun j hj hj' => by
        obtain ⟨i', q', hk', hi', ha', hfi'⟩ := hf (j + 1) (by simpa using hj) (by simpa using hj')
        have h1 : addr i' = cs[j] := by simpa using ha'
        have h0 : addr i = c := by simpa using ha
        refine ⟨i', q', hk', hi', h1, ?_⟩
        have hne : i' ≠ i := by
          intro e
          apply hnd'.1
          have hc : cs[j] = c := by rw [← h1, e, h0]
          rw [← hc]
          exact List.getElem_mem hj
        unfold ftOC_upd
        rw [if_neg hne, hfi']
        all_goals rfl)
    refine ⟨g, ?_⟩
    rw [ftOC_RX_pull b _ q i rs f k a hk hi hfi, hg]
    show _ = ((c ↦₆₄ BitVec.ofNat 64 ys.length) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cs uu) ∗ ftOC_RX g k a b rs
    rw [sepConj_assoc]
    all_goals rfl

/-- **`ib_classes_ctors`' records with the CTORS array and the count words split off** (an equation). -/
theorem ftOC_split (a b C : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))) (u : List (List ClassCtor))
    (cw : List (BitVec 64)) (hmem : (C, cw) ∈ rs) (hlen : cw.length = u.length)
    (hcc : ∀ c (hc : c < u.length), ∃ lw, (cw.getD c 0#64, lw) ∈ rs ∧ CctlOK rs u[c] lw)
    (hnd : (C :: cw).Nodup) :
    ∃ R : SepProp, RoomRecs a b rs = (C ↦₆₄* cw) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs cw u ∗ R := by
  obtain ⟨iC, hiC, hrC⟩ := List.getElem_of_mem hmem
  have hrec : RoomRecs a b rs = ftOC_RX (ftOC_cells rs) 0 a b rs :=
    ftOC_RX_recs (ftOC_cells rs) b rs 0 a (fun i hi => by rw [Nat.zero_add]; exact ftOC_cells_of rs i hi)
  have hf0C : ftOC_cells rs iC = (C ↦₆₄* cw) ∗ emp := by
    rw [sepConj_emp, ftOC_cells_of rs iC hiC, hrC]
  have hpull := ftOC_RX_pull b _ emp iC rs (ftOC_cells rs) 0 a (Nat.zero_le _) (by omega) hf0C
  have hnd' := List.nodup_cons.mp hnd
  obtain ⟨g, hg⟩ := ftOC_RX_cctl b a rs 0 (ftOC_addr rs) cw u (ftOC_upd (ftOC_cells rs) iC emp) hnd'.2 hlen
    (fun j hj hj' => by
      obtain ⟨lw, hlm, hok⟩ := hcc j hj'
      obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hlm
      obtain ⟨hl1, hl0, -⟩ := hok
      have hcj : cw.getD j 0#64 = cw[j] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hai : ftOC_addr rs i = cw[j] := by
        rw [ftOC_addr_of rs i hi, hri]
        exact hcj
      have hne : i ≠ iC := by
        intro e
        apply hnd'.1
        have hc : cw[j] = C := by
          rw [← hai, e, ftOC_addr_of rs iC hiC, hrC]
        rw [← hc]
        exact List.getElem_mem hj
      cases lw with
      | nil => exact absurd hl1 (by simp only [List.length_nil]; omega)
      | cons w ws =>
        have hw : w = BitVec.ofNat 64 u[j].length := by simpa using hl0
        refine ⟨i, ((cw[j] + 8#64) ↦₆₄* ws), Nat.zero_le _, by omega, hai, ?_⟩
        unfold ftOC_upd
        rw [if_neg hne, ftOC_cells_of rs i hi, hri]
        show ((cw.getD j 0#64) ↦₆₄* (w :: ws)) = _
        rw [hcj, hw]
        all_goals rfl)
  exact ⟨ftOC_RX g 0 a b rs, by rw [hrec, hpull, hg]⟩

/-- **The records' bounds**: every record of `RoomRecs a b rs` lies in `[a, b)`. -/
theorem ftOC_recs_bounds (b : BitVec 64) :
    ∀ (rs : List (BitVec 64 × List (BitVec 64))) (a : BitVec 64) (h : Heap), (RoomRecs a b rs).holds h →
      ∀ r ∈ rs, a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat
  | [], _, _, _ => by intro r hr; simp at hr
  | r :: rs, a, h, hh => by
    rw [RoomRecs, pure_sepConj] at hh
    obtain ⟨⟨h1, h2⟩, hh⟩ := hh
    obtain ⟨_, h₂, _, _, _, ⟨_, h₄, _, _, _, hrest⟩⟩ := hh
    have hlt : r.1.toNat + 8 * r.2.length < 2 ^ 64 := Nat.lt_of_le_of_lt h2 b.isLt
    have ha' : (r.1 + BitVec.ofNat 64 (8 * r.2.length)).toNat = r.1.toNat + 8 * r.2.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * r.2.length < 2 ^ 64),
        Nat.mod_eq_of_lt hlt]
    intro r' hr'
    rcases List.mem_cons.mp hr' with e | hr'
    · subst e
      exact ⟨h1, h2⟩
    · have hb := ftOC_recs_bounds b rs _ h₄ hrest r' hr'
      rw [ha'] at hb
      omega

theorem ftOC_recs_eq (a b : BitVec 64) (rs : List (BitVec 64 × List (BitVec 64))) :
    RoomRecs a b rs =
      ⌜∀ r ∈ rs, a.toNat ≤ r.1.toNat ∧ r.1.toNat + 8 * r.2.length ≤ b.toNat⌝ ∗ RoomRecs a b rs := by
  rw [pure_sepConj]
  ext h
  exact ⟨fun hh => ⟨ftOC_recs_bounds b rs a h hh, hh⟩, fun hh => hh.2⟩

variable [XHost] (T : TierI)

/-! ## The ghost's slots after the two calls -/

omit [XHost] in
theorem ftOC_slot4 (g : G T) (v : List TargetMajor) (u : List (List ClassCtor)) (σ2 : RState) (x2 : KImg T.V)
    (φ2 : Nat) (rt2 A C : BitVec 64) :
    slotW T (gMc T g v u σ2 x2 φ2 rt2 A C) 4 = slotW T g 4 := by
  simp [slotW, List.getD_eq_getElem?_getD]

omit [XHost] in
theorem ftOC_slot5 (g : G T) (v : List TargetMajor) (u : List (List ClassCtor)) (σ2 : RState) (x2 : KImg T.V)
    (φ2 : Nat) (rt2 A C : BitVec 64) (hw : g.w.length = 11) :
    slotW T (gMc T g v u σ2 x2 φ2 rt2 A C) 5 = A := by
  simp [slotW, List.getD_eq_getElem?_getD, hw]

omit [XHost] in
theorem ftOC_slot6 (g : G T) (v : List TargetMajor) (u : List (List ClassCtor)) (σ2 : RState) (x2 : KImg T.V)
    (φ2 : Nat) (rt2 A C : BitVec 64) (hw : g.w.length = 11) :
    slotW T (gMc T g v u σ2 x2 φ2 rt2 A C) 6 = C := by
  simp [slotW, List.getD_eq_getElem?_getD, hw]

omit [XHost] in
theorem ftOC_gN5 (g : G T) (A : BitVec 64) (v : List TargetMajor) (hw : g.w.length = 11) :
    slotW T (gN T g A v) 5 = A := by
  simp [slotW, gN, List.getD_eq_getElem?_getD, hw]

theorem ftOC_ftPart_congr (a : IArgs T GA) (g g' : G T) (n : Nat) (hi : BitVec 64)
    (h4 : slotW T g' 4 = slotW T g 4) : ftPart T a g' n hi = ftPart T a g n hi := by
  unfold ftPart
  rw [h4]

omit [XHost] in
theorem ftOC_msEnd_congr (a : IArgs T GA) (g g' : G T) (h5 : slotW T g' 5 = slotW T g 5) :
    msEnd T a g' = msEnd T a g := by
  unfold msEnd
  rw [h5]

theorem ftOC_msPart_congr (a : IArgs T GA) (g g' : G T) (h5 : slotW T g' 5 = slotW T g 5)
    (hms : g'.ms2 = g.ms2) : msPart T a g' = msPart T a g := by
  unfold msPart
  rw [ftOC_msEnd_congr T a g g' h5, h5, hms]

/-! ## `outC` -/

/-- **The records of `madeC .mc` from `MNm`'s parts and the callee's records.** -/
theorem ftOC_core (nd : Nat) (a : IArgs T GA) (g : G T) (v : List TargetMajor) (u : List (List ClassCtor))
    (σ2 : RState) (x2 : KImg T.V) (φ2 : Nat) (rt1 rt2 A : BitVec 64) (s2 : MachineData)
    (hent : EntOK T (P0C T nd) a) (hw11 : g.w.length = 11) (hrt : a.rt.toNat ≤ g.rt.toNat)
    (hrt1 : g.rt.toNat ≤ rt1.toNat) (hrt12 : rt1.toNat ≤ rt2.toNat) (hR2 : IbRoomOK a.rb rt2 a.rl) :
    (⌜A = g.rt ∧ rt1.toNat = msEnd T a (gN T g A v)⌝ ∗ ftPart T a g (kM T a) g.rt ∗ msPart T a (gN T g A v)) ∗
      ctorsOut u s2 rt1 rt2 ⊢
    (P0C T nd).made .mc a (gMc T g v u σ2 x2 φ2 rt2 A s2.regs.rax.toBitVec) := by
  unfold ctorsOut
  rw [sepConj_sepExists]
  refine Entails.sepExists_elim fun rs => ?_
  rw [ftOC_recs_eq rt1 rt2 rs]
  rw [show ∀ (X Y W : SepProp) (φ ψ χ : Prop), (⌜φ⌝ ∗ X ∗ Y) ∗ (⌜ψ⌝ ∗ ⌜χ⌝ ∗ W) =
      ⌜φ⌝ ∗ ⌜ψ⌝ ∗ ⌜χ⌝ ∗ (X ∗ Y ∗ W) from fun X Y W φ ψ χ => by ac_rfl]
  refine Entails.pure_left fun hF => Entails.pure_left fun hCt => Entails.pure_left fun hb => ?_
  obtain ⟨hAg, hm⟩ := hF
  subst hAg
  obtain ⟨cw, hmem, hlen, hcc, hnd2⟩ := hCt
  obtain ⟨R, hRR⟩ := ftOC_split rt1 rt2 _ rs u cw hmem hlen hcc hnd2
  rw [hRR]
  have h4 := ftOC_slot4 T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec
  have h5 := ftOC_slot5 T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec hw11
  have h6 := ftOC_slot6 T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec hw11
  have hN5 := ftOC_gN5 T g g.rt v hw11
  have hmE : msEnd T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec) = rt1.toNat := by
    rw [hm]
    exact ftOC_msEnd_congr T a _ _ (by rw [h5, hN5])
  have hofs : BitVec.ofNat 64 (msEnd T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec)) = rt1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hmE, Nat.mod_eq_of_lt rt1.isLt]
  have hFt : ftPart T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec) (kM T a)
      (slotW T (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec) 5) = ftPart T a g (kM T a) g.rt := by
    rw [h5]
    exact ftOC_ftPart_congr T a _ _ _ _ h4
  have hMs : msPart T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec) = msPart T a (gN T g g.rt v) :=
    ftOC_msPart_congr T a _ _ (by rw [h5, hN5]) rfl
  obtain ⟨s0, -, hacc⟩ := hent
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc.2.1.2.2.2
  have hrl : rt2.toNat ≤ a.rl.toNat := hR2.le2
  have hbC := hb _ hmem
  have hrd : ∀ (e : BitVec 64) (n : Nat), rt1.toNat ≤ e.toNat → e.toNat + n ≤ rt2.toNat → RdOK e n := by
    intro e n h1 h2
    refine RdOK.within_wr hwr ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  show _ ⊢ ccMade T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec)
    (callsPart T a (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec) rt2)
  unfold ccMade callsPart ctRest
  refine Entails.sepExists_right cw ?_
  refine Entails.pure_right ⟨hlen, ?_, ?_⟩ ?_
  · rw [h6]
    exact hrd _ _ hbC.1 hbC.2
  · intro c hc
    obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hc
    obtain ⟨lw, hlm, hok⟩ := hcc j (by omega)
    have hbl := hb _ hlm
    have hgd : cw.getD j 0#64 = c := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hcj]
    rw [hgd] at hbl
    have hb1 : rt1.toNat ≤ c.toNat := hbl.1
    have hb2 : c.toNat + 8 * lw.length ≤ rt2.toNat := hbl.2
    have hl1 : lw.length = 1 + 3 * u[j].length := hok.1
    exact hrd _ _ hb1 (by omega)
  have hct' : (gMc T g v u σ2 x2 φ2 rt2 g.rt s2.regs.rax.toBitVec).ctors = u := rfl
  rw [h6, hFt, hMs, hct']
  refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (Entails.sepExists_right rs (Entails.sepExists_right R
      (Entails.pure_right ⟨?_, ?_, ?_, ?_, ?_⟩ (entails_refl R))))))))
  · exact Entails.of_eq (by ac_rfl)
  · rw [hmE]
    exact hrt12
  · rw [hofs]
    refine hwr.within ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · exact ⟨cw, hmem, hlen, hcc, hnd2⟩
  · exact hmem
  · rw [hofs]
    exact Entails.of_eq hRR.symm

/-- **`outC` at `P0C T nd`**, exactly the field's type, from `hsC` (the callee's out is
`ctorsOut`) and `hOZ` (the call's parts and frame give `xcells` and `MNm`'s parts back). -/
theorem ftOC_outC (nd : Nat) (a : IArgs T GA) {αC ζC : Type} (sC : ISig αC (List (List ClassCtor)))
    (xC : BitVec 64 → List TargetMajor → BitVec 64 → αC)
    (OC RC ZC : G T → List TargetMajor → BitVec 64 → BitVec 64 → ζC → SepProp)
    (hsC : ∀ x u s rt rt', sC.out x u s rt rt' ⊢ ctorsOut u s rt rt')
    (hOZ : ∀ (g : G T) (v : List TargetMajor) (A rt1 : BitVec 64) (z : ζC), g.j = kM T a →
      EntOK T (P0C T nd) a → g.w.length = 11 →
      SatImp ((OC g v A rt1 z ∗ RC g v A rt1 z) ∗ ZC g v A rt1 z)
        ((P0C T nd).sig.xcells a.a ∗ (⌜A = g.rt ∧ rt1.toNat = msEnd T a (gN T g A v)⌝ ∗
          ftPart T a g (kM T a) g.rt ∗ msPart T a (gN T g A v)))) :
    ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (rt1 : BitVec 64) (u : List (List ClassCtor))
      (σ2 : RState) (s2 : MachineData) (rt2 : BitVec 64) (x2 : KImg T.V) (φ2 : Nat) (A C : BitVec 64) (z : ζC),
      g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
      C = s2.regs.rax.toBitVec →
      g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → rt1.toNat ≤ rt2.toNat →
      IbRoomOK a.rb rt1 a.rl → IbRoomOK a.rb rt2 a.rl →
      SatImp ((OC g v A rt1 z ∗ RC g v A rt1 z) ∗ sC.out (xC (g.w.getD 4 0#64) v A) u s2 rt1 rt2 ∗ ZC g v A rt1 z)
        ((P0C T nd).sig.xcells a.a ∗ (P0C T nd).made .mc a (gMc T g v u σ2 x2 φ2 rt2 A C)) := by
  intro g v σ1 rt1 u σ2 s2 rt2 x2 φ2 A C z hjk hent _ _ hC hw11 hrt hrt1 hrt12 _ hR2
  subst hC
  refine SatImp.trans (ConLecheX86.F2.Prove.F11.Dgen.RFt.SatImp.of_entails (B := ((OC g v A rt1 z ∗ RC g v A rt1 z) ∗ ZC g v A rt1 z) ∗
    sC.out (xC (g.w.getD 4 0#64) v A) u s2 rt1 rt2) (Entails.of_eq (by ac_rfl))) ?_
  refine SatImp.trans (SatImp.frame _ (hOZ g v A rt1 z hjk hent hw11)) (ConLecheX86.F2.Prove.F11.Dgen.RFt.SatImp.of_entails ?_)
  rw [sepConj_assoc]
  refine sepConj_mono_right (SepProp.entails_trans (sepConj_mono_right (hsC _ u s2 rt1 rt2)) ?_)
  exact ftOC_core T nd a g v u σ2 x2 φ2 rt1 rt2 A s2 hent hw11 hrt hrt1 hrt12 hR2

/-- `ftOC_outC` has exactly the type of the field `Laws.outC` (checked against a structure value `L`). -/
example (nd : Nat) (a : IArgs T GA) {αN αC ζN ζC : Type} (sN : ISig αN (List TargetMajor))
    (mN : αN → EnvV → RM (List TargetMajor)) (sC : ISig αC (List (List ClassCtor)))
    (mC : αC → EnvV → RM (List (List ClassCtor))) {xaC : IArgs T αC → Prop}
    (L : Laws T (P0C T nd) a sN mN sC mC ζN ζC xaC)
    (hsC : ∀ x u s rt rt', sC.out x u s rt rt' ⊢ ctorsOut u s rt rt')
    (hOZ : ∀ (g : G T) (v : List TargetMajor) (A rt1 : BitVec 64) (z : ζC), g.j = kM T a →
      EntOK T (P0C T nd) a → g.w.length = 11 →
      SatImp ((L.OC g v A rt1 z ∗ L.RC g v A rt1 z) ∗ L.ZC g v A rt1 z)
        ((P0C T nd).sig.xcells a.a ∗ (⌜A = g.rt ∧ rt1.toNat = msEnd T a (gN T g A v)⌝ ∗
          ftPart T a g (kM T a) g.rt ∗ msPart T a (gN T g A v)))) :
    type_of% L.outC :=
  ftOC_outC T nd a sC L.xC L.OC L.RC L.ZC hsC hOZ

/-! ## The case `C ∈ cw` -/

end ConLecheX86.F2.Prove.F11.Dgen.RFt
