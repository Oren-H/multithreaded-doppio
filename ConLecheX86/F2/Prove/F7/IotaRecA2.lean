import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.IotaRecA2Model
import ConLecheX86.F2.Prove.F7.IotaRecA2Aux
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.ProofIrrel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.FactsBits
import ConLecheX86.F2.Prove.Env.FactsLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaRec

open_if_ns ConLecheX86.F2.Prove.F7

/-- Pick a factor out of a right-nested `∗` chain. -/
local macro "xpick" : tactic =>
  `(tactic| with_reducible repeat' (first | exact hpick_lhere | exact hpick_rhere | apply hpick_right |
      apply hpick_left))

section Pick

variable [XHost]

theorem heq_lhere {X B : SepProp} : (X ∗ B) = X ∗ B := rfl

theorem heq_rhere {A X : SepProp} : (A ∗ X) = X ∗ A := SepProp.sepConj_comm _ _

theorem heq_right {A B X FB : SepProp} (h : B = X ∗ FB) : (A ∗ B) = X ∗ (A ∗ FB) := by
  rw [h, SepProp.sepConj_left_comm]

/-- **The recursor's area is a factor of the environment's cells, as an equality**: whichever of the two
areas (`RecArea`) the recursor's list base names, `EnvCells` is its words times a rest. -/
theorem envCells_eq (S : BitVec 64) {en : EnvImg} {base : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (h : RecArea en base ws lim) : ∃ F : SepProp, EnvCells S en = (base ↦₆₄* ws) ∗ F := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨_, by delta EnvCells
                 exact heq_right (heq_right (heq_right (heq_right (heq_right (heq_right
                   (heq_right (heq_right heq_lhere)))))))⟩
  · exact ⟨_, by delta EnvCells
                 exact heq_right (heq_right (heq_right (heq_right (heq_right (heq_right
                   (heq_right (heq_right (heq_right (heq_right heq_rhere)))))))))⟩

/-- **The recursor's area is a factor of the environment's cells**: whichever of the two areas
(`RecArea`) the recursor's list base names, its words are one `↦₆₄*` factor of `EnvCells`. -/
theorem envCells_pick (S : BitVec 64) {en : EnvImg} {base : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (h : RecArea en base ws lim) : ∃ F : SepProp, EnvCells S en ⊢ (base ↦₆₄* ws) ∗ F := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨_, by delta EnvCells; xpick⟩
  · exact ⟨_, by delta EnvCells; xpick⟩

/-- A 4-byte read inside an area's words, from the area's write fact. -/
theorem rd_in_area {base : BitVec 64} {ws : List (BitVec 64)} (hacc : WrOK base (8 * ws.length))
    (hlen : 8 * ws.length < 2 ^ 64) {j o : Nat} (hj : j < ws.length) (ho : o + 4 ≤ 8) :
    RdOK (base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) 4 := by
  refine RdOK.within_wr hacc ?_
  have e : base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o - base = BitVec.ofNat 64 (8 * j + o) := by
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Pick

section Model

/-- **The spine's length and its arguments**: where `numArgsS` counts, `appArgsAccS` collects, and the count is
the list's length (both recursions walk the same `app` chain). -/
theorem numArgs_appArgs {st : Store} :
    ∀ {h : Handle} {m n : Nat} {acc : List Handle}, Red.numArgsS st h n = some m →
      ∃ L, Red.appArgsAccS st h acc = some L ∧ L.length + n = m + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n acc hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          obtain ⟨L, hL, hlen⟩ := ih f hf (acc := a :: acc) hr
          refine ⟨L, ?_, ?_⟩
          · rw [Red.appArgsAccS, hv]; simpa only [hf, if_true] using hL
          · simp only [List.length_cons] at hlen; omega
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        refine ⟨acc, ?_, by omega⟩
        rw [Red.appArgsAccS, hv]
        cases v <;> first | exact (hna _ _ rfl).elim | rfl

/-- **The spine's length is at most the head's handle**: every step of `numArgsS` goes to a strictly smaller
handle, so the count is bounded by the node (and so by `2 ^ 32`, through `LiveE.lt32`). -/
theorem numArgs_le {st : Store} :
    ∀ {h : Handle} {m n : Nat}, Red.numArgsS st h n = some m → m ≤ h + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          have h2 : f + 1 ≤ h := hf
          have h3 : m ≤ f + (n + 1) := ih f hf hr
          refine Nat.le_trans h3 ?_
          rw [Nat.add_comm n 1, ← Nat.add_assoc]
          exact Nat.add_le_add_right h2 n
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        rw [hm]
        exact Nat.le_add_left n h

/-- Frame word `k` after a write into it. -/
theorem slot_set {fr : List (BitVec 64)} {k : Nat} (hk : k < fr.length) (v : BitVec 64) :
    slot (fr.set k v) k = v := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_set_self, List.length_set, hk, if_pos,
    Option.getD_some]

/-- Another frame word after a write. -/
theorem slot_set_ne {fr : List (BitVec 64)} {j k : Nat} (h : j ≠ k) (v : BitVec 64) :
    slot (fr.set k v) j = slot fr j := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_set_ne h.symm]

/-- The entry block's frame words survive a write into words 8..23. -/
theorem frE_set [XHost] {a : IRA} {img : StoreImg2} {en : EnvImg} {fr : List (BitVec 64)}
    (h : FrE a img en fr) {k : Nat} (hk : 8 ≤ k) (hk' : k ≤ 23) (v : BitVec 64) :
    FrE a img en (fr.set k v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h24, ⟨q, hq1, hq2⟩, h26⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨q, ?_, hq2⟩, ?_⟩ <;>
    rw [slot_set_ne (by omega)] <;>
    first
      | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
      | exact h24 | exact hq1 | exact h26

end Model

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- **The cut table of region A2**: ONE cut, the rule loop's head `iota_rec__rule`, at the scan position `i`.
Nothing of the ghost record changes while the scan runs (no node is made, no word is written), so `g` is a
parameter of the table and not of the cut; the measure is the number of rules left. The assertion is `XA2`'s,
its memory part apart. -/
def cutsA2 (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Cuts Nat where
  lab _ := "iota_rec__rule"
  pre i s := InPre W K n x t g s ∧ FrA g ∧ MA x.x.env g ∧ MN g ∧ g.sp = fb t ∧ g.σc = g.σ₁ ∧
    (Red.peelPisS x.σ.store (x.a.mI + 1) x.a.cv.type).isSome = true ∧
    prepareMajorHF2 x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.isK x.a.rules ((argsA x.a).getD x.a.mI 0) x.σ =
      .ok (.ctor g.major g.cj g.usj g.cvj g.cnP g.nF g.induct, g.σ₁) ∧
    i ≤ x.a.rules.length ∧ s.regs.rcx.toBitVec.toNat = x.a.rules.length - i ∧
    s.regs.rsi.toBitVec = x.a.base + BitVec.ofNat 64 (8 * (rulesOff g.aws g.ro + 2 * i)) ∧
    s.regs.rdx.toBitVec.toNat = g.cj ∧ (∀ rl ∈ x.a.rules.take i, rl.ctor ≠ g.cj)
  mem _ _ m := m ⊨ InMem W x R ra t g emp
  meas i _ := x.a.rules.length - i

/-- The base's cut `XA2` is this table's assertion at `i`. -/
theorem cutsA2_P (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (s : MachineData)
    (h : XA2 W K n x R ra t g i s) : (cutsA2 W K n x R ra t g).P i s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hm⟩

set_option maxHeartbeats 40000000 in
/-- **The region A2**: from the rule loop's head to `iota_rec__nocert` (the rule found, its arguments in the
buffer, `r12` the level count) or `iota_rec__none`, the two stack guards aside. -/
theorem r_A2 {k : Nat} (hk : XInfixAt code k) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hB : ∀ g' s, XB W K n x R ra t g' s →
      Runs (Kraken.Labels.label! "iota_rec__nocert") s (Post W K n x R ra t))
    (hN : ∀ g' s, XN W K n x R ra t g' s →
      Runs (Kraken.Labels.label! "iota_rec__none") s (Post W K n x R ra t))
    (i : Nat) : (cutsA2 W K n x R ra t g).Region (Post W K n x R ra t) i := by
  xenter hk
  obtain ⟨hin, hfa, hma, hmn, hsp, hst, hpeel, hpm, hile, hrcx, hrsi, hrdx, hpfx⟩ := hpre
  have hcj32 : g.cj < 2 ^ 32 := hmn.1
  have hin' := hin
  obtain ⟨hET, hbp, hrsp, h14, h15, hdf, hkept, hal, hlo, hle, hrep, hgeo, hext, hphi, hext_pk, hfrlen, hfrE,
    hrecA⟩ := hin'
  have hregs : ConLecheX86.F2.Prove.F7.IRA.regs x.σ x.a t := hET.2.2.1.1.2.2.1
  have hmI : x.a.mI < (argsA x.a).size := by
    have h := hregs.2.2.2.2.2.2.2.2.1
    show x.a.mI < (hs x.a.vs).toArray.size
    simp only [List.size_toArray, hs, List.length_map]
    omega
  xrunH hk stops ["iota_rec__none", "iota_rec__nocert"]
  case ht =>
    have hc : s.regs.rcx.toBitVec = 0#64 := by assumption
    have hi : x.a.rules.length ≤ i := by
      have h0 : x.a.rules.length - i = 0 := by rw [← hrcx, hc]; rfl
      omega
    have hfind : x.a.rules.find? (fun r' => r'.ctor == g.cj) = none := by
      rw [List.find?_eq_none]
      intro r hr
      simp only [beq_iff_eq, Bool.not_eq_true, beq_eq_false_iff_ne]
      exact hpfx r (by rwa [List.take_of_length_le hi])
    refine exit_runs (fun m' hm' => Runs.mono (hN g _ ?_) (fun st h => Or.inl h))
    refine ⟨?_, ?_, ?_⟩
    · exact hin
    · show theRun W K n x x.σ = _
      rw [hst]
      exact run_norule hpeel hmI hpm hfind
    · show m' ⊨ _
      have h0 : (fb t).toNat - g.sp.toNat = 0 := by rw [hsp]; omega
      rw [h0, memRegion_zero]
      exact hm'
  case h.hf =>
    have hc : ¬ (s.regs.rcx.toBitVec = 0#64) := by
      have h := (by assumption : (s.regs.rcx.toBitVec == 0#64) = false)
      simpa using h
    have hlt : i < x.a.rules.length := by
      rcases Nat.lt_or_ge i x.a.rules.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrcx]; show x.a.rules.length - i = 0; omega)) hc
    obtain ⟨hb, hR, hcrec⟩ := hrecA
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    obtain ⟨F0, hF0⟩ := envCells_pick x.S hb
    have hrd : ∀ (j o : Nat), j < g.aws.length → o + 4 ≤ 8 →
        MemRd (SepProp.Satisfies (InMem W x R ra t g emp))
          (x.a.base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o) .W32
          ((g.aws.getD j 0#64 >>> (8 * o)).setWidth 32) := by
      intro j o hj ho
      refine MemRd.of_words64_word (F := ?F) ?hent ho hj
      case hent =>
       delta InMem KCells
       rw [henv]
       exact hpick_left (hpick_right (hpick_right (hpick_left hF0)))
    have hrep' : EnvRep g.σc.store x.fe g.xc.img g.xc.env := hrep.2.2.1.1
    rw [henv] at hrep'
    have hwr : WrOK x.a.base (8 * g.aws.length) := by
      have hacc1 : EnvAcc x.x.env := hET.2.2.2.1.1.2.2.1
      rcases hb with ⟨hbase, hws, _⟩ | ⟨hbase, hws, _⟩
      · rw [hbase, hws]; exact hacc1.1
      · rw [hbase, hws]; exact hacc1.2.2.2
    have hawsl : 8 * g.aws.length < 2 ^ 64 := by
      rcases hb with ⟨_, hws, _⟩ | ⟨_, hws, _⟩
      · rw [hws]; have := hrep'.eb_geom.1; have := hrep'.eb_geom.2; omega
      · rw [hws]; have := hrep'.rb_geom.2; omega
    have halim : g.alim ≤ g.aws.length := by
      rcases hb with ⟨_, hws, hlim⟩ | ⟨_, hws, hlim⟩
      · rw [hws, hlim]; exact hrep'.et_le
      · rw [hws, hlim]; exact hrep'.rt_le
    have hrule : RuleAt g.aws g.alim (rulesOff g.aws g.ro + 2 * i) x.a.rules[i] := recAt_rule hcrec i hlt
    have hj2 : rulesOff g.aws g.ro + 2 * i + 2 ≤ g.alim := ruleAt_lt hrule
    have hjlt : rulesOff g.aws g.ro + 2 * i < g.aws.length := by omega
    have hrd0 := hrd (rulesOff g.aws g.ro + 2 * i) 0 hjlt (by omega)
    have hacc0 := rd_in_area hwr hawsl hjlt (o := 0) (by omega)
    have e0 : x.a.base + BitVec.ofNat 64 (8 * (rulesOff g.aws g.ro + 2 * i)) + BitVec.ofNat 64 0
        = s.regs.rsi.toBitVec := by rw [hrsi]; bv_omega
    rw [e0] at hrd0 hacc0
    xrunH hk stops ["iota_rec__none", "iota_rec__nocert"]
    case h.hf.h.h =>
      have hcmp : (BitVec.setWidth 32 s.regs.rdx.toBitVec ==
          BitVec.setWidth 32 (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64 >>> 0)) = false := by assumption
      have hne : x.a.rules[i].ctor ≠ g.cj := by
        intro heq
        rw [beq_eq_false_iff_ne] at hcmp
        refine hcmp (BitVec.eq_of_toNat_eq ?_)
        have hc := ruleAt_ctor hrule
        have hlt32 : x.a.rules[i].ctor < 2 ^ 32 := by rw [← hc]; exact Nat.mod_lt _ (by decide)
        have hw : ((g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64) >>> 0).toNat
            = (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64).toNat := by simp
        have hc2 : (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64).toNat % 2 ^ 32 = x.a.rules[i].ctor := by
          rw [← hc]; simp [ConLecheX86.Prove.Store.fld]
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdx, hw]
        have heqN : (x.a.rules[i].ctor : Nat) = (g.cj : Nat) := heq
        have hlt32N : (x.a.rules[i].ctor : Nat) < 2 ^ 32 := hlt32
        have hc2N : (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64).toNat % 2 ^ 32
            = (x.a.rules[i].ctor : Nat) := hc2
        have hcjlt : (g.cj : Nat) < 2 ^ 32 := heqN ▸ hlt32N
        rw [Nat.mod_eq_of_lt hcjlt]
        exact (hc2N.trans heqN).symm
      refine exit_cut (i + 1) rfl (fun m' hm' => ⟨⟨?_, hfa, hma, hmn, hsp, hst, hpeel, hpm, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩)
      · exact hin
      · omega
      · show (s.regs.rcx.toBitVec - 1#64).toNat = x.a.rules.length - (i + 1)
        have h1 : 1 ≤ s.regs.rcx.toBitVec.toNat := by
          rcases Nat.eq_zero_or_pos s.regs.rcx.toBitVec.toNat with h0 | h0
          · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hc
          · exact h0
        have h2 := s.regs.rcx.toBitVec.isLt
        rw [BitVec.toNat_sub]
        show (2 ^ 64 - 1 + s.regs.rcx.toBitVec.toNat) % 2 ^ 64 = _
        rw [hrcx] at h1 ⊢
        omega
      · show s.regs.rsi.toBitVec + 16#64 = _
        rw [hrsi]
        have : 8 * (rulesOff g.aws g.ro + 2 * (i + 1)) = 8 * (rulesOff g.aws g.ro + 2 * i) + 16 := by omega
        rw [this]
        bv_omega
      · exact hrdx
      · exact prefix_all_succ hpfx hlt hne
      · exact hm'
      · show x.a.rules.length - (i + 1) < x.a.rules.length - i
        omega
    case ht =>
      have hcmp : BitVec.setWidth 32 s.regs.rdx.toBitVec
          = BitVec.setWidth 32 (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64 >>> 0) := by assumption
      have heq : x.a.rules[i].ctor = g.cj := by
        have hcc := ruleAt_ctor hrule
        have hc2 : (g.aws.getD (rulesOff g.aws g.ro + 2 * i) 0#64).toNat % 2 ^ 32 = x.a.rules[i].ctor := by
          rw [← hcc]; simp [ConLecheX86.Prove.Store.fld]
        have hw := congrArg BitVec.toNat hcmp
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrdx] at hw
        have hw2 : (g.cj : Nat) % 2 ^ 32 = x.a.rules[i].ctor := by
          rw [hw]; simpa using hc2
        rw [Nat.mod_eq_of_lt hcj32] at hw2
        exact hw2.symm
      have hfound : x.a.rules.find? (fun r' => r'.ctor == g.cj) = some x.a.rules[i] :=
        find?_some_of_prefix hpfx hlt heq
      obtain ⟨L, hL, hLlen⟩ := numArgs_appArgs (acc := []) hfa.2.2.2.2.2
      rw [List.length_nil, Nat.add_zero, Nat.add_zero] at hLlen
      obtain ⟨FA, hEA⟩ := envCells_eq x.S hb
      have hbaseN : x.a.base.toNat + 8 * g.aws.length ≤ 2 ^ 64 := by
        rcases hb with ⟨hb1, hb2, -⟩ | ⟨hb1, hb2, -⟩
        · rw [hb1, hb2]; exact hrep'.eb_geom.2
        · rw [hb1, hb2]; exact Nat.le_of_lt hrep'.rb_geom.2
      have hnw : x.a.base.toNat + 8 * (rulesOff g.aws g.ro + 2 * i) < 2 ^ 64 := by omega
      have hsiN := ConLecheX86.Prove.F7.IotaRec.Aux.rsi_toNat hrsi hnw
      have hrdA : RdOK x.a.base (8 * g.aws.length) := RdOK.of_wr hwr
      have harea : StackArea x.lo t.regs.rsp.toBitVec := hET.2.2.2.1.2.2
      have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hET.2.2.1.1.2.2.2.2.2.2.1
      have h248 : x.lo.toNat + 248 ≤ t.regs.rsp.toBitVec.toNat := by
        have hl := hET.2.2.2.2
        unfold cStackSlack at hslack
        omega
      have hfbN : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 248 := by
        have hr := t.regs.rsp.toBitVec.isLt
        unfold fb
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
      have hfrw : WrOK (fb t) 216 := by
        have hl := x.lo.isLt
        refine harea.2.2.within ?_
        rw [BitVec.toNat_sub, hfbN]
        omega
      delta InMem KCells Frame KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
      rw [henv]
      dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
      rw [hEA]
      have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hET.2.2.1.1.1
      rw [← hbp] at hfrw ⊢
      rw [← hS]
      have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hET.2.2.2.1.1.1.1
      have hc4 : s.regs.rsi.toBitVec.toNat + 4 < 2 ^ 64 := by rw [hsiN]; omega
      have hix : (s.regs.rsi.toBitVec + 4#64 - x.a.base).toNat
          = 8 * (rulesOff g.aws g.ro + 2 * i) + 4 := ConLecheX86.Prove.F7.IotaRec.Aux.ix_hi hsiN hc4
      have hnfN : ∀ nn : Nat, nn = 8 * (rulesOff g.aws g.ro + 2 * i) + 4 →
          (BitVec.setWidth 64 (BitVec.setWidth 32
            (g.aws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat = x.a.rules[i].nfields :=
        fun nn hn => (ConLecheX86.Prove.F7.IotaRec.Aux.hi32_read g.aws _ hn).trans (ruleAt_nfields hrule)
      xrunH hk stops ["iota_rec__none", "iota_rec__nocert"]
      case ht =>
        rename_i hcmp
        obtain ⟨nfv, hnf1, hnf2⟩ : ∃ nfv : BitVec 64,
            BitVec.setWidth 64 (BitVec.setWidth 32
              (g.aws.getD ((s.regs.rsi.toBitVec + 4#64 - x.a.base).toNat / 8) 0#64 >>>
                (8 * ((s.regs.rsi.toBitVec + 4#64 - x.a.base).toNat % 8)))) = nfv ∧
            nfv.toNat = x.a.rules[i].nfields := ⟨_, rfl, hnfN _ hix⟩
        rw [hnf1] at hv hcmp ⊢
        have h13 : ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).getD 13 0#64 = slot g.fr 13 := by
          show slot _ 13 = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega)]
        have h16 : ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).getD 16 0#64 = slot g.fr 16 := by
          show slot _ 16 = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega)]
        rw [h13] at hv
        rw [h16] at hcmp
        have hne : ¬ (v = slot g.fr 16) := by simpa using hcmp
        have hsz : L.length ≠ g.cnP + x.a.rules[i].nfields := by
          intro he
          refine hne (BitVec.eq_of_toNat_eq ?_)
          have hcn : (slot g.fr 13).toNat = g.cnP := hfa.2.2.2.2.1
          have h16lt := (slot g.fr 16).isLt
          rw [hLlen] at he
          have hlt : g.cnP + x.a.rules[i].nfields < 2 ^ Width.W64.bits := by
            show _ < 2 ^ 64
            rw [← he]; exact h16lt
          rw [← hv, BitVec.toNat_add, hcn, hnf2, he]
          exact Nat.mod_eq_of_lt hlt
        refine exit_runs (fun m' hm' => Runs.mono (hN
          { g with fr := (g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv } _ ?_) (fun st h => Or.inl h))
        refine ⟨⟨hET, hbp, hrsp, h14, h15, hdf, hkept, hal, hlo, hle, hrep, hgeo, hext, hphi, hext_pk, ?_, ?_,
          ⟨hb, hR, hcrec⟩⟩, ?_, ?_⟩
        · show ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).length = 27
          rw [List.length_set, List.length_set]; exact hfrlen
        · exact frE_set (frE_set hfrE (by omega) (by omega) _) (by omega) (by omega) _
        · show theRun W K n x x.σ = _
          rw [hst]
          exact run_km hpeel hmI hpm hfound hL hsz
        · show m' ⊨ _
          have h0 : (fb t).toNat - g.sp.toNat = 0 := by rw [hsp]; omega
          rw [h0, memRegion_zero]
          delta InMem KCells Frame KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
          rw [henv]
          dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
          rw [hEA, ← hbp, ← hS]
          xsep hm'
      all_goals (try (xend
                      exact ConLecheX86.F2.Prove.F7.IotaRec.Aux.out_exhausted W K n x R ra t _ h14 h15 hdf hkept (by xanyR hm)))
      rename_i v2 hv2 hsize v1 hv1 af hguard1 hguard2 vd hvd
      obtain ⟨nfv, hnf1, hnf2⟩ : ∃ nfv : BitVec 64,
          BitVec.setWidth 64 (BitVec.setWidth 32
            (g.aws.getD ((s.regs.rsi.toBitVec + 4#64 - x.a.base).toNat / 8) 0#64 >>>
              (8 * ((s.regs.rsi.toBitVec + 4#64 - x.a.base).toNat % 8)))) = nfv ∧
          nfv.toNat = x.a.rules[i].nfields := ⟨_, rfl, hnfN _ hix⟩
      rw [hnf1] at hv2 hsize hv1 hvd hv ⊢
      have h16 : ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).getD 16 0#64 = slot g.fr 16 := by
        show slot _ 16 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega)]
      rw [h16] at hsize hv1
      subst hv1
      generalize hv1 : slot g.fr 16 * 4#64 + 15#64 = v1 at *
      have h16' : (((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).getD 16 0#64 = slot g.fr 16 := by
        show slot _ 16 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega)]
      have h8' : (((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).getD 8 0#64 = slot g.fr 8 := by
        show slot _ 8 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega)]
      rw [h16'] at hv
      rw [h8'] at hvd
      have hkm : (slot g.fr 16).toNat = L.length := hLlen.symm
      have h13 : ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).getD 13 0#64 = slot g.fr 13 := by
        show slot _ 13 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega)]
      rw [h13] at hv2
      have hcnp32 : g.cnP < 2 ^ 32 := by
        obtain ⟨cws, clim, oc, hca, hCj, hcrecC⟩ := crecAt_area hma.1
        have h := hcrecC.2.2.2.2.2.2.1
        rw [← h]; exact fld_lt32 _ _
      have hszeq : L.length = g.cnP + x.a.rules[i].nfields := by
        have hnf32 : x.a.rules[i].nfields < 2 ^ 32 := ruleAt_nfields_lt hrule
        have hcn : (slot g.fr 13).toNat = g.cnP := hfa.2.2.2.2.1
        have h := congrArg BitVec.toNat (hv2.trans hsize)
        rw [BitVec.toNat_add, hcn, hnf2, hkm] at h
        rw [← h]
        refine Nat.mod_eq_of_lt ?_
        show g.cnP + x.a.rules[i].nfields < 2 ^ 64
        omega
      have hmajor32 : g.major < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 (hst ▸ hrep.1.wf2) hma.2.1
      have hkmle : L.length ≤ g.major := by
        have h := numArgs_le (st := g.σ₁.store) hfa.2.2.2.2.2
        rw [← hkm]; omega
      have hkm32 : L.length < 2 ^ 32 := Nat.lt_of_le_of_lt hkmle hmajor32
      have hkm15 : 4 * L.length + 15 < 2 ^ 64 := by
        have h1 : L.length < 2 ^ 32 := hkm32
        omega
      have hcv : v1 &&& 18446744073709551600#64 = BitVec.ofNat 64 (rnd16 L.length) := by
        rw [← hv1]; exact ConLecheX86.F2.Prove.F7.IotaRec.Aux.rnd16_bv hkm15 hkm
      have hlimle : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard1; exact hguard1
      have hrnd16lt : rnd16 L.length < 2 ^ 64 := by have := ConLecheX86.F2.Prove.F7.IotaRec.Aux.rnd16_lt L.length; omega
      have hrnd16ge := ConLecheX86.F2.Prove.F7.IotaRec.Aux.rnd16_ge L.length
      have hrspN : s.regs.rsp.toBitVec.toNat = g.sp.toNat := by rw [hrsp]
      have hguard : rnd16 L.length ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard2
        rw [hcv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnd16lt, BitVec.toNat_sub] at hguard2
        have hl := x.lim.isLt
        have hr := s.regs.rsp.toBitVec.isLt
        omega
      have hslack' : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hslack
      have hroom : x.lo.toNat + rnd16 L.length ≤ s.regs.rsp.toBitVec.toNat := by
        unfold cStackSlack at hslack'; omega
      rw [← hrsp]
      refine ConLecheX86.F2.Prove.F7.IotaRec.Aux.wpS_bufCarve (km := L.length) hroom hcv
        (hpick_right (hpick_right (hpick_right (hpick_right hpick_lhere)))) ?hw
      intro cs hcs
      have hS' : s.regs.r14.toBitVec = x.S := hS
      have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hET.2.2.1.1.2.1
      have h248 : (248#64).toNat = 248 := rfl
      have htrsp := hET.2.2.2.2
      have hfbN : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 248 := by
        show (t.regs.rsp.toBitVec - 248#64).toNat = _
        rw [BitVec.toNat_sub, h248]
        have h2 := t.regs.rsp.toBitVec.isLt
        unfold cStackSlack at hslack'
        omega
      have hBN : (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
          = s.regs.rsp.toBitVec.toNat - rnd16 L.length := by
        rw [hcv, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrnd16lt]
        have h2 := s.regs.rsp.toBitVec.isLt
        omega
      have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat := by
        unfold cStackSlack at hslack'; omega
      have hBle : (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
          ≤ t.regs.rsp.toBitVec.toNat := by
        unfold cStackSlack at hslack'; omega
      have hbufN : (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat + 4 * L.length
          ≤ 2 ^ 64 := by
        have h2 := s.regs.rsp.toBitVec.isLt
        omega
      have halB : (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat % 16 = 0 := by
        have hm := ConLecheX86.F2.Prove.F7.IotaRec.Aux.rnd16_mod L.length
        omega
      have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
        rw [hrsp, hsp]
        refine harea.below (n := 248) ?_
        unfold cStackSlack at hslack'; omega
      have hrdi : vd.toNat = g.major := by
        rw [← hvd, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hfa.1]
        rw [Nat.mod_eq_of_lt hmajor32]
        exact Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le hmajor32 (Nat.pow_le_pow_right (by omega) (by omega)))
      refine wpS_callSpineFill (ConLecheX86.F2.Prove.F7.KView.withEnv W) (by xtgt) hsf x g.xc g.σc g.φc (BufCells x.a.buf x.a.vs) g.major
        (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)) L.length cs
        (F := memRegion (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)
              + BitVec.ofNat 64 (4 * cs.length)) (rnd16 cs.length - 4 * cs.length) ∗
            ((s.regs.rbp.toBitVec ↦₆₄* ((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
                (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))) ∗ Saved t ra ∗ R))
        ?hmem hS' h15' hrdi rfl ?hrdx ?he ?hk hcs hbufN
        (ConLecheX86.F2.Prove.F7.IotaRec.Aux.buf_wr hareaS hcv hroom) hrep (ConLecheX86.F2.Prove.F7.KAcc.of_geom hET.2.2.2.1.1 hgeo)
        (ConLecheX86.F2.Prove.F7.IotaRec.Aux.call_harea harea hlo8 hBle) hlo8 halB hdf ?hret
      case hmem =>
        delta KAt KCells KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell Buf BufCells
        rw [henv]
        dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
        rw [hEA, ← hS]
        xent
      case hrdx => rw [← hv]; exact hkm
      case he => rw [hst]; exact hma.2.1
      case hk => rw [hst, ← hkm]; exact hfa.2.2.2.2.2
      case hret =>
      intro s' args hargs
      have hargsL : args = L := by
        rw [hst] at hargs
        exact Option.some.inj (hargs.symm.trans hL)
      subst hargsL
      delta KAt KCells KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell BufCells
      rw [henv]
      dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
      rw [hEA, ← hS]
      xrun hk stops ["iota_rec__nocert"]
      have h12 : (((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).getD 12 0#64
          = s.regs.rsi.toBitVec := by
        show slot _ 12 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega)]
        exact slot_set (by rw [hfrlen]; omega) _
      rw [h12] at hv
      rw [← hv]
      have hc12 : s.regs.rsi.toBitVec.toNat + 12 < 2 ^ 64 := by rw [hsiN]; omega
      have hix12 : (s.regs.rsi.toBitVec + 12#64 - x.a.base).toNat
          = 8 * (rulesOff g.aws g.ro + 2 * i) + 12 :=
        ConLecheX86.Prove.Env.FactsOk.idx_add_sub (c := 12) hsiN hc12
      have hfoff : ∀ nn : Nat, nn = 8 * (rulesOff g.aws g.ro + 2 * i) + 12 →
          (BitVec.setWidth 64 (BitVec.setWidth 32
            (g.aws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat
            = fld (g.aws.getD (rulesOff g.aws g.ro + 2 * i + 1) 0) 32 32 :=
        fun nn hn => ConLecheX86.Prove.F7.IotaRec.Aux.hi32_read g.aws _ (by omega)
      have hfire := ruleAt_fire hrule
      have hwfst : g.σ₁.store.WF2 := hst ▸ hrep.1.wf2
      have hlive : ∀ u ∈ args, LiveE g.σ₁.store u :=
        appArgs_live hwfst hL (fun u hu => by cases hu)
      have hhs : hs (args.map (BitVec.ofNat 32)) = args :=
        hs_map_ofNat (fun u hu => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwfst (hlive u hu))
      clear hrd hF0 hnfN hnf1 hv2 hsize hv1 hguard1 hguard2 hvd hrdi hc12 hc4 h12 h16 h16' h8' hv hpfx
      xrun hk stops ["iota_rec__fire0", "iota_rec__nocert"]
      case ht =>
        rename_i af1 af0 hbr
        have hfvN := hfoff _ hix12
        obtain ⟨FO, hFO⟩ : ∃ FO : Nat,
            fld (g.aws.getD (rulesOff g.aws g.ro + 2 * i + 1) 0) 32 32 = FO := ⟨_, rfl⟩
        rw [hFO] at hfire hfvN
        have hf0 : FO = 0 := by rw [← hfvN]; exact ConLecheX86.Prove.F7.IotaRec.Aux.w64_toNat_of_zero hbr
        obtain ⟨cws, clim, oc, hca, hCj, hcrecC⟩ := crecAt_area hma.1
        obtain ⟨FB, hEB⟩ := envCells_eq x.S hca
        have hwrB : WrOK g.baseJ (8 * cws.length) := by
          have hacc1 : EnvAcc x.x.env := hET.2.2.2.1.1.2.2.1
          rcases hca with ⟨hb1, hb2, -⟩ | ⟨hb1, hb2, -⟩
          · rw [hb1, hb2]; exact hacc1.1
          · rw [hb1, hb2]; exact hacc1.2.2.2
        have hbaseJN : g.baseJ.toNat + 8 * cws.length ≤ 2 ^ 64 := by
          rcases hca with ⟨hb1, hb2, -⟩ | ⟨hb1, hb2, -⟩
          · rw [hb1, hb2]; exact hrep'.eb_geom.2
          · rw [hb1, hb2]; exact Nat.le_of_lt hrep'.rb_geom.2
        have hclim : clim ≤ cws.length := by
          rcases hca with ⟨-, hb2, hb3⟩ | ⟨-, hb2, hb3⟩
          · rw [hb2, hb3]; exact hrep'.et_le
          · rw [hb2, hb3]; exact hrep'.rt_le
        have hoc : oc + 6 ≤ clim := hcrecC.1
        have hPfits : fld (cws.getD (oc + 1) 0) 32 32 + listWords g.cvj.lps.length ≤ clim :=
          ctor_lps_fits hcrecC
        have hPlt : fld (cws.getD (oc + 1) 0) 32 32 < cws.length := by
          have h : 1 ≤ listWords g.cvj.lps.length := by unfold listWords; omega
          omega
        have hcount : fld (cws.getD (fld (cws.getD (oc + 1) 0) 32 32) 0) 0 32 = g.cvj.lps.length := by
          have h := ctor_lps_count hcrecC
          simpa [u32At] using h
        rw [← hEA, hEB]
        xrun hk stops ["iota_rec__nocert"]
        have hCjf : v = g.Cj := by
          rw [← hv]
          show slot _ 9 = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega),
            slot_set_ne (by omega)]
          exact hfa.2.1
        rw [hCjf]
        have hCjN : g.Cj.toNat = g.baseJ.toNat + 8 * oc := ConLecheX86.Prove.F7.IotaRec.Aux.rsi_toNat hCj (by omega)
        have hixCj : (g.Cj + 12#64 - g.baseJ).toNat = 8 * oc + 12 :=
          ConLecheX86.Prove.Env.FactsOk.idx_add_sub (c := 12) hCjN (by omega)
        have haccCj : RdOK (g.Cj + 12#64) 4 := by
          refine RdOK.within_wr hwrB ?_
          rw [hixCj]; omega
        have hpoff : ∀ nn : Nat, nn = 8 * oc + 12 →
            (BitVec.setWidth 64 (BitVec.setWidth 32
              (cws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat
              = fld (cws.getD (oc + 1) 0) 32 32 :=
          fun nn hn => ConLecheX86.Prove.F7.IotaRec.Aux.hi32_read cws (oc + 1) (by omega)
        xrun hk stops ["iota_rec__nocert"]
        have hbJf : v = g.baseJ := by
          rw [← hv]
          show slot _ 10 = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega),
            slot_set_ne (by omega)]
          exact hfa.2.2.1
        rw [hbJf]
        obtain ⟨PV, hPV1, hPV2⟩ : ∃ PV : BitVec 64,
            BitVec.setWidth 64 (BitVec.setWidth 32
              (cws.getD ((g.Cj + 12#64 - g.baseJ).toNat / 8) 0#64 >>>
                (8 * ((g.Cj + 12#64 - g.baseJ).toNat % 8)))) = PV ∧
            PV.toNat = fld (cws.getD (oc + 1) 0) 32 32 := ⟨_, rfl, hpoff _ hixCj⟩
        rw [hPV1]
        have hixP : (g.baseJ + PV * 8#64 - g.baseJ).toNat = 8 * PV.toNat :=
          ConLecheX86.Prove.F7.IotaRec.Aux.ix_scaled rfl (by rw [hPV2]; omega)
        have haccP : RdOK (g.baseJ + PV * 8#64) 4 := by
          refine RdOK.within_wr hwrB ?_
          rw [hixP, hPV2]; omega
        have hPVlt : PV.toNat < 2 ^ 32 := by rw [hPV2]; exact fld_lt32 _ _
        have hidxP : (PV * 8#64).toNat / 8 = PV.toNat := by
          rw [ConLecheX86.Prove.F7.IotaRec.Aux.scale8 (f := PV.toNat) rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show 8 * PV.toNat < 2 ^ 64 by omega)]
          omega
        have hcnt : ∀ nn : Nat, nn = 8 * PV.toNat →
            (BitVec.setWidth 64 (BitVec.setWidth 32
              (cws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat = fld (cws.getD PV.toNat 0) 0 32 :=
          fun nn hn => ConLecheX86.Prove.F7.IotaRec.Aux.lo32_read cws PV.toNat hn
        xrun hk stops ["iota_rec__nocert"]
        refine exit_runs (fun m' hm' => Runs.mono (hB
          { g with sp := s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64),
                   fr := (((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
                     (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64,
                   mb := s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64),
                   mvs := args.map (BitVec.ofNat 32), margs := args, rl := x.a.rules[i],
                   rw := rulesOff g.aws g.ro + 2 * i } _ ?_) (fun st h => Or.inl h))
        have hslo : ∀ j : Nat, j ≠ 12 → j ≠ 14 → j ≠ 15 → j ≠ 17 →
            slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
              (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) j = slot g.fr j := by
          intro j j12 j14 j15 j17
          rw [slot_set_ne j17, slot_set_ne j15, slot_set_ne j14, slot_set_ne j12]
        have hspN : g.sp.toNat = (fb t).toNat := by rw [hsp]
        refine ⟨⟨hET, hbp, rfl, h14, h15, (by first | rfl | exact hdf), hkept, ?_, ?_, ?_, hrep, hgeo, hext, hphi, hext_pk,
            ?_, ?_, ⟨hb, hR, hcrec⟩⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨hma.1, hrule, hfound, hszeq, ?_, hhs, hma.2.1, hma.2.2.1, hma.2.2.2, hL, ?_, ?_⟩,
          hlive, hmn, rfl, ?_, ?_, ?_, ?_⟩
        · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat % 16 = 0
          exact halB
        · show x.lo.toNat ≤ (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
          omega
        · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat ≤ (fb t).toNat
          omega
        · show ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64).length = 27
          rw [List.length_set, List.length_set, List.length_set, List.length_set]
          exact hfrlen
        · exact frE_set (frE_set (frE_set (frE_set hfrE (by omega) (by omega) _)
            (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
        · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 8).toNat = g.major
          rw [hslo 8 (by omega) (by omega) (by omega) (by omega)]
          exact hfa.1
        · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 9 = g.Cj
          rw [hslo 9 (by omega) (by omega) (by omega) (by omega)]
          exact hfa.2.1
        · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 10 = g.baseJ
          rw [hslo 10 (by omega) (by omega) (by omega) (by omega)]
          exact hfa.2.2.1
        · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 11).toNat = g.H
          rw [hslo 11 (by omega) (by omega) (by omega) (by omega)]
          exact hfa.2.2.2.1
        · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 12 = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega),
            slot_set (by rw [hfrlen]; omega)]
          exact hrsi
        · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 13).toNat = g.cnP
          rw [hslo 13 (by omega) (by omega) (by omega) (by omega)]
          exact hfa.2.2.2.2.1
        · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 14).toNat = _
          rw [slot_set_ne (by omega), slot_set_ne (by omega),
            slot_set (by rw [List.length_set, hfrlen]; omega)]
          exact hnf2
        · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 15 = _
          rw [slot_set_ne (by omega),
            slot_set (by rw [List.length_set, List.length_set, hfrlen]; omega)]
        · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 16).toNat = args.length
          rw [hslo 16 (by omega) (by omega) (by omega) (by omega)]
          exact hkm
        · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17 0#64) 17 = _
          rw [slot_set (by rw [List.length_set, List.length_set, List.length_set, hfrlen]; omega), hFO, hf0]
          rfl
        · show (args.map (BitVec.ofNat 32)).length = args.length
          rw [List.length_map]
        · show g.σ₁.store.Ext g.σc.store
          rw [hst]
          exact Store.Ext.refl _
        · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
            + rnd16 (args.map (BitVec.ofNat 32)).length = (fb t).toNat
          rw [List.length_map]
          omega
        · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
          omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cws.getD ((PV * 8#64).toNat / 8) 0#64))).toNat = _
          rw [hidxP, ConLecheX86.Prove.Env.FactsOk.lo32_64, hPV2]
          show fld (cws.getD (fld (cws.getD (oc + 1) 0) 32 32) 0) 0 32 = _
          rw [hcount]
          exact (fire_count_zero hfire hf0).symm
        · show theRun W K n x x.σ = _
          rw [hst]
          exact run_cb hpeel hmI hpm hfound hL hszeq
        · show m' ⊨ _
          rw [hcs] at hm'
          delta InMem KCells Frame KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell Buf BufCells
          simp only [List.length_map]
          rw [henv]
          dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
          rw [hEA, ← hbp, ← hS]
          rw [← hEB, hEA] at hm'
          xsep hm'

      rename_i af1 af0 hbr
      have hfvN := hfoff _ hix12
      obtain ⟨FO, hFO⟩ : ∃ FO : Nat, fld (g.aws.getD (rulesOff g.aws g.ro + 2 * i + 1) 0) 32 32 = FO :=
        ⟨_, rfl⟩
      rw [hFO] at hfire hfvN
      have hfne : FO ≠ 0 := by rw [← hfvN]; exact ConLecheX86.Prove.F7.IotaRec.Aux.w64_toNat_ne_zero hbr
      have hfolt : FO < g.aws.length := by have h := fire_bound hfire hfne; omega
      have hv1b : v = x.a.base := by
        rw [← hv]
        show slot _ 1 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega)]
        exact hfrE.2.1
      rw [hv1b, ConLecheX86.Prove.F7.IotaRec.Aux.scale8 hfvN]
      have hacc4 : RdOK (x.a.base + BitVec.ofNat 64 (8 * FO) + BitVec.ofNat 64 4) 4 :=
        rd_in_area hwr hawsl hfolt (by omega)
      have hix4 : (x.a.base + BitVec.ofNat 64 (8 * FO) + 4#64 - x.a.base).toNat = 8 * FO + 4 := by
        have e : x.a.base + BitVec.ofNat 64 (8 * FO) + 4#64 - x.a.base
            = BitVec.ofNat 64 (8 * FO + 4) := by bv_omega
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlev : ∀ nn : Nat, nn = 8 * FO + 4 →
          (BitVec.setWidth 64 (BitVec.setWidth 32
            (g.aws.getD (nn / 8) 0#64 >>> (8 * (nn % 8))))).toNat = fld (g.aws.getD FO 0) 32 32 :=
        fun nn hn => ConLecheX86.Prove.F7.IotaRec.Aux.hi32_read g.aws FO hn
      have hne0 : ¬ (x.a.base + BitVec.ofNat 64 (8 * FO) = 0#64) := by
        intro h0
        have h1 : (x.a.base + BitVec.ofNat 64 (8 * FO)).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        have h2 := x.a.base.isLt
        rw [Nat.mod_eq_of_lt (show 8 * FO < 2 ^ 64 by omega)] at h1
        rw [Nat.mod_eq_of_lt (show x.a.base.toNat + 8 * FO < 2 ^ 64 by omega)] at h1
        omega
      xrunH hk stops ["iota_rec__nocert"]
      refine exit_runs (fun m' hm' => Runs.mono (hB
        { g with sp := s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64),
                 fr := (((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
                   (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
                   (x.a.base + BitVec.ofNat 64 (8 * FO)),
                 mb := s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64),
                 mvs := args.map (BitVec.ofNat 32), margs := args, rl := x.a.rules[i],
                 rw := rulesOff g.aws g.ro + 2 * i } _ ?_) (fun st h => Or.inl h))
      have hslo : ∀ j : Nat, j ≠ 12 → j ≠ 14 → j ≠ 15 → j ≠ 17 →
          slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
            (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
            (x.a.base + BitVec.ofNat 64 (8 * FO))) j = slot g.fr j := by
        intro j j12 j14 j15 j17
        rw [slot_set_ne j17, slot_set_ne j15, slot_set_ne j14, slot_set_ne j12]
      have hspN : g.sp.toNat = (fb t).toNat := by rw [hsp]
      refine ⟨⟨hET, hbp, rfl, h14, h15, (by first | rfl | exact hdf), hkept, ?_, ?_, ?_, hrep, hgeo, hext, hphi, hext_pk,
          ?_, ?_, ⟨hb, hR, hcrec⟩⟩,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨hma.1, hrule, hfound, hszeq, ?_, hhs, hma.2.1, hma.2.2.1, hma.2.2.2, hL, ?_, ?_⟩,
        hlive, hmn, rfl, ?_, ?_, ?_, ?_⟩
      · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat % 16 = 0
        exact halB
      · show x.lo.toNat ≤ (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
        omega
      · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat ≤ (fb t).toNat
        omega
      · show ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))).length = 27
        rw [List.length_set, List.length_set, List.length_set, List.length_set]
        exact hfrlen
      · exact frE_set (frE_set (frE_set (frE_set hfrE (by omega) (by omega) _)
          (by omega) (by omega) _) (by omega) (by omega) _) (by omega) (by omega) _
      · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 8).toNat = g.major
        rw [hslo 8 (by omega) (by omega) (by omega) (by omega)]
        exact hfa.1
      · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 9 = g.Cj
        rw [hslo 9 (by omega) (by omega) (by omega) (by omega)]
        exact hfa.2.1
      · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 10 = g.baseJ
        rw [hslo 10 (by omega) (by omega) (by omega) (by omega)]
        exact hfa.2.2.1
      · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 11).toNat = g.H
        rw [hslo 11 (by omega) (by omega) (by omega) (by omega)]
        exact hfa.2.2.2.1
      · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 12 = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega), slot_set_ne (by omega),
          slot_set (by rw [hfrlen]; omega)]
        exact hrsi
      · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 13).toNat = g.cnP
        rw [hslo 13 (by omega) (by omega) (by omega) (by omega)]
        exact hfa.2.2.2.2.1
      · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 14).toNat = _
        rw [slot_set_ne (by omega), slot_set_ne (by omega),
          slot_set (by rw [List.length_set, hfrlen]; omega)]
        exact hnf2
      · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 15 = _
        rw [slot_set_ne (by omega),
          slot_set (by rw [List.length_set, List.length_set, hfrlen]; omega)]
      · show (slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 16).toNat = args.length
        rw [hslo 16 (by omega) (by omega) (by omega) (by omega)]
        exact hkm
      · show slot ((((g.fr.set 12 s.regs.rsi.toBitVec).set 14 nfv).set 15
          (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64))).set 17
          (x.a.base + BitVec.ofNat 64 (8 * FO))) 17 = _
        rw [slot_set (by rw [List.length_set, List.length_set, List.length_set, hfrlen]; omega), hFO]
        exact (fireAddr_pos x.a.base hfne).symm
      · show (args.map (BitVec.ofNat 32)).length = args.length
        rw [List.length_map]
      · show g.σ₁.store.Ext g.σc.store
        rw [hst]
        exact Store.Ext.refl _
      · show (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
          + rnd16 (args.map (BitVec.ofNat 32)).length = (fb t).toNat
        rw [List.length_map]
        omega
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - (v1 &&& 18446744073709551600#64)).toNat
        omega
      · have hix4' : (BitVec.ofNat 64 (8 * FO)).toNat + 4 = 8 * FO + 4 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * FO < 2 ^ 64 by omega)]
        show (BitVec.setWidth 64 (BitVec.setWidth 32
          (g.aws.getD (((BitVec.ofNat 64 (8 * FO)).toNat + 4) / 8) 0#64 >>>
            (8 * (((BitVec.ofNat 64 (8 * FO)).toNat + 4) % 8))))).toNat = _
        rw [hlev _ hix4']
        exact (fire_count_pos hfire hfne).symm
      · show theRun W K n x x.σ = _
        rw [hst]
        exact run_cb hpeel hmI hpm hfound hL hszeq
      · show m' ⊨ _
        rw [hcs] at hm'
        delta InMem KCells Frame KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell Buf BufCells
        simp only [List.length_map]
        rw [henv]
        dsimp only [ConLecheX86.F2.Prove.F7.KView.withEnv]
        rw [hEA, ← hbp, ← hS]
        xsep hm'

end Region

end ConLecheX86.F2.Prove.F7.IotaRec
