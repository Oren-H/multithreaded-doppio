import ConLecheX86.F2.Prove.F11.G4.P7RulesOfWIP
import ConLecheX86.F2.Prove.F11.G4.P7RofAns
import ConLecheX86.F2.Prove.F11.G4.P7RofN
import ConLecheX86.F2.Prove.F11.G4.P7RofStep
import ConLecheX86.F2.Prove.F11.G4.P7RofMem
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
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
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure roomOK_alloc callEntry_r14' end_any'
  callEntry_rdi callEntry_rdi')
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits)

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove

variable [XHost] (T : TierI)

/-- A two-word read-only array as its two cells. -/
theorem cvg_cells (A w0 w1 : BitVec 64) :
    (A ↦₆₄ᵣ* [w0, w1]) = ((A ↦₆₄ᵣ w0) ∗ ((A + 8#64) ↦₆₄ᵣ w1) ∗ emp) := by
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil]

theorem rax0_absurd {r : BitVec 64} (h : r.toNat = 0) (hb : (r == 0#64) = false) : False := by
  have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  simp [e] at hb

theorem sat_cct_nf' [XHost] {m : Mem 64} {X : BitVec 64} {x : ClassCtor} {F : SepProp}
    (h : m ⊨ CctRO X x ∗ F) :
    ∃ cw : List (BitVec 64), m ⊨ ⌜CctOK x cw ∧ RdOK X 24⌝ ∗
      (((X + 4#64) ↦₃₂ᵣ (cw.getD 0 0#64).extractLsb' 32 32) ∗ F) := by
  obtain ⟨cw, hok, hrd, h2⟩ := sat_cct_nf h
  exact ⟨cw, by rw [pure_sepConj_of_true ⟨hok, hrd⟩]; exact h2⟩

theorem wpS_sat_at [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M P F P' : SepProp} (hd : P ⊢ P') (he : M ⊢ P ∗ F)
    (h : wpS p Q E s (SepProp.Satisfies (P' ∗ F))) : wpS p Q E s (SepProp.Satisfies M) :=
  fun m hm => h m (Satisfies.mono (sepConj_mono_left hd) (Satisfies.mono he hm))

theorem part145_wpS_sat_dup [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M P F S : SepProp} (hd : P ⊢ S ∗ P) (he : M ⊢ P ∗ F)
    (h : wpS p Q E s (SepProp.Satisfies (S ∗ (P ∗ F)))) : wpS p Q E s (SepProp.Satisfies M) :=
  fun m hm => h m (Satisfies.mono (entails_trans (sepConj_mono_left hd)
    (Entails.of_eq (by rw [sepConj_assoc]))) (Satisfies.mono he hm))

/-- **One word peeled off the top of the stack area.** -/
theorem part145_peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) h, e]

/-- The stack area as `n` words from the top and the rest below them. -/
def part145_frameWords (lo : BitVec 64) : BitVec 64 → Nat → SepProp
  | r, 0 => memRegion lo (r.toNat - lo.toNat)
  | r, n + 1 => memRegion (r - 8#64) 8 ∗ part145_frameWords lo (r - 8#64) n

/-- **The stack area at a frame of `n` words.** -/
theorem part145_frame_words {lo : BitVec 64} : ∀ (n : Nat) {r : BitVec 64}, lo.toNat + 8 * n ≤ r.toNat →
    memRegion lo (r.toNat - lo.toNat) = part145_frameWords lo r n
  | 0, _, _ => rfl
  | n + 1, r, h => by
    have hr := r.isLt
    have e : (r - 8#64).toNat = r.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [part145_peel8 (by lia), part145_frame_words n (r := r - 8#64) (by rw [e]; lia)]
    rfl

/-- **The stack area at this function's frame** (88 bytes: four pushed registers and seven local words), as the
eleven words and the rest below them. -/
theorem part145_frame11 {lo r : BitVec 64} (h : lo.toNat + 88 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64) 8 ∗ memRegion (r - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion (r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) 8 ∗
      memRegion lo
        ((r - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64 - 8#64).toNat - lo.toNat) := by
  rw [part145_frame_words 11 h]
  rfl

/-- **The left half of a separating conjunction holds of the same memory.** -/
theorem part145_sat_left {P Q : SepProp} {m : Mem 64} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨-, ⟨h₁, h₂, -, rfl, hp, -⟩, hk⟩ := h
  refine ⟨h₁, hp, fun a c hc => hk a c ?_⟩
  show (h₁.phys a).or (h₂.phys a) = some c
  rw [hc]; rfl

/-- **Read-only leftovers are dropped**: `Q` splits into what is wanted and a remainder (`xent` instantiates
the remainder). -/
theorem part145_sat_drop {P Q R : SepProp} {m : Mem 64} (he : Q ⊢ P ∗ R) (h : m ⊨ Q) : m ⊨ P :=
  part145_sat_left (Satisfies.mono he h)

theorem fold_triple {A B C D E : SepProp} (h : A ∗ (B ∗ C) ⊢ D) : A ∗ (B ∗ (C ∗ E)) ⊢ D ∗ E :=
  entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_left h)

theorem frame_cells {r v0 v8 v16 v24 v32 v40 v56 v64 v72 v80 v88 : BitVec 64} :
    ((r + 88#64) ↦₆₄ v88) ∗ ((r + 80#64) ↦₆₄ v80) ∗ ((r + 72#64) ↦₆₄ v72) ∗ ((r + 64#64) ↦₆₄ v64) ∗
        ((r + 56#64) ↦₆₄ v56) ∗ memRegion (r + 48#64) 8 ∗ ((r + 40#64) ↦₆₄ v40) ∗ ((r + 32#64) ↦₆₄ v32) ∗
        ((r + 24#64) ↦₆₄ v24) ∗ ((r + 16#64) ↦₆₄ v16) ∗ ((r + 8#64) ↦₆₄ v8) ∗ (r ↦₆₄ v0) ⊢
      memRegion (r + 88#64) 8 ∗ memRegion (r + 80#64) 8 ∗ memRegion (r + 72#64) 8 ∗
        memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗
        memRegion (r + 40#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗
        memRegion (r + 16#64) 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion r 8 :=
  sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono_right
              (sepConj_mono (pointsTo64_memRegion _ _)
                (sepConj_mono (pointsTo64_memRegion _ _)
                  (sepConj_mono (pointsTo64_memRegion _ _)
                    (sepConj_mono (pointsTo64_memRegion _ _)
                      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))))))))

/-! ## The answer handed back -/

theorem out_fold3 (nd : Nat) (x : RoA) (acc : List Handle) (st : MachineData)
    (rt top rt' : BitVec 64) (N : Nat)
    (hrax : st.regs.rax.toBitVec = rt) (h32 : ∀ h ∈ acc, h < 2 ^ 32)
    (hrd : RdOK rt (4 * acc.length)) (htop : top.toNat = rt.toNat + N)
    (hMN : 4 * acc.length ≤ N) (hle : top.toNat ≤ rt'.toNat) (hN : N = round8 (4 * acc.length))
    (hrd8 : RdOK rt N) :
    (X86WP.Heap.pointsToWords32 rt (acc.map (BitVec.ofNat 32)) ∗
        (memRegion (rt + BitVec.ofNat 64 (4 * acc.length)) (N - 4 * acc.length) ∗
          memRegion top (rt'.toNat - top.toNat))) ⊢
      (rulesOfSig nd).out x acc st.noMem rt rt' := by
  subst hN
  have htl := top.isLt
  have htop' : rt + BitVec.ofNat 64 (round8 (4 * acc.length)) = top := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, htop,
      Nat.mod_eq_of_lt (show round8 (4 * acc.length) < 2 ^ 64 by lia), Nat.mod_eq_of_lt (by lia)]
  simp only [rulesOfSig, RoomWith, HsSeg, Nat.sub_self, memRegion_zero, emp_sepConj, MachineData.noMem]
  refine Entails.pure_right hrax (Entails.pure_right ⟨Nat.le_refl _, by lia⟩ ?_)
  rw [htop', ← htop, pure_sepConj_of_true hrd8, sepConj_assoc]
  exact sepConj_mono_left (P2.hsOut_of h32 hrd)

/-- `testq %rbp, %rbp` falling through against `rbp = 0`. -/
theorem rbp0_absurd {r : BitVec 64} (h : r.toNat = 0) (hb : (r == 0#64) = false) : False := by
  have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
  simp [e] at hb

/-! ## The region -/

/-- Two literal offsets of one address taken together. -/
theorem off_sub {r a b c : BitVec 64} (h : a - b = c) : r + a - b = r + c := by
  subst h; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hP : (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hG : (ConLecheX86.F2.Prove.F11.G4.P0b.genRuleC T nd).Meets 0 (Kraken.Labels.label! "ib_class_gen_rule"))
    (hR : (rcC T mode nd).Meets 0 (Kraken.Labels.label! "ib_class_rule_check"))
    (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T) :
    (cuts T mode nd a R ra t).Region ((rulesOfC T mode nd).Outcome 0 a R ra t) (.loop g) := by
  obtain ⟨j, σj, xj, φj, rtj, acc, as⟩ := g
  xenter hk
  unfold LoopRegs at hpre
  obtain ⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS', hB', ⟨s0, hs0, hargs, hacc⟩, hal, hGf, hasl, ht8,
    hwr, hjle, hacl, hac32, haclive, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hpre
  obtain ⟨-, -, ⟨hdi0, hsi0, hdx0, hcx0, hr80, hr90, hcv, hcvg, hcl, hcrl, hn32, hxs32, hglive, hctl, hnames,
    hlps⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hcA, hRa⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  dsimp only at hbx hbp h12 h13 ht8 hasl hacl hac32 haclive hdone hrep hgeo hka hext hφ hext_pk hrt hroom
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hjl : a.a.j < a.a.cvGs.length := (List.getElem?_eq_some_iff.1 hcv).1
  have hcvR : a.a.cvGs[a.a.j] = a.a.cvR := (List.getElem?_eq_some_iff.1 hcv).2
  obtain ⟨hcwl, hcvj⟩ := hcvg
  have hj2 : 2 * a.a.j + 2 ≤ a.a.cvw.length := by lia
  have hin : LpsIn a.a.R (lAOf T a) a.a.cvR.lps := by
    have := (hcvj a.a.j hjl).2.2; rwa [hcvR] at this
  have hS1 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS'
  have hB1 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB'
  have hneed' : a.lo.toNat + (nd + 320) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hesp : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by lia)
  rw [hesp] at hsr hsw
  have harea' : StackArea a.lo s.regs.rsp.toBitVec := by
    have := harea.below (n := 88) (by lia); rwa [hesp] at this
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea'.below (n := 8) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrcv : RdOK s.regs.r13.toBitVec 16 := by
    rw [h13]; exact hcA.sub (16 * a.a.j) 16 (by lia)
  have hgl : a.a.q.gw.length = 8 := hGf.1.len
  have hcls32 : a.a.g.cls.length < 2 ^ 32 := by rw [← hGf.1.ncls]; exact (hi32 a.a.q.gw 0).isLt
  have hroomA : ∀ c, c ≤ 224 → a.lo.toNat + (nd + c) + 8 ≤ s.regs.rsp.toBitVec.toNat := fun c hc => by lia
  have hgl0 : 0 < a.a.q.gw.length := by rw [hgl]; decide
  have hgl4 : 4 < a.a.q.gw.length := by rw [hgl]; decide
  have hb64 : round8 (4 * nOf T a) ≤ 2 ^ 64 := by have := (top1 T a).isLt; lia
  rcases Nat.lt_or_ge j (nOf T a) with hlt | hge
  ·
    have hj4 : 4 * j + 4 ≤ round8 (4 * nOf T a) := by unfold round8; lia
    unfold loopMem pinMem xcOf frameMem at hmem ⊢
    dsimp only at hmem ⊢
    rw [cvg_cells, ← h13] at hmem ⊢
    xrun hk
    rotate_left
    · exfalso
      have hz : s.regs.rbp.toBitVec = 0#64 := by
        first
          | assumption
          | (have hb : (s.regs.rbp.toBitVec == 0#64) = true := by assumption
             simpa using hb)
      rw [hz] at hbp
      simp only [BitVec.toNat_ofNat] at hbp
      lia
    have hlpsj : ∀ n ∈ a.a.cvR.lps, (σj.store.decodeN n).isSome :=
      fun n hn => P2.isSome_decodeN_ext hext (hlps n hn)
    have hrtle : a.rt.toNat ≤ rtj.toNat := by lia
    have hraj : IbRoomAcc a.S rtj a.rl := IbRoomAcc.mono hra hrtle hroom.le2
    xcallI hP with (⟨a.S, a.B, a.fe, xj, σj, φj, a.lo, a.lim, a.rb, rtj, a.rl,
        (⟨lAOf T a, a.a.cvR.lps⟩ : G4.PlA)⟩ : IArgs T G4.PlA) (frame := F1)
    case hmem => simp only [IAt]; xent
    case h14 => exact hS1
    case h15 => exact hB1
    case hregs =>
      refine ⟨?_, hlpsj⟩
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => exact hroomA 0 (by decide)
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hraj
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 rl σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      simp only [IAt]
      dsimp only at hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      obtain ⟨hrax1, hdls1⟩ := hres1
      have hrl32 : rl < 2 ^ 32 := decodeLs_lt32 hrep1.1.wf2 hdls1
      have hext01 : a.σ.store.Ext σ1.store := hext.trans hext1
      have hext01_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hxj : (xsOf T a).getD j default = (xsOf T a)[j]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hxmem : (xsOf T a).getD j default ∈ xsOf T a := by
        rw [hxj]; exact List.getElem_mem hlt
      have hcasl : a.a.c < as.length := by rw [hasl, hGf.1.nctors]; exact hcl
      have hjxs : j < ((xsOf T a)).length := hlt
      xrun hk
      refine part145_wpS_sat_dup (hd := cctl_lend (a := as.getD a.a.c 0#64) (xs := xsOf T a) hjxs)
        (by xent) ?_
      xcallI hG with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
          (⟨a.a.G, a.a.g, a.a.q, a.a.nA, a.a.cvGs, rl, a.a.c,
            as.getD a.a.c 0#64 + 8#64 + BitVec.ofNat 64 (24 * j), (xsOf T a).getD j default⟩ :
            P0b.GrA)⟩ : IArgs T P0b.GrA) (frame := F2)
      case hmem => simp only [IAt, P0b.genRuleSig, pushedOf]; xent
      case h14 => exact hS1
      case h15 => exact hB1
      case hregs =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcrl, hn32, hdls1, P2.GLive.ext hext01 hglive,
          P2.CctLive.ext hext01 (hctl _ hxmem), fun cvF2 hcv' => P2.isSome_decodeN_ext hext01 (hnames cvF2 hcv')⟩
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by lia)
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
          have hr1 : s1.regs.rax.toBitVec.toNat = rl := hrax1
          simp only [BitVec.toNat_setWidth, hr1]
          rw [Nat.mod_eq_of_lt hrl32, Nat.mod_eq_of_lt (Nat.lt_trans hrl32 (by decide))]
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by lia)
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
          exact hbx
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => exact hroomA 224 (by decide)
      case hroom => exact hroom1
      case hacc => exact hka1
      case hracc => exact IbRoomAcc.mono hraj hrt1 hroom1.le2
      case hxacc => trivial
      case harea => exact harea8
      case hdf => first | rfl | exact hdf
      case hal => exact hal0
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any' hm' (by xent)
      case hret =>
        intro s2 gen σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        simp only [IAt]
        dsimp only at hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
        rcases gen with _ | gh
        ·
          xrun hk
          · xend
            exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (end_any' hm (by xent))
          exact (rax0_absurd hres2 (by assumption)).elim
        · simp only [P0b.genRuleSig]
          obtain ⟨hrax2, hlive2⟩ := hres2
          obtain ⟨wgh, hwgh⟩ := Option.isSome_iff_exists.mp hlive2
          obtain ⟨hgh1, -, hgh32⟩ := ConLecheX86.F2.Prove.F11.StreamClosed.live_bounds hrep2.1 hwgh
          have hr2 : s2.regs.rax.toBitVec.toNat = gh := hrax2
          have hgv : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 gh := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr2]
          have hwr12 : WrOK s.regs.r12.toBitVec 4 := by
            rw [h12]; exact hwr.sub (4 * j) 4 hj4
          refine wpS_sat_at (hd := ans_open (rt := a.rt) (n := nOf T a) (j := j) hlt hb64) (by xent) ?_
          rw [← h12]
          have hrdG : RdOK a.a.G 64 := hGf.2.1
          have hrdRD : RdOK (gRD a.a.q.gw) 24 := hGf.2.2.2.2.1
          refine wpS_sat_at (hd := g_np_dup (A := a.a.G) (gw := a.a.q.gw) hgl0) (by xent) ?_
          refine wpS_sat_at (hd := g_rd_dup (A := a.a.G) (gw := a.a.q.gw) hgl4) (by xent) ?_
          refine wpS_sat_lend (fun mm hmm => sat_cct_nf' (X := as.getD a.a.c 0#64 + 8#64 +
            BitVec.ofNat 64 (24 * j)) (x := (xsOf T a).getD j default) (by xsep hmm)) (fun cw => ?_)
          refine wpS_pure_front (fun hcn => ?_)
          obtain ⟨hcok, hcrd⟩ := hcn
          have hcrd4 : RdOK (s.regs.rbx.toBitVec + 4#64) 4 := by
            rw [hbx]; exact hcrd.sub 4 4 (by first | decide | lia)
          rw [← hbx]
          have hnfv : ((cw.getD 0 0#64).extractLsb' 32 32).toNat = ((xsOf T a).getD j default).nF := by
            rw [bv_hi]; exact hcok.nf
          xrun hk
          ·
            exfalso
            rename_i haf hz
            rw [hz] at hr2
            simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hr2
            exact absurd hgh1 (by rw [← hr2]; decide)
          have hsl32 : a.a.q.rd.slots.length < 2 ^ 32 := hGf.2.2.2.1.2.1
          have hnf32 : ((cw.getD 0 0#64).extractLsb' 32 32).toNat < 2 ^ 32 :=
            ((cw.getD 0 0#64).extractLsb' 32 32).isLt
          xcallI hR with (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
              (rcAOf T a (a.a.g.nP + a.a.g.slots.length + ((xsOf T a)[j]'hjxs).nF) gh : RcA)⟩ :
              IArgs T RcA) (frame := F3)
          case hmem =>
            simp only [IAt, rcSig, rcAOf, pushedOf]
            rw [cvg_cells, ← h13]
            xent
          case h14 => exact hS1
          case h15 => exact hB1
          case hregs =>
            refine rcA_of_loop T nd a σ2 _ _ gh s2.regs.rax.toBitVec ?_ ?_ ?_ hr2 hgh32 ?_ ?_ hin hlive2 hn32
              (fun nm hnm => P2.isSome_decodeN_ext (hext1.trans hext2) (hlpsj nm hnm))
            · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
              exact h13
            · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
              rw [← n_model (g := a.a.g) (q := a.a.q) (xs := xsOf T a) (j := j)
                (v := (cw.getD 0 0#64).extractLsb' 32 32) hGf.1 hGf.2.2.1 hjxs hnfv]
              simp only [lo32, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              lia
            · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
            · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
            · simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]
          case hrep => exact hrep2
          case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
          case hlo => exact hlim
          case hneed => exact hroomA 64 (by decide)
          case hroom => exact hroom2
          case hacc => exact hka2
          case hracc => exact IbRoomAcc.mono (IbRoomAcc.mono hraj hrt1 hroom1.le2) hrt2 hroom2.le2
          case hxacc =>
            refine ⟨?_, hRa⟩
            show RdOK (cvAOf T a) 16
            rw [← h13]; exact hrcv
          case harea => exact harea8
          case hdf => first | rfl | exact hdf
          case hal => exact hal0
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · exact end_any' hm' (by xent)
          case hret =>
            intro s3 _ σ3 x3 φ3 rt3 hm3 _ hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
            simp only [IAt, rcSig, rcAOf]
            dsimp only at hm3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
            xrun hk
            xcut (.loop ⟨j + 1, σ3, x3, φ3, rt3, acc ++ [gh], as⟩)
            · exact loopRegs_step T mode nd a t s _ hpre hlt hm1 hm2 hm3 rfl hrep3 hgeo1 hgeo2 hgeo3
                hka3 hext1 hext2 hext3 hφ1 hφ2 hφ3 hext1_pk hext2_pk hext3_pk hrt1 hrt2 hrt3 hroom3 hgh32 hlive2
                (by first | rfl | simp) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp)
                (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | simp)
                rfl rfl rfl (by first | rfl | exact hdf) hkept
            ·
              rw [hgv, h12] at hm
              show m ⊨ loopMem T a R ra t _ ⟨j + 1, σ3, x3, φ3, rt3, acc ++ [gh], as⟩
              refine Satisfies.mono (loopMem_step T a R ra t _ hacl hrt hrt1 hrt2 hrt3) ?_
              simp only [pinMem, xcOf, frameMem]
              first
                | xsep hm
                | exact part145_sat_drop (by xent) hm
                | exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
            · exact Nat.sub_succ_lt_self _ _ hlt
  ·
    have hiN : j = nOf T a := Nat.le_antisymm hjle hge
    subst hiN
    have ht8' : (top1 T a).toNat = a.rt.toNat + round8 (4 * acc.length) := by rw [hacl]; exact ht8
    simp only [loopMem, frameMem, xcOf, pushedOf, u32s, ← hacl] at hmem ⊢
    xrun hk
    rotate_left
    · xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T acc σj xj φj rtj ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hdone.last, haclive, hrep, hgeo, hka, hext, hφ, hext_pk, by lia, hroom⟩ ?_
      · show s.regs.rsp.toBitVec + 96#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · have e0 : s.regs.rsp.toBitVec + 88#64 - 8#64 = s.regs.rsp.toBitVec + 80#64 := off_sub (by decide)
        have e1 : s.regs.rsp.toBitVec + 80#64 - 8#64 = s.regs.rsp.toBitVec + 72#64 := off_sub (by decide)
        have e2 : s.regs.rsp.toBitVec + 72#64 - 8#64 = s.regs.rsp.toBitVec + 64#64 := off_sub (by decide)
        have e3 : s.regs.rsp.toBitVec + 64#64 - 8#64 = s.regs.rsp.toBitVec + 56#64 := off_sub (by decide)
        have e4 : s.regs.rsp.toBitVec + 56#64 - 8#64 = s.regs.rsp.toBitVec + 48#64 := off_sub (by decide)
        have e5 : s.regs.rsp.toBitVec + 48#64 - 8#64 = s.regs.rsp.toBitVec + 40#64 := off_sub (by decide)
        have e6 : s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 := off_sub (by decide)
        have e7 : s.regs.rsp.toBitVec + 32#64 - 8#64 = s.regs.rsp.toBitVec + 24#64 := off_sub (by decide)
        have e8 : s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 := off_sub (by decide)
        have e9 : s.regs.rsp.toBitVec + 16#64 - 8#64 = s.regs.rsp.toBitVec + 8#64 := off_sub (by decide)
        have e10 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := BitVec.add_sub_cancel _ _
        have hxc : (rulesOfSig nd).xcells a.a = GRO a.a.G a.a.g a.a.q ∗ (a.a.cA ↦₆₄ᵣ* a.a.cvw) ∗
            ROCells a.a.R ∗ HsRO a.a.nA (a.a.cvGs.map (·.name)) ∗ HsRO a.a.q.RC a.a.q.rd.recCls := rfl
        rw [hxc, htsp, part145_frame11 (lo := a.lo) (r := s.regs.rsp.toBitVec + 88#64) (by rw [← htsp]; lia),
          e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
        have hrd : RdOK a.rt (4 * acc.length) := by
          rw [hacl]; exact RdOK.of_wr (wr_prefix hwr (by unfold round8; lia))
        have hMN : 4 * acc.length ≤ round8 (4 * acc.length) := by unfold round8; lia
        have hrd8 : RdOK a.rt (round8 (4 * acc.length)) := by
          rw [hacl]; exact RdOK.of_wr (wr_prefix hwr (by unfold round8; lia))
        refine part145_sat_drop (by xent) (Satisfies.mono (sepConj_mono frame_cells
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right
              (fold_triple (out_fold3 nd a.a acc _ a.rt (top1 T a) rtj (round8 (4 * acc.length))
                ?_ hac32 hrd ht8' hMN hrt rfl hrd8)))))))) hm)
        rfl
    exact (rbp0_absurd (by rw [hbp]; lia) (by assumption)).elim

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
