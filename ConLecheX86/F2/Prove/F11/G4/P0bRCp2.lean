import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F11.G4.P0bREccLib
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRCp2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.Prove.F11.G4.P0bREcc
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)
open ConLecheX86.Prove.F11.Dread (fvarTyP fvarTypeD_run)

set_option linter.unusedSectionVars false

theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

/-- The two forms of a u32 list (the store layer's and the heap layer's) are one. -/
theorem ptw32_store_heap (A : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs = X86WP.Heap.pointsToWords32 A vs := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih]

theorem sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

/-- An entailment through a part `A ⊢ B` of the assertion. -/
theorem ent_via {P A B F Q : SepProp} (h1 : P ⊢ A ∗ F) (h2 : A ⊢ B) (h3 : B ∗ F ⊢ Q) : P ⊢ Q :=
  SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) h3)

/-- **The words of A**: the prefix, then the fields' binders. -/
theorem w32_eq_of {w : List (BitVec 32)} {pre fs : List Nat} (hl : w.length = pre.length + fs.length)
    (h1 : ∀ j, j < pre.length → (w.getD j 0#32).toNat = pre.getD j 0)
    (h2 : ∀ j, j < fs.length → (w.getD (pre.length + j) 0#32).toNat = fs.getD j 0) :
    w.map BitVec.toNat = pre ++ fs := by
  apply List.ext_getElem (by simp [hl])
  intro n hn1 hn2
  have hnw : n < w.length := by simpa using hn1
  rw [List.getElem_map]
  rcases Nat.lt_or_ge n pre.length with h | h
  · rw [List.getElem_append_left h]
    have := h1 n h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnw, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some] at this
  · rw [List.getElem_append_right h]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj : j < fs.length := by omega
    have := h2 j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnw, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some] at this
    rw [this]; congr 1; omega

/-- The stack area at the entry's `rsp` (`r + 152`) is the area below the frame, the 15 locals and the four
saved words. -/
theorem frame_area {lo r : BitVec 64} (h : lo.toNat + 152 ≤ (r + 152#64).toNat) :
    memRegion lo ((r + 152#64).toNat - lo.toNat) = memRegion r 120 ∗ (memRegion (r + 120#64) 8 ∗
      (memRegion (r + 128#64) 8 ∗ (memRegion (r + 136#64) 8 ∗ (memRegion (r + 144#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 152) h]
  have e0 : r + 152#64 - BitVec.ofNat 64 152 = r := by bv_omega
  have hle : (r + 152#64).toNat = r.toNat + 152 := by
    have := (r + 152#64).isLt
    rw [BitVec.toNat_add] at h ⊢; simp only [BitVec.toNat_ofNat] at h ⊢; omega
  have e1 : (r + 152#64).toNat - 152 - lo.toNat = r.toNat - lo.toNat := by omega
  rw [e0, e1, show (152 : Nat) = 120 + 32 from rfl, memRegion_split _ 120 32 (by omega),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by omega),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by omega),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by omega)]
  have f1 : r + BitVec.ofNat 64 120 = r + 120#64 := rfl
  have f2 : r + 120#64 + BitVec.ofNat 64 8 = r + 128#64 := by bv_omega
  have f3 : r + 128#64 + BitVec.ofNat 64 8 = r + 136#64 := by bv_omega
  have f4 : r + 136#64 + BitVec.ofNat 64 8 = r + 144#64 := by bv_omega
  rw [f1, f2, f3, f4]
  simp only [sepConj_assoc]

/-- The 15 local words are 120 bytes of the stack. -/
theorem locals_region (r : BitVec 64) (lw : List (BitVec 64)) (hl : lw.length = 15) :
    (r ↦₆₄* lw) ⊢ memRegion r 120 := by
  rw [pointsToWords64_eq_pointsToBytes]
  have := pointsToBytes_memRegion r (unpackL lw)
  rwa [unpackL_length, hl] at this

variable [XHost] (T : TierI)

theorem cctRO_sub (a : BitVec 64) (x : ClassCtor) :
    CctRO a x = ∃∗ y : {cw : List (BitVec 64) // CctOK x cw ∧ RdOK a 24 ∧ RdOK (cctKinds cw) (8 * x.kinds.length)},
      (a ↦₆₄ᵣ* y.1) ∗ (cctKinds y.1 ↦₆₄ᵣ* x.kinds.map kindWord) := by
  unfold CctRO; exact sepExists_pure_eq _ _

/-- The type load `movl 12(%a,%idx,4)` of unit `idx + 3` of a u32 list, as a memory fact the
stepping takes as an assumption. Without it the side-goal search of that
step does not end (probe Q1: `xstep 5` more than 54 minutes, `xstep 4` 50 s), although `MemRd.of_words32_ix` reads
it: the fact is that rule applied by hand, here. -/
theorem cp2_rd12U {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (idx : BitVec 64) (hj : idx.toNat + 3 < us.length)
    (k : X86WP.MemRd (SepProp.Satisfies P) (a + idx * 4#64 + 12#64) .W32 (us.getD (idx.toNat + 3) 0#32) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (X86WP.Heap.MemRd.of_words32_ix (c := 12) rfl rfl (by omega) (by decide) h hj)

/-- A u32 list around its cell `p + j`, at the address `b + j * 4` with `b = A + 4 p` (the effective address of
`(%b,%j,4)`). -/
theorem words32_split_at (A b j : BitVec 64) (p : Nat) (vs : List (BitVec 32)) (hb : b = A + BitVec.ofNat 64 (4 * p))
    (hj : p + j.toNat < vs.length) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs =
      ((b + j * 4#64) ↦₃₂ vs.getD (p + j.toNat) 0#32) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 A (vs.take (p + j.toNat)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (b + j * 4#64 + 4#64) (vs.drop (p + j.toNat + 1))) := by
  have e : A + BitVec.ofNat 64 (4 * (p + j.toNat)) = b + j * 4#64 := by
    subst hb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [ConLecheX86.Prove.Store.words32_cell A vs _ hj, e]

theorem words32_set_at (A b j : BitVec 64) (p : Nat) (vs : List (BitVec 32)) (hb : b = A + BitVec.ofNat 64 (4 * p))
    (hj : p + j.toNat < vs.length) (v : BitVec 32) :
    ((b + j * 4#64) ↦₃₂ v) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 A (vs.take (p + j.toNat)) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (b + j * 4#64 + 4#64) (vs.drop (p + j.toNat + 1))) =
      ConLecheX86.Prove.Store.pointsToWords32 A (vs.set (p + j.toNat) v) := by
  have e : A + BitVec.ofNat 64 (4 * (p + j.toNat)) = b + j * 4#64 := by
    subst hb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [← ConLecheX86.Prove.Store.words32_cell_set A vs _ hj v, e]

/-- The prefix words stay when a binder's word is written. -/
theorem pre_set {w : List (BitVec 32)} {pre : List Nat} {p i : Nat} (v : BitVec 32)
    (h : ∀ j, j < p → (w.getD j 0#32).toNat = pre.getD j 0) :
    ∀ j, j < p → ((w.set (p + i) v).getD j 0#32).toNat = pre.getD j 0 := by
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
  exact h j hj

/-- **One binder more**: the word `p + i` written with the binder of field `i`. -/
theorem bnd_set (T : TierI) {w : List (BitVec 32)} {fvs : List Handle} {σ : RState} {p i : Nat} (v : BitVec 32)
    (hpi : p + i < w.length)
    (h : ∀ j, j < i → ∀ b, @fvarTypeD RState T.I (fvs.getD j 0) σ = .ok (b, σ) → (w.getD (p + j) 0#32).toNat = b)
    (hv : ∀ b, @fvarTypeD RState T.I (fvs.getD i 0) σ = .ok (b, σ) → v.toNat = b) :
    ∀ j, j < i + 1 → ∀ b, @fvarTypeD RState T.I (fvs.getD j 0) σ = .ok (b, σ) →
      ((w.set (p + i) v).getD (p + j) 0#32).toNat = b := by
  intro j hj b hb
  rcases Nat.lt_or_ge j i with hji | hji
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact h j hji b hb
  · have e : j = i := by omega
    subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hpi, Option.getD_some]
    exact hv b hb

/-- The binder of a live handle, as the word written: `fvarTyP` (below `2^32`). -/
theorem bnd_val (T : TierI) {σ : RState} {fv : Handle} {w : NodeE} (hv : σ.store.viewE? fv = some w)
    (h32 : fvarTyP σ.store fv < 2 ^ 32) :
    ∀ b, @fvarTypeD RState T.I fv σ = .ok (b, σ) → (BitVec.ofNat 32 (fvarTyP σ.store fv)).toNat = b := by
  intro b hb
  have hv' : (@IndCtx.store RState T.I σ).viewE? fv = some w := by rw [T.store_eq]; exact hv
  have hrun := @fvarTypeD_run RState T.I σ fv w hv'
  rw [T.store_eq] at hrun
  have e : (@fvarTypeD RState T.I fv) σ = .ok (fvarTyP σ.store fv, σ) := hrun
  rw [e] at hb
  cases hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]

/-- **The `fvar` arm**: the tag byte of unit `fv` is 2, so the node is an `fvar`, and unit
`fv + 3` (the high half of the fields' word at unit `fv + 2`) is its type: what `movl 12(%r15,%rdx,4)` reads. -/
theorem fvTy_hit {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {fv : Handle}
    {v : NodeE} (hv : st.viewE? fv = some v)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD fv 0#32)) = 2#32) :
    (us.getD (fv + 3) 0#32).toNat = fvarTyP st fv ∧ fvarTyP st fv < 2 ^ 32 := by
  have htag : (us.getD fv 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) := viewE_tag har hv
  have h2 : ConLecheX86.Prove.Store.tagOf (.e v) = 2 := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  cases v with
  | fvar i ty =>
    have hf := viewE_fields har hv
    simp only [FieldsOK2] at hf
    have hf' : u64At us (fv + 2) = pack i ty := hf
    have hfv : fv < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (Option.isSome_iff_exists.2 ⟨_, hv⟩)
    have hty : ty < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ty 3) (echildF hwf.toWF hv).2) hfv
    have e : fvarTyP st fv = ty := by simp only [fvarTyP, hv]
    have hhi : us.getD (fv + 2 + 1) 0#32 = BitVec.ofNat 32 ty := by
      rw [← ConLecheX86.Prove.Store.WordsU.u64At_hi, hf', pack_hiU (fvar_idx_lt hwf.toWF hv)]
    rw [show fv + 3 = fv + 2 + 1 from rfl, hhi, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hty]
    exact ⟨rfl, hty⟩
  | _ => first | exact absurd h2 (by decide) | simp [ConLecheX86.Prove.Store.tagOf] at h2

/-- **The other arms**: the tag byte of unit `fv` is not 2, so the node is not an `fvar` and its
binder is the node. -/
theorem fvTy_miss {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {fv : Handle}
    {v : NodeE} (hv : st.viewE? fv = some v)
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD fv 0#32)) == 2#32) = false) :
    fvarTyP st fv = fv := by
  have htag : (us.getD fv 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) := viewE_tag har hv
  cases v with
  | fvar i ty =>
    exfalso
    have h2 : (us.getD fv 0#32).toNat % 256 = 2 := htag
    have e : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD fv 0#32)) = 2#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [e] at ht
    simp at ht
  | _ => simp only [fvarTyP, hv]

theorem fvTy_bound {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {fv : Handle}
    {v : NodeE} (hv : st.viewE? fv = some v)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD fv 0#32)) = 2#32) : fv + 3 < us.length := by
  have htag : (us.getD fv 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) := viewE_tag har hv
  have h2 : ConLecheX86.Prove.Store.tagOf (.e v) = 2 := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have hsp := (viewE_span hwf har hv).2
  cases v with
  | fvar i ty =>
    have h6 : fv + 6 ≤ us.length := hsp
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 6) fv) h6
  | _ => first | exact absurd h2 (by decide) | simp [ConLecheX86.Prove.Store.tagOf] at h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem gr_cp2_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcl : (closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.cp2 g) := by
  have hg := gCode_of hk
  xenter hg
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlw15, hlw0⟩,
    hst, hhit, hrcx, hiF, hr8, hr9, hw32l, hinA, hpre, hbnd, hbody, hlive, hdone⟩ := hpre
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  obtain ⟨-, -, hregs0, -, hφt, hlim, hneed, -⟩ := id hargs
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by omega)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  obtain ⟨hrep, hgeo, hkag, hext, hφ, hext_pk, hrt, hroom⟩ := id hst
  have hf : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := by
    simp only [gMem, genRuleSig, GRO, GROw] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  generalize hO : (genRuleC T nd).Outcome 0 a R ra t = O
  simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
  rw [pure_sepConj_of_true hf, cctRO_sub, roomHas_sub]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨cw, hcw⟩ => ?_
  dsimp only
  rw [hsOut_sub (g.lw.getD 2 0#64) g.fvs]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨vf, hvf, hrdF⟩ => ?_
  dsimp only
  have hrdG : RdOK s.regs.rbx.toBitVec 64 := hrbx ▸ hf.2.1
  have hrdX : RdOK s.regs.rbp.toBitVec 24 := hrbp ▸ hcw.2.1
  have hrdF' : RdOK s.regs.r9.toBitVec (4 * vf.length) := hr9 ▸ hrdF
  have hvfl : vf.length = nF T a := by rw [← hhit.2.2.2.1, ← hvf, List.length_map]
  have hcwl : cw.length = 3 := hcw.1.len
  have hgwl : a.a.q.gw.length = 8 := hf.1.len
  rw [← hrbx, ← hrbp, ← hr9]
  have hnF : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = nF T a := by
    have h1 := hcw.1.nf
    simp only [hi32] at h1
    rw [BitVec.toNat_setWidth, h1]
    have := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    rw [h1] at this; show _ = a.a.x.nF; omega
  have hlw : (genRuleSig nd).regs a.σ a.a s0 := hregs0
  xrunH hg
  case h.h.hf =>
    rename_i hne
    have hlt : g.i < nF T a := by
      rcases Nat.lt_or_ge g.i (nF T a) with h | h
      · exact h
      · exfalso
        have : s.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) :=
          BitVec.eq_of_toNat_eq (by omega)
        simp [this] at hne
    have hj : s.regs.rcx.toBitVec.toNat < vf.length := by omega
    have hjl : g.i < g.fvs.length := by rw [hhit.2.2.2.1]; exact hlt
    have hfvj : (vf.getD s.regs.rcx.toBitVec.toNat 0#32).toNat = g.fvs.getD g.i 0 := by
      rw [hrcx, ← hvf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      rcases vf[g.i]? with _ | v <;> rfl
    have hlv : LiveE g.σ.store (g.fvs.getD g.i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      exact hhit.2.2.2.2.2.1 _ (List.getElem_mem hjl)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlv
    obtain ⟨hsp1, hsp2⟩ := viewE_span hrep.1.wf2 hrep.1.arena hv
    have hfv32 : g.fvs.getD g.i 0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlv
    have hfl : g.fvs.getD g.i 0 < g.x.img.us.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hsp2
    have hrdx : (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat = g.fvs.getD g.i 0 := by
      rw [BitVec.toNat_setWidth, hfvj]; omega
    have hBr : a.B = s.regs.r15.toBitVec := by rw [h15, hB]
    have hBrd : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
      rw [← hBr]; exact X86WP.RdOK.of_wr hkag.1.2.1
    have hidx0 : (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat < g.x.img.us.length := by
      rw [hrdx]; exact hfl
    have hidxB : (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32) * 8#64).toNat / 8 =
        g.fvs.getD g.i 0 := by
      rw [BitVec.toNat_mul, hrdx, BitVec.toNat_ofNat]; omega
    have hcase : (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32 ∧
          (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat + 3 < g.x.img.us.length ∧
          (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat + 12 / 4 < g.x.img.us.length) ∨
        BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) ≠ 2#32 := by
      by_cases h2 : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32
      · have hb := fvTy_bound hrep.1.wf2 hrep.1.arena hv (by rw [hrdx] at h2; exact h2)
        exact Or.inl ⟨h2, by rw [hrdx]; exact hb, by rw [hrdx]; omega⟩
      · exact Or.inr h2
    have hpj : rP T a + s.regs.rcx.toBitVec.toNat < g.w32.length := by rw [hw32l, hrcx]; omega
    have hb8 : s.regs.r8.toBitVec = g.lw.getD 9 0#64 + BitVec.ofNat 64 (4 * rP T a) := hr8
    have hv' : (@IndCtx.store RState T.I g.σ).viewE? (g.fvs.getD g.i 0) = some v := by rw [T.store_eq]; exact hv
    have hwrA : WrOK (g.lw.getD 9 0#64) (4 * g.w32.length) := by
      refine hra.2.2.2.within ?_
      have := hroom.le2
      have := hinA.1
      have := hinA.2
      have := (g.lw.getD 9 0#64).isLt
      rw [hw32l]
      simp only [BitVec.toNat_sub]
      omega
    have hwr8 : WrOK s.regs.r8.toBitVec (4 * nF T a) := by
      rw [hr8]
      refine hwrA.within ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, hw32l]
      have := Nat.mod_le (4 * rP T a) (2 ^ 64)
      omega
    have hC : Cp2Regs T nd a t s g :=
      ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlw15, hlw0⟩,
        hst, hhit, hrcx, hiF, hr8, hr9, hw32l, hinA, hpre, hbnd, hbody, hlive, hdone⟩
    clear hlw hregs0 hargs hacc hka hra harea hφt hlim hneed hneed' hs152 hsr hsw hts hgeo hkag hext hφ hrt hroom
      hmem hrdG hrdX hnF hcwl hgwl hvfl hsp1 hsp2 hfl hlv hfvj hjl hwrA hst hhit hiF hw32l hinA hpre
      hbnd hbody hlive hdone htsp hrbx hrbp hr12 hr13 h14 h15 hdf hkept hS hB hs0 hal hlw15 hlw0 hne
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [hBr, words32_split_at _ _ _ _ _ hb8 hpj]
    have hP := And.intro hC (And.intro hf (And.intro hJ (And.intro hcw (And.intro hvf (And.intro hrdF (And.intro hBr
      (And.intro hb8 (And.intro hpj (And.intro hv (And.intro hv' (And.intro hrep (And.intro hfv32 (And.intro hidxB
      (And.intro hrdx (And.intro hO (And.intro hr8 hr9))))))))))))))))
    clear hC hf hJ hcw hvf hrdF hBr hb8 hpj hv' hv hrep hfv32 hidxB hrdx hO hr8 hr9
    rcases hcase with ⟨htag2, hb3, hb3'⟩ | hne2
    focus
      xstep 4
      · rename_i hbr
        exact absurd htag2 (by simpa using hbr)
      refine cp2_rd12U (a := s.regs.r15.toBitVec) (us := g.x.img.us) (by xent)
        (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)) hb3 (fun hrd12 => ?_)
      xrunH hg
    rotate_left
    focus
      xstep 4
      rotate_left
      · rename_i hbr
        exact absurd hbr hne2
      xrunH hg
    rotate_left
    all_goals obtain ⟨hC, hf, hJ, hcw, hvf, hrdF, hBr, hb8, hpj, hv, hv', hrep, hfv32, hidxB, hrdx, hO, hr8, hr9⟩ := hP
    all_goals
      obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hlw15, hlw0⟩, hst, hhit, hrcx, hiF, -, -, hw32l, hinA, hpre, hbnd, hbody, hlive, hdone⟩ := id hC
    all_goals
      have hfvj : (vf.getD s.regs.rcx.toBitVec.toNat 0#32).toNat = g.fvs.getD g.i 0 := by
        rw [← hrdx, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (vf.getD s.regs.rcx.toBitVec.toNat 0#32).isLt (by decide))]
    all_goals have hpi : rP T a + g.i < g.w32.length := by rw [← hrcx]; exact hpj
    all_goals
      have h32P : fvarTyP g.σ.store (g.fvs.getD g.i 0) < 2 ^ 32 := by
        cases hvv : v with
        | fvar i0 ty0 =>
          have hv0 := hv.trans (congrArg some hvv)
          rw [show fvarTyP g.σ.store (g.fvs.getD g.i 0) = ty0 from by simp only [fvarTyP, hv0]]
          exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ty0 3) (echildF hrep.1.wf hv0).2) hfv32
        | _ =>
          have hv0 := hv.trans (congrArg some hvv)
          rw [show fvarTyP g.σ.store (g.fvs.getD g.i 0) = g.fvs.getD g.i 0 from by
            simp only [fvarTyP, hv0]]
          exact hfv32
    all_goals
      have hbv : ∀ b, @fvarTypeD RState T.I (g.fvs.getD g.i 0) g.σ = .ok (b, g.σ) →
        (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0))).toNat = b := bnd_val T hv h32P
    all_goals
      have hvw : ∀ u : BitVec 32, u.toNat = fvarTyP g.σ.store (g.fvs.getD g.i 0) →
          u = BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)) := fun u hu => by
        apply BitVec.eq_of_toNat_eq; rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32P]
    all_goals
      have hhit2 : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32 →
          g.x.img.us.getD ((BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat + 3) 0#32
            = BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)) := by
        rw [hrdx]; exact fun ht => hvw _ (fvTy_hit hrep.1.wf2 hrep.1.arena hv ht).1
    all_goals
      have hhit3 : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32 →
          g.x.img.us.getD ((BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat + 12 / 4) 0#32
            = BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)) := hhit2
    all_goals
      have hmiss2 : (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
            (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) == 2#32) = false →
          vf.getD s.regs.rcx.toBitVec.toNat 0#32
            = BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)) := by
        rw [hrdx]; exact fun ht => hvw _ (by rw [hfvj, fvTy_miss hrep.1.arena hv ht])
    rotate_left
    · have hT : (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
          (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) == 2#32) = false := by
        first | assumption | exact beq_eq_false_iff_ne.2 hne2 | simpa using hne2
      xcut (.cp2 { g with i := g.i + 1, w32 := g.w32.set (rP T a + g.i) (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0))) })
      case pre =>
        refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, hlw15, hlw0⟩, hst, hhit, ?_, by show g.i + 1 ≤ nF T a; omega, hr8, hr9,
          by simp only [List.length_set]; exact hw32l, hinA, pre_set _ hpre,
          bnd_set T _ hpi hbnd hbv, hbody, hlive, hdone⟩
        show (s.regs.rcx.toBitVec + 1#64).toNat = g.i + 1
        have := hinA.2
        have := g.rt.isLt
        rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      case mem =>
        have hJ' := w32_room_swap
          (vs' := g.w32.set (rP T a + g.i) (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0))))
          (by rw [List.length_set]) hJ
        have e1 := words32_set_at (g.lw.getD 9 0#64) s.regs.r8.toBitVec s.regs.rcx.toBitVec (rP T a) g.w32
          hb8 hpj (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)))
        rw [hrcx] at e1
        simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
        rw [pure_sepConj_of_true hf, cctRO_sub, roomHas_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨J, hJ'⟩, sat_ex.2 ⟨⟨cw, hcw⟩, ?_⟩⟩
        dsimp only
        rw [hsOut_sub (g.lw.getD 2 0#64) g.fvs]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨vf, hvf, hrdF⟩, ?_⟩
        dsimp only
        rw [← hrbx, ← hrbp, ← hr9]
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [hBr, ← e1]
        try simp only [sw3264] at hm
        rw [hmiss2 hT] at hm
        rw [hrcx] at hm
        xsep hm
      case meas => show nF T a - (g.i + 1) < nF T a - g.i; omega
    · have hT : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD
          (BitVec.setWidth 64 (vf.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat 0#32)) = 2#32 := by
        first | assumption | exact htag2
      xcut (.cp2 { g with i := g.i + 1, w32 := g.w32.set (rP T a + g.i) (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0))) })
      case pre =>
        refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, hlw15, hlw0⟩, hst, hhit, ?_, by show g.i + 1 ≤ nF T a; omega, hr8, hr9,
          by simp only [List.length_set]; exact hw32l, hinA, pre_set _ hpre,
          bnd_set T _ hpi hbnd hbv, hbody, hlive, hdone⟩
        show (s.regs.rcx.toBitVec + 1#64).toNat = g.i + 1
        have := hinA.2
        have := g.rt.isLt
        rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      case mem =>
        have hJ' := w32_room_swap
          (vs' := g.w32.set (rP T a + g.i) (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0))))
          (by rw [List.length_set]) hJ
        have e1 := words32_set_at (g.lw.getD 9 0#64) s.regs.r8.toBitVec s.regs.rcx.toBitVec (rP T a) g.w32
          hb8 hpj (BitVec.ofNat 32 (fvarTyP g.σ.store (g.fvs.getD g.i 0)))
        rw [hrcx] at e1
        simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
        rw [pure_sepConj_of_true hf, cctRO_sub, roomHas_sub]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨J, hJ'⟩, sat_ex.2 ⟨⟨cw, hcw⟩, ?_⟩⟩
        dsimp only
        rw [hsOut_sub (g.lw.getD 2 0#64) g.fvs]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_ex.2 ⟨⟨vf, hvf, hrdF⟩, ?_⟩
        dsimp only
        rw [← hrbx, ← hrbp, ← hr9]
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [hBr, ← e1]
        try simp only [sw3264] at hm
        first | rw [hhit2 hT] at hm | rw [hhit3 hT] at hm
        rw [hrcx] at hm
        xsep hm
      case meas => show nF T a - (g.i + 1) < nF T a - g.i; omega
  rename_i heq _
  have hgi : g.i = nF T a := by
    have := congrArg BitVec.toNat heq
    rw [hnF, hrcx] at this; exact this
  have hrP32 : rP T a < 2 ^ 32 := by
    have h1 := hf.1.npre
    have h32 := (hi32 a.a.q.gw 6).isLt
    rw [h1] at h32; exact h32
  have hnF32 : nF T a < 2 ^ 32 := by
    have h1 := hcw.1.nf
    have h32 := (hi32 cw 0).isLt
    rw [h1] at h32; exact h32
  have hgP : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
    have h1 := hf.1.npre
    simp only [hi32] at h1
    rw [BitVec.toNat_setWidth, h1]
    show a.a.g.pre.length % 2 ^ 64 = a.a.g.pre.length
    omega
  have hgl : P2.GLive a.σ.store a.a.g := hregs0.2.2.2.2.2.2.2.2.2.1
  have hfvl : g.fvs.length = nF T a := hhit.2.2.2.1
  have hA : g.w32.map BitVec.toNat = a.a.g.pre ++ g.fvs.map (fvarTyP g.σ.store) := by
    refine w32_eq_of (by rw [hw32l, List.length_map, hfvl]) hpre ?_
    intro j hj
    rw [List.length_map, hfvl] at hj
    have hjf : j < g.fvs.length := by omega
    have hlj : LiveE g.σ.store (g.fvs.getD j 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some]
      exact hhit.2.2.2.2.2.1 _ (List.getElem_mem hjf)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hlj
    have hw' : (@IndCtx.store RState T.I g.σ).viewE? (g.fvs.getD j 0) = some w := by rw [T.store_eq]; exact hw
    have hrun := @fvarTypeD_run RState T.I g.σ (g.fvs.getD j 0) w hw'
    rw [T.store_eq] at hrun
    rw [hbnd j (by omega) _ hrun]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjf, Option.map_some,
      Option.getD_some]
  have hlvA : ∀ b ∈ g.w32.map BitVec.toNat, LiveE g.σ.store b := by
    rw [hA]
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact (hgl.pre b hb).ext hext
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      have hlx := hhit.2.2.2.2.2.1 x hx
      unfold fvarTyP
      split
      · rename_i i0 ty0 hv0
        exact (echildF hrep.1.wf hv0).1
      · exact hlx
  have hAl : rP T a + nF T a < 2 ^ 62 := by
    have := hinA.2
    have := g.rt.isLt
    omega
  have hwrA : WrOK (g.lw.getD 9 0#64) (4 * g.w32.length) := by
    refine hra.2.2.2.within ?_
    have := hroom.le2
    have := hinA.1
    have := hinA.2
    have := (g.lw.getD 9 0#64).isLt
    rw [hw32l]
    simp only [BitVec.toNat_sub]
    omega
  have hrdA : RdOK (g.lw.getD 9 0#64) (4 * g.w32.length) := X86WP.RdOK.of_wr hwrA
  have hracc : IbRoomAcc a.S g.rt a.rl := by
    refine ⟨hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.within ?_⟩
    have := hroom.le2
    have := g.rt.isLt
    simp only [BitVec.toNat_sub]
    omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 160) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hb32 : g.ihs.getD 0 0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  rw [ptw32_store_heap]
  xcallIL (fun _ _ _ _ _ => SepProp.NoRO.pure _) hcl with
    (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨g.lw.getD 9 0#64, g.w32.map BitVec.toNat, 0, g.ihs.getD 0 0⟩⟩ : IArgs T ClA)
    (X86WP.Heap.pointsToWords32 (g.lw.getD 9 0#64) g.w32)
    (ConLecheX86.Prove.F9.pointsToWords32RO (g.lw.getD 9 0#64) g.w32) emp (frame := F1)
  case hl => exact lends_words32 _ _
  case hx =>
    show _ ⊢ HsRO _ _
    rw [sepConj_emp]
    unfold HsRO
    exact Entails.sepExists_right g.w32 (SepProp.pure_intro ⟨rfl, hrdA⟩)
  case hdup => rw [sepConj_emp]; exact entails_refl _
  case hmem => delta IAt; dsimp only; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨rfl, ?_, rfl, ?_, by rw [List.length_map, hw32l]; omega, hlive, hlvA⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = _
      rw [List.length_map, hw32l, BitVec.toNat_add, hnF, hgP]
      omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.lw.getD 11 0#64))).toNat = g.ihs.getD 0 0
      rw [BitVec.toNat_setWidth, hbody]
      omega
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nd + 64) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hkag
  case hracc => exact hracc
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [← hO]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_any' hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt
    dsimp only
    xrunH hg
    xend
    rw [← hO]
    have hr1 : s1.regs.rax.toBitVec.toNat = v := hres1.1
    have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
    simp only [closeLamsSig] at hm
    have hrteq : rt1.toNat = g.rt.toNat := by
      have h := hm
      simp only [sepConj_assoc, sepConj_pure_left_comm] at h
      exact (sat_pure_sepConj.1 h).1
    rw [sepConj_comm (X86WP.Heap.pointsToWords32 _ _) _, pure_sepConj_of_true hrteq] at hm
    have e : rt1 = g.rt := BitVec.eq_of_toNat_eq hrteq
    subst e
    have hM1' : @closeLamsF2 RState T.I (a.a.g.pre ++ g.fvs.map (fvarTyP g.σ.store)) 0 (g.ihs.getD 0 0) g.σ =
        .ok (v, σ1) := by rw [← hA]; exact hM1
    have hmap : (g.fvs.mapM (@ClassGen.binder RState T.I a.a.g)) g.σ = .ok (g.fvs.map (fvarTyP g.σ.store), g.σ) := by
      have h := @ConLecheX86.Prove.F11.G4.P6.binders_run RState T.I a.a.g g.σ g.fvs (fun x hx => by
        rw [T.store_eq]; exact hhit.2.2.2.2.2.1 x hx)
      rw [T.store_eq] at h
      exact h
    have hroomE : (X86WP.Heap.pointsToWords32 s.regs.r9.toBitVec vf ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 9 0#64) g.w32) ∗ J ⊢
        memRegion a.rt (g.rt.toNat - a.rt.toNat) := by
      refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono ?_ ?_)) hJ
      · rw [hr9]; unfold P1.HsOut; exact Entails.sepExists_right vf (SepProp.pure_intro ⟨hvf, hrdF⟩)
      · rw [ptw32_store_heap]; exact entails_refl _
    have hloc := locals_region s.regs.rsp.toBitVec g.lw hlw15
    have hfa : a.lo.toNat + 152 ≤ (s.regs.rsp.toBitVec + 152#64).toNat := by rw [← htsp]; omega
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some v) σ1 x1 φ1 g.rt ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨?_, ?_, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hacc1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom1⟩ ?_
    · show s.regs.rsp.toBitVec + 160#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · show @classGenRuleF2 RState T.I a.a.g a.a.q.rd.recCls a.a.cvGs a.a.rlvls a.a.c a.a.x a.σ = .ok (some v, σ1)
      refine hdone _ _ ?_
      rw [RM.bind_ok hmap, RM.bind_ok hM1']
      rfl
    · refine ⟨?_, hres1.2⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
      have hv32' : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hres1.2
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, Nat.mod_eq_of_lt hv32',
        Nat.mod_eq_of_lt (Nat.lt_trans hv32' (by decide))]
    · simp only [genRuleSig, GRO, GROw]
      rw [pure_sepConj_of_true hf, cctRO_sub, htsp, frame_area hfa]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex.2 ⟨⟨cw, hcw⟩, ?_⟩
      dsimp only
      refine SepProp.Satisfies.mono (ent_via
        (A := (X86WP.Heap.pointsToWords32 s.regs.r9.toBitVec vf ∗ X86WP.Heap.pointsToWords32 (g.lw.getD 9 0#64) g.w32) ∗ J)
        (by xent) hroomE ?_) hm
      refine ent_via (A := s.regs.rsp.toBitVec ↦₆₄* g.lw) (by xent) hloc ?_
      rw [← hrbx, ← hrbp]
      xent

end ConLecheX86.F2.Prove.F11.G4.P0bRCp2
