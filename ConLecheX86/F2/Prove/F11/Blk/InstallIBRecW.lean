import ConLecheX86.F2.Prove.F11.Blk.InstallIBComp
import ConLecheX86.F2.Prove.F11.Blk.InstallIBFrame
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F11.Blk.InstallIBBumpRecs
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMem
import ConLecheX86.F2.Prove.F11.Blk.RecFireLv
import ConLecheX86.Prove.F11.Blk.RecFireWords
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.F11.Blk.RecFireLvD
import ConLecheX86.Prove.F11.Blk.LevelsLive
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

set_option autoImplicit false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

namespace RecW

universe uR

theorem wpS_sepEx [XHost] {α : Sort uR} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (Satisfies (P x))) : wpS p Q E s (Satisfies (SepProp.sepExists P)) := by
  intro mm hmm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := hmm
  exact h x mm ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The five slots as cells. -/
theorem slots5 (sp w0 w1 w2 w3 w4 : BitVec 64) :
    (sp ↦₆₄* [w0, w1, w2, w3, w4]) =
      ((sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ w1) ∗ ((sp + 16#64) ↦₆₄ w2) ∗ ((sp + 24#64) ↦₆₄ w3) ∗
        ((sp + 32#64) ↦₆₄ w4)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e1 : sp + 8#64 + 8#64 = sp + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : sp + 16#64 + 8#64 = sp + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : sp + 24#64 + 8#64 = sp + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]

/-- A word list owns its bytes. -/
theorem words64_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    simp only [X86WP.Heap.pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | cons w ws ih =>
    rw [X86WP.Heap.pointsToWords64_cons, List.length_cons,
      show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia, memRegion_split _ 8 _ (by simp at h; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by simp at h; lia))

/-- Nine cells from `sp` up, as one word list. -/
theorem cells9 (sp w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) :
    (sp ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8]) =
      ((sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ w1) ∗ ((sp + 16#64) ↦₆₄ w2) ∗ ((sp + 24#64) ↦₆₄ w3) ∗
        ((sp + 32#64) ↦₆₄ w4) ∗ ((sp + 40#64) ↦₆₄ w5) ∗ ((sp + 48#64) ↦₆₄ w6) ∗ ((sp + 56#64) ↦₆₄ w7) ∗
        ((sp + 64#64) ↦₆₄ w8)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e1 : sp + 8#64 + 8#64 = sp + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : sp + 16#64 + 8#64 = sp + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : sp + 24#64 + 8#64 = sp + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : sp + 32#64 + 8#64 = sp + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : sp + 40#64 + 8#64 = sp + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : sp + 48#64 + 8#64 = sp + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : sp + 56#64 + 8#64 = sp + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- **The frame given back at the return**: the return cell, the four saved words, the five slots, the call
slot and the stack area below it are the return cell's bytes and the caller's stack area `[lo, sp + 72)`. -/
theorem ret_frame (sp lo ra w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) (Rst : SepProp)
    (h1 : lo.toNat + 8 ≤ sp.toNat) (h2 : sp.toNat + 80 ≤ 2 ^ 64) :
    ((sp + 72#64) ↦₆₄ ra) ∗ ((sp + 64#64) ↦₆₄ w8) ∗ ((sp + 56#64) ↦₆₄ w7) ∗ ((sp + 48#64) ↦₆₄ w6) ∗
        ((sp + 40#64) ↦₆₄ w5) ∗ (sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ w1) ∗ ((sp + 16#64) ↦₆₄ w2) ∗
        ((sp + 24#64) ↦₆₄ w3) ∗ ((sp + 32#64) ↦₆₄ w4) ∗ memRegion (sp - 8#64) 8 ∗
        memRegion lo ((sp - 8#64).toNat - lo.toNat) ∗ Rst ⊢
      memRegion (sp + 72#64) 8 ∗ memRegion lo ((sp + 72#64).toNat - lo.toNat) ∗ Rst := by
  have h72 : (sp + 72#64).toNat = sp.toNat + 72 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
  have h8 : (sp - 8#64).toNat = sp.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : sp + 72#64 - BitVec.ofNat 64 80 = sp - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : sp - 8#64 + BitVec.ofNat 64 8 = sp := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_below (lo := lo) (r := sp + 72#64) (n := 80) (by lia), e1,
    show (80 : Nat) = 8 + 72 from rfl, memRegion_split (sp - 8#64) 8 72 (by lia), e2,
    show (sp + 72#64).toNat - (8 + 72) - lo.toNat = (sp - 8#64).toNat - lo.toNat by lia]
  have hw : (sp ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8]) ⊢ memRegion sp 72 :=
    words64_region sp _ (by simp only [List.length_cons, List.length_nil]; lia)
  rw [cells9] at hw
  have hre : ((sp + 72#64) ↦₆₄ ra) ∗ ((sp + 64#64) ↦₆₄ w8) ∗ ((sp + 56#64) ↦₆₄ w7) ∗ ((sp + 48#64) ↦₆₄ w6) ∗
        ((sp + 40#64) ↦₆₄ w5) ∗ (sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ w1) ∗ ((sp + 16#64) ↦₆₄ w2) ∗
        ((sp + 24#64) ↦₆₄ w3) ∗ ((sp + 32#64) ↦₆₄ w4) ∗ memRegion (sp - 8#64) 8 ∗
        memRegion lo ((sp - 8#64).toNat - lo.toNat) ∗ Rst ⊢
      ((sp + 72#64) ↦₆₄ ra) ∗ ((memRegion (sp - 8#64) 8 ∗ ((sp ↦₆₄ w0) ∗ ((sp + 8#64) ↦₆₄ w1) ∗
        ((sp + 16#64) ↦₆₄ w2) ∗ ((sp + 24#64) ↦₆₄ w3) ∗ ((sp + 32#64) ↦₆₄ w4) ∗ ((sp + 40#64) ↦₆₄ w5) ∗
        ((sp + 48#64) ↦₆₄ w6) ∗ ((sp + 56#64) ↦₆₄ w7) ∗ ((sp + 64#64) ↦₆₄ w8))) ∗
        memRegion lo ((sp - 8#64).toNat - lo.toNat)) ∗ Rst := by
    xent
  exact SepProp.entails_trans hre (sepConj_mono (pointsTo64_memRegion (sp + 72#64) ra)
    (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hw))))

/-- **The DL record and the room's words as `inOutF` at the fires `fvs`** (form (A), `installIC`'s out cell). -/
theorem inOutF_of {x : InA} {cs : List CInfoH} {fvs : List RecRuleFireH} {s : MachineData} {rt rt' : BitVec 64}
    {dws rws : List (BitVec 64)} {W : WR}
    (h : s.regs.rax.toBitVec = rt ∧
      (∃ tbs, x.ts = tbs.filterMap id ∧ DLAt x.b x.R (W ++ [(x.q, x.qws)]) cs tbs fvs dws) ∧
      WRLay (rt + BitVec.ofNat 64 (8 * dws.length)) W rws ∧
      rt.toNat + 8 * dws.length + 8 * rws.length = rt'.toNat) :
    ((rt ↦₆₄* dws) ∗ ((rt + BitVec.ofNat 64 (8 * dws.length)) ↦₆₄* rws)) ⊢ inOutF x cs fvs s rt rt' := by
  unfold inOutF
  refine Entails.sepExists_right dws ?_
  refine Entails.sepExists_right rws ?_
  refine Entails.sepExists_right W ?_
  exact Entails.pure_right h (entails_refl _)

/-- A `mapM` in `AM σ` that succeeds answers as many values as the list has elements. -/
theorem mapM_length {σ α β : Type} : ∀ (l : List α) (g : α → AM σ β) (s s' : σ) (r : List β),
    (l.mapM g) s = .ok (r, s') → r.length = l.length
  | [], g, s, s', r, h => by
    rw [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := amPure_ok h
    rfl
  | x :: l, g, s, s', r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, s1, -, h2⟩ := amBind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := amBind_ok h2
    obtain ⟨rfl, -⟩ := amPure_ok h4
    rw [List.length_cons, List.length_cons, mapM_length l g s1 s2 bs h3]

/-- The formers of all members are `p.k` many. -/
theorem formersTake_length_k {σ : Type} [IndCtx σ] {p : BlockShape} {isRec : Bool}
    {fs : List CInfoH} {s s' : σ} (h : @formersTake σ _ p isRec p.k s = .ok (fs, s')) :
    fs.length = p.k := by
  have hl := mapM_length (σ := σ) _ _ s s' fs h
  rw [hl]
  simp only [List.length_take, List.length_zipIdx, List.length_map, BlockShape.k, Nat.min_self]

/-- The flattened groups of a list of members are as many as its constructors. -/
theorem ctorGroups_flat_length (nP : Nat) : ∀ (ms : List MemberShape),
    ((ms.map fun m => (m.cvT.name, m.ctors)).flatMap
      fun g => g.2.map fun c => (CInfoH.ctorInfo c.1 nP c.2 g.1)).length = numCtorsOf ms
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_map, numCtorsOf,
      ctorGroups_flat_length nP l]

/-- All constructors: `p.numCtors` many. -/
theorem ctorsTake_length_k (p : BlockShape) : (ctorsTake p p.k).length = p.numCtors := by
  have e : p.ctorGroups.take p.k = p.members.map fun m => (m.cvT.name, m.ctors) := by
    simp only [BlockShape.ctorGroups, BlockShape.k]
    exact List.take_of_length_le (by simp)
  simp only [ctorsTake, e, BlockShape.numCtors]
  exact ctorGroups_flat_length p.nP p.members

/-- `blockRecs` answers one record per recursor. -/
theorem blockRecs_length {σ : Type} [IndCtx σ] {p : BlockShape} : ∀ (l : List RecShape) {s s' : σ}
    {rs : List CInfoH}, @blockRecsF2 σ _ p l s = .ok (rs, s') → rs.length = l.length
  | [], s, s', rs, h => by
    obtain ⟨hrs, -⟩ := amPure_ok h
    subst hrs; rfl
  | rc :: l, s, s', rs, h => by
    unfold blockRecsF2 at h
    obtain ⟨f0, t0, hf0, h2⟩ := amBind_ok h
    obtain ⟨rs', t1, hrs0, h3⟩ := amBind_ok h2
    have hrs' : @blockRecsF2 σ _ p l t0 = .ok (rs', t1) := hrs0
    obtain ⟨hr1, -⟩ := amPure_ok h3
    subst hr1
    simp only [List.length_cons, blockRecs_length l hrs']

theorem wpS_fact [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop} (hf : ∀ mm : Mem 64, mm ⊨ P → φ)
    (h : φ → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  fun mm hmm => h (hf mm hmm) mm hmm

/-- **Two records of the chunks at one address agree at index `i`**. -/
theorem ro_agree {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} (he : InRO R a e) (he' : InRO R a e')
    {F : SepProp} {mm : Mem 64} (hm : mm ⊨ ROCells R ∗ F) (i : Nat) (h8 : 8 * i < 2 ^ 64)
    (hi : i < e.length) (hi' : i < e'.length) : e.getD i 0#64 = e'.getD i 0#64 := by
  have hm1 : mm ⊨ (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F)) := by
    refine Satisfies.mono ?_ hm
    refine SepProp.entails_trans (sepConj_mono_left (ro_take he)) ?_
    refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take he'))) ?_
    xent
  have e0 : a + BitVec.ofNat 64 (8 * i) - a = BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  have hk0 : (a + BitVec.ofNat 64 (8 * i) - a).toNat = 8 * i := by
    rw [e0]; simp only [BitVec.toNat_ofNat]; lia
  have hd : 8 * i / 8 = i := by lia
  have r1 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e)
    (off := 8 * i) (SepProp.entails_refl _) hk0 (by lia) (by rw [hd]; exact hi)
  have r2 := MemRd.of_words64RO_in (P := (a ↦₆₄ᵣ* e) ∗ ((a ↦₆₄ᵣ* e') ∗ (ROCells R ∗ F))) (ws := e')
    (off := 8 * i) (F := (a ↦₆₄ᵣ* e) ∗ (ROCells R ∗ F)) (by xent) hk0 (by lia)
    (by rw [hd]; exact hi')
  rw [hd] at r1 r2
  obtain ⟨i1, h1, e1⟩ := r1 mm hm1
  obtain ⟨i2, h2, e2⟩ := r2 mm hm1
  rw [h1] at h2
  cases h2
  exact e1.symm.trans e2

/-- **Two records of the chunks at one address of the same length are one list.** -/
theorem ro_agree_eq {R : RO} {a : BitVec 64} {e e' : List (BitVec 64)} (he : InRO R a e)
    (he' : InRO R a e') (hl : e.length = e'.length) (h8 : 8 * e.length < 2 ^ 64)
    {F : SepProp} {mm : Mem 64} (hm : mm ⊨ ROCells R ∗ F) : e = e' := by
  refine List.ext_getElem hl fun i hi hi' => ?_
  have h := ro_agree he he' hm i (by lia) hi hi'
  rwa [getD_eq _ _ hi, getD_eq _ _ hi'] at h

theorem lt264 {n : Nat} (h : n < 128) : n < 2 ^ 64 := by
  have h1 : (2:Nat) ^ 7 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by lia) (by lia)
  have h2 : (2:Nat) ^ 7 = 128 := by decide
  lia

theorem midMem_ro {T : TierI} {a : IArgs T InA} {Fr : SepProp} {ra : Int64}
    {t : MachineData} {sp : BitVec 64} {sl : List (BitVec 64)} {dl : BitVec 64} {m : Mid T}
    {mm : Mem 64} (h : mm ⊨ MidMem T a Fr ra t sp sl dl m) :
    mm ⊨ ROCells a.a.R ∗ SepProp.anyHeap :=
  Satisfies.mono (SepProp.entails_trans (by unfold MidMem; xent : MidMem T a Fr ra t sp sl dl m ⊢ ROCells a.a.R ∗ _)
    (sepConj_mono_right (entails_anyHeap _))) h

/-- The top 8 bytes of a stack area. -/
theorem split8 {lo r q : BitVec 64} (hq : r = q + 8#64) (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion q 8 ∗ memRegion lo (q.toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = q := by rw [hq]; exact BitVec.add_sub_cancel _ _
  have e2 : r.toNat - 8 = q.toNat := by
    have hr := r.isLt
    have hq' : q = r - 8#64 := by rw [hq]; exact (BitVec.add_sub_cancel _ _).symm
    rw [hq', BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  rw [e1, e2]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rsi' (s : MachineData) (ra : Int64) : (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem cvLiveN_ext {st st' : Store} {cv : CValH} (h : CVLiveN st cv) (hx : st.Ext st') :
    CVLiveN st' cv :=
  ⟨h.1.ext hx, h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

theorem shapeLive_ext {st st' : Store} {p : BlockShape} (h : ShapeLive st p) (hx : st.Ext st') :
    ShapeLive st' p :=
  ⟨fun ms hms => ⟨cvLiveN_ext (h.1 ms hms).1 hx, (h.1 ms hms).2.1.ext hx,
      fun c hc => cvLiveN_ext ((h.1 ms hms).2.2 c hc) hx⟩,
    h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A list of eight words, named. -/
theorem list8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

def dlSet (dws : List (BitVec 64)) (j : Nat) (mid : List (BitVec 64)) : List (BitVec 64) :=
  dws.take (1 + 8 * j) ++ mid ++ dws.drop (9 + 8 * j)

theorem dlSet_self (dws : List (BitVec 64)) (j : Nat) : dlSet dws j (dlDesc dws j) = dws := by
  have h : dws.drop (9 + 8 * j) = (dws.drop (1 + 8 * j)).drop 8 := by
    rw [List.drop_drop]; congr 1; lia
  unfold dlSet dlDesc
  rw [List.append_assoc, h, List.take_append_drop, List.take_append_drop]

theorem dlDesc_length {dws : List (BitVec 64)} {j : Nat} (hj : 9 + 8 * j ≤ dws.length) :
    (dlDesc dws j).length = 8 := by
  simp only [dlDesc, List.length_take, List.length_drop]
  lia

theorem dlSet_split (dl : BitVec 64) (dws mid : List (BitVec 64)) (j : Nat)
    (hj : 1 + 8 * j ≤ dws.length) (hm : mid.length = 8) :
    (dl ↦₆₄* dlSet dws j mid) = (dl ↦₆₄* dws.take (1 + 8 * j)) ∗
      (((dl + BitVec.ofNat 64 (8 * (1 + 8 * j))) ↦₆₄* mid) ∗
        ((dl + BitVec.ofNat 64 (8 * (1 + 8 * j)) + BitVec.ofNat 64 64) ↦₆₄*
          dws.drop (9 + 8 * j))) := by
  simp only [dlSet, List.append_assoc]
  rw [WordList.words_append, WordList.words_append, List.length_take, Nat.min_eq_left hj, hm,
    show 8 * 8 = 64 from rfl]

/-- The chunks lent out and given back. -/
theorem ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    (ROCells R ∗ (a ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro_give h hh x, fun x => ro_take h hh x⟩)

/-- A `wpS` under a weaker assertion. -/
theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (Satisfies P')) :
    wpS p Q E s (Satisfies P) :=
  fun mm hmm => k mm (Satisfies.mono h hmm)

/-- **What word 6 of a REC descriptor needs of `ib_rec_fire`'s answer**: 0 and `.plain`, or a FIRE record in
the word records `W`. -/
def FireOK (b : Blk) (R : RO) (W : WR) (rax : BitVec 64) (f : RecRuleFireH) : Prop :=
  (rax = 0#64 ∧ f = .plain) ∨ (rax ≠ 0#64 ∧ FireIn b R W rax f)

/-- **`recFire` never answers `.levels`**. -/
theorem recFire_ne_levels {σ : Type} [IndCtx σ] {p : BlockShape} {rc : RecShape} {s s' : σ}
    {lv : List Handle} (h : @recFireF2 σ _ p rc s = .ok (.levels lv, s')) : False :=
  ConLecheX86.F2.Prove.F11.Blk.RecFireLv.recFire_ne_levels h

/-- **`ib_rec_fire`'s room, as words**: the bytes `[rt, rt1)` it leaves are one run of words, tiled by a word
record `Wn` that holds the FIRE record when there is one. -/
theorem rfOut_words {x : Tbl.RfA} {fv : RecRuleFireH} {st : MachineData} {rt rt1 : BitVec 64} (b : Blk) (R : RO)
    (hres : fv = .plain → st.regs.rax.toBitVec = 0#64) (hnl : ∀ lv, fv ≠ .levels lv)
    (hal : rt.toNat % 8 = 0) (hal1 : rt1.toNat % 8 = 0) (hle : rt.toNat ≤ rt1.toNat) (hpos : 0 < rt.toNat)
    (hal8 : ∀ lv ps, fv = .nested lv ps → st.regs.rax.toBitVec.toNat % 8 = 0) :
    Tbl.rfOut x fv st rt rt1 ⊢ ∃∗ nw : List (BitVec 64), ∃∗ Wn : WR,
      ⌜WRLay rt Wn nw ∧ rt.toNat + 8 * nw.length = rt1.toNat ∧ FireOK b R Wn st.regs.rax.toBitVec fv⌝ ∗
        (rt ↦₆₄* nw) :=
  ConLecheX86.Prove.F11.Blk.RecFireWords.rfOut_words b R hres hnl hal hal1 hle hpos hal8

theorem wrLay_acc : ∀ (W : WR) (base : BitVec 64) (ws : List (BitVec 64)),
    WRLay base W ws → RdOK base (8 * ws.length) → WRAcc W
  | [], _, _, _, _ => trivial
  | (q, esF2) :: rest, base, ws, h, hr => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h
    simp only [List.length_append] at hr
    simp only [WRAcc]
    refine ⟨?_, wrLay_acc rest _ tl hrest ?_⟩
    · exact hr.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
    · exact hr.sub (8 * esF2.length) (8 * tl.length) (by lia)

/-- A callee whose model is `pure ()` leaves the model state as it was. -/
theorem pure_ok' {v : Unit} {σ σ' : RState} (h : (pure () : RM Unit) σ = .ok (v, σ')) : σ' = σ := by
  change Except.ok ((), σ) = Except.ok (v, σ') at h
  cases h; rfl

theorem bumpLGen_ok' {σ : Type} [IndCtx σ] {v : Unit} {s s' : σ}
    (h : (bumpLGen : AM σ Unit) s = .ok (v, s')) : s' = IndCtx.bumpGen s := by
  have he : (((), IndCtx.bumpGen s) : Unit × σ) = (v, s') := Except.ok.inj h
  exact (congrArg Prod.snd he).symm

theorem wpS_callICm {Dsc : Blk → RO → WR → List (BitVec 64) → CInfoH → Prop} {nd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (cm0 W K I hI hN Dsc nd).Meets 0 f) (y : IArgs (envTier W K I hI hN) CmA)
    (hmem : P ⊢ IAt (envTier W K I hI hN) y y.x y.φ y.rt ((cmSig Dsc nd).xcells y.a)
      s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : (cmSig Dsc nd).regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe y.x y.σ) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hroom : IbRoomOK y.rb y.rt y.rl) (hA : Area0Facts y.x.env y.a.b)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x) (hracc : IbRoomAcc y.S y.rt y.rl)
    (hxacc : (cmSig Dsc nd).xacc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
      (rt' : BitVec 64),
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) ((cmSig Dsc nd).view y.a y.fe ()) x' σ' →
      IGeom (envTier W K I hI hN) y.x x' → KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x' →
      y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img → y.rt.toNat ≤ rt'.toNat → IbRoomOK y.rb rt' y.rl →
      σ' = y.σ → CR0 x'.env (afterCall s s').regs.rax.toBitVec y.a.c →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (IAt (envTier W K I hI hN) y x' φ' rt'
          ((cmSig Dsc nd).xcells y.a ∗
            (cmSig Dsc nd).out y.a () (afterCall s s').noMem y.rt rt') s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗
        IbRoom y.S y.rb y.rt y.rl ∗ (cmSig Dsc nd).xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [IAt]
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, htop, hlo, ?_, hroom⟩, hA⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]
      have hnd : (cmSig Dsc nd).need = nd := rfl
      lia
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta cm0 ConLecheX86.F2.Prove.F11.G2.ibXC at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', rt', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨⟨hmo, hres, hrep', hgeom, hacc', hext, hφ, hext_pk, hrt, hroom'⟩, hx⟩, hh1⟩ := hh1
    refine hret s' σ' x' φ' rt' hrep' hgeom hacc' hext hφ hext_pk hrt hroom' (pure_ok' hmo) hx mm
      ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [IAt]
    delta Reg64s.get64
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hracc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; lia)

/-- A descriptor's eight words as cells at the displacements the instructions use. -/
theorem words8 (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (p ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) =
      ((p ↦₆₄ w0) ∗ ((p + 8#64) ↦₆₄ w1) ∗ ((p + 16#64) ↦₆₄ w2) ∗ ((p + 24#64) ↦₆₄ w3) ∗
        ((p + 32#64) ↦₆₄ w4) ∗ ((p + 40#64) ↦₆₄ w5) ∗ ((p + 48#64) ↦₆₄ w6) ∗
        ((p + 56#64) ↦₆₄ w7)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e1 : p + 8#64 + 8#64 = p + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1]
  have e2 : p + 16#64 + 8#64 = p + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2]
  have e3 : p + 24#64 + 8#64 = p + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e3]
  have e4 : p + 32#64 + 8#64 = p + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e4]
  have e5 : p + 40#64 + 8#64 = p + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e5]
  have e6 : p + 48#64 + 8#64 = p + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e6]

/-- A shift by zero (what a load at offset 0 leaves). -/
theorem shr0 (x : BitVec 64) : x >>> 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_zero]

/-- The low half of a word after `movl u, 0(..)`, `movl v, 4(..)`. -/
theorem putW2_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 Width.W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  lia

/-- The high half of that word. -/
theorem putW2_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 Width.W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  lia

/-- A word built as `movl hi, %ecx; shlq $32, %rcx; movl lo, %edx; orq %rdx, %rcx`. -/
theorem or_shl_toNat (lo hi : BitVec 32) :
    (BitVec.setWidth 64 hi <<< 32 ||| BitVec.setWidth 64 lo).toNat
      = lo.toNat + 2 ^ 32 * hi.toNat := by
  have hl : lo.toNat < 2 ^ 32 := lo.isLt
  have hh : hi.toNat < 2 ^ 32 := hi.isLt
  have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
  have hle : (2 : Nat) ^ 32 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by lia) (by lia)
  have hlt : hi.toNat * 2 ^ 32 < 2 ^ 64 := by
    rw [← h64]; exact Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos 32)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show hi.toNat < 2 ^ 64 by lia),
    Nat.mod_eq_of_lt (show lo.toNat < 2 ^ 64 by lia), Nat.mod_eq_of_lt hlt,
    mul_two_pow_lor _ hl]
  lia

/-- A zero-extended 32-bit field read back. -/
theorem fld_ext32 (u : BitVec 32) :
    X86WP.Heap.fld (BitVec.setWidth 64 u).toNat 0 32 = u.toNat := by
  have h1 : u.toNat < 2 ^ 32 := u.isLt
  have hle : (2 : Nat) ^ 32 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by lia) (by lia)
  rw [X86WP.Heap.fld_zero_lo, BitVec.toNat_setWidth]
  lia

/-- The rule pairs do not read a rule's fire: replacing every fire keeps them. -/
theorem rulesIn_fire {b : Blk} {R : RO} {W : WR} {A : BitVec 64} {rules : List RecRuleH}
    (f : RecRuleFireH) (h : RulesIn b R W A rules) :
    RulesIn b R W A (rules.map ({ · with fire := f })) := by
  obtain ⟨rw, hr, hl, hi⟩ := h
  refine ⟨rw, hr, by rw [List.length_map]; exact hl, fun i hi' => ?_⟩
  have hi2 : i < rules.length := by simpa using hi'
  simp only [List.getElem_map]
  exact hi i hi2

/-- `pushAll` puts the list in front of the overlay, newest first. -/
theorem pushAll_ovl : ∀ (cs : List CInfoH) (fe : EnvV), (EnvV.pushAll cs fe).ovl = cs.reverse ++ fe.ovl
  | [], _ => rfl
  | c :: cs, fe => by
    show (EnvV.pushAll cs (fe.push c)).ovl = _
    rw [pushAll_ovl cs (fe.push c)]
    show cs.reverse ++ (c :: fe.ovl) = (c :: cs).reverse ++ fe.ovl
    simp

theorem recs_of_rep [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} {cs : List CInfoH}
    {fe : EnvV} (h : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) (EnvV.pushAll cs fe) x σ) :
    ∃ recs : List (BitVec 64), recs.length = cs.length ∧
      ∀ (j : Nat) (h1 : j < recs.length) (h2 : j < cs.length), CR0 x.env recs[j] cs[j] := by
  have hO : EnvOKW (EnvV.pushAll cs fe) σ.store x.img x.env := h.2.2.1
  have hE := ConLecheX86.F2.Prove.F7.EnvOKW.rep hO
  refine ⟨(List.range cs.length).map (fun j => x.env.rb +
    BitVec.ofNat 64 (8 * ConLecheX86.Prove.Env.entOff x.env (fe.ovl.length + j))), by simp, ?_⟩
  intro j h1 h2
  refine ⟨ConLecheX86.Prove.Env.entOff x.env (fe.ovl.length + j), by simp, hE.ovl _ _ ?_⟩
  have hov : (EnvV.pushAll cs fe).ovl.reverse = fe.ovl.reverse ++ cs := by
    rw [pushAll_ovl]; simp
  rw [hov, List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem h2]

/-- A live name is a NAME node (`FactsOk.isN_of_decodeN`, read off `LiveNm`). -/
theorem node_of_liveNm {st : Store} {h : Handle} (hl : Leaf.LiveNm st h) :
    ∃ v, st.node? h = some (.n v) := by
  unfold Leaf.LiveNm at hl
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 hl
  rw [Store.decodeN] at hN
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hN
  | some nd =>
    cases nd with
    | n v => exact ⟨v, rfl⟩
    | _ => simp [Store.viewN?, hn] at hN

theorem igeom_trans {T : TierI} {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The splice keeps the DL words' length. -/
theorem dlSet_length {dws mid : List (BitVec 64)} {j : Nat} (h8 : mid.length = 8)
    (hj : 9 + 8 * j ≤ dws.length) : (dlSet dws j mid).length = dws.length := by
  simp only [dlSet, List.length_append, List.length_take, List.length_drop, h8]
  lia

/-- Word 0 of the DL words (the count) is untouched by a splice. -/
theorem dlSet_getD_zero {dws mid : List (BitVec 64)} {j : Nat} (h8 : mid.length = 8)
    (hj : 9 + 8 * j ≤ dws.length) : (dlSet dws j mid).getD 0 0#64 = dws.getD 0 0#64 := by
  have h := splice_getElem? dws mid j h8 hj 0
  rw [ite_eq_left (by lia : 0 < 1 + 8 * j)] at h
  simp only [List.getD_eq_getElem?_getD]
  rw [show (dlSet dws j mid)[0]? = dws[0]? from h]

/-- A decrement of a nonzero word. -/
theorem dec_toNat {x : BitVec 64} {k : Nat} (h : x.toNat = k + 1) : (x - 1#64).toNat = k := by
  have := x.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia

/-- **Two word records laid out one after the other** are one record over the two runs. -/
theorem wrLay_app : ∀ (W1 W2 : WR) (base : BitVec 64) (ws1 ws2 : List (BitVec 64)),
    WRLay base W1 ws1 → WRLay (base + BitVec.ofNat 64 (8 * ws1.length)) W2 ws2 →
    WRLay base (W1 ++ W2) (ws1 ++ ws2)
  | [], W2, base, ws1, ws2, h1, h2 => by
    obtain rfl : ws1 = [] := h1
    have e : base + BitVec.ofNat 64 (8 * ([] : List (BitVec 64)).length) = base := by
      simp
    rw [e] at h2
    exact h2
  | (q, esF2) :: rest, W2, base, ws1, ws2, h1, h2 => by
    obtain ⟨rfl, tl, rfl, hrest⟩ := h1
    refine ⟨rfl, tl ++ ws2, by simp, ?_⟩
    refine wrLay_app rest W2 _ tl ws2 hrest ?_
    have e : q + BitVec.ofNat 64 (8 * esF2.length) + BitVec.ofNat 64 (8 * tl.length)
        = q + BitVec.ofNat 64 (8 * (esF2 ++ tl).length) := by
      rw [wr_ofs_add]
      congr 2
      simp only [List.length_append]
      lia
    rw [e]
    exact h2

/-- The room's top as a number, when nothing wraps. -/
theorem midRt_toNat' {T : TierI} (dl : BitVec 64) (m : Mid T)
    (h : dl.toNat + 8 * m.dws.length + 8 * m.rws.length < 2 ^ 64) :
    (midRt T dl m).toNat = dl.toNat + 8 * m.dws.length + 8 * m.rws.length := by
  simp only [midRt, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by lia : 8 * m.dws.length + 8 * m.rws.length < 2 ^ 64),
    Nat.mod_eq_of_lt (by lia : dl.toNat + (8 * m.dws.length + 8 * m.rws.length) < 2 ^ 64)]
  lia

/-- A fire that is never `.levels`, whose `.nested` levels and pins decode, is `FireLive`. -/
theorem fireLive_of {st : Store} {fv : RecRuleFireH} (hnl : ∀ lv, fv ≠ .levels lv)
    (hl : ∀ lv ps, fv = .nested lv ps → ∀ l ∈ lv, (st.decodeL l).isSome = true)
    (hp : ∀ lv ps, fv = .nested lv ps → ∀ h ∈ ps, LiveE st h) (hwf : st.WF) : FireLive st fv := by
  cases fv with
  | plain => trivial
  | nested lv ps =>
    refine ⟨hl lv ps rfl, fun h hh => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hp lv ps rfl h hh)
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  | levels lv => exact absurd rfl (hnl lv)

/-- **`ovl_push`'s `PushOK` of the recursor this iteration makes**: its common data from `CVLiveN`,
its rules' ctor names NAME nodes and right-hand sides decoding, every rule firing `fv`. -/
theorem pushOK_rec {st : Store} (hwf : st.WF) {cv : CValH} {mI rP : Nat} {isK : Bool} {rules : List RecRuleH}
    {fv : RecRuleFireH} (hcv : CVLiveN st cv) (hN : ∀ rl ∈ rules, IsNameN st rl.ctor)
    (hR : ∀ rl ∈ rules, (st.decodeE rl.rhs).isSome = true) (hF : FireLive st fv) :
    PushOK st (.recInfo cv mI rP isK (rules.map ({ · with fire := fv }))) := by
  obtain ⟨ht, hn, hp⟩ := ConLecheX86.Compose.Bridge.ovl_cv_of_live hwf hcv
  obtain ⟨hdn, hdp⟩ := ConLecheX86.Compose.Bridge.ovl_decs_of_live hcv
  refine ⟨fun rl hr => ?_, ht, ⟨hn, hp, fun rl hr => ?_⟩, hdn, hdp, (fun _ _ _ hd => nomatch hd),
    fun _ _ _ _ rules' heq rl hr => ?_⟩
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact hN r0 hr0
  · obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hr
    exact hF
  · injection heq with _ _ _ _ hrl
    subst hrl
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact hR r0 hr0

end RecW

/-- **The descriptor's words written** (block `b8` to its first call): from the recursor's entry `e` at `r13` to the
seven words at `r12` (word 6 is there already), and the registers of `ib_crec_make`. The other cells `F` are not
looked at. -/
theorem desc_fill {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {d0 d1 d2 d3 d4 d5 d7 : BitVec 64} {e : List (BitVec 64)}
    (h : P ⊢ (u.regs.r12.toBitVec ↦₆₄ d0) ∗ ((u.regs.r12.toBitVec + 8#64) ↦₆₄ d1) ∗ ((u.regs.r12.toBitVec + 16#64) ↦₆₄ d2) ∗
      ((u.regs.r12.toBitVec + 24#64) ↦₆₄ d3) ∗ ((u.regs.r12.toBitVec + 32#64) ↦₆₄ d4) ∗ ((u.regs.r12.toBitVec + 40#64) ↦₆₄ d5) ∗
      ((u.regs.r12.toBitVec + 56#64) ↦₆₄ d7) ∗ (u.regs.r13.toBitVec ↦₆₄ᵣ* e) ∗ F)
    (hw : WrOK u.regs.r12.toBitVec 64) (hr : RdOK u.regs.r13.toBitVec 48) (he : e.length = 6)
    (k : ∀ st, wpS rest Q E { u with
        regs := { u.regs with
          rcx := .ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)))
          rdx := .ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) <<< 32)
          rsi := u.regs.r12
          rdi := .ofBitVec 0#64 }
        status := st }
      (Satisfies ((u.regs.r12.toBitVec ↦₆₄ u.regs.rcx.toBitVec) ∗
        ((u.regs.r12.toBitVec + 8#64) ↦₆₄ putW (putW d1 0 Width.W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 Width.W32
          (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))) ∗
        ((u.regs.r12.toBitVec + 16#64) ↦₆₄ e.getD 3 0#64) ∗
        ((u.regs.r12.toBitVec + 24#64) ↦₆₄ (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0)) |||
          BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) <<< 32)) ∗
        ((u.regs.r12.toBitVec + 32#64) ↦₆₄ e.getD 4 0#64) ∗
        ((u.regs.r12.toBitVec + 40#64) ↦₆₄ BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32))) ∗
        ((u.regs.r12.toBitVec + 56#64) ↦₆₄ 0#64) ∗ (u.regs.r13.toBitVec ↦₆₄ᵣ* e) ∗ F))) :
    wpS (⸨prog|
    ib_install__c0:
      movq %rcx, 0(%r12)
      movl 0(%r13), %ecx
      movl %ecx, 8(%r12)
      movl 4(%r13), %ecx
      movl %ecx, 12(%r12)
      movq 24(%r13), %rcx
      movq %rcx, 16(%r12)
      movl 8(%r13), %ecx
      movl 12(%r13), %edx
      shlq $32, %rdx
      orq %rdx, %rcx
      movq %rcx, 24(%r12)
      movq 32(%r13), %rcx
      movq %rcx, 32(%r12)
      movl 20(%r13), %ecx
      movq %rcx, 40(%r12)
      movq $0, 56(%r12)
      xorl %edi, %edi
      movq %r12, %rsi⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 20
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

/-- Two ways to one goal, told apart by a value and by the flags alone: the goal is proved once, for every value with
the fact and all flags. -/
theorem two_arms {α β : Type} {φ : α → Prop} {P : α → β → Prop} {G : Prop} (h : (∀ a b, φ a → P a b) → G)
    (k : ∀ a b, φ a → P a b) : G := h k

open RecW in
set_option maxHeartbeats 8000000 in
/-- **The region of the cut `.recC dl isRec r m`** (the recursors' loop, block `b7`). -/
theorem r_recW {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 160 + nc ≤ nd)
    (hRF : (ConLecheX86.F2.Prove.F11.Tbl.recFireC (envTier W K I hI hN) nc).Meets 0 (Kraken.Labels.label! "ib_rec_fire"))
    (hCM : (crecMakeGIC W K I hI hN nc).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hOP : (ovlPushICN (envTier W K I hI hN) CR0 nc).Meets 0 (Kraken.Labels.label! "ovl_push"))
    (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
    (dl : BitVec 64) (isRec : Bool) (r : Nat) (m : Mid (envTier W K I hI hN)) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
      ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.recC dl isRec r m) := by
  revert m
  intro mg
  xenter hk
  obtain ⟨⟨htsp, hbx, h14s, h15s, hS, hB, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    hok, hbnd, hrle, hr12, ⟨hdr, hsh, hr13, hSNC, hSNR⟩, hmod⟩ := hpre
  obtain ⟨hdwl, hdw0, htbl, htsf, htqe, hcsl, hrep, hgeo, hka, hext, hfi, hext_pk, hdl, hrteq, hrtle, hroom,
    hrecs, hwrl, hdesc, hmf⟩ := id hok
  subst hdl
  obtain ⟨h14, h15, hinregs, hrep0, hfit, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hka0, hra0, hxacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed2 : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 80) (by lia)
  rw [hts] at hsr hsw
  refine wpS_sepEx fun c1 => wpS_sepEx fun c2 => ?_
  have hreg : InA.regs FA a.σ a.a s0 := hinregs
  obtain ⟨hshA, hrsi, hTQ, hFAp, ⟨hdr2, hin2, hsh2, hSNC2, hSNR2, hRS⟩, hlive, hDA, htopb, hAtail⟩ := hreg
  have hrcA : ∀ rc ∈ a.a.p.recs, ∀ rl ∈ rc.rules, IsNameN a.σ.store rl.ctor := by
    first | exact hAtail | exact hAtail.1
  have hrhsA : ∀ rc ∈ a.a.p.recs, ∀ rl ∈ rc.rules, LiveE a.σ.store rl.rhs := hAtail.2.2
  obtain ⟨hdr1, hin1, hsh1, rfl⟩ := id hsh
  refine wpS_fact (φ := hdr2 = hdr1) (fun mm hmm => ?_) (fun hhdr => ?_)
  · exact ro_agree_eq hin2 hin1 (by rw [hsh2.1, hsh1.1]) (by rw [hsh2.1]; exact lt264 (by lia))
      (midMem_ro hmm)
  subst hhdr
  unfold MidMem slotsInd Saved
  rw [slots5]
  simp only [sepConj_assoc]
  xnormt
  xrunH hk
  case ht.h.h.h.h.h.h.h =>
    have hz : BitVec.ofNat 64 (a.a.p.recs.length - r) = 0#64 := by assumption
    have hbnd' : remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40 := hbnd
    have hrr : r = a.a.p.recs.length := by
      have h0 : (BitVec.ofNat 64 (a.a.p.recs.length - r)).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_ofNat] at h0
      have hle : (2:Nat) ^ 40 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by lia) (by lia)
      have h1 : a.a.p.recs.length - r < 2 ^ 64 := by lia
      rw [Nat.mod_eq_of_lt h1] at h0
      lia
    subst hrr
    obtain ⟨fs, rs, σ0, σ1, σf, hisr, hft, hbr, hcs, hσf⟩ := hmod
    rw [recsTake_full] at hbr
    have hfsl : fs.length = a.a.p.k := formersTake_length_k hft
    rw [formersTake_full] at hft
    have hrsl : rs.length = a.a.p.recs.length := blockRecs_length _ hbr
    have hfull : mg.cs.length = a.a.p.k + a.a.p.numCtors + a.a.p.recs.length := by
      rw [hcs, List.length_append, List.length_append, hfsl, ctorsTake_length_k, hrsl]
    obtain ⟨fvs, ⟨tbs, htbs, hDL⟩, hfvl⟩ := MidOK.dl_out _ hok hfull
    xend
    refine installIC.out_ret (envTier W K I hI hN) mg.cs mg.σ mg.x mg.φ (midRt (envTier W K I hI hN) a.rt mg)
      fvs ?_ hdf ⟨rfl, rfl, rfl, rfl, h14s, h15s⟩ hkept
      ⟨?_, trivial, hrep, hgeo, hka, hext, hfi, hext_pk, hrtle, hroom⟩ hrecs hfvl ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have hbc : @blockConstantsF2 RState I a.a.p a.σ = .ok (mg.cs, σf) := by
        unfold blockConstantsF2
        refine amBind_mk hisr (amBind_mk hft (amBind_mk hbr ?_))
        rw [hcs, ctorsTake_full]
        rfl
      rw [hσf]
      exact amBind_mk hbc rfl
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (inOutF_of ⟨rfl, ⟨tbs, htbs, hDL⟩, hwrl, hrteq.symm⟩)))))))) ?_
      have hm2 := Satisfies.mono (SepProp.entails_trans (by xent) (ret_frame s.regs.rsp.toBitVec a.lo ra.toBitVec
        (BitVec.ofNat 64 isRec.toNat) a.rt (BitVec.ofNat 64 (a.a.p.recs.length - a.a.p.recs.length)) c1 c2
        t.regs.r13.toBitVec t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec
        (KCells (envTier W K I hI hN).V a.S a.B mg.x ∗ KnotWords a.S a.lim mg.φ false ∗
          IbRoom a.S a.rb (midRt (envTier W K I hI hN) a.rt mg) a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
          (a.a.q ↦₆₄* a.a.qws) ∗ (a.rt ↦₆₄* mg.dws) ∗
          ((a.rt + BitVec.ofNat 64 (8 * mg.dws.length)) ↦₆₄* mg.rws) ∗ F)
        (by lia) (by lia))) hm
      rw [htsp]
      simp only [inSig]
      xsep hm2
  case h.hf.h.h =>
    have hnz : (BitVec.ofNat 64 (a.a.p.recs.length - r) == 0#64) = false := by assumption
    have hbnd' : remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40 := hbnd
    have hrlt : r < a.a.p.recs.length := by
      rcases Nat.lt_or_ge r a.a.p.recs.length with h | h
      · exact h
      · exfalso
        rw [show a.a.p.recs.length - r = 0 from by lia] at hnz
        exact absurd hnz (by decide)
    obtain ⟨hRF1, hRI1⟩ := hRS r hrlt
    have hEnd : ∀ (t' st : MachineData) (pc : Int64),
        ConLecheX86.Prove.Exit.GiveUpAt t' pc st → t'.regs.r14 = t.regs.r14 →
        t'.regs.r15 = t.regs.r15 → Kept t t' → (st.dmem ⊨ anyHeap ∗ F) →
        (installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
      fun _ _ _ h h4 h5 hkk hmm => installIC.out_end_of _ h h4 h5 hkk hmm
    have hlv : CVLiveN a.σ.store (a.a.p.recs[r]'hrlt).cvR := hlive _ (List.getElem_mem hrlt)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := harea.below (n := 80) (by lia)
      rwa [hts] at h
    have hroomW : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra0.2.2.2
    have hmidsub : ((midRt (envTier W K I hI hN) a.rt mg) - a.rt).toNat
        = 8 * mg.dws.length + 8 * mg.rws.length := by
      unfold midRt
      rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      lia
    have hracc' : IbRoomAcc a.S (midRt (envTier W K I hI hN) a.rt mg) a.rl :=
      ⟨hra0.1, hra0.2.1, hra0.2.2.1, hroomW.within (by
        have h2 := hroom.le2
        rw [hmidsub]
        lia)⟩
    xcallI hRF with (⟨a.S, a.B, EnvV.pushAll mg.cs a.fe, mg.x, mg.σ, mg.φ, a.lo, a.lim, a.rb,
        midRt (envTier W K I hI hN) a.rt mg, a.rl,
        ⟨a.a.toShA, s.regs.r13.toBitVec, a.a.p.recs[r]'hrlt⟩⟩ :
      IArgs (envTier W K I hI hN) Tbl.RfA) (frame := F1)
    case hmem =>
      simp only [IAt, Tbl.rfSig]
      rw [split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (q := s.regs.rsp.toBitVec - 8#64)
        (BitVec.sub_add_cancel _ _).symm (by lia)]
      xent
    case h14 => rw [h14s]; exact hS
    case h15 => rw [h15s]; exact hB
    case hregs =>
      refine ⟨⟨?_, hshA.2.1, shapeLive_ext hshA.2.2 hext⟩, ?_, ?_, (hlv.1.2).ext hext⟩
      · dsimp only; rw [callEntry_rdi']; exact hbx
      · dsimp only; rw [callEntry_rsi']
      · dsimp only; rw [← hr13] at hRF1; exact hRF1
    case hrep => exact hrep
    case htop => exact Nat.le_trans hfi hfit
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (80 + nc) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hracc'
    case hxacc => exact hxacc.1
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      iterate 14 (replace hm' := RecW.any_absorb hm')
      exact Runs.done (Or.inl (hEnd _ _ _ hg'
            (by rw [F7.callEntry_r14]; exact h14s) (by rw [F7.callEntry_r15]; exact h15s) hkept hm'))
    case hret =>
      intro s1 fv σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hrcN : ∀ rl ∈ (a.a.p.recs[r]'hrlt).rules, IsNameN a.σ.store rl.ctor :=
        hrcA _ (List.getElem_mem hrlt)
      have hrhs : ∀ rl ∈ (a.a.p.recs[r]'hrlt).rules, LiveE a.σ.store rl.rhs := hrhsA _ (List.getElem_mem hrlt)
      have hlvD : ∀ lv ps, fv = .nested lv ps → ∀ l ∈ lv, (σ1.store.decodeL l).isSome = true := by
        intro lv ps hfv l hl
        have hM1' := hM1
        rw [hfv] at hM1'
        obtain ⟨us, hus⟩ := RecFireLvD.recFire_nested_lvls hM1'
        have hst : ∀ s : RState, @IndCtx.store RState I s = s.store := by
          intro s; rw [hI]; try rfl
        have hus' : mg.σ.store.viewLs? us = some lv := by
          have h0 := hus
          simp only [hst] at h0
          exact h0
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (decodeL_of_viewLs hrep.1.wf hus' l hl)
        rw [ConLecheX86.Link.decodeL_ext hext1 hu]
        rfl
      have hnl : ∀ lv, fv ≠ .levels lv := fun lv h => by subst h; exact recFire_ne_levels hM1
      have hres1' : fv = .plain → s1.regs.rax.toBitVec = 0#64 := hres1.1
      have hmidal : (midRt (envTier W K I hI hN) a.rt mg).toNat % 8 = 0 := hroom.al_top
      have hmidpos : 0 < (midRt (envTier W K I hI hN) a.rt mg).toNat := by rw [hrteq]; lia
      simp only [IAt, Tbl.rfSig]
      refine wpS_ent (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (SepProp.entails_trans ConLecheX86.Prove.F11.Blk.RecFireWords.rfOut_al8 (pure_elim fun hal8 =>
          rfOut_words a.a.b a.a.R hres1' hnl hmidal hroom1.al_top hrt1 hmidpos hal8))))))) ?_
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sepEx fun nw => wpS_sepEx fun Wn => ?_
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine wpS_pureL fun hfire => ?_
      obtain ⟨hWL, hnwl, hFOK⟩ := hfire
      obtain ⟨fs, rs, σa, σb, σg, hisr, hft, hbr, hcs, hσg⟩ := hmod
      have hcsl' : mg.cs.length = a.a.p.k + a.a.p.numCtors + r := by
        rw [hcs, List.length_append, List.length_append, formersTake_length_k hft, ctorsTake_length_k,
          blockRecs_length _ hbr, List.length_take]
        lia
      have hjlt : 9 + 8 * mg.cs.length ≤ mg.dws.length := by rw [hdwl]; lia
      obtain ⟨e, hinE, hlE, hisK, hnm, hty, hlps, hnr, hrules, hmi, hrp, hmi32, hrp32⟩ := hRI1
      have hsplit : (a.rt ↦₆₄* mg.dws) =
          (a.rt ↦₆₄* mg.dws.take (1 + 8 * mg.cs.length)) ∗
            (((a.rt + BitVec.ofNat 64 (8 * (1 + 8 * mg.cs.length))) ↦₆₄* dlDesc mg.dws mg.cs.length) ∗
              ((a.rt + BitVec.ofNat 64 (8 * (1 + 8 * mg.cs.length)) + BitVec.ofNat 64 64) ↦₆₄*
                mg.dws.drop (9 + 8 * mg.cs.length))) := by
        conv => lhs; rw [← dlSet_self mg.dws mg.cs.length]
        exact dlSet_split a.rt mg.dws (dlDesc mg.dws mg.cs.length) mg.cs.length (by lia)
          (dlDesc_length hjlt)
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, hd8⟩ := list8 _ (dlDesc_length hjlt)
      rw [← ro_eq hinE, ro_cell hinE (j := 5) (by rw [hlE]; decide), hsplit, hd8,
        show 8 * (1 + 8 * mg.cs.length) = 8 + 64 * mg.cs.length from by lia, ← hr12, ← hr13]
      simp only [pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp, SepProp.sepConj_assoc]
      xnormt
      have hDoff : (s.regs.r12.toBitVec - a.rt).toNat = 8 + 64 * mg.cs.length := by
        rw [hr12, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        lia
      have hWD : WrOK s.regs.r12.toBitVec 64 := by
        refine hroomW.within ?_
        have h2 := hroom.le2
        rw [hDoff]
        lia
      have hRE : RdOK s.regs.r13.toBitVec 48 := by
        have h := inRO_rdok hxacc.1 hinE
        rw [hlE, ← hr13] at h
        exact h
      have hlE6 : e.length = 6 := hlE
      apply two_arms (β := _) (φ := fun w0 : BitVec 64 => w0.toNat = 6 + 2 ^ 8 * (a.a.p.recs[r]'hrlt).isK.toNat)
      · intro key
        bv_hiddenK (xrun hk stops ["ib_install__c0"])
        all_goals (first
          | (have h5 : BitVec.setWidth 32 (e.getD 5 0#64) = 0#32 := by assumption
             have hkk : (a.a.p.recs[r]'hrlt).isK.toNat = 0 := by
               have h := hisK
               unfold RsIsK at h
               change (BitVec.setWidth 32 (e.getD 5 0#64)).toNat = _ at h
               rw [h5] at h
               exact h.symm
             generalize hW0 : (6#64 : BitVec 64) = w0
             have hw0 : w0.toNat = 6 + 2 ^ 8 * (a.a.p.recs[r]'hrlt).isK.toNat := by rw [← hW0, hkk]; rfl
             generalize Flags.sub (BitVec.setWidth 32 (e.getD 5 0#64)) 0#32 = st0
             exact key w0 st0 hw0)
          | (have h5 : (BitVec.setWidth 32 (e.getD 5 0#64) == 0#32) = false := by assumption
             have hkk : (a.a.p.recs[r]'hrlt).isK.toNat = 1 := by
               have h := hisK
               unfold RsIsK at h
               change (BitVec.setWidth 32 (e.getD 5 0#64)).toNat = _ at h
               have hne : BitVec.setWidth 32 (e.getD 5 0#64) ≠ 0#32 := by simpa using h5
               have hne' : (BitVec.setWidth 32 (e.getD 5 0#64)).toNat ≠ 0 := fun h0 =>
                 hne (BitVec.eq_of_toNat_eq (by simpa using h0))
               have hle : (a.a.p.recs[r]'hrlt).isK.toNat ≤ 1 := by cases (a.a.p.recs[r]'hrlt).isK <;> simp
               lia
             generalize hW0 : (262#64 : BitVec 64) = w0
             have hw0 : w0.toNat = 6 + 2 ^ 8 * (a.a.p.recs[r]'hrlt).isK.toNat := by rw [← hW0, hkk]; rfl
             rename_i af
             generalize Flags.logic (262#32) af = st0
             exact key w0 st0 hw0))
      · intro w0 st0 hw0
        try dsimp only at hw0 ⊢
        have hb8 : XInfixAt b8 _ := infix_append_right (infix_append_left hk)
        refine exit_goto hb8 (label_head hb8 rfl) ?_
        delta b8
        refine desc_fill (e := e) (F := ?FF) (by xent) hWD hRE hlE6 ?_
        intro st1
        dsimp only
        have hrt1' : (midRt (envTier W K I hI hN) a.rt mg).toNat ≤ rt1.toNat := hrt1
        have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
        have hsub1 : (rt1 - a.rt).toNat = rt1.toNat - a.rt.toNat := by
          rw [BitVec.toNat_sub]
          have := a.rt.isLt
          have := rt1.isLt
          lia
        have hracc1 : IbRoomAcc a.S rt1 a.rl :=
          ⟨hra0.1, hra0.2.1, hra0.2.2.1, hroomW.within (by rw [hsub1]; lia)⟩
        have hlv1 : CVLiveN σ1.store (a.a.p.recs[r]'hrlt).cvR := cvLiveN_ext (cvLiveN_ext hlv hext) hext1
        obtain ⟨cR, hcR⟩ : ∃ cR : CInfoH, cR = CInfoH.recInfo (a.a.p.recs[r]'hrlt).cvR
            (a.a.p.recs[r]'hrlt).mI (a.a.p.recs[r]'hrlt).rP (a.a.p.recs[r]'hrlt).isK
            ((a.a.p.recs[r]'hrlt).rules.map ({ · with fire := fv })) := ⟨_, rfl⟩
        obtain ⟨dwR, hdwR⟩ : ∃ dwR : List (BitVec 64), dwR =
            [w0,
             putW (putW d1 0 Width.W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 Width.W32
               (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)),
             e.getD 3 0#64,
             BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0)) |||
               BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) <<< 32,
             e.getD 4 0#64,
             BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)),
             s1.regs.rax.toBitVec, 0#64] := ⟨_, rfl⟩
        have hdl8 : dwR.length = 8 := by rw [hdwR]; rfl
        have hlvc : CInfoLive σ1.store cR := by rw [hcR]; exact hlv1
        have hDescG : DescAtG a.a.b a.a.R Wn dwR cR := by
          rw [hcR, hdwR]
          refine ⟨rfl, hw0, ?_, ?_, ?_, ?_, hmi32, hrp32, ?_, ?_, ?_⟩
          · show (BitVec.setWidth 32
              (putW (putW d1 0 Width.W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 Width.W32
                (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)))).toNat = _
            rw [putW2_lo, shr0]
            exact hnm
          · show (BitVec.setWidth 32
              (putW (putW d1 0 Width.W32 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))) 4 Width.W32
                (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32)) >>> 32)).toNat = _
            rw [putW2_hi]
            exact hty
          · exact listIn_wr_mono (fun _ h => absurd h List.not_mem_nil) hlps
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 0)) |||
              BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) <<< 32).toNat = _
            rw [BitVec.or_comm, or_shl_toNat, shr0]
            have h1 : (BitVec.setWidth 32 (e.getD 1 0#64)).toNat = (a.a.p.recs[r]'hrlt).mI := hmi
            have h2 : (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat = (a.a.p.recs[r]'hrlt).rP := hrp
            rw [h1, h2]
          · show X86WP.Heap.fld
              (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32))).toNat 0 32 = _
            rw [fld_ext32, List.length_map]
            exact hnr
          · intro hp
            exact rulesIn_fire fv (rulesIn_wr_mono (fun _ h => absurd h List.not_mem_nil)
              (hrules (by simpa using hp)))
          · rcases hFOK with ⟨h0, hp⟩ | ⟨hne, hfi'⟩
            · refine Or.inl ⟨h0, fun rl hrl => ?_⟩
              obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hrl
              exact hp
            · refine Or.inr ⟨fv, hne, hfi', fun rl hrl => ?_⟩
              obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hrl
              rfl
        refine wpS_callICm (F := ?_) ?htgt hCM
          (⟨a.S, a.B, EnvV.pushAll mg.cs a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨s.regs.r12.toBitVec, dwR, cR, a.a.b, a.a.R, Wn⟩⟩ : IArgs (envTier W K I hI hN) CmA)
          ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hA ?hacc ?hracc ?hxacc ?harea ?hal
          ?hdf ?hret ?hend
        case htgt => xtgt
        case hmem =>
          simp only [IAt, cmSig]
          rw [hdwR, words8, ← wrLay_cells Wn _ nw hWL,
            split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (q := s.regs.rsp.toBitVec - 8#64)
              (BitVec.sub_add_cancel _ _).symm (by lia)]
          xent
        case h14 => rw [h14s]; exact hS
        case h15 => rw [h15s]; exact hB
        case hregs =>
          delta cmSig
          dsimp only
          refine ⟨?_, ?_, hDescG, hlvc⟩
          · rw [callEntry_rdi']
            first
              | rfl
              | simp only [BitVec.setWidth_zero, BitVec.toNat_ofNat, Nat.zero_mod]
              | simp
          · rw [callEntry_rsi']
        case hrep => exact hrep1
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hfi hfit)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroom1
        case hA => exact ⟨F2.Prove.Env.EnvRep.rws_len (ConLecheX86.F2.Prove.F7.EnvOKW.rep hrep1.2.2.1), htopb⟩
        case hacc => exact hka1
        case hracc => exact hracc1
        case hxacc =>
          refine ⟨?_, hxacc.2.1, hxacc.1, wrLay_acc Wn _ nw hWL ?_⟩
          · rw [hdl8]; exact RdOK.of_wr hWD
          · refine RdOK.within_wr hroomW ?_
            rw [hmidsub]
            lia
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (hEnd _ _ _ hg'
            (by rw [F7.callEntry_r14]; exact h14s) (by rw [F7.callEntry_r15]; exact h15s) hkept ?_))
          repeat (first | with_reducible exact hm' | replace hm' := RecW.any_absorb hm')
        case hret =>
          intro s2 σ2 x2 φ2 rt2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hσ2 hCR2
          subst σ2
          simp only [IAt, cmSig]
          try simp only [sepConj_assoc]
          simp only [sepConj_pure_left_comm]
          refine wpS_pureL fun hrt2e => ?_
          subst rt2
          xrunH hk
          refine wpS_callIW (envTier W K I hI hN) (F := ?_) ?htgt3 hOP
            (⟨a.S, a.B, EnvV.pushAll mg.cs a.fe, x2, σ1, φ2, a.lo, a.lim, a.rb, rt1, a.rl,
              ⟨s2.regs.rax.toBitVec, cR⟩⟩ : IArgs (envTier W K I hI hN) OvA)
            ?hmem3 ?h143 ?h153 ?hregs3 ?hrep3 ?htop3 ?hlo3 ?hneed3 ?hroom3 ?hw3 ?hacc3 ?hracc3 ?hxacc3
            ?harea3 ?hal3 ?hdf3 ?hret3 ?hend3
          case htgt3 => xtgt
          case hmem3 =>
            simp only [IAt, emp_sepConj, sepConj_emp]
            rw [split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (q := s.regs.rsp.toBitVec - 8#64)
              (BitVec.sub_add_cancel _ _).symm (by lia)]
            xent
          case h143 => exact (congrArg (fun r => r.toBitVec) h14s).trans hS
          case h153 => exact (congrArg (fun r => r.toBitVec) h15s).trans hB
          case hregs3 =>
            refine ⟨?_, by rw [hcR]; exact node_of_liveNm hlv1.2.1, by
              rw [hcR]
              exact pushOK_rec hrep1.1.wf hlv1 (fun rl hr => (hrcN rl hr).ext (hext.trans hext1))
                (fun rl hr => by
                  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hrhs rl hr)
                  exact isSome_decodeE_of_ext hext1
                    (ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf (hext.viewE? hv)))
                (fireLive_of hnl hlvD hres1.2 hrep1.1.wf)⟩
            first
              | rfl
              | (dsimp only; done)
              | (rw [callEntry_rdi']; done)
              | (dsimp only; rw [callEntry_rdi'])
              | simp [afterCall, callEntry_rdi']
          case hrep3 => exact hrep2
          case htop3 => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hfi hfit))
          case hlo3 => exact hlim
          case hneed3 => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hroom3 => exact hroom1
          case hw3 => exact hCR2
          case hacc3 => exact hka2
          case hracc3 => exact hracc1
          case hxacc3 => trivial
          case harea3 => exact harea'
          case hal3 => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf3 => first | rfl | exact hdf
          case hend3 =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (hEnd _ _ _ hg'
              (by rw [F7.callEntry_r14]; exact h14s) (by rw [F7.callEntry_r15]; exact h15s) hkept ?_))
            repeat (first | with_reducible exact hm' | replace hm' := RecW.any_absorb hm')
          case hret3 =>
            intro s3 v σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
            have hσ3 : σ3 = IndCtx.bumpGen σ1 := bumpLGen_ok' hm3
            subst σ3
            simp only [IAt, emp_sepConj, sepConj_emp]
            try simp only [sepConj_assoc]
            simp only [sepConj_pure_left_comm]
            refine wpS_pureL fun hrt3e => ?_
            subst rt3
            xrunH hk
            obtain ⟨mg', hmg'⟩ : ∃ m : Mid (envTier W K I hI hN), m =
                ⟨IndCtx.bumpGen σ1, x3, φ3, mg.cs ++ [cR], mg.tbs,
                  dlSet mg.dws mg.cs.length dwR, mg.rws ++ nw, mg.wrs ++ Wn⟩ := ⟨_, rfl⟩
            have hσ' : mg'.σ = IndCtx.bumpGen σ1 := by rw [hmg']
            rw [hσg] at hM1
            obtain ⟨σg', hσg'eq, hrf'⟩ :=
              GB.of_repeatN (tierStLaws (envTier W K I hI hN))
                (recFire_GB (tierStLaws (envTier W K I hI hN)) a.a.p (a.a.p.recs[r]'hrlt)) hM1
            rw [← hσg] at hM1
            have hx' : mg'.x = x3 := by rw [hmg']
            have hφ' : mg'.φ = φ3 := by rw [hmg']
            have hcs' : mg'.cs = mg.cs ++ [cR] := by rw [hmg']
            have htbs' : mg'.tbs = mg.tbs := by rw [hmg']
            have hdws' : mg'.dws = dlSet mg.dws mg.cs.length dwR := by rw [hmg']
            have hrws' : mg'.rws = mg.rws ++ nw := by rw [hmg']
            have hwrs' : mg'.wrs = mg.wrs ++ Wn := by rw [hmg']
            have hdwl' : mg'.dws.length = mg.dws.length := by rw [hdws', dlSet_length hdl8 hjlt]
            have hb' : a.rt.toNat + 8 * mg'.dws.length + 8 * mg'.rws.length < 2 ^ 64 := by
              rw [hdwl', hrws', List.length_append]
              have := rt1.isLt
              lia
            have hmidN : (midRt (envTier W K I hI hN) a.rt mg').toNat = rt1.toNat := by
              rw [midRt_toNat' _ _ hb', hdwl', hrws', List.length_append]
              lia
            have hmid' : midRt (envTier W K I hI hN) a.rt mg' = rt1 := BitVec.eq_of_toNat_eq hmidN
            have hrep' : KRep (envTier W K I hI hN).V (EnvV.pushAll (mg.cs ++ [cR]) a.fe) x3
                (IndCtx.bumpGen σ1) := by
              rw [pushAll_snoc]; exact hrep3
            have hkle : a.a.p.k ≤ mg.cs.length := by rw [hcsl']; lia
            have hnew : DescAtE a.a.b a.a.R (midWR (envTier W K I hI hN) a a.rt mg') dwR
                ((dlTbs mg.tbs (mg.cs.length + 1))[mg.cs.length]'(by simp)) cR := by
              refine ⟨descAtG_wr_mono (fun e he => ?_) hDescG, ?_⟩
              · simp only [midWR, hwrs', List.mem_append]
                exact Or.inl (Or.inr he)
              · rw [dlTbs_getElem_none mg.tbs (mg.cs.length + 1) mg.cs.length (by lia)
                  (by rw [htbl]; exact hkle), hcR]
                trivial
            have hWsub : ∀ e ∈ midWR (envTier W K I hI hN) a a.rt mg,
                e ∈ midWR (envTier W K I hI hN) a a.rt mg' := by
              intro e he
              simp only [midWR, hwrs', List.mem_append, List.mem_singleton] at he ⊢
              rcases he with he | he
              · exact Or.inl (Or.inl he)
              · exact Or.inr he
            have hcnt : BitVec.ofNat 64 (a.a.p.recs.length - r) - 1#64
                = BitVec.ofNat 64 (a.a.p.recs.length - (r + 1)) := by
              apply BitVec.eq_of_toNat_eq
              rw [dec_toNat (k := a.a.p.recs.length - (r + 1))]
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
                lia
            have hr12' : s.regs.r12.toBitVec + 64#64
                = a.rt + BitVec.ofNat 64 (8 + 64 * (mg.cs ++ [cR]).length) := by
              rw [hr12, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, wr_ofs_add]
              congr 2
              simp only [List.length_append, List.length_singleton]
              lia
            have hr13' : s.regs.r13.toBitVec + 48#64 = shRecs hdr2 + BitVec.ofNat 64 (48 * (r + 1)) := by
              rw [hr13, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, wr_ofs_add,
                show 48 * r + 48 = 48 * (r + 1) from by lia]
            have hFE : FireE a.a.b a.a.R (midWR (envTier W K I hI hN) a a.rt mg') dwR fv cR := by
              have hWn : ∀ e ∈ Wn, e ∈ midWR (envTier W K I hI hN) a a.rt mg' := fun e he => by
                simp only [midWR, hwrs', List.mem_append]
                exact Or.inl (Or.inr he)
              rw [hcR, hdwR]
              refine ⟨?_, fun rl hrl => ?_⟩
              · rcases hFOK with ⟨h0, hp⟩ | ⟨hne, hfi'⟩
                · exact Or.inl ⟨h0, hp⟩
                · exact Or.inr ⟨hne, fireIn_wr_mono hWn hfi'⟩
              · obtain ⟨r0, -, rfl⟩ := List.mem_map.1 hrl
                rfl
            have hbs : mg'.σ.store = σ1.store := by
              rw [hσ', show (IndCtx.bumpGen σ1 : RState) = { σ1 with lgen := σ1.lgen + 1 } from
                (envTier W K I hI hN).bumpGen_eq σ1]
            have hFL : ConLecheX86.Prove.F7.FireLive mg'.σ.store fv := by
              rw [hbs]; exact fireLive_of hnl hlvD hres1.2 hrep1.1.wf
            xcut (Cut.recC a.rt isRec (r + 1) mg')
            case pre =>
              refine ⟨⟨htsp, hbx, h14s, h15s, hS, hB, rfl, hkept, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, hbnd,
                by lia, ?_, ⟨hdr2, hsh, ?_, hSNC, hSNR⟩, fs, rs ++ [cR], σa, σb, σg', hisr, hft,
                ?_, ?_, ?_⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hdwl']; exact hdwl
                · rw [hdws', dlSet_getD_zero hdl8 hjlt]; exact hdw0
                · rw [htbs']; exact htbl
                · rw [htbs']; exact htsf
                · rw [htbs']; exact htqe
                · rw [hcs']
                  simp only [List.length_append, List.length_singleton]
                  lia
                · rw [hcs', hx', hσ']; exact hrep'
                · rw [hx']; exact igeom_trans (igeom_trans (igeom_trans hgeo hgeo1) hgeo2) hgeo3
                · rw [hx']; exact hka3
                · rw [hσ', show (IndCtx.bumpGen σ1 : RState) = { σ1 with lgen := σ1.lgen + 1 } from
                    (envTier W K I hI hN).bumpGen_eq σ1]
                  exact hext.trans hext1
                · rw [hφ']; exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hfi))
                · rw [hσ', hx']
                  exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext3) hext_pk
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext3 hext1_pk
                      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk))
                · exact midRt_toNat' _ _ hb'
                · rw [hmidN]; lia
                · rw [hmid']; exact hroom3
                · rw [hx', hcs']; exact recs_of_rep hrep'
                · rw [hdwl', hwrs', hrws']
                  refine wrLay_app _ _ _ _ _ hwrl ?_
                  rw [wr_ofs_add]
                  exact hWL
                · rw [hcs', htbs', hdws']
                  exact desc_step hWsub hdl8 hjlt hdesc hnew
                · exact MidFire.step hmf hcs' hdws' hdl8 hjlt hWsub (by rw [hbs]; exact hext1) hFE hFL
              · rw [hcs']; exact hr12'
              · exact hr13'
              · rw [List.take_succ_eq_append_getElem hrlt, hcR]
                exact blockRecs_snoc _ _ hbr hrf'
              · rw [hcs', hcs]
                simp only [List.append_assoc]
              · rw [hσ', hcs', List.length_append, List.length_singleton, hσg'eq]
                rfl
            case mem =>
              refine Satisfies.mono (Entails.sepExists_right c1 (Entails.sepExists_right c2 ?_)) hm
              unfold MidMem slotsInd Saved
              rw [slots5, hmid', hdwl', hdws', hrws', hx', hφ',
                dlSet_split a.rt mg.dws dwR mg.cs.length (by lia) hdl8,
                show 8 * (1 + 8 * mg.cs.length) = 8 + 64 * mg.cs.length from by lia, ← hr12,
                hdwR, words8, words64_append,
                wr_ofs_add a.rt (8 * mg.dws.length) (8 * mg.rws.length),
                show a.rt + BitVec.ofNat 64 (8 * mg.dws.length + 8 * mg.rws.length)
                  = midRt (envTier W K I hI hN) a.rt mg from rfl,
                wrLay_cells Wn _ nw hWL,
                split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (q := s.regs.rsp.toBitVec - 8#64)
                  (BitVec.sub_add_cancel _ _).symm (by lia)]
              try rw [hcnt]
              conv => rhs; rw [← ro_eq hinE, ro_cell hinE (j := 5) (by rw [hlE]; decide), ← hr13]
              simp only [sepConj_assoc, Nat.reduceMul]
              xent
            case meas =>
              first | exact meas_rec_rec (envTier W K I hI hN) hrlt | exact meas_rec_rec hrlt | lia

end ConLecheX86.F2.Prove.F11.Blk.IIns
