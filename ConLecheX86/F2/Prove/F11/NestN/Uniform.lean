import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.UniformCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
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
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsRO)
open ConLecheX86.F2.Prove.F11.NestN.UniCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace Uni

/-! ## The model -/

section Model

variable (I : IndCtx RState)

/-- **Every constructor of `cs` answered `true`**, threading the state from `σ` to `σ'`. -/
def AllOk (ctx : NestCtx) : List (CValH × Nat) → RState → RState → Prop
  | [], σ, σ' => σ' = σ
  | c :: cs, σ, σ' => ∃ σ1, @nestUniformOkF2 RState I ctx c.1 σ = .ok (true, σ1) ∧ AllOk ctx cs σ1 σ'

variable {I}

theorem AllOk.append_iff {ctx : NestCtx} :
    ∀ (l1 l2 : List (CValH × Nat)) (σ σ' : RState),
      AllOk I ctx (l1 ++ l2) σ σ' ↔ ∃ σm, AllOk I ctx l1 σ σm ∧ AllOk I ctx l2 σm σ'
  | [], l2, σ, σ' => by
    constructor
    · intro h; exact ⟨σ, rfl, h⟩
    · rintro ⟨σm, h1, h2⟩
      have e : σm = σ := h1
      subst e; exact h2
  | c :: l1, l2, σ, σ' => by
    show (∃ σ1, _ ∧ AllOk I ctx (l1 ++ l2) σ1 σ') ↔ ∃ σm, (∃ σ1, _ ∧ AllOk I ctx l1 σ1 σm) ∧ _
    constructor
    · rintro ⟨σ1, h1, h2⟩
      obtain ⟨σm, h3, h4⟩ := (AllOk.append_iff l1 l2 σ1 σ').1 h2
      exact ⟨σm, ⟨σ1, h1, h3⟩, h4⟩
    · rintro ⟨σm, ⟨σ1, h1, h3⟩, h4⟩
      exact ⟨σ1, h1, (AllOk.append_iff l1 l2 σ1 σ').2 ⟨σm, h3, h4⟩⟩

/-- One more constructor answered `true`. -/
theorem AllOk.snoc {ctx : NestCtx} {l : List (CValH × Nat)} {c : CValH × Nat} {σ σm σ' : RState}
    (h : AllOk I ctx l σ σm) (hc : @nestUniformOkF2 RState I ctx c.1 σm = .ok (true, σ')) :
    AllOk I ctx (l ++ [c]) σ σ' :=
  (AllOk.append_iff l [c] σ σ').2 ⟨σm, h, σ', hc, rfl⟩

/-- `List.allM` over a run of `true` answers. -/
theorem allM_ok {ctx : NestCtx} :
    ∀ {cs : List (CValH × Nat)} {σ σ' : RState}, AllOk I ctx cs σ σ' →
      (cs.allM (fun c => @nestUniformOkF2 RState I ctx c.1)) σ = .ok (true, σ')
  | [], σ, σ', h => by
    have e : σ' = σ := h
    subst e; rfl
  | c :: cs, σ, σ', ⟨σ1, h1, h2⟩ => by
    show (do
      match (← @nestUniformOkF2 RState I ctx c.1) with
      | true => cs.allM (fun c => @nestUniformOkF2 RState I ctx c.1)
      | false => pure false : RM Bool) σ = _
    rw [RM.bind_ok h1]
    exact allM_ok h2

theorem nestUniform_ok {ctx : NestCtx} :
    ∀ (css : List (List (CValH × Nat))) (σ σ' : RState), AllOk I ctx css.flatten σ σ' →
      @nestUniformF2 RState I ctx css σ = .ok ((), σ')
  | [], σ, σ', h => by
    have e : σ' = σ := h
    subst e; rfl
  | cs :: css, σ, σ', h => by
    rw [List.flatten_cons] at h
    obtain ⟨σm, h1, h2⟩ := (AllOk.append_iff cs css.flatten σ σ').1 h
    show (cs.allM (fun c => @nestUniformOkF2 RState I ctx c.1) >>= _) σ = _
    rw [RM.bind_ok (allM_ok h1)]
    exact nestUniform_ok css σm σ' h2

/-- **One constructor, the four calls of the text**: the domains name no member, `inst_lparams`, the canonical
crest exists, no member constant left: `nestUniformOk` is `true`. -/
theorem nestUniformOk_true {ctx : NestCtx} {cv : CValH} {t cr : Handle} {σ0 σ1 σ2 σ3 σ4 : RState}
    (h1 : @piDomsOcc RState I ctx.names ctx.nP (ctx.hiAt 0) ctx.nP cv.type σ0 = .ok (false, σ1))
    (h2 : @instLPFastF2 RState I coreWalkFuel cv.lps ctx.lvls cv.type σ1 = .ok (t, σ2))
    (h3 : @nestCanonCrestF2 RState I ctx.names ctx.lvls ctx.nP t σ2 = .ok (some cr, σ3))
    (h4 : @nestOcc RState I ctx.names 0 0 cr σ3 = .ok (false, σ4)) :
    @nestUniformOkF2 RState I ctx cv σ0 = .ok (true, σ4) := by
  have hr : @nestRootCanonF2 RState I ctx cv σ1 = .ok (some cr, σ3) := by
    have h2' : @instLPFastF2 RState I coreWalkFuel cv.levelParams ctx.lvls cv.type σ1 = .ok (t, σ2) := h2
    unfold nestRootCanonF2
    rw [RM.bind_ok h2']
    exact h3
  unfold nestUniformOkF2
  rw [RM.bind_ok h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hr]
  dsimp only
  rw [RM.bind_ok h4]
  rfl

end Model

/-! ## The views, opened -/

section Views

variable [XHost]

/-- The pure facts of `NctxFix` (its text, unchanged). -/
def NcP (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

/-- The lists of `NctxFix` that `ib_nest_uniform` does not read. -/
def NcRest (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64)) : SepProp :=
  LpsRO (cw.getD 2 0#64) ctx.lps ∗ HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

theorem nctx_eq (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    NctxFix C ctx holes = ∃∗ cw : List (BitVec 64), ⌜NcP C ctx holes cw⌝ ∗
      ((C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ NcRest ctx holes cw) := rfl

/-- The pure facts of `CsRO`, its LPS lists in BLOCK (`Loc = b.LpsL`). -/
def CsP (b : Blk) (C : BitVec 64) (cs : List (CValH × Nat)) (cc : List (BitVec 64)) : Prop :=
  CsRep cs cc ∧ CsLps b.LpsL cs cc ∧ RdOK C (8 * cc.length)

theorem csro_eq (b : Blk) (C : BitVec 64) (cs : List (CValH × Nat)) :
    CsRO C cs b.LpsL = ∃∗ cc : List (BitVec 64), ⌜CsP b C cs cc⌝ ∗ (C ↦₆₄ᵣ* cc) := rfl

/-- The opened argument cells of `ib_nest_uniform` (BLOCK's words as they are). -/
def XOpen (b : Blk) (X C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw cc : List (BitVec 64)) :
    SepProp :=
  (X ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗ NcRest ctx holes cw ∗ (C ↦₆₄ᵣ* cc) ∗ b.cells

/-- **Opening the two views**: their words become ghosts, their facts pure. -/
theorem xc_eq (b : Blk) (X C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cs : List (CValH × Nat)) :
    (NctxFix X ctx holes ∗ CsRO C cs b.LpsL ∗ b.cells) = ∃∗ cw : List (BitVec 64), ∃∗ cc : List (BitVec 64),
      ⌜NcP X ctx holes cw ∧ CsP b C cs cc⌝ ∗ XOpen b X C ctx holes cw cc := by
  rw [nctx_eq, csro_eq]
  simp only [sepExists_sepConj_left]
  simp only [sepExists_sepConj_right]
  congr 1; funext cw; congr 1; funext cc
  simp only [sepConj_assoc]
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj_pure_assoc]
  simp only [XOpen, sepConj_assoc]

/-- Closing them again. -/
theorem xc_close {b : Blk} {X C : BitVec 64} {ctx : NestCtx} {holes : List Handle} {cs : List (CValH × Nat)}
    {cw cc : List (BitVec 64)} (h1 : NcP X ctx holes cw) (h2 : CsP b C cs cc) :
    XOpen b X C ctx holes cw cc ⊢ NctxFix X ctx holes ∗ CsRO C cs b.LpsL ∗ b.cells := by
  rw [xc_eq]
  exact Entails.sepExists_right cw (Entails.sepExists_right cc (Entails.pure_right ⟨h1, h2⟩ (entails_refl _)))

end Views

/-! ## The CS array at the cursor -/

section Cs

variable [XHost]

/-- **BLOCK's words, split at word `l`** (the count word of a constructor's LPS list at `bb + 8 l`). -/
theorem blk_split (b : Blk) (l : Nat) (hl : l ≤ b.bw.length) :
    b.cells = (b.bb ↦₆₄ᵣ* b.bw.take l) ∗ ((b.bb + BitVec.ofNat 64 (8 * l)) ↦₆₄ᵣ* b.bw.drop l) := by
  show (b.bb ↦₆₄ᵣ* b.bw) = _
  rw [wordsRO_split b.bb b.bw l, List.length_take, Nat.min_eq_left hl]

omit [XHost] in
/-- **A constructor's LPS list in BLOCK** (`b.LpsL`): its count word is word `l` of BLOCK, inside BLOCK's words
when BLOCK's `top` is. -/
theorem lpsL_word {b : Blk} {L : BitVec 64} {lps : List Handle} (h : b.LpsL L lps) (ht : b.top ≤ b.bw.length) :
    ∃ l, L = b.bb + BitVec.ofNat 64 (8 * l) ∧ l < b.bw.length ∧
      (b.bw.getD l 0#64).toNat % 2 ^ 32 = lps.length := by
  obtain ⟨l, hL, h1, h2, -⟩ := h
  refine ⟨l, hL, ?_, ?_⟩
  · unfold ConLecheX86.Prove.F1.Decl.lpsWords at h1; omega
  · unfold ConLecheX86.Prove.F1.Decl.u32At at h2; simpa using h2

end Cs

/-! ## Small facts -/

/-- A pure fact at the front of a memory fact. -/
theorem sat_pure {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

section W

variable [XHost]

/-- An existential of the memory assertion, opened. -/
theorem wpS_sex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact at the front of the memory assertion, taken out. -/
theorem wpS_spure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) :=
  fun m hm => (sat_pure hm).elim fun hφ hm' => h hφ m hm'

end W

/-- `ls` node `h`: the 64-bit word at units `h + 2`, `h + 3` is its count, the node (header and count, 4
units) inside the arena, below `2^32`. -/
theorem ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧ h + 4 ≤ img.us.length ∧ h < 2 ^ 32 ∧
      us.length < 2 ^ 33 := by
  have hn : st.node? h = some (.ls us) := by
    unfold Store.viewLs? at hv
    split at hv
    · rename_i us' he; cases hv; exact he
    · cases hv
  obtain ⟨ent, he, hen⟩ := node?_eq_some hn
  have hf := (hok.arena.node h ent he).2
  rw [hen] at hf
  obtain ⟨h1, h2⟩ := hok.wf2.span h ent he
  have h4 := hok.wf2.top_le
  have h5 := hok.wf2.cap_le
  have h6 := hok.arena.len
  have hw : ent.node.units = 2 * (2 + (us.length + 1) / 2) := by rw [hen]; rfl
  refine ⟨hf.1, ?_, ?_, ?_⟩ <;> simp only [Handle] at * <;> omega

/-- **The CS words, split at entry `i`** (24 bytes each). -/
theorem csWords_at [XHost] (C : BitVec 64) (cw : List (BitVec 64)) (i : Nat) (h : 3 * i ≤ cw.length) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take (3 * i)) ∗ ((C + BitVec.ofNat 64 (24 * i)) ↦₆₄ᵣ* cw.drop (3 * i)) := by
  rw [wordsRO_split C cw (3 * i), List.length_take, Nat.min_eq_left h, show 8 * (3 * i) = 24 * i by omega]

/-- A zero-extended u32. -/
theorem zx_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

/-- The room's top word kept by an F11 callee (`out = ⌜rt' = rt⌝`): the fact taken out of the memory. -/
theorem wpS_iat [XHost] (T : TierI) {β : Type} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (y : IArgs T β) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (xc : SepProp) (r : BitVec 64) (F : SepProp) {p : Prop}
    (h : p → wpS rest Q E s (SepProp.Satisfies (IAt T y x φ rt xc r F))) :
    wpS rest Q E s (SepProp.Satisfies (IAt T y x φ rt (xc ∗ ⌜p⌝) r F)) := by
  have e : IAt T y x φ rt (xc ∗ ⌜p⌝) r F = ⌜p⌝ ∗ IAt T y x φ rt xc r F := by simp only [IAt]; ac_rfl
  rw [e]; exact wpS_spure h

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (… ∗ R))`. -/
syntax "udrop " term : tactic
macro_rules
  | `(tactic| udrop $h) => `(tactic|
      (have h0 := $h
       repeat (first | with_reducible exact h0 | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

theorem ext_trans {a b c : ConLecheX86.Model.Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

/-- `cmpq %r8, %rdx; cmova %r8, %rdx`: the smaller of the two. -/
theorem min_sel {x y : BitVec 64} : (if x.ult y = true then x else y).toNat = min y.toNat x.toNat := by
  split <;> rename_i h <;> simp only [BitVec.ult, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not,
    Nat.not_lt] at h <;> omega

/-- The room's spent bytes, joined at a later top. -/
theorem room_join3 (r0 r1 r2 : BitVec 64) (h01 : r0.toNat ≤ r1.toNat) (h12 : r1.toNat ≤ r2.toNat) :
    memRegion r0 (r2.toNat - r0.toNat) = memRegion r0 (r1.toNat - r0.toNat) ∗ memRegion r1 (r2.toNat - r1.toNat) := by
  have e : r2.toNat - r0.toNat = (r1.toNat - r0.toNat) + (r2.toNat - r1.toNat) := by omega
  have e2 : r0 + BitVec.ofNat 64 (r1.toNat - r0.toNat) = r1 := by
    apply BitVec.eq_of_toNat_eq
    have := r1.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r1.toNat - r0.toNat < 2 ^ 64),
      show r0.toNat + (r1.toNat - r0.toNat) = r1.toNat by omega]
    exact Nat.mod_eq_of_lt r1.isLt
  have := r2.isLt
  rw [e, memRegion_split r0 _ _ (by omega), e2]

/-- `ret_ent` with the room's spent bytes `M` beside the room. -/
theorem ret_entM {r lo ra w1 w2 w3 : BitVec 64} {KC KW IR M XO XC R : SepProp} (hx : XO ⊢ XC)
    (h : lo.toNat + 24 ≤ (r + 24#64).toNat) :
    ((r + 24#64) ↦₆₄ ra) ∗ ((r + 16#64) ↦₆₄ w1) ∗ ((r + 8#64) ↦₆₄ w2) ∗ (r ↦₆₄ w3) ∗ KC ∗ KW ∗ IR ∗ M ∗ XO ∗
        memRegion lo (r.toNat - lo.toNat) ∗ R ⊢
      memRegion (r + 24#64) 8 ∗ ((KC ∗ KW ∗ IR ∗ XC ∗ M ∗ memRegion lo ((r + 24#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame3s h]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left hx))))))))) ?_
  exact Entails.of_eq (by ac_rfl)

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The ghost of the loop head after `i` constructors: the model state, the image, the fuel word, the NCTX's
words and the CS array's words (fixed: the views opened at the entry), the room's top. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  cw : List (BitVec 64)
  cc : List (BitVec 64)
  rt : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T)

def LoopMem (a : IArgs T UA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗ XOpen a.a.b a.a.X a.a.C a.a.ctx a.a.holes g.cw g.cc ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

end Uni

section Result

variable [XHost] (T : TierI)

end Result

end ConLecheX86.F2.Prove.F11.NestN
