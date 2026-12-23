import ConLecheX86.F2.Prove.F11.G4T.Common
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.Nest.EForm
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink instLPXK ilpSig)
open ConLecheX86.Prove.F11.Leaf (ILA KsLoc)
open ConLecheX86.Prove.F11.G4T.FSpec (CtA ctSig)

namespace ConLecheX86.F2.Prove.F11.G4T.CtorAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.CtorAt

open_if_ns ConLecheX86.Prove.F11.G4T.Code
open_if_ns ConLecheX86.F2.Prove.F11.G4T.Code

/-! ## The code: the last three blocks of the pinned file `ib_target_k53.s` -/

/-- The blocks before `ib_target_ctor_at` in the file. -/
def preCode : Program := ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b1 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b2 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b3 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b4 ++
  ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b5 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b6 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b7 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b8 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b9 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b10

/-- `ib_target_ctor_at`'s blocks. -/
def ctCode : Program := ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b11 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b12 ++ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b13

theorem code_split : ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.code = preCode ++ ctCode := by
  simp only [ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.code, preCode, ctCode, List.append_assoc]

/-! ## The model's two arms -/

section Model

variable (T : TierI)

theorem ct_member {M : TargetMajor} {c : CValH} {i : Nat} (h : M.member = some i) (σ : RState) :
    @targetCtorAtF2 RState T.I M c σ = .ok (c.type, σ) := by
  unfold targetCtorAtF2; rw [h]; rfl

theorem ct_outside {M : TargetMajor} {c : CValH} (h : M.member = none) {σ : RState} {vs : List Handle}
    (hv : σ.store.viewLs? M.lvls = some vs) :
    @targetCtorAtF2 RState T.I M c σ =
      @runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · c.lps vs c.type) σ := by
  unfold targetCtorAtF2; rw [h]
  unfold instLPFastF2
  show (do let usL ← @viewLs RState T.I M.lvls; _) σ = _
  simp only [bind, StateT.bind, viewLs_ok T hv]
  rfl

end Model

/-! ## The records, opened for the reads and closed again -/

section Records

variable [XHost]

/-- The pure facts of the opened records: TMAJ's words `tm`, the CS entry's `cw` (its `CS_LPS` word a counted list
of the environment's image `E` for an outside class, `LocOf E M`). -/
def OFacts (aM ac : BitVec 64) (E : ConLecheX86.Prove.Env.EnvImg) (M : TargetMajor) (c : CValH × Nat)
    (tm cw : List (BitVec 64)) : Prop :=
  TmOK M tm ∧ RdOK aM 64 ∧ CsRep [c] cw ∧ CsLps (LocOf E M) [c] cw ∧ RdOK ac (8 * cw.length)

/-- The cells of the opened records. -/
def OCells (aM ac : BitVec 64) (M : TargetMajor) (tm cw : List (BitVec 64)) : SepProp :=
  (aM ↦₆₄ᵣ* tm) ∗ tmRest M tm ∗ (ac ↦₆₄ᵣ* cw)

omit [XHost] in
theorem cw3 {c : CValH × Nat} {cw : List (BitVec 64)} (h : CsRep [c] cw) :
    ∃ w0 w1 w2, cw = [w0, w1, w2] := by
  have hl := h.1
  match cw, hl with
  | [w0, w1, w2], _ => exact ⟨w0, w1, w2, rfl⟩

theorem csRO_eq (ac : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    CsRO ac cs Loc = ∃∗ cw, ⌜CsRep cs cw ∧ CsLps Loc cs cw ∧ RdOK ac (8 * cw.length)⌝ ∗ (ac ↦₆₄ᵣ* cw) := rfl

theorem xc_open {aM ac : BitVec 64} {E : ConLecheX86.Prove.Env.EnvImg} {M : TargetMajor} {c : CValH × Nat} :
    (TmajRO aM M ∗ CsRO ac [c] (LocOf E M)) ⊢
      ∃∗ tm, ∃∗ cw, ⌜OFacts aM ac E M c tm cw⌝ ∗ OCells aM ac M tm cw := by
  rw [tmajRO_eq, csRO_eq]
  rw [sepExists_sepConj_left]; refine Entails.sepExists_elim fun tm => ?_
  rw [sepExists_sepConj_right]; refine Entails.sepExists_elim fun cw => ?_
  rw [sepConj_assoc]; refine Entails.pure_left fun hA => ?_
  rw [sepConj_pure_left_comm]; refine Entails.pure_left fun hB => ?_
  refine Entails.sepExists_right tm (Entails.sepExists_right cw
    (Entails.pure_right ⟨hA.1, hA.2, hB.1, hB.2.1, hB.2.2⟩ ?_))
  simp only [OCells]
  xent

theorem xc_close {aM ac : BitVec 64} {E : ConLecheX86.Prove.Env.EnvImg} {M : TargetMajor} {c : CValH × Nat}
    {tm cw : List (BitVec 64)} (hf : OFacts aM ac E M c tm cw) :
    OCells aM ac M tm cw ⊢ TmajRO aM M ∗ CsRO ac [c] (LocOf E M) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  rw [tmajRO_eq, csRO_eq]
  refine Entails.trans ?_ (sepConj_mono (Entails.sepExists_intro tm) (Entails.sepExists_intro cw))
  rw [sepConj_assoc]
  refine Entails.pure_right ⟨h1, h2⟩ ?_
  rw [sepConj_pure_left_comm]
  refine Entails.pure_right ⟨h3, h4, h5⟩ ?_
  simp only [OCells]
  xent

/-- The entry's memory with the records opened. -/
theorem sat_open {A K W I mr R : SepProp} {aM ac : BitVec 64} {E : ConLecheX86.Prove.Env.EnvImg}
    {M : TargetMajor} {c : CValH × Nat}
    {m : Mem 64} (hm : m ⊨ A ∗ ((K ∗ W ∗ I ∗ (TmajRO aM M ∗ CsRO ac [c] (LocOf E M)) ∗ mr) ∗ R)) :
    ∃ tm cw, OFacts aM ac E M c tm cw ∧
      m ⊨ A ∗ ((K ∗ W ∗ I ∗ OCells aM ac M tm cw ∗ mr) ∗ R) := by
  have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left xc_open)))))) hm
  obtain ⟨h, hh, hk⟩ := hm1
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh
  obtain ⟨tm, cw, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨tm, cw, hh.1, h, hh.2, hk⟩

theorem wpS_open {p : Program} {Q : MachineData → Prop} {E' : Int64 → MachineData → Prop} {s : MachineData}
    {A K W I mr R : SepProp} {aM ac : BitVec 64} {E : ConLecheX86.Prove.Env.EnvImg} {M : TargetMajor}
    {c : CValH × Nat}
    (h : ∀ tm cw, OFacts aM ac E M c tm cw →
      wpS p Q E' s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ OCells aM ac M tm cw ∗ mr) ∗ R)))) :
    wpS p Q E' s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ (TmajRO aM M ∗ CsRO ac [c] (LocOf E M)) ∗ mr) ∗ R))) :=
  fun m hm => let ⟨tm, cw, hf, hm'⟩ := sat_open hm; h tm cw hf m hm'

omit [XHost] in
theorem ct_ent_conv {P A B Q : SepProp} (he : P ⊢ A ∗ Q) (hab : A ⊢ B) : P ⊢ B ∗ Q :=
  Entails.trans he (sepConj_mono_left hab)

end Records

/-! ## The `CS_LPS` list in the environment's words -/

section Env

variable [XHost]

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc ListAt u32At listWords)
open ConLecheX86.F2.Prove.Env (EnvRep)

/-- `EnvCells` with ENV's words in front. -/
theorem ct_envCells_eb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

theorem ct_envCells_rb (S : BitVec 64) (e : EnvImg) : ∃ G, EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ G :=
  ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
   SepProp.Entails.antisymm (by unfold EnvCells; xent) (by unfold EnvCells; xent)⟩

/-- **A counted list of the environment's image (`LpsEnv`), its word list in front**: the list at `A` is at word
`p` of one word list `ws` at `b`, below `lim`; the facts the reads at `A` ask. -/
theorem ct_env_list {st : Store} {V : EnvV} {img : StoreImg2} {S : BitVec 64} {e : EnvImg} {A : BitVec 64}
    {ks : List Handle} (hrep : EnvRep st V img e) (hacc : EnvAcc e) (h : Nest.LpsEnv e A ks) :
    ∃ (b : BitVec 64) (ws : List (BitVec 64)) (lim p : Nat) (G : SepProp),
      A = b + BitVec.ofNat 64 (8 * p) ∧ ListAt ws lim p ks ∧ lim ≤ ws.length ∧
      b.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK b (8 * ws.length) ∧ EnvCells S e = (b ↦₆₄* ws) ∗ G := by
  obtain ⟨p, ⟨hA, hL⟩ | ⟨hA, hL⟩⟩ := h
  · obtain ⟨G, hG⟩ := ct_envCells_eb S e
    exact ⟨e.eb, e.ews, e.et, p, G, hA, hL, hrep.et_le, hrep.eb_geom.2, RdOK.of_wr hacc.1, hG⟩
  · obtain ⟨G, hG⟩ := ct_envCells_rb S e
    exact ⟨e.rb, e.rws, e.rt, p, G, hA, hL, hrep.rt_le, (Nat.le_of_lt hrep.rb_geom.2), RdOK.of_wr hacc.2.2.2, hG⟩

omit [XHost] in
/-- The list's word is inside the word list. -/
theorem ct_list_lt {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks)
    (hl : lim ≤ ws.length) : p < ws.length := by
  have h1 := h.1
  unfold listWords at h1
  omega

omit [XHost] in
/-- The list's count, as `movl 0(A)` zero-extends it: the low half of its first word. -/
theorem ct_list_count {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64 >>> 0))).toNat = ks.length := by
  have h2 := h.2.1
  rw [zx32_toNat, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, ← h2]
  simp [ConLecheX86.Prove.Env.u32At, ConLecheX86.Prove.Store.fld]

/-- The knot's cells with the store's words and a word list of the environment's image in front. -/
theorem kcells_env (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) {b : BitVec 64} {ws : List (BitVec 64)}
    {G : SepProp} (h : V.envCells S B x.env = (b ↦₆₄* ws) ∗ G) :
    ∃ Rest, ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ ((b ↦₆₄* ws) ∗ Rest) := by
  refine ⟨(((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
    V.T.cells S x.tv ∗ G ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept, ?_⟩
  rw [kcells_eq]
  unfold KRest
  rw [h]
  exact SepProp.Entails.antisymm (by xent) (by xent)

end Env

/-! ## Register values -/

theorem type_toNat {c : CValH × Nat} {cw : List (BitVec 64)} (h : CsRep [c] cw) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = c.1.type := by
  rw [zx32_toNat]
  have := (h.2 0 (by simp)).2.1
  simpa using this

/-! ## The cuts -/

variable [XHost] (T : TierI)

inductive Cut | entry | n (tm cw : List (BitVec 64)) (vs : List Handle)

/-- The facts at `ib_target_ctor_at__n` (the call of `inst_lparams`, 8 bytes below the entry). -/
def NRegs (L : EnvLink T.V) (nI : Nat) (a : IArgs T CtA) (t s : MachineData) (tm cw : List (BitVec 64))
    (vs : List Handle) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    s.regs.rdi.toBitVec = cw.getD 2 0#64 + 4#64 ∧
    s.regs.rsi.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a.a.M.lvls + 16) ∧
    s.regs.rdx.toBitVec.toNat = min a.a.c.1.lps.length vs.length ∧
    s.regs.rcx.toBitVec.toNat = a.a.c.1.type ∧
    a.σ.store.viewLs? a.a.M.lvls = some vs ∧ a.a.M.member = none ∧
    OFacts a.a.aM a.a.ac a.a.E a.a.M a.a.c tm cw ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ctorAtC T L nI).args a s0 ∧ (ctorAtC T L nI).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

def cuts (L : EnvLink T.V) (nI : Nat) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => "ib_target_ctor_at" | .n _ _ _ => "ib_target_ctor_at__n"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorAtC T L nI).args a s ∧ (ctorAtC T L nI).acc a s
    | .n tm cw vs => fun s => NRegs T L nI a t s tm cw vs
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ctorAtC T L nI).pre a t.noMem ∗ R))
    | .n tm cw _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ OCells a.a.aM a.a.ac a.a.M tm cw ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 1
    | .n _ _ _ => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ctCode k) (L : EnvLink T.V) (nI : Nat) (a : IArgs T CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts T L nI a R ra t).Region ((ctorAtC T L nI).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hlive, ⟨vs, hvs⟩⟩, hrep, hφ, hlim, hneed, hroom⟩, htie⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  refine wpS_open (K := KCells T.V a.S a.B a.x) (W := KnotWords a.S a.lim a.φ false)
    (I := IbRoom a.S a.rb a.rt a.rl) (mr := memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))
    fun tm cw hf => ?_
  have hf0 := hf
  obtain ⟨htm, haM, hcw, hcsl, hac⟩ := hf
  have haM0 := haM
  have hac0 := hac
  have hcl : cw.length = 3 := by have := hcw.1; simpa using this
  by_cases hmem : a.a.M.member = none
  case neg =>
    simp only [OCells]
    obtain ⟨hsr0, -⟩ := harea.guard (slack := 0) (by have := harea.1; omega)
    rw [← hdi] at haM
    rw [← hsi] at hac
    have htl : tm.length = 8 := htm.len
    rw [← hdi, ← hsi]
    xrun hk
    case h.hf.h.h =>
      rename_i hne
      obtain ⟨i, hmi⟩ := member_of_ne htm.member hne
      xend
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T a.a.c.1.type a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
        ⟨ct_member T hmi a.σ, ⟨type_toNat hcw, hlive⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka,
          ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ rfl ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · rw [hdi, hsi] at hm
        have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (xc_close hf0))))))) hm
        rw [hsp] at hm2
        dsimp only [ctSig]
        rw [Nat.sub_self, memRegion_zero, emp_sepConj]
        xsep hm2
    all_goals
      exfalso
      rename_i hme
      exact hmem (none_of_eq htm.member hme)
  have hL0 : Nest.LpsEnv a.a.E (cw.getD 2 0#64) a.a.c.1.lps := by
    have h := hcsl 0 (by simp)
    rw [LocOf_none hmem] at h
    exact h
  have hER := L.ok _ _ _ _ hrep.2.2.1
  rw [htie] at hER
  have hEA := L.acc _ _ _ hka.2.2.1
  rw [htie] at hEA
  obtain ⟨b, ws, lim, p, G, hA, hLA, hlimw, hb64, hbrd, hEC⟩ := ct_env_list (S := a.S) hER hEA hL0
  have hpw := ct_list_lt hLA hlimw
  have hcnt := ct_list_count hLA
  have hcells : T.V.envCells a.S a.B a.x.env = (b ↦₆₄* ws) ∗ G := by
    rw [L.cells, htie]; exact hEC
  obtain ⟨Rest, hK⟩ := kcells_env T.V a.S a.B a.x hcells
  obtain ⟨w0, w1, w2, rfl⟩ := cw3 hcw
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hA
  subst hA
  have hrdA : RdOK (b + BitVec.ofNat 64 (8 * p)) 4 := hbrd.sub (8 * p) 4 (by omega)
  clear hbrd
  rw [hK]
  simp only [OCells]
  have htl : tm.length = 8 := htm.len
  have ⟨hlv2, hw1, hvl⟩ := ls_facts hrep.1.wf2 hrep.1.arena hvs
  have hlvl : (hi32 tm 0).toNat = a.a.M.lvls := htm.lvls
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat = a.a.M.lvls := by
    rw [zx32_toNat]; exact hlvl
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 4 ≤ a.x.img.us.length := by
    rw [hidx]; exact hlv2
  have hrax : (BitVec.setWidth 64 (a.x.img.us.getD
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat + 2) 0#32)).toNat =
        vs.length := by
    rw [hidx]; exact ConLecheX86.Prove.Store.unit_val hw1 hvl
  obtain ⟨hsr0, -⟩ := harea.guard (slack := 0) (by have := harea.1; omega)
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr0
  rw [← hdi] at haM
  rw [← hsi] at hac
  have hB4 : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := RdOK.of_wr (h15 ▸ hka.1.2.1)
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hneed' : a.lo.toNat + (16 + nI) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsub8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [← hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [← hdi, ← hsi, ← h15]
  xrun hk
  case h.hf.h.h =>
    rename_i hne
    obtain ⟨i, hmi⟩ := member_of_ne htm.member hne
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T a.a.c.1.type a.σ a.x a.φ a.rt ?_ hdf hsaved hkept
      ⟨ct_member T hmi a.σ, ⟨type_toNat hcw, hlive⟩, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ rfl ?_
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · rw [hdi, hsi, h15] at hm
      rw [← hK] at hm
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (xc_close hf0))))))) hm
      rw [hsp] at hm2
      dsimp only [ctSig]
      rw [Nat.sub_self, memRegion_zero, emp_sepConj]
      xsep hm2
  case ht.h.h.h.h.h.h =>
    rename_i hme
    have hnone := none_of_eq htm.member hme
    have hp8 : (BitVec.ofNat 64 (8 * p)).toNat / 8 = p := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hcnt' : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((BitVec.ofNat 64 (8 * p)).toNat / 8) 0#64))).toNat =
        a.a.c.1.lps.length := by
      rw [hp8]; have := ct_list_count hLA; rwa [BitVec.ushiftRight_zero] at this
    have hty := type_toNat hcw
    simp only [List.getD_cons_zero] at hty
    have hrdi8 : b + BitVec.ofNat 64 (8 * p) + 4#64 =
        [w0, w1, b + BitVec.ofNat 64 (8 * p)].getD 2 0#64 + 4#64 := by
      simp only [List.getD_cons_succ, List.getD_cons_zero]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    xrun hk
    case ht =>
      rename_i hj
      xcut (.n tm [w0, w1, b + BitVec.ofNat 64 (8 * p)] vs)
      · refine ⟨?_, hsaved, hdf, hkept, ?_, ?_, hrdi8, ?_, ?_, hty, hvs, hnone, hf0,
          ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64
          rw [BitVec.sub_add_cancel, hsp]
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
        · exact addr_ls4 _ _ _ hidx
        · exact min_ult_false hrax hcnt' hj
      · rw [hdi, hsi, h15] at hm
        rw [← hK] at hm
        rw [hsp, memRegion_split_below (n := 8) (lo := a.lo) (r := t.regs.rsp.toBitVec) (by rw [← hsp]; omega)]
          at hm
        rw [hsp, hsub8]
        simp only [OCells]
        xsep hm
    case h.h.h.hf.h =>
      rename_i hj
      xcut (.n tm [w0, w1, b + BitVec.ofNat 64 (8 * p)] vs)
      · refine ⟨?_, hsaved, hdf, hkept, ?_, ?_, hrdi8, ?_, ?_, hty, hvs, hnone, hf0,
          ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 + 8#64
          rw [BitVec.sub_add_cancel, hsp]
        · rw [← h14']; exact h14
        · rw [← h15']; exact h15
        · exact addr_ls4 _ _ _ hidx
        · exact min_ult_true hrax hcnt' hj
      · rw [hdi, hsi, h15] at hm
        rw [← hK] at hm
        rw [hsp, memRegion_split_below (n := 8) (lo := a.lo) (r := t.regs.rsp.toBitVec) (by rw [← hsp]; omega)]
          at hm
        rw [hsp, hsub8]
        simp only [OCells]
        xsep hm

theorem r_n {k : Nat} (hk : XInfixAt ctCode k) (L : EnvLink T.V) (nI : Nat)
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData) (tm cw : List (BitVec 64)) (vs : List Handle) :
    (cuts T L nI a R ra t).Region ((ctorAtC T L nI).Outcome 0 a R ra t) (.n tm cw vs) := by
  xenter hk
  obtain ⟨htsp, hsaved, hdf, hkept, hS, hB, hrdi, hrsi, hrdx, hrcx, hvs, hnone, hf,
    ⟨s0, hs0, hargs, hacc⟩, hal⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, hlive, -⟩, hrep, hφ, hlim, hneed, hroom⟩, htie⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hneed' : a.lo.toNat + (16 + nI) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs8 : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 8) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  obtain ⟨hsr0, -⟩ := harea.guard (slack := 0) (by have := harea.1; omega)
  have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← htsp]; simpa using hsr0
  have hxa : Leaf.EnvListAt (L.img a.x.env) (cw.getD 2 0#64) a.a.c.1.lps := by
    have h := hf.2.2.2.1 0 (by simp)
    rw [LocOf_none hnone] at h
    rw [htie]; exact h
  xrun hk
  refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
      IbRoom a.S a.rb a.rt a.rl ∗ OCells a.a.aM a.a.ac a.a.M tm cw ∗ R) (by xtgt) hil
    (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim,
      ⟨a.a.c.1.lps, a.a.M.lvls, vs, a.a.c.1.type, .env (cw.getD 2 0#64)⟩⟩ : KArgs T.V ILA)
    ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt ilpSig
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hrdi, hrsi, hvs, hrdx, hrcx, hlive⟩
  case hxa => exact hxa
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nI + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 4 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 hM hres hrep1 hg1 hext1 hφ1 hext1_pk
    delta ConLecheX86.F2.Prove.F7.KAt
    simp only [ilpSig]
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T v σ1 x1 φ1 a.rt ?_ (by first | rfl | exact hdf) hsaved hkept
      ⟨?_, hres, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hg1, ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom⟩ hg1.2.2.1 ?_
    · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · show @targetCtorAtF2 RState T.I a.a.M a.a.c.1 a.σ = .ok (v, σ1)
      rw [ct_outside T hnone hvs]; exact hM
    · dsimp only [ctSig]
      rw [Nat.sub_self, memRegion_zero, emp_sepConj,
        memRegion_split_below (n := 8) (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega),
        show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [htsp]; bv_omega,
        show t.regs.rsp.toBitVec.toNat - 8 = s.regs.rsp.toBitVec.toNat by omega, htsp]
      refine Satisfies.mono ?_ hm
      refine Entails.trans (ct_ent_conv (by xent) (pointsTo64_memRegion (s.regs.rsp.toBitVec + 8#64) ra.toBitVec)) ?_
      refine Entails.trans (ct_ent_conv (by xent) (xc_close hf)) ?_
      xent

/-! ## The result -/

/-- **`ib_target_ctor_at` meets `ctorAtC T L nI`** on every host that holds the file's code, at every placement `k`,
whenever the code at `inst_lparams` meets `instLPXK T L nI`. -/
theorem ctorAt_meets_code {k : Nat} (hk : XInfixAt ctCode k) (L : EnvLink T.V) (nI : Nat)
    (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T L nI x R ra t).runs_label
    (fun | .entry => r_entry T hk L nI x R ra t | .n tm cw vs => r_n T hk L nI hil x R ra t tm cw vs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_target_ctor_at` meets its contract (THE RESULT).** The code the reader reads from the pinned text of
`ib_target_k53.s` at `ib_target_ctor_at`, placed anywhere in any host program, meets
`ctorAtC T L nI` whenever the code at `inst_lparams` meets `instLPXK T L nI`: for every model state the bytes stand
for, every TMAJ and CS entry lent read-only (the entry's `CS_LPS` list in the environment's image `E`, the image the
knot's environment stands for through `L`), the call returns with M4b's `targetCtorAt M c` run from that state (its
answer in `rax`, a live node; the end state's image in memory, its environment unchanged; the room unchanged), or
ends at a give-up. -/
theorem ib_target_ctor_at_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    (L : EnvLink T.V) (nI : Nat) (hil : (instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams")) :
    (ctorAtC T L nI).Meets 0 (Kraken.Labels.label! "ib_target_ctor_at") :=
  ctorAt_meets_code T (XInfixAt.append_right (a := preCode) (code_split ▸ ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.code_eq_text ▸ hk)) L nI hil

end ConLecheX86.F2.Prove.F11.G4T.CtorAt
