import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetOutsideInst
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.M4b.Proof.Facts.ExprOps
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
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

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
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.F11.Leaf (IbFrom EnvListAt)
open ConLecheX86.F2.Prove.Env (envFindC FindArgs)
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecAt CRecOK kindOf KindAt ListAt u32At)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.F2.Prove.F11.G4T.OutsideInstEntryAux
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T

variable [XHost]

/-- The entry's assertion in the shape the stepping tactic reads (`ibC`'s `pre` unfolded by unification). -/
theorem oe_wpS_shape {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A K W I X mr R : SepProp}
    (h : wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ X ∗ mr) ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ X ∗ mr) ∗ R))) := h

section EnvFindCall

variable {V : ConLecheX86.F2.Prove.F7.KView}

/-- The knot's cells and words besides the three `env_find` is handed. -/
def OEKRest (S B lim : BitVec 64) (x : KImg V) (e : Bool) : SepProp :=
  V.T.cells S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept ∗ LimitCell S lim ∗ TowerCell S e

omit [XHost] in
/-- `callEntry` keeps `r14` (the form `env_find`'s `pre` leaves after the projections reduce). -/
theorem oe_callEntry_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 :=
  ConLecheX86.Prove.F7.callEntry_r14 s ra

omit [XHost] in
theorem oe_callEntry_r15 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 :=
  ConLecheX86.Prove.F7.callEntry_r15 s ra

omit [XHost] in
theorem oe_callEntry_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem oe_callEntry_rsi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem oe_kcells_open (L : EnvLink V) (S B lim : BitVec 64) (x : KImg V) (φ : Nat) (e : Bool) (F : SepProp) :
    KCells V S B x ∗ KnotWords S lim φ e ∗ F ⊢
      (StoreCells2 B S x.img ∗ EnvCells S (L.img x.env) ∗ ConLecheX86.Prove.Env.FuelCell S φ) ∗
        (OEKRest S B lim x e ∗ F) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, OEKRest, L.cells, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.Env.FuelCell]
  xent

theorem oe_kcells_close (L : EnvLink V) (S B lim : BitVec 64) (x : KImg V) (φ : Nat) (e : Bool) (F : SepProp) :
    (StoreCells2 B S x.img ∗ EnvCells S (L.img x.env) ∗ ConLecheX86.Prove.Env.FuelCell S φ) ∗
        (OEKRest S B lim x e ∗ F) ⊢ KCells V S B x ∗ KnotWords S lim φ e ∗ F := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, OEKRest, L.cells, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.Env.FuelCell]
  xent

/-- A `wpS` whose assertion carries a ghost with a fact (`env_find`'s post: the new fuel; `IbFrom`'s top). -/
theorem oe_wpS_exNat {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {C : α → Prop} {G : α → SepProp}
    (hP : P ⊢ ∃∗ b : α, ⌜C b⌝ ∗ G b)
    (h : ∀ b, C b → wpS p Q E s (Satisfies (G b))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hp, hh, hk⟩ := hm
  obtain ⟨b, hb⟩ := hP hp hh
  have hb' : (⌜C b⌝ ∗ G b).holds hp := hb
  rw [pure_sepConj] at hb'
  exact h b hb'.1 m ⟨hp, hb'.2, hk⟩

omit [XHost] in
/-- A ghost with a fact is pulled out past one part of the chain. -/
theorem oe_ex_pull {A : SepProp} {α : Type} {C : α → Prop} {G : α → SepProp} :
    A ∗ (∃∗ b : α, ⌜C b⌝ ∗ G b) ⊢ ∃∗ b : α, ⌜C b⌝ ∗ (A ∗ G b) := by
  rw [sepExists_sepConj_right]
  refine Entails.sepExists_elim fun b => ?_
  refine Entails.sepExists_right b ?_
  rw [sepConj_pure_left_comm]
  exact Entails.refl _

omit [XHost] in
/-- **The W_IB room handed back by a callee**: `IbFrom`'s top as a ghost with its two facts. -/
theorem oe_ibFrom_open (S rb rl fl : BitVec 64) (F : SepProp) :
    IbFrom S rb rl fl ∗ F ⊢ ∃∗ top : BitVec 64, ⌜IbRoomOK rb top rl ∧ fl.toNat ≤ top.toNat⌝ ∗
      ((IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat)) ∗ F) := by
  simp only [IbFrom]
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun top => ?_
  refine Entails.sepExists_right top ?_
  rw [sepConj_assoc]
  exact Entails.refl _

/-- `env_find`'s post, with the knot's other cells, is the knot's cells at the new fuel. -/
theorem oe_post_open (L : EnvLink V) {S B lim : BitVec 64} {x : KImg V} {φ : Nat} {e : Bool} {A F : SepProp} :
    A ∗ ((∃∗ f' : Nat, ⌜f' ≤ φ⌝ ∗
        (StoreCells2 B S x.img ∗ EnvCells S (L.img x.env) ∗ ConLecheX86.Prove.Env.FuelCell S f')) ∗
      (OEKRest S B lim x e ∗ F)) ⊢
      ∃∗ f' : Nat, ⌜f' ≤ φ⌝ ∗ (A ∗ (KCells V S B x ∗ KnotWords S lim f' e ∗ F)) := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun f' => ?_
  refine Entails.sepExists_right f' ?_
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm]
  exact Entails.pure_left fun hle =>
    Entails.pure_right hle (sepConj_mono_right (oe_kcells_close L S B lim x f' e F))

/-- **A call of `env_find(rdi n)` from an F11 function**: the three cells it is handed come out of `KCells` and
`KnotWords`, and the continuation has them back with the new fuel `φ' ≤ φ`. -/
theorem oe_wpS_callEF {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindC.Meets 0 f) (L : EnvLink V)
    {S B lim : BitVec 64} {x : KImg V} {φ : Nat} {e : Bool} {fe : EnvV} {σ : RState} {n : Handle}
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (KCells V S B x ∗ KnotWords S lim φ e ∗ F))
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B)
    (hrdi : s.regs.rdi.toBitVec.toNat = n) (hname : ∃ v, σ.store.node? n = some (.n v))
    (hrep : KRep V fe x σ) (hφ : φ < 2 ^ 64) (hacc : KAcc V S B x)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ →
      envFindC.res ⟨σ.store, fe, x.img, L.img x.env, n, 0, φ⟩ (callEntry s 0).noMem (afterCall s s').noMem →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          (KCells V S B x ∗ KnotWords S lim φ' e ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ (OEKRest S B lim x e ∗ F)) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  refine wpS_callR' htgt hc (x := ⟨σ.store, fe, x.img, L.img x.env, n, 0, φ⟩)
    (F := OEKRest S B lim x e ∗ F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ hend ?_ hstk
  · refine SepProp.entails_trans hmem ?_
    simp only [envFindC, Reg64s.get64, oe_callEntry_r14, oe_callEntry_r15, h14, h15]
    exact sepConj_mono_right (oe_kcells_open L S B lim x φ e F)
  · exact ⟨⟨hrep.1, L.ok _ _ _ _ hrep.2.2.1, hname, hrdi⟩, hφ⟩
  · intro s' hres
    refine oe_wpS_exNat (C := fun φ' => φ' ≤ φ)
      (G := fun φ' => memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        (KCells V S B x ∗ KnotWords S lim φ' e ∗ F)) ?_ (fun φ' hφ' => hret s' φ' hφ' hres)
    simp only [envFindC, Reg64s.get64, oe_callEntry_r14, oe_callEntry_r15, h14, h15]
    exact oe_post_open L
  · simp only [envFindC, oe_callEntry_r14, oe_callEntry_r15, h14, h15]
    exact ⟨hacc.1, L.acc _ _ _ hacc.2.2.1⟩

end EnvFindCall

/-! ## Where the found CREC lies: the two arms of `CRecAt` as one fact -/

section Crec

variable {V : ConLecheX86.F2.Prove.F7.KView}

omit [XHost] in
theorem oe_sepprop_eq {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  ext h
  exact ⟨fun hp => h1 h hp, fun hq => h2 h hq⟩

/-- The eight environment state words of `EnvCells` (its four areas left out). -/
def OEEnvHead (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- The store's cells besides the arena words (`StoreCells` without its first part). -/
def OEStoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The knot's cells besides the environment's AND besides the arena words (those two are kept in plain sight:
the lps list is read in the environment image, the level list in the arena). -/
def OEKOther (S B : BitVec 64) (x : KImg V) : SepProp :=
  OEStoreRest S x.img ∗ V.T.cells S x.tv ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

/-- **The area a found CREC lies in**: ENV (the prefix records) or the overlay's record area. One fact, so that
the instruction stream after `env_find` is stepped once and not twice. -/
def OECrecArea (e : EnvImg) (base : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) : Prop :=
  (base = e.eb ∧ ws = e.ews ∧ lim = e.et) ∨ (base = e.rb ∧ ws = e.rws ∧ lim = e.rt)

omit [XHost] in
/-- `env_find`'s answer, read as: the CREC is word `o` of an area whose base is `rdx`. -/
theorem oe_crecAt_site {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64} (h : CRecAt e c rax rdx) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), rax = rdx + BitVec.ofNat 64 (8 * o) ∧
      OECrecArea e rdx ws lim ∧ CRecOK ws lim o c := by
  obtain ⟨o, h | h⟩ := h
  · exact ⟨e.ews, e.et, o, by rw [h.1, h.2.1], Or.inl ⟨h.2.1, rfl, rfl⟩, h.2.2⟩
  · exact ⟨e.rws, e.rt, o, by rw [h.1, h.2.1], Or.inr ⟨h.2.1, rfl, rfl⟩, h.2.2⟩

/-- The area's words, taken out of the knot's cells, with the arena in front of them (the level-list reads after
`ib_family_telescope` go to the arena, so it may not be hidden inside the rest). -/
theorem oe_kcells_area (L : EnvLink V) (S B : BitVec 64) (x : KImg V) {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (h : OECrecArea (L.img x.env) base ws lim) :
    ∃ Rst : SepProp, KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (base ↦₆₄* ws) ∗ Rst := by
  rcases h with ⟨hb, hw, -⟩ | ⟨hb, hw, -⟩
  · rw [hb, hw]
    exact ⟨OEEnvHead S (L.img x.env) ∗ ((L.img x.env).ob ↦₆₄* (L.img x.env).ows) ∗
        ((L.img x.env).mb ↦₆₄* (L.img x.env).mws) ∗ ((L.img x.env).rb ↦₆₄* (L.img x.env).rws) ∗
        OEKOther S B x,
      oe_sepprop_eq (by simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, OEEnvHead, OEKOther, OEStoreRest, StoreCells2]; xent)
        (by simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, OEEnvHead, OEKOther, OEStoreRest, StoreCells2]; xent)⟩
  · rw [hb, hw]
    exact ⟨OEEnvHead S (L.img x.env) ∗ ((L.img x.env).eb ↦₆₄* (L.img x.env).ews) ∗
        ((L.img x.env).ob ↦₆₄* (L.img x.env).ows) ∗ ((L.img x.env).mb ↦₆₄* (L.img x.env).mws) ∗
        OEKOther S B x,
      oe_sepprop_eq (by simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, OEEnvHead, OEKOther, OEStoreRest, StoreCells2]; xent)
        (by simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, OEEnvHead, OEKOther, OEStoreRest, StoreCells2]; xent)⟩

omit [XHost] in
theorem oe_kind_eq {ws : List (BitVec 64)} {o : Nat}
    (h : BitVec.setWidth 8 (ws.getD o 0#64) = 4#8) : ConLecheX86.Prove.Env.kindOf ws o = 4 := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  simp only [ConLecheX86.Prove.Env.kindOf, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
/-- **Kind byte 4 is an IND CREC**: the other kinds have bytes 1, 2, 3, 5, 6. -/
theorem oe_ind_of_kind {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : CRecOK ws lim o c)
    (hk : ConLecheX86.Prove.Env.kindOf ws o = 4) : ∃ cvF2 capsF2, c = .indInfo cvF2 capsF2 := by
  have hK := h.2.2.2.2
  unfold ConLecheX86.Prove.Env.kindOf at hk
  cases c with
  | axiomInfo cvF2 => simp only [KindAt] at hK; exact absurd (hK.symm.trans hk) (by decide)
  | defnInfo cvF2 v hint => simp only [KindAt] at hK; exact absurd (hK.1.symm.trans hk) (by decide)
  | thmInfo cvF2 => simp only [KindAt] at hK; exact absurd (hK.symm.trans hk) (by decide)
  | indInfo cvF2 capsF2 => exact ⟨cvF2, capsF2, rfl⟩
  | ctorInfo cvF2 np nf ind => simp only [KindAt] at hK; exact absurd (hK.1.symm.trans hk) (by decide)
  | recInfo cvF2 mI rP isK rulesF2 => simp only [KindAt] at hK; exact absurd (hK.1.symm.trans hk) (by decide)

/-- The area's words may be read. -/
theorem oe_area_rdok (L : EnvLink V) (S B : BitVec 64) (x : KImg V) {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hacc : KAcc V S B x) (h : OECrecArea (L.img x.env) base ws lim) :
    RdOK base (8 * ws.length) := by
  have hea := L.acc S B x.env hacc.2.2.1
  rcases h with ⟨hb, hw, -⟩ | ⟨hb, hw, -⟩
  · rw [hb, hw]; exact RdOK.of_wr hea.1
  · rw [hb, hw]; exact RdOK.of_wr hea.2.2.2

omit [XHost] in
/-- The address of word `n` of an area, as `lea (%base,%i,8)` leaves it. -/
theorem oe_mul8 (base v : BitVec 64) (n : Nat) (h : v.toNat = n) :
    base + v * 8#64 = base + BitVec.ofNat 64 (8 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  have := v.isLt; omega

omit [XHost] in
theorem oe_envListAt_of_area {e : EnvImg} {base : BitVec 64} {ws : List (BitVec 64)} {lim p : Nat}
    {ks : List Handle} (h : OECrecArea e base ws lim) (hl : ListAt ws lim p ks) :
    EnvListAt e (base + BitVec.ofNat 64 (8 * p)) ks := by
  rcases h with ⟨hb, hw, hlm⟩ | ⟨hb, hw, hlm⟩
  · exact ⟨p, Or.inl ⟨by rw [hb], by rw [← hw, ← hlm]; exact hl⟩⟩
  · exact ⟨p, Or.inr ⟨by rw [hb], by rw [← hw, ← hlm]; exact hl⟩⟩

omit [XHost] in
theorem oe_list_count {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    ((ws.getD p 0#64).setWidth 32).toNat = ks.length := by
  have h2 : ConLecheX86.Prove.Env.u32At ws p 0 = ks.length := h.2.1
  unfold ConLecheX86.Prove.Env.u32At ConLecheX86.Prove.Store.fld at h2
  rw [BitVec.toNat_setWidth]; simpa using h2

/-- The area's length: its CRECs end inside the list, and the list does not wrap (so a word index that the
stepping tactic reads off an address is the index of the model's own `getD`). -/
theorem oe_area_len (L : EnvLink V) {st : Store} {fe : EnvV} {im : StoreImg2} (x : KImg V)
    {base : BitVec 64} {ws : List (BitVec 64)} {lim : Nat} (hok : V.envOK fe st im x.env)
    (h : OECrecArea (L.img x.env) base ws lim) : lim ≤ ws.length ∧ 8 * ws.length < 2 ^ 64 := by
  have hr := L.ok fe st im x.env hok
  rcases h with ⟨-, hw, hl⟩ | ⟨-, hw, hl⟩
  · subst hw; subst hl; exact ⟨hr.et_le, by have := hr.eb_geom.2; have := hr.eb_geom.1; omega⟩
  · subst hw; subst hl; exact ⟨hr.rt_le, by have := hr.rb_geom.2; omega⟩

end Crec

/-- `oe_xanyR2 hm`: the memory of a give-up, every part but the frame `R` dropped into `anyHeap`. -/
macro "oe_xanyR2 " h:ident : tactic =>
  `(tactic| (have hAny := ConLecheX86.Prove.F7.any_frame $h
             (repeat (replace hAny := ConLecheX86.Prove.F7.any_absorb hAny))
             exact hAny))

variable (T : ConLecheX86.F2.Prove.F11.TierI)

theorem oe_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

end ConLecheX86.F2.Prove.F11.G4T.OutsideInstEntryAux
