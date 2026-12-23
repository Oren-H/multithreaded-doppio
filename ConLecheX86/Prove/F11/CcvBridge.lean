import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9.Arms (CcvI HOK NFlagOK ccvNeed CcvArgs)

namespace ConLecheX86.Prove.F11

/-! ## M4a's core view of the tier's context -/

/-- **M4a's `CoreI` of the tier's context**: the state `RState`, its store, the context's four core entry points and
level comparisons. At M4b's instance (`T.I = Arms.indCtx (knotCore mkB) Kc`) it is `knotCore mkB` field for field. -/
@[reducible] def TierI.core (T : TierI) : CoreI where
  CS := RState
  store := RState.store
  withStore := fun s st => { s with store := st }
  infer := T.I.infer
  ensureSort := T.I.ensureSort
  defeq := T.I.defeq
  whnf := T.I.whnf
  isEquivL := T.I.isEquivL
  leqL := T.I.leqL
  bumpGen := T.I.bumpGen

/-- The cells' own ghost of a `check_constant_val` call at F11 (fixed through the call): BLOCK, the W_IB room's base,
its top at the call, its limit. -/
structure CcvD where
  b : Blk
  rb : BitVec 64
  rt0 : BitVec 64
  rl : BitVec 64

variable (T : TierI)

/-- The layout ghost (moves with the call): the view, the image, the fuel word, the limit word, the room's top. -/
structure CcvG where
  fe : EnvV
  x : KImg T.V
  φ : Nat
  lim : BitVec 64
  rt : BitVec 64

/-- What a layout says of itself alone: the H area holds the view's well-known names, it has 4096 slots, and the
view's two name families leave room for a flag byte. -/
def CcvG.OK {T : TierI} (g : CcvG T) : Prop :=
  HOK g.fe.wk g.x.hs ∧ g.x.hs.length = 4096 ∧ ∀ n, ∃ w, NFlagOK g.fe.wk n w

/-- The layouts with `CcvG.OK`. -/
abbrev CcvGT := { g : CcvG T // g.OK }

/-- The state has an image of `cap` arena words (at some view). -/
def RepAt (cap : Nat) (s : RState) : Prop :=
  ∃ (fe : EnvV) (x : KImg T.V), KRep T.V fe x s ∧ x.img.ws.length = cap

section Cells

variable [XHost]

/-- The pure part of the cells. -/
def CcvQ (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) : Prop :=
  KRep T.V g.fe g.x s ∧ KAcc T.V S B g.x ∧ g.φ ≤ fuelTop ∧ IbRoomOK d.rb g.rt d.rl ∧ IbRoomAcc S g.rt d.rl ∧
    d.rt0.toNat ≤ g.rt.toNat

/-- The cells: the knot's, the room at its current top, BLOCK (read only), and the room's bytes made since the call. -/
def CcvCells (S B : BitVec 64) (d : CcvD) (g : CcvG T) : SepProp :=
  KCells T.V S B g.x ∗ KnotWords S g.lim g.φ false ∗ IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗
    memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)

/-- **The tier's `W`** at F11. -/
def CcvW (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) : SepProp :=
  ⌜CcvQ T S B d s g⌝ ∗ CcvCells T S B d g

end Cells

/-- **The facts the F11 form does not carry** (each a fact of the tier's view, the cold checks and the walk `hlb`;
see the module doc for which hold at the concrete view). -/
structure CcvFacts (K : ColdI T.core) (hlb : Store → Handle → Bool) : Prop where
  /-- the context's constant check is M4a's at its core view (`rfl` at M4b's instance) -/
  ccv : ∀ fe cv aO aR aS, T.I.checkConstantVal fe cv aO aR aS = checkConstantValAt T.core K fe cv aO aR aS
  /-- the H area's meaning gives the well-known name slots (4096 u32 slots) -/
  hok : ∀ fe st hs, T.V.hOK fe st hs → hs.length = 4096 ∧ HOK fe.wk hs
  /-- the view's Nat-op names and div/mod names are apart (a flag byte exists for every handle) -/
  wkflag : ∀ fe st hs, T.V.hOK fe st hs → ∀ n, ∃ w, NFlagOK fe.wk n w
  /-- the header word of a live node says what the cold checks say -/
  hdr : ∀ fe x s h, KRep T.V fe x s → LiveN s.store h →
    h < 2 ^ 32 ∧ h < x.img.ws.length ∧ ConLecheX86.Prove.F9.Arms.HdrOK K hlb s.store h (x.img.ws.getD h 0#64)
  /-- word 2 of a live NAME node holds the name flag byte the view's names give -/
  nflag : ∀ fe x s n, KRep T.V fe x s → (∃ v, s.store.node? n = some (.n v)) →
    n + 3 ≤ x.img.ws.length ∧ NFlagOK fe.wk n (x.img.ws.getD (n + 2) 0#64)

/-! ## Small lemmas -/

/-- A handle that decodes as a name is a NAME node. -/
theorem nameNode_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  have hi := ConLecheX86.Link.decodeN_inv hn
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
  | str p x =>
    obtain ⟨_, _, hv, _⟩ := hi
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k =>
    obtain ⟨_, hv, _⟩ := hi
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- A list of handles that each decode as names decodes as a name list (`Store.decNs`): the last conjunct of
`CcvI.ccvW`'s registers, from `ccvSig`'s own `∀ n ∈ lps, decodeN` fact. -/
theorem ccv_decNs_isSome {st : Store} :
    ∀ (hs : List Handle), (∀ n ∈ hs, (st.decodeN n).isSome) → (st.decNs hs).isSome
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl h (List.mem_cons_self ..))
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp
      (ccv_decNs_isSome hs (fun n hn => hl n (List.mem_cons_of_mem _ hn)))
    unfold Store.decNs at hns ⊢
    rw [List.mapM_cons, hn, hns]; rfl

theorem liveN_of_liveE {st : Store} {h : Handle} (hl : LiveE st h) : LiveN st h := by
  unfold LiveE Store.viewE? at hl
  unfold LiveN
  cases hn : st.nodes[h]? with
  | none => simp [Store.node?, hn] at hl
  | some e => rfl

theorem sat_pure {Q : Prop} {X R : SepProp} {m : Mem 64} (h : m ⊨ (⌜Q⌝ ∗ X) ∗ R) : Q := by
  obtain ⟨hh, hp, _⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact hp.1

theorem ent_pure_drop {Q : Prop} {X R : SepProp} : (⌜Q⌝ ∗ X) ∗ R ⊢ X ∗ R :=
  sepConj_mono_left (pure_elim fun _ => entails_refl _)

/-- The cells of `W` (its pure part dropped). -/
theorem ccvW_cells [XHost] (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) :
    CcvW T S B d s g ⊢ CcvCells T S B d g :=
  pure_elim fun _ => entails_refl _

/-- The H area out of the cells. -/
theorem ccvCells_h (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.x.hs) ∗
      (StoreCells B S g.x.img ∗ T.V.T.cells S g.x.tv ∗
      T.V.envCells S B g.x.env ∗ T.V.keptCells S B g.x.kept ∗ KnotWords S g.lim g.φ false ∗
      IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗ memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells KCells
  xent

/-- The arena out of the cells. -/
theorem ccvCells_arena (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (B ↦₆₄* g.x.img.ws) ∗ ((((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.x.img.top) ∗
      ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.x.img.limit) ∗
      HotCells S 128#64 136#64 144#64 152#64 160#64 g.x.img.tapp ∗
      HotCells S 192#64 200#64 208#64 216#64 224#64 g.x.img.tlam ∗
      HotCells S 256#64 264#64 272#64 280#64 288#64 g.x.img.tpi) ∗ T.V.T.cells S g.x.tv ∗
      T.V.envCells S B g.x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.x.hs) ∗
      T.V.keptCells S B g.x.kept ∗
      KnotWords S g.lim g.φ false ∗ IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗
      memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells KCells StoreCells
  xent

/-- BLOCK out of the cells. -/
theorem ccvCells_blk (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (d.b.bb ↦₆₄ᵣ* d.b.bw) ∗ (KCells T.V S B g.x ∗ KnotWords S g.lim g.φ false ∗
      IbRoom S d.rb g.rt d.rl ∗ memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells Blk.cells
  xent

/-- The low u32 of a word, as `u32At` reads it. -/
theorem lo32_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 = n) :
    (x >>> (8 * 0)).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
  have : n < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem off_hdr {h c : Nat} (hh : h < c) : 8 * h + 8 ≤ 8 * c := by omega
theorem off_nflag {n c : Nat} (hn : n + 3 ≤ c) : 8 * n + 16 + 8 ≤ 8 * c := by omega
theorem lt_nflag {n c : Nat} (hn : n + 3 ≤ c) : n + 2 < c := by omega
theorem addr_nflag (n : Nat) : 8 * (n + 2) = 8 * n + 16 := by omega

/-- A list of BLOCK: its count word is a word of BLOCK below `top`. -/
theorem lps_word {b : Blk} {L : BitVec 64} {lps : List Handle} (hL : b.LpsL L lps) (ht : b.top ≤ b.bw.length) :
    ∃ l, L = b.bb + BitVec.ofNat 64 (8 * l) ∧ l < b.bw.length ∧
      (b.bw.getD l 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 = lps.length := by
  obtain ⟨l, hLe, hat⟩ := hL
  obtain ⟨h1, h2, _⟩ := hat
  refine ⟨l, hLe, ?_, ?_⟩
  · unfold ConLecheX86.Prove.F1.Decl.lpsWords at h1; omega
  · unfold ConLecheX86.Prove.F1.Decl.u32At at h2; simpa using h2

/-- The `check_constant_val` lps lists at F11: BLOCK's, with BLOCK's words covering its `top`. -/
def CcvLps (d : CcvD) (L : BitVec 64) (lps : List Handle) : Prop := d.b.LpsL L lps ∧ d.b.top ≤ d.b.bw.length

/-! ## The instance -/

section Inst

variable [XHost]

def TierI.toCcv (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFacts T K hlb) (cap : Nat) : CcvI where
  C := T.core
  K := K
  G := CcvGT T
  D := CcvD
  W S B d σ g := CcvW T S B d σ.core g.1
  Acc S B d := RdOK B (8 * cap) ∧ RdOK (S + 8192#64) (4 * 4096) ∧ d.b.acc
  LoOK g lo := lo.toNat + cStackSlack ≤ g.1.lim.toNat
  LiveH σ h := LiveN σ.core.store h ∧ RepAt T cap σ.core
  Grows σ g σ' g' := σ.core.store.Ext σ'.core.store ∧ IGeom T g.1.x g'.1.x ∧ g'.1.φ ≤ g.1.φ ∧ g'.1.fe = g.1.fe ∧
    g'.1.lim = g.1.lim ∧ (RepAt T cap σ.core → RepAt T cap σ'.core)
  grows_refl σ g := ⟨Store.Ext.refl _, IGeom.refl T _, Nat.le_refl _, rfl, rfl, id⟩
  grows_trans h1 h2 := ⟨h1.1.trans h2.1, IGeom.trans T h1.2.1 h2.2.1, Nat.le_trans h2.2.2.1 h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, fun r => h2.2.2.2.2.2 (h1.2.2.2.2.2 r)⟩
  live_grows hg hl := ⟨hl.1.ext hg.1, hg.2.2.2.2.2 hl.2⟩
  dec_grows hg hd := ConLecheX86.Link.isSome_decodeE_ext hg.1 hd
  lo_grows _ _ _ _ _ hg hlo := by
    show _ ≤ _
    rw [hg.2.2.2.2.1]; exact hlo
  live_lt hl := by
    obtain ⟨fe, x, hr, _⟩ := hl.2
    exact (hf.hdr fe x _ _ hr hl.1).1
  fv _ g := g.1.fe
  fv_core _ _ _ _ hg := hg.2.2.2.1
  hlb := hlb
  harea S B d σ g _ := by
    refine ⟨g.1.x.hs, g.2.1, fun h => by rw [g.2.2.1]; exact h.2.1, fun P R j ea hP hj hjb hea => ?_⟩
    have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
      (ccvCells_h T S B d g.1)))
    rw [sepConj_assoc] at h1
    have := ConLecheX86.Prove.Store.MemRd.of_words32_in (ea := ea) (off := 4 * j) h1 (by subst hea; bv_omega)
      (by omega) (by omega)
    rwa [show 4 * j / 4 = j by omega] at this
  hdr S B d σ g h hle _ := by
    classical
    have hl := hle.1
    obtain ⟨fe0, x0, hr0, hl0⟩ := hl.2
    have hb := hf.hdr fe0 x0 _ _ hr0 hl.1
    have hrd : RdOK B (8 * cap) → RdOK (B + BitVec.ofNat 64 (8 * h)) 8 := fun ha =>
      ha.sub _ _ (off_hdr (hl0 ▸ hb.2.1))
    by_cases hq : KRep T.V g.1.fe g.1.x σ.core
    · have hb' := hf.hdr _ _ _ _ hq hl.1
      refine ⟨g.1.x.img.ws.getD h 0#64, hb'.2.2, fun ha => hrd ha.1, fun P R hP => ?_⟩
      have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
        (ccvCells_arena T S B d g.1)))
      rw [sepConj_assoc, WordList.words_cell B _ h hb'.2.1, sepConj_assoc] at h1
      exact MemRd.of_pts64 h1
    · refine ⟨x0.img.ws.getD h 0#64, hb.2.2, fun ha => hrd ha.1, fun P R hP m hm => ?_⟩
      exact absurd (sat_pure (Satisfies.mono hP hm)).1 hq
  nflag S B d σ g n hln _ := by
    classical
    have hl := hln.1
    obtain ⟨fe0, x0, hr0, hl0⟩ := hl.2
    have hb := hf.nflag fe0 x0 _ _ hr0 hln.2
    have hrd : RdOK B (8 * cap) → RdOK (B + BitVec.ofNat 64 (8 * n + 16)) 8 := fun ha =>
      ha.sub _ _ (off_nflag (hl0 ▸ hb.1))
    by_cases hq : KRep T.V g.1.fe g.1.x σ.core
    · have hb' := hf.nflag _ _ _ _ hq hln.2
      refine ⟨g.1.x.img.ws.getD (n + 2) 0#64, hb'.2, fun ha => hrd ha.1, fun P R hP => ?_⟩
      have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
        (ccvCells_arena T S B d g.1)))
      rw [sepConj_assoc] at h1
      have := MemRd.of_words64_word (w := .W8) (o := 4) (j := n + 2) h1 (by decide) (lt_nflag hb'.1)
      rw [addr_nflag] at this
      exact this
    · obtain ⟨w, hw⟩ := g.2.2.2 n
      refine ⟨w, hw, fun ha => hrd ha.1, fun P R hP m hm => ?_⟩
      exact absurd (sat_pure (Satisfies.mono hP hm)).1 hq
  LpsL _ _ d L lps := CcvLps d L lps
  lps_cnt S B d σ g L lps P R hL hP := by
    obtain ⟨l, hLe, hl, hc⟩ := lps_word hL.1 hL.2
    have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
      (ccvCells_blk T S B d g.1)))
    rw [sepConj_assoc] at h1
    have := MemRd.of_words64RO_word (w := .W32) (o := 0) (j := l) h1 (by decide) hl
    rw [lo32_ofNat hc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hLe] at this
    exact this
  lps_rd S B d L lps hL ha := by
    obtain ⟨l, hLe, hl, _⟩ := lps_word hL.1 hL.2
    rw [hLe]
    exact ha.2.2.sub _ _ (by omega)
  lps_len S B d L lps hL := by
    obtain ⟨l, _, _, hc⟩ := lps_word hL.1 hL.2
    rw [← hc]; exact Nat.mod_lt _ (by decide)

end Inst

/-! ## The bridge of `check_constant_val`'s contract -/

/-- A core call inside the arms' monad that answered. -/
theorem liftC_ok {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {v : α}
    (h : liftC C m σ = .ok (v, σ')) : m σ.core = .ok (v, σ'.core) := by
  unfold liftC at h
  cases hm : m σ.core with
  | error e => rw [hm] at h; cases h
  | ok p =>
    obtain ⟨a, c'⟩ := p
    rw [hm] at h
    cases h
    rfl

section Bridge

variable [XHost]

end Bridge

end ConLecheX86.Prove.F11
