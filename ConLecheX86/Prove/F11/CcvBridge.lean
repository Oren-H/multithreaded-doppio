import ConLecheX86.Prove.F9.CcvTier
import ConLecheX86.Prove.F11.G4Callees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9.Arms (CcvI HOK NFlagOK)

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

section Cells

variable [XHost]

end Cells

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

/-- The low u32 of a word, as `u32At` reads it. -/
theorem lo32_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 = n) :
    (x >>> (8 * 0)).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h
  have : n < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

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
