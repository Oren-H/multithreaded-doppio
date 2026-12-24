import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11

/-! ## The model -/

section Model

theorem st_bind_ok {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {v : β} (h : (m >>= f) s = .ok (v, s')) : ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok (v, s') := by
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp
    exact ⟨p.1, p.2, hp, h⟩

theorem st_bind_of {σ ε α β : Type} {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s1 : σ}
    {a : α} (h : m s = .ok (a, s1)) : (m >>= f) s = f a s1 := by
  simp only [bind, StateT.bind, Except.bind, h]

end Model

theorem node_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Node} (hn : st.node? h = some n) :
    st'.node? h = some n := by
  unfold Store.node? at hn ⊢
  cases e : st.nodes[h]? with
  | none => rw [e] at hn; cases hn
  | some ent => rw [e] at hn; rw [hx.nodes h ent e]; exact hn

theorem ParamLvlsAt.ext {st st' : Store} (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (h : ParamLvlsAt st lps lv) : ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => node_ext hx (hq q hq'), node_ext hx hv⟩

theorem AllLiveH.ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} (h : AllLiveH st hs) :
    AllLiveH st' hs := fun x hx' => (h x hx').ext hx

theorem TmLive.ext {st st' : Store} (hx : st.Ext st') {M : TargetMajor} (h : TmLive st M) : TmLive st' M :=
  ⟨ConLecheX86.Link.isSome_decodeLs_ext hx h.1, AllLiveH.ext hx h.2.1, AllLiveH.ext hx h.2.2.1,
    ConLecheX86.Link.isSome_decodeN_ext hx h.2.2.2⟩

theorem CxLive.ext {st st' : Store} (hx : st.Ext st') {c : Cx} (h : CxLive st c) : CxLive st' c :=
  ⟨fun f hf => (h.1 f hf).ext hx, fun e he => (h.2.1 e he).ext hx, fun f hf => (h.2.2.1 f hf).ext hx,
    ParamLvlsAt.ext hx h.2.2.2.1, fun M hM => TmLive.ext hx (h.2.2.2.2 M hM)⟩

/-! ## Read-only records may be held twice -/

theorem ro_words32RO (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih => exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ro_HsRO [XHost] (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ro_words32RO _ _)

theorem ro_NfsRO [XHost] (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ro_HsRO _ _))

theorem ro_nfsCellsRO [XHost] : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (ro_NfsRO a e).sepConj (ro_nfsCellsRO as es)

theorem ro_NfsTblRO [XHost] (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    (ro_nfsCellsRO _ _))

/-! ## Memory facts at the level of `⊨` (the logic is affine there) -/

theorem sat_dup {m : Mem 64} {P R : SepProp} (hP : ROPlain P) (h : m ⊨ P ∗ R) : m ⊨ P ∗ (P ∗ R) := by
  rw [← sepConj_assoc]; exact Satisfies.mono (sepConj_mono_left (Lend.dup hP)) h

theorem sat_pure_l {m : Mem 64} {φ : Prop} {R : SepProp} (h : m ⊨ ⌜φ⌝ ∗ R) : φ ∧ m ⊨ R := by
  obtain ⟨hh, h1, hk⟩ := h
  rw [pure_sepConj] at h1
  exact ⟨h1.1, hh, h1.2, hk⟩

theorem sat_ex_l {α : Sort _} {m : Mem 64} {P : α → SepProp} {R : SepProp} (h : m ⊨ (∃∗ x, P x) ∗ R) :
    ∃ x, m ⊨ P x ∗ R := by
  rw [sepExists_sepConj] at h
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := h
  exact ⟨x, hh, hx, hk⟩

/-- Drop the part `X` (named) of a memory fact. -/
theorem sat_drop {m : Mem 64} {P Q : SepProp} (X : SepProp) (h : m ⊨ P) (he : P ⊢ X ∗ Q) : m ⊨ Q :=
  Satisfies.drop_left (Satisfies.mono he h)

variable [XHost] in
/-- Add read facts `X a` (with pure facts `φ a`) in front of a memory assertion: what the steps read. -/
theorem wpS_intro_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} {φ : α → Prop}
    (hX : ∀ m, m ⊨ P → ∃ a, φ a ∧ m ⊨ X a ∗ P)
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (X a ∗ P))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨a, hφ, hm'⟩ := hX m hm
  exact h a hφ m hm'

variable [XHost] in
theorem wpS_pure_x {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} (he : P ⊢ ⌜φ⌝ ∗ F) (h : φ → wpS p Q E s (Satisfies F)) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hφ, hm'⟩ := sat_pure_l (Satisfies.mono he hm)
  exact h hφ m hm'

/-- `end_any` of F7's Whnf, here: a memory fact ends as any heap with the frame. -/
theorem sat_end_any {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- Replace the part `X` of a memory fact by a weaker `Y`. -/
theorem sat_repl {m : Mem 64} {P Q X Y : SepProp} (h : m ⊨ P) (he : P ⊢ X ∗ Q) (hx : X ⊢ Y) : m ⊨ Y ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (sepConj_mono_left hx)) h

/-! ## The NFS cells, opened -/

/-- The words of the NFS cells at `as` (read copies; the ds lists left out). -/
def nfsOpenRO [XHost] : List (BitVec 64) → List (List (BitVec 64)) → SepProp
  | a :: as, nw :: nws => (a ↦₆₄ᵣ* nw) ∗ nfsOpenRO as nws
  | _, _ => emp

/-- The cells' words stand for the entries, and each cell may be read. -/
def NfsW [XHost] (as : List (BitVec 64)) (es : List NestCtorNf) (nws : List (List (BitVec 64))) : Prop :=
  nws.length = es.length ∧ ∀ q (h1 : q < es.length) (h2 : q < nws.length) (h3 : q < as.length),
    NfsOK es[q] nws[q] ∧ RdOK as[q] 40

theorem nfs_open [XHost] {m : Mem 64} : ∀ (as : List (BitVec 64)) (es : List NestCtorNf) {R : SepProp},
    as.length = es.length → m ⊨ nfsCellsRO as es ∗ R → ∃ nws, NfsW as es nws ∧ m ⊨ nfsOpenRO as nws ∗ R
  | [], [], R, _, h => ⟨[], ⟨rfl, fun q h1 => absurd h1 (Nat.not_lt_zero _)⟩, h⟩
  | [], _ :: _, _, hl, _ => by cases hl
  | _ :: _, [], _, hl, _ => by cases hl
  | a :: as, e :: es, R, hl, h => by
    have hl' : as.length = es.length := by simpa using hl
    simp only [nfsCellsRO, NfsRO, sepConj_assoc] at h
    obtain ⟨nw, h⟩ := sat_ex_l h
    rw [sepConj_assoc, sepConj_assoc] at h
    obtain ⟨⟨hok, hrd⟩, h⟩ := sat_pure_l h
    have h' : m ⊨ nfsCellsRO as es ∗ ((a ↦₆₄ᵣ* nw) ∗ R) :=
      sat_drop (HsRO (nw.getD 2 0#64) e.ds) h (by xent)
    obtain ⟨nws, ⟨hlen, hq⟩, h2⟩ := nfs_open as es hl' h'
    refine ⟨nw :: nws, ⟨by simp [hlen], ?_⟩, ?_⟩
    · intro q h1 h2' h3
      cases q with
      | zero => exact ⟨hok, hrd⟩
      | succ q => exact hq q (by simpa using h1) (by simpa using h2') (by simpa using h3)
    · show m ⊨ ((a ↦₆₄ᵣ* nw) ∗ nfsOpenRO as nws) ∗ R
      exact Satisfies.mono (by xent) h2

/-! ## W_IB lists given back as bytes -/

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have := hpick_region_of_pts32 (Q := a ↦₃₂ v) (F := emp) (by rw [sepConj_emp]; exact entails_refl _)
  rwa [sepConj_emp] at this

theorem words32_region (a : BitVec 64) : ∀ (vs : List (BitVec 32)), 4 * vs.length ≤ 2 ^ 64 →
    (X86WP.Heap.pointsToWords32 a vs) ⊢ memRegion a (4 * vs.length)
  | [], _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | v :: vs, hl => by
    simp only [List.length_cons] at hl
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 _ (by lia)]
    exact sepConj_mono (pts32_region a v) (words32_region _ vs (by lia))

/-! ## Two u32 values in one word -/

theorem or_shl32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x ||| y <<< 32).toNat = x.toNat + y.toNat * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by lia : y.toNat * 2 ^ 32 < 2 ^ 64), Nat.or_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hx]
  lia

/-! ## The stack frame of four pushed words and 24 bytes -/

/-- The packed word of `r9` at the call of `ib_target_k53`: `d` in the high half, the leaf (`pk`'s high half)
in the low half. -/
theorem pack_lo_hi {d lf : Nat} {pk : BitVec 64} (hd : d < 2 ^ 32) (hpk : pk.toNat / 2 ^ 32 = lf)
    (hlf : lf < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 d) <<< 32 ||| pk >>> 32)).toNat = lf ∧
      ((BitVec.setWidth 64 (BitVec.ofNat 32 d) <<< 32 ||| pk >>> 32) >>> 32).toNat = d := by
  have hx : (pk >>> 32).toNat = lf := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact hpk
  have hy : (BitVec.setWidth 64 (BitVec.ofNat 32 d)).toNat = d := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by lia)]
  have e := or_shl32 (x := pk >>> 32) (y := BitVec.setWidth 64 (BitVec.ofNat 32 d)) (by lia) (by lia)
  rw [BitVec.or_comm, hx, hy] at e
  constructor
  · rw [BitVec.toNat_setWidth, e]; lia
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]; lia

/-- The room's bytes up to the top `rt1` after a list of `n` bytes at `grt` and its rounding. -/
theorem room_join {art grt rt1 : BitVec 64} {n r : Nat} (h1 : art.toNat ≤ grt.toNat)
    (h2 : rt1.toNat = grt.toNat + r) (hn : n ≤ r) :
    memRegion art (grt.toNat - art.toNat) ∗ (memRegion grt n ∗ memRegion (grt + BitVec.ofNat 64 n) (r - n)) =
      memRegion art (rt1.toNat - art.toNat) := by
  have := rt1.isLt
  rw [← memRegion_split _ _ _ (by lia), Nat.add_sub_cancel' hn, show r = rt1.toNat - grt.toNat by lia,
    junk_join h1 (by lia)]

theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-! ## `ib_class_nodes_agree` -/

section NodesAgree

open ConLecheX86.Prove.F11.G4T.ACallees
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

variable (T : TierI)

variable [XHost]

end NodesAgree

end ConLecheX86.Prove.F11.G4T.FieldsAgree
