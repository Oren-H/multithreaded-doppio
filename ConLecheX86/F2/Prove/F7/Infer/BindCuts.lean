import ConLecheX86.F2.Prove.F7.Infer.BindModel
import ConLecheX86.F2.Prove.F7.Infer.WantSig
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.CtxK

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body

/-! ## Memory helpers -/

theorem bwpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A frame step of the `wpS` memory: the atoms `A` (found by `xent`, rest `F`) become `B`. -/
theorem bwpS_frame [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A B F : SepProp} (hAB : A ⊢ B) (he : P ⊢ A ∗ F)
    (h : wpS p Q E s (SepProp.Satisfies (B ∗ F))) : wpS p Q E s (SepProp.Satisfies P) :=
  bwpS_ent (SepProp.entails_trans he (sepConj_mono_left hAB)) h

/-- An 8-byte cell and the region after it are one region. -/
theorem cell_region (a a' v : BitVec 64) (j : Nat) (ha : a' = a + 8#64) (hj : 8 + j ≤ 2 ^ 64) :
    (a ↦₆₄ v) ∗ memRegion a' j ⊢ memRegion a (8 + j) := by
  rw [memRegion_split a 8 j hj, ha]
  exact sepConj_mono_left (pointsTo64_memRegion a v)

/-- The region below `r` gives up its top `c` bytes. -/
theorem region_take {lo r : BitVec 64} {c : Nat} (hn : lo.toNat + c ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢
      memRegion lo ((r - BitVec.ofNat 64 c).toNat - lo.toNat) ∗ memRegion (r - BitVec.ofNat 64 c) c := by
  have hr := r.isLt
  have e : (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below hn, e, sepConj_comm]
  exact SepProp.entails_refl _

/-- Every 4-byte list is the little-endian bytes of one 32-bit word. -/
theorem bytesW_W32_surj (bs : List (BitVec 8)) (hl : bs.length = 4) :
    ∃ v : BitVec 32, bytesW .W32 v = bs := by
  refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
  have hb := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hl])
  simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb]
  simp [List.map_map, Function.comp_def]

theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- A cell of the head region, with an existential value (64 bits). -/
theorem peel64 {m : DataMem} {a a' : BitVec 64} {n : Nat} {F : SepProp} (h : m ⊨ memRegion a n ∗ F)
    (hn : 8 ≤ n) (hn' : n ≤ 2 ^ 64) (ha : a' = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion a' (n - 8) ∗ ((a ↦₆₄ v) ∗ F) := by
  rw [show n = 8 + (n - 8) by omega, memRegion_split a 8 (n - 8) (by omega), memRegion_eight,
    sepConj_assoc, sepExists_sepConj_left] at h
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := h
  refine ⟨v, ?_⟩
  rw [ha, sepConj_left_comm]
  exact ⟨hh, hv, hk⟩

/-- A cell of the head region, with an existential value (32 bits). -/
theorem peel32 {m : DataMem} {a a' : BitVec 64} {n : Nat} {F : SepProp} (h : m ⊨ memRegion a n ∗ F)
    (hn : 4 ≤ n) (hn' : n ≤ 2 ^ 64) (ha : a' = a + 4#64) :
    ∃ v : BitVec 32, m ⊨ memRegion a' (n - 4) ∗ ((a ↦₃₂ v) ∗ F) := by
  rw [show n = 4 + (n - 4) by omega, memRegion_split a 4 (n - 4) (by omega), memRegion_four,
    sepConj_assoc, sepExists_sepConj_left] at h
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := h
  refine ⟨v, ?_⟩
  rw [ha, sepConj_left_comm]
  exact ⟨hh, hv, hk⟩

/-- The head `i` bytes of the head region, kept as a region. -/
theorem peelR {m : DataMem} {a a' : BitVec 64} {n i : Nat} {F : SepProp} (h : m ⊨ memRegion a n ∗ F)
    (hn : i ≤ n) (hn' : n ≤ 2 ^ 64) (ha : a' = a + BitVec.ofNat 64 i) :
    m ⊨ memRegion a' (n - i) ∗ (memRegion a i ∗ F) := by
  rw [show n = i + (n - i) by omega, memRegion_split a i (n - i) (by omega), sepConj_assoc] at h
  rw [ha, sepConj_left_comm]
  exact h

/-- `k` words of 32 bits of the head region, with an existential list. -/
theorem peelW : ∀ (k : Nat) {m : DataMem} {a a' : BitVec 64} {n : Nat} {F : SepProp},
    m ⊨ memRegion a n ∗ F → 4 * k ≤ n → n ≤ 2 ^ 64 → a' = a + BitVec.ofNat 64 (4 * k) →
    ∃ ws : List (BitVec 32), ws.length = k ∧ m ⊨ memRegion a' (n - 4 * k) ∗ (X86WP.Heap.pointsToWords32 a ws ∗ F)
  | 0, m, a, a', n, F, h, _, _, ha => by
    refine ⟨[], rfl, ?_⟩
    rw [ha, show 4 * 0 = 0 from rfl, BitVec.add_zero, Nat.sub_zero, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
    exact h
  | k + 1, m, a, a', n, F, h, hk, hn, ha => by
    obtain ⟨v, hv⟩ := peel32 h (by omega) hn rfl
    obtain ⟨ws, hl, hw⟩ := peelW k hv (by omega) (by omega) (a' := a') (by
      rw [ha, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    refine ⟨v :: ws, by simp [hl], ?_⟩
    rw [show n - 4 * (k + 1) = n - 4 - 4 * k by omega, X86WP.Heap.pointsToWords32_cons,
      sepConj_assoc (a ↦₃₂ v), sepConj_left_comm (a ↦₃₂ v)]
    exact hw

/-- The buffer the text takes at `infer_body__bcounted` (`r` its lowest byte, `r + 48` = `rbp`): the six cells,
`fvs[0]` and the rest of `fvs`, `stk[0]` and the rest of `stk`, the padding. -/
def Buf (r : BitVec 64) (nm c : Nat) (v0 v1 v2 v3 v4 : BitVec 64) (f0 s0 : BitVec 32) (gf gs : List (BitVec 32)) :
    SepProp :=
  (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ∗
    memRegion (r + 40#64) 8 ∗ ((r + 48#64) ↦₃₂ f0) ∗
    X86WP.Heap.pointsToWords32 (r + 48#64 + BitVec.ofNat 64 (4 * 1)) gf ∗
    ((r + 48#64 + BitVec.ofNat 64 (4 * nm)) ↦₃₂ s0) ∗
    X86WP.Heap.pointsToWords32 (r + 48#64 + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * 1)) gs ∗
    memRegion (r + 48#64 + BitVec.ofNat 64 (8 * nm)) (c - 48 - 8 * nm)

theorem buf_sat {m : DataMem} {r : BitVec 64} {nm c : Nat} {F : SepProp} (hn : 1 ≤ nm) (hc : 48 + 8 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (h : m ⊨ memRegion r c ∗ F) :
    ∃ (v0 v1 v2 v3 v4 : BitVec 64) (f0 s0 : BitVec 32) (gf gs : List (BitVec 32)),
      gf.length = nm - 1 ∧ gs.length = nm - 1 ∧ m ⊨ Buf r nm c v0 v1 v2 v3 v4 f0 s0 gf gs ∗ F := by
  have a8 : ∀ k : Nat, r + BitVec.ofNat 64 k + 8#64 = r + BitVec.ofNat 64 (k + 8) := by
    intro k; rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add]
  obtain ⟨v0, h⟩ := peel64 h (by omega) hr (a' := r + 8#64) rfl
  obtain ⟨v1, h⟩ := peel64 h (by omega) (by omega) (a' := r + 16#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v2, h⟩ := peel64 h (by omega) (by omega) (a' := r + 24#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v3, h⟩ := peel64 h (by omega) (by omega) (a' := r + 32#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨v4, h⟩ := peel64 h (by omega) (by omega) (a' := r + 40#64) (by rw [BitVec.add_assoc]; rfl)
  have h := peelR (i := 8) h (by omega) (by omega) (a' := r + 48#64) (by rw [BitVec.add_assoc]; rfl)
  obtain ⟨f0, h⟩ := peel32 h (by omega) (by omega) (a' := r + 48#64 + BitVec.ofNat 64 (4 * 1)) rfl
  obtain ⟨gf, hgf, h⟩ := peelW (nm - 1) h (by omega) (by omega) (a' := r + 48#64 + BitVec.ofNat 64 (4 * nm)) (by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨s0, h⟩ := peel32 h (by omega) (by omega)
    (a' := r + 48#64 + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * 1)) rfl
  obtain ⟨gs, hgs, h⟩ := peelW (nm - 1) h (by omega) (by omega) (a' := r + 48#64 + BitVec.ofNat 64 (8 * nm)) (by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨v0, v1, v2, v3, v4, f0, s0, gf, gs, hgf, hgs, ?_⟩
  rw [show c - 8 - 8 - 8 - 8 - 8 - 8 - 4 - 4 * (nm - 1) - 4 - 4 * (nm - 1) = c - 48 - 8 * nm by omega] at h
  simp only [Buf]
  xsep h

theorem bwpS_buf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {r : BitVec 64} {nm c : Nat} (hn : 1 ≤ nm) (hc : 48 + 8 * nm ≤ c)
    (hr : c ≤ 2 ^ 64) (he : P ⊢ memRegion r c ∗ F)
    (h : ∀ (v0 v1 v2 v3 v4 : BitVec 64) (f0 s0 : BitVec 32) (gf gs : List (BitVec 32)),
      gf.length = nm - 1 → gs.length = nm - 1 →
        wpS p Q E s (SepProp.Satisfies (Buf r nm c v0 v1 v2 v3 v4 f0 s0 gf gs ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨v0, v1, v2, v3, v4, f0, s0, gf, gs, hgf, hgs, hm'⟩ := buf_sat hn hc hr (SepProp.Satisfies.mono he hm)
  exact h v0 v1 v2 v3 v4 f0 s0 gf gs hgf hgs m hm'

theorem words32_single (a : BitVec 64) (v : BitVec 32) : X86WP.Heap.pointsToWords32 a [v] = (a ↦₃₂ v) := by
  rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]

theorem setWidth_ofNat32 {x : Nat} (_hx : x < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The store's and the view's cells besides the arena. -/
def BRest [XHost] (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      V.keptCells S B x.kept

theorem bKCells_eq [XHost] (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = X86WP.Heap.pointsToWords32 B x.img.us ∗ BRest V S B x := by
  simp only [KCells, StoreCells2, BRest, sepConj_assoc]

/-- A live expression node is not handle 0 and lies below `2^32`. -/
theorem blive_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨h2, hs⟩ := ConLecheX86.F2.Roots.ViewE.viewE_span2 hok.wf2 hok.arena hv
  have h2 : 2 ≤ (h : Nat) := h2
  have hs : (h : Nat) + (Node.e e).units ≤ img.us.length := hs
  have h3 : 3 ≤ (Node.e e).units := by
    simp only [Node.units]; split <;> (try cases e) <;> simp_all [Node.words, Node.small] <;> (try split) <;> omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem fvar_ty_unit {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) :
    (img.us.getD (h + 3) 0#32).toNat = ty ∧ h + 4 ≤ img.us.length ∧ ty < 2 ^ 32 := by
  have hf : u64At img.us (h + 2) = pack i ty := ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv
  obtain ⟨-, hs⟩ := ConLecheX86.F2.Roots.ViewE.viewE_span2 hok.wf2 hok.arena hv
  have hs : (h : Nat) + (Node.e (.fvar i ty)).units ≤ img.us.length := hs
  have hwf : st.WF := hok.wf2.toWF
  have hi : i < 2 ^ 32 := by
    obtain ⟨ent, he, hn⟩ := ConLecheX86.F2.Roots.ViewE.entry_of_viewE hv
    have := hok.wf2.fits h ent he
    rw [hn] at this
    simpa [Node.fits] using this
  have hty : ty < 2 ^ 32 := by
    have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
    rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
    simp only [Option.isSome_map] at hd
    rw [Store.decodeE.eq_def] at hd
    have hl : LiveE st ty := by
      show (st.viewE? ty).isSome = true
      cases hvx : st.viewE? ty with
      | none => rw [hvx] at hd; simp at hd
      | some _ => rfl
    exact hl.lt32 hwf
  have hu : (Node.e (.fvar i ty)).units = 6 := by simp [Node.units, Node.small, Node.words]
  refine ⟨?_, by omega, hty⟩
  have h1 := ConLecheX86.Prove.Store.WordsU.u64At_hi img.us (h + 2)
  rw [hf] at h1
  rw [← h1, BitVec.extractLsb'_toNat]
  simp only [pack, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- What the text keeps in `fvs`: fvar nodes (`infer_body__lslow` reads unit `fv + 3`, their type). -/
def FvOK (st : Store) (fvs : List Handle) : Prop := ∀ v ∈ fvs, ∃ i ty, st.viewE? v = some (.fvar i ty)

theorem FvOK.ext {st st' : Store} (hx : st.Ext st') {fvs : List Handle} (h : FvOK st fvs) : FvOK st' fvs := by
  intro v hv
  obtain ⟨i, ty, he⟩ := h v hv
  exact ⟨i, ty, hx.viewE? he⟩

/-- The text's `fvs`: variables' nodes, one nest opened from the depth `d` on. -/
structure FvN (σ : RState) (d : Nat) (fvs : List Handle) : Prop where
  ok : FvOK σ.store fvs
  nest : NestAt σ d fvs

theorem FvN.keep {σ σ' : RState} {d e : Nat} {fvs : List Handle} (h : FvN σ d fvs) (hk : ConLecheX86.Prove.F11.Strict.Kept e σ σ') (he : d + fvs.length ≤ e)
    (hx : σ.store.Ext σ'.store) : FvN σ' d fvs := ⟨h.ok.ext hx, h.nest.keep hk he fun _ _ hv => hx.viewE? hv⟩

/-- A step on the store alone. -/
theorem FvN.step {σ σ' : RState} {d : Nat} {fvs : List Handle} {p : Store → Prop} (h : FvN σ d fvs) (hs : σ.strict = false)
    (hr : ∃ st, p st ∧ σ' = { σ with store := st }) (hx : σ.store.Ext σ'.store) : FvN σ' d fvs := by
  obtain ⟨st, -, rfl⟩ := hr
  exact h.keep (kept_store hs _ _) (Nat.le_refl _) hx

/-- The instantiation is a step on the store alone. -/
theorem instRev_store {e r : Handle} {vs : Array Handle} {d : Nat} {σ σ' : RState} (h : instListRevHF2 e vs d σ = .ok (r, σ')) :
    ∃ st, True ∧ σ' = { σ with store := st } := by
  unfold instListRevHF2 Red.instRevF2 at h
  obtain ⟨st, -, e⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  exact ⟨st, trivial, e⟩

theorem bend_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem ix4_0 {r : BitVec 64} {i : Nat} (h : r.toNat = i) (hi : i < 2 ^ 32) :
    (r * 4#64).toNat / 4 = i := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  omega

theorem LiveL_lt32 {st : Store} {h : Handle} (hwf : st.WF2) (hl : LiveL st h) : h < 2 ^ 32 := by
  have hl' : (match st.node? h with | some (.l v) => some v | _ => none : Option NodeL).isSome = true := hl
  split at hl'
  · exact (handle_bounds hwf.toWF ‹_›).2
  · simp at hl'

/-- The tag byte 3 read at a live handle: a sort node. -/
theorem sort_of_tag {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} (hl : LiveE st h)
    {r : BitVec 64} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD (BitVec.toNat (r * 4#64) / 4) 0#32)) = 3#32) :
    ∃ u, st.viewE? h = some (.sort u) := by
  rw [ix4_0 hr hh] at ht
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have htw : (ws.getD h 0#32).toNat % 256 = tagOf (.e e) := tag_word har hv
  have h3 : (ws.getD h 0#32).toNat % 256 = 3 := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  rw [h3] at htw
  cases e <;> simp only [tagOf] at htw <;> first | exact ⟨_, hv⟩ | exact absurd htw (by decide)

theorem accB [XHost] {V : KView} {r : BitVec 64} {x x' : KImg V} (h : RdOK r (4 * x.img.us.length))
    (hg : KGeom V x x') : RdOK r (4 * x'.img.us.length) := by
  rw [hg.1.1]; exact h

theorem LiveL_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveL st h) : LiveL st' h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  show (st'.viewL? h).isSome = true
  rw [hx.viewL? hv]; rfl

/-- What the text keeps in `stk`: a level (the ∀ arm) or an expression (the λ arm). -/
def SOK (pi : Bool) (st : Store) (h : Handle) : Prop := if pi then LiveL st h else LiveE st h

theorem SOK.ext {pi : Bool} {st st' : Store} (hx : st.Ext st') {h : Handle} (hs : SOK pi st h) : SOK pi st' h := by
  cases pi
  · simp only [SOK, Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact hs.ext hx
  · simp only [SOK, ↓reduceIte] at hs ⊢; exact LiveL_ext hx hs

theorem SOK.extC {pi : Bool} {st st' : Store} (hx : ExtC st st') {h : Handle} (hs : SOK pi st h) : SOK pi st' h := by
  cases pi
  · simp only [SOK, Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact LiveE.extC hs hx
  · simp only [SOK, ↓reduceIte] at hs ⊢
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    show (st'.viewL? h).isSome = true
    rw [hx.viewL? hv]; rfl

theorem SOK.lt32 {pi : Bool} {st : Store} (hwf : st.WF2) {h : Handle} (hs : SOK pi st h) : h < 2 ^ 32 := by
  cases pi
  · simp only [SOK, Bool.false_eq_true, ↓reduceIte] at hs; exact hs.lt32 hwf.toWF
  · simp only [SOK, ↓reduceIte] at hs; exact LiveL_lt32 hwf hs

/-- The `ws.getD` reading of a 64-bit value that is a small number. -/
theorem ofNat_of_toNat {w : BitVec 64} {v : Nat} (h : w.toNat = v) : w = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt]

theorem armTag_lt (pi : Bool) : armTag pi < 256 := by cases pi <;> decide

/-- `(8 nm + 63) & -16`: the size of the buffer the text takes (`fvs` and `stk`, 48 bytes of cells). -/
def cOf (nm : Nat) : Nat := (8 * nm + 63) / 16 * 16

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

/-! ## The cut table -/

inductive Cut (V : KView) where
  | entry
  /-- `infer_body__bcount`: the opening's sort `u` and fvar `fv0`, the state, the word at `0(%rsp)`, the count
  `cnt`, the node `tc` -/
  | count (u fv0 : Handle) (σc : RState) (xc : KImg V) (φc : Nat) (w0 : BitVec 64) (cnt tc : Nat)
  /-- `infer_body__bfar`: as `count`, behind more than 64 binders -/
  | far (u fv0 : Handle) (σc : RState) (xc : KImg V) (φc : Nat) (w0 : BitVec 64) (cnt tc : Nat)
  /-- `infer_body__bcounted`: as `count`, at the count `nm` where the text stops -/
  | counted (u fv0 : Handle) (σc : RState) (xc : KImg V) (φc : Nat) (w0 : BitVec 64) (nm tc : Nat)
  | loop (σc : RState) (xc : KImg V) (φc : Nat) (nm p tp : Nat) (fvs ss : List Handle)
      (gf gs : List (BitVec 32)) (w24 w16 : BitVec 64)
  /-- `infer_body__bleaf`: the telescope stopped at `tp` after `nm` binders -/
  | leaf (σc : RState) (xc : KImg V) (φc nm tp : Nat) (fvs ss : List Handle) (w24 w16 : BitVec 64)
  /-- `infer_body__lout` (λ): `J` entries of `stk` left, the current result `cur`; `fvs` the fvars -/
  | lout (σc : RState) (xc : KImg V) (φc nm J cur : Nat) (fvs ss : List Handle)
      (w24 w16 : BitVec 64)
  /-- `infer_body__pout` (∀): as `lout` -/
  | pout (σc : RState) (xc : KImg V) (φc nm J cur : Nat) (fvs ss : List Handle)
      (w24 w16 : BitVec 64)
  /-- `infer_body__lclose` (λ): the body's type `bt` is to be closed over the `nm` binders -/
  | lclose (σc : RState) (xc : KImg V) (φc nm bt : Nat) (fvs ss : List Handle) (w24 w16 : BitVec 64)
  /-- `infer_body__lwl` (λ with a wanted type): `j` of its arrows walked, the node `p` next, which names at most those `j` variables -/
  | want (σc : RState) (xc : KImg V) (φc nm bt p j : Nat) (fvs ss : List Handle) (w24 w16 : BitVec 64)
  /-- `infer_body__lwbuild` (λ with a wanted type): the arrow's body `p` is to be built and compared with `bt` -/
  | wbuild (σc : RState) (xc : KImg V) (φc nm bt p : Nat) (fvs ss : List Handle)
  /-- `infer_body__bdone`: the answer `v`, its flag `fl` -/
  | done (σc : RState) (xc : KImg V) (φc nm v : Nat) (fl : Bool) (fw sw : List (BitVec 32)) (w24 w16 : BitVec 64)

/-- The saved part of the frame. -/
def SFrame (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec)

omit [XHost] in
/-- The arm's 56 bytes of locals with the saved registers are the frame. -/
theorem bframe_of_locals {ra : Int64} {t : MachineData} {b w0 x z w : BitVec 64}
    (hb : b = t.regs.rsp.toBitVec - 88#64) :
    (SFrame ra t ∗ (b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ x) ∗ ((b + 16#64) ↦₆₄ z) ∗ ((b + 24#64) ↦₆₄ w) ∗
      memRegion (b + 32#64) 24) ⊢
      BFrame ra t := by
  have h0 := cell_region (b + 24#64) (b + 32#64) w 24 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have h1 := cell_region (b + 16#64) (b + 24#64) z 32 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have h2 := cell_region (b + 8#64) (b + 16#64) x (8 + 32) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have h3 := cell_region b (b + 8#64) w0 (8 + (8 + 32)) rfl (by decide)
  simp only [SFrame, BFrame, sepConj_assoc]
  rw [← hb]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right ?_))))
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right h0))) ?_
  exact SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right h1))
    (SepProp.entails_trans (sepConj_mono_right h2) h3)

/-- **The memory at `infer_body__binders`**: `ArmMem` with the wanted type's cell `pw` at `24(%rsp)` (an arrow's is any
word). -/
def EntMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    SepProp :=
  (SFrame ra t ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 24 ∗ ((t.regs.rsp.toBitVec - 88#64 + 24#64) ↦₆₄ pw) ∗
      memRegion (t.regs.rsp.toBitVec - 88#64 + 32#64) 24) ∗
    ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat)) ∗ R)

/-- What every cut after the entry keeps: the entry's facts and the arm's node. -/
def Base (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.r12.toBitVec.toNat = y.a.d ∧ EntryOK W n y t ∧ y.a.f = false ∧ y.a.d < 2 ^ 32 ∧
    y.σ.store.viewE? y.a.i = some (mkB pi ty b) ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x

/-- The model state at a cut: its image, its growth from the entry's, the fuel. -/
def StOK (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : Prop :=
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x xc ∧ y.σ.store.Ext σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img

/-- The same with other variables open than at the entry: its image, its growth from the entry's, the fuel. -/
def StOC (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) : Prop :=
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x xc ∧ ExtC y.σ.store σc.store ∧ φc ≤ y.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σc.store y.x.img xc.img

/-- The registers at `infer_body__bcount` (and `bfar`). -/
def CPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc cnt tc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = cnt ∧ s.regs.rcx.toBitVec.toNat = tc ∧
    s.regs.rdx.toBitVec.toNat = armTag pi ∧
    armM L K pi P n y.a y.fe y.e y.σ =
      under y.σ.store.ctx (nestLenH (probeU y.fe y.e .infer) pi (peelFuel + 1 - cnt) tc cnt >>= fun c =>
        teleWH pi (K y.fe n y.e) y.a.d P c b 1 [fv0].toArray [if pi then u else ty]) σc ∧
    LiveE σc.store fv0 ∧ FvN σc y.a.d [fv0] ∧ SOK pi σc.store (if pi then u else ty) ∧ u < 2 ^ 32 ∧
    1 ≤ cnt ∧ cnt ≤ peelFuel + 1 ∧ Walk σc.store pi b (cnt - 1) tc ∧ LiveE σc.store tc

/-- The registers at `infer_body__bcounted`: the nest opens `cnt` binders. -/
def CdPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (u fv0 : Handle) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc cnt tc : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64 ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = y.a.i ∧ s.regs.rax.toBitVec.toNat = cnt ∧ s.regs.rcx.toBitVec.toNat = tc ∧
    s.regs.rdx.toBitVec.toNat = armTag pi ∧
    armM L K pi P n y.a y.fe y.e y.σ =
      under y.σ.store.ctx (teleWH pi (K y.fe n y.e) y.a.d P (cnt - 1) b 1 [fv0].toArray [if pi then u else ty]) σc ∧
    LiveE σc.store fv0 ∧ FvN σc y.a.d [fv0] ∧ SOK pi σc.store (if pi then u else ty) ∧ u < 2 ^ 32 ∧
    1 ≤ cnt ∧ cnt ≤ peelFuel + 1 ∧ Walk σc.store pi b (cnt - 1) tc ∧ LiveE σc.store tc

/-- The memory at `infer_body__bcount` (`r = rsp`). -/
def CMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r w0 : BitVec 64) (u fv0 : Handle) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗ (r ↦₆₄ w0) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 u) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 fv0) ∗ ((r + 24#64) ↦₆₄ pw) ∗ memRegion (r + 32#64) 24 ∗ SFrame ra t ∗ R

/-- The memory at `infer_body__bloop` (`r = rsp`, `q = rbp`). -/
def LMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (pi : Bool) (nm p : Nat) (fvs ss : List Handle)
    (gf gs : List (BitVec 32)) (w24 w16 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (cOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 (armTag pi)) ∗ ((r + 24#64) ↦₆₄ w24) ∗ ((r + 32#64) ↦₆₄ w16) ∗
    ((r + 40#64) ↦₆₄ pw) ∗
    X86WP.Heap.pointsToWords32 q (fvs.map (BitVec.ofNat 32)) ∗
    X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * p)) gf ∗
    X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * nm)) (ss.map (BitVec.ofNat 32)) ∗
    X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * nm) + BitVec.ofNat 64 (4 * p)) gs ∗
    memRegion (q + BitVec.ofNat 64 (8 * nm)) (cOf nm - 48 - 8 * nm) ∗ BFrame ra t ∗ R

/-- The registers of the buffer: `rsp` is `t.rsp - 88 - cOf nm`, `rbp = rsp + 48`, the room test passed. -/
def BufRegs (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (nm : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + cOf nm + 88 = t.regs.rsp.toBitVec.toNat ∧
    s.regs.rbp.toBitVec = s.regs.rsp.toBitVec + 48#64 ∧ y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat

/-- The registers at `infer_body__bloop`. -/
def LPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm p tp : Nat) (fvs ss : List Handle)
    (gf gs : List (BitVec 32)) (s : MachineData) : Prop :=
  BufRegs W y t nm s ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = p ∧
    armM L K pi P n y.a y.fe y.e y.σ =
      under y.σ.store.ctx (teleWH pi (K y.fe n y.e) y.a.d P (nm - p) tp p fvs.toArray ss.reverse) σc ∧
    fvs.length = p ∧ ss.length = p ∧ gf.length = nm - p ∧ gs.length = nm - p ∧
    (∀ v ∈ fvs, LiveE σc.store v) ∧ FvN σc y.a.d fvs ∧ (∀ v ∈ ss, SOK pi σc.store v) ∧
    PeelEnd σc.store pi tp (nm - p) ∧ 1 ≤ p ∧ p ≤ nm ∧ nm ≤ peelFuel + 1

/-- The registers at `infer_body__bleaf`: the telescope stopped at `tp` after `nm` binders; the model is at its
leaf. -/
def LfPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (fvs ss : List Handle) (s : MachineData) : Prop :=
  BufRegs W y t nm s ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = tp ∧ s.regs.r13.toBitVec.toNat = nm ∧
    armM L K pi P n y.a y.fe y.e y.σ = under y.σ.store.ctx (leafWH pi (K y.fe n y.e) y.a.d P tp nm fvs.toArray ss.reverse) σc ∧
    fvs.length = nm ∧ ss.length = nm ∧ (∀ v ∈ fvs, LiveE σc.store v) ∧ FvN σc y.a.d fvs ∧
    (∀ v ∈ ss, SOK pi σc.store v) ∧ LiveE σc.store tp ∧ 1 ≤ nm ∧ nm ≤ peelFuel + 1

/-- The registers at `infer_body__lout` (`pi = false`) and `infer_body__pout` (`pi = true`): `J` entries of `stk`
left to fold, the current result `cur` (an expression for λ, a level for ∀). -/
def OPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm J cur : Nat) (fvs ss : List Handle)
    (s : MachineData) : Prop :=
  BufRegs W y t nm s ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.r13.toBitVec.toNat = J ∧
    armM L K pi P n y.a y.fe y.e y.σ =
      under y.σ.store.ctx (flagF (if pi then pisTail (ss.take J).reverse cur
        else inferLamsOutSHF2 y.a.d fvs.toArray (ss.take J).reverse (J - 1) cur)) σc ∧
    ss.length = nm ∧ fvs.length = nm ∧ (∀ v ∈ ss, SOK pi σc.store v) ∧ SOK pi σc.store cur ∧ J ≤ nm ∧
    1 ≤ nm ∧ nm ≤ peelFuel + 1 ∧ FvN σc y.a.d fvs

def WCore (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm bt : Nat) (fvs ss : List Handle)
    (s : MachineData) : Prop :=
  BufRegs W y t nm s ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧ s.regs.r13.toBitVec.toNat = nm ∧
    fvs.length = nm ∧ ss.length = nm ∧ (∀ v ∈ fvs, LiveE σc.store v) ∧ FvN σc y.a.d fvs ∧
    (∀ v ∈ ss, SOK pi σc.store v) ∧ LiveE σc.store bt ∧ 1 ≤ nm ∧ nm ≤ peelFuel + 1 ∧ pi = false

/-- The wanted type of the walk: a live handle, in the cell `pw`. -/
def WantOK (st : Store) : Prop := P ≠ 0 ∧ LiveE st P ∧ pw.toNat = P

/-- The registers at `infer_body__bdone`: the answer `v` in `rbx`, the model's run answered it. -/
def DPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm v : Nat) (fl : Bool) (fw sw : List (BitVec 32))
    (s : MachineData) : Prop :=
  BufRegs W y t nm s ∧ Base W n y t pi ty b s ∧ StOC W y σc xc φc ∧
    s.regs.rbx.toBitVec.toNat = v + fl.toNat * 2 ^ 32 ∧
    armM L K pi P n y.a y.fe y.e y.σ = .ok ((v, fl), putCtx σc y.σ.store.ctx) ∧ LiveE σc.store v ∧ fw.length = nm ∧ sw.length = nm ∧
    1 ≤ nm ∧ nm ≤ peelFuel + 1

def BMem (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (r q : BitVec 64) (pi : Bool) (nm : Nat) (fw sw : List (BitVec 32))
    (w24 w16 : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 y.B xc.img.us ∗ BRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B xc ∗ KnotWords y.S y.lim φc y.e ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗
    (r ↦₆₄ BitVec.ofNat 64 (cOf nm)) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 nm) ∗
    ((r + 16#64) ↦₆₄ BitVec.ofNat 64 (armTag pi)) ∗ ((r + 24#64) ↦₆₄ w24) ∗ ((r + 32#64) ↦₆₄ w16) ∗
    ((r + 40#64) ↦₆₄ pw) ∗
    X86WP.Heap.pointsToWords32 q fw ∗ X86WP.Heap.pointsToWords32 (q + BitVec.ofNat 64 (4 * nm)) sw ∗
    memRegion (q + BitVec.ofNat 64 (8 * nm)) (cOf nm - 48 - 8 * nm) ∗ BFrame ra t ∗ R

def cuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (pi : Bool) (ty b : Handle) : Cuts (Cut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .entry => "infer_body__binders"
    | .count .. => "infer_body__bcount"
    | .far .. => "infer_body__bfar"
    | .counted .. => "infer_body__bcounted"
    | .loop .. => "infer_body__bloop"
    | .leaf .. => "infer_body__bleaf"
    | .lout .. => "infer_body__lout"
    | .pout .. => "infer_body__pout"
    | .lclose .. => "infer_body__lclose"
    | .want .. => "infer_body__lwl"
    | .wbuild .. => "infer_body__lwbuild"
    | .done .. => "infer_body__bdone"
  pre
    | .entry => fun s => ArmPre W n y t (mkB pi ty b) s ∧ y.a.f = false
    | .count u fv0 σc xc φc w0 cnt tc => fun s => CPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s ∧ w0.toNat = armTag pi
    | .far u fv0 σc xc φc w0 cnt tc => fun s => CPre L W K P n y t pi ty b u fv0 σc xc φc cnt tc s ∧ 64 < cnt ∧ w0.toNat = armTag pi
    | .counted u fv0 σc xc φc _ nm tc => CdPre L W K P n y t pi ty b u fv0 σc xc φc nm tc
    | .loop σc xc φc nm p tp fvs ss gf gs _ _ => LPre L W K P n y t pi ty b σc xc φc nm p tp fvs ss gf gs
    | .leaf σc xc φc nm tp fvs ss _ _ => LfPre L W K P n y t pi ty b σc xc φc nm tp fvs ss
    | .lout σc xc φc nm J cur fvs ss _ _ => fun s => OPre L W K P n y t pi ty b σc xc φc nm J cur fvs ss s ∧ pi = false
    | .pout σc xc φc nm J cur fvs ss _ _ => fun s => OPre L W K P n y t pi ty b σc xc φc nm J cur fvs ss s ∧ pi = true
    | .lclose σc xc φc nm bt fvs ss _ _ => fun s => WCore W n y t pi ty b σc xc φc nm bt fvs ss s ∧
        s.regs.rax.toBitVec.toNat = bt ∧
        armM L K pi P n y.a y.fe y.e y.σ = under y.σ.store.ctx (lamCloseWHF2 y.a.d nm fvs.toArray ss.reverse bt) σc
    | .want σc xc φc nm bt p j fvs ss _ _ => fun s => WCore W n y t pi ty b σc xc φc nm bt fvs ss s ∧
        s.regs.rax.toBitVec.toNat = bt ∧ s.regs.rdi.toBitVec.toNat = p ∧ s.regs.rdx.toBitVec.toNat = j ∧
        s.regs.rcx.toBitVec = s.regs.rbp.toBitVec + BitVec.ofNat 64 (4 * nm) ∧ j < nm ∧ LiveE σc.store p ∧
        WantOK P pw σc.store ∧
        armM L K pi P n y.a y.fe y.e y.σ =
          under y.σ.store.ctx (walkRest (K y.fe n y.e) y.a.d P nm fvs.toArray ss.reverse bt p (ss.drop j)) σc ∧
        ∀ E, σc.store.decodeE p = some E → E.looseBVarsBounded j = true
    | .wbuild σc xc φc nm bt p fvs ss => fun s => WCore W n y t pi ty b σc xc φc nm bt fvs ss s ∧
        LiveE σc.store p ∧ WantOK P pw σc.store ∧
        armM L K pi P n y.a y.fe y.e y.σ =
          under y.σ.store.ctx (lamWantHF2 (K y.fe n y.e) y.a.d P nm fvs.toArray ss.reverse bt p) σc
    | .done σc xc φc nm v fl fw sw _ _ => DPre L W K P n y t pi ty b σc xc φc nm v fl fw sw
  mem
    | .entry => fun _ => SepProp.Satisfies (EntMem W pw y R ra t)
    | .count u fv0 _ xc φc w0 _ _ => fun s =>
        SepProp.Satisfies (CMem W pw y R ra t xc φc s.regs.rsp.toBitVec w0 u fv0)
    | .far u fv0 _ xc φc w0 _ _ => fun s =>
        SepProp.Satisfies (CMem W pw y R ra t xc φc s.regs.rsp.toBitVec w0 u fv0)
    | .counted u fv0 _ xc φc w0 _ _ => fun s =>
        SepProp.Satisfies (CMem W pw y R ra t xc φc s.regs.rsp.toBitVec w0 u fv0)
    | .loop _ xc φc nm p _ fvs ss gf gs w24 w16 => fun s =>
        SepProp.Satisfies (LMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm p fvs ss gf gs w24 w16)
    | .leaf _ xc φc nm _ fvs ss w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    | .lout _ xc φc nm _ _ fvs ss w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    | .pout _ xc φc nm _ _ fvs ss w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    | .lclose _ xc φc nm _ fvs ss w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    | .want _ xc φc nm _ _ _ fvs ss w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    | .wbuild _ xc φc nm bt p fvs ss => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm
          (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) (BitVec.ofNat 64 bt) (BitVec.ofNat 64 p))
    | .done _ xc φc nm _ _ fw sw w24 w16 => fun s =>
        SepProp.Satisfies (BMem W pw y R ra t xc φc s.regs.rsp.toBitVec s.regs.rbp.toBitVec pi nm fw sw w24 w16)
  meas
    | .entry => fun _ => 2 ^ 40
    | .count _ _ _ _ _ _ cnt _ => fun _ => 2 ^ 39 + (2 ^ 30 - cnt)
    | .far _ _ _ _ _ _ cnt _ => fun _ => 2 ^ 38 + 2 ^ 37 + (2 ^ 30 - cnt)
    | .counted .. => fun _ => 2 ^ 38
    | .loop _ _ _ _ p .. => fun _ => 2 ^ 37 + (2 ^ 30 - p)
    | .leaf .. => fun _ => 2 ^ 36
    | .want _ _ _ _ _ _ j .. => fun _ => 2 ^ 35 + 3 * 2 ^ 32 + (2 ^ 30 - j)
    | .wbuild .. => fun _ => 2 ^ 35 + 2 * 2 ^ 32
    | .lclose .. => fun _ => 2 ^ 35 + 2 ^ 32
    | .lout _ _ _ _ J .. => fun _ => 2 ^ 35 + J
    | .pout _ _ _ _ J .. => fun _ => 2 ^ 35 + J
    | .done .. => fun _ => 0

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind
