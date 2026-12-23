import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.FamTeleModel
import ConLecheX86.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F7.KArm
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf hiding EnvLink famTeleXK ftXA mkSortK whnfTeleK closeTeleG
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Leaf.FamTele
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode (code)

open ConLecheX86.F2.Prove.F11.G0 (RArgs ArenaR Arena ArenaAcc piResultC)

/-! ## Memory lemmas -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A pure fact taken out of the memory assertion. -/
theorem wpS_pure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A : SepProp} {φ : Prop} (hP : P = ⌜φ⌝ ∗ A) (h : φ → wpS p Q E s (SepProp.Satisfies A)) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  rw [hP] at hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The W_IB room's top taken out of `IbFrom`. -/
theorem wpS_ibFrom [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {S rb rl fl : BitVec 64} (hP : P ⊢ IbFrom S rb rl fl ∗ F)
    (h : ∀ top : BitVec 64, IbRoomOK rb top rl → fl.toNat ≤ top.toNat →
      wpS p Q E s (SepProp.Satisfies ((IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono hP hm
  simp only [IbFrom] at hm'
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨top, htop⟩, hk⟩ := hm'
  dsimp only at htop
  rw [sepConj_assoc, pure_sepConj] at htop
  exact h top htop.1.1 htop.1.2 m ⟨hh, htop.2, hk⟩

/-- The room from the floor, its top `top` given. -/
theorem ibFrom_intro {S rb rl fl top : BitVec 64} (hok : IbRoomOK rb top rl) (hfl : fl.toNat ≤ top.toNat) :
    IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat) ⊢ IbFrom S rb rl fl := by
  unfold IbFrom
  refine entails_trans ?_ (sepExists_intro (P := fun top : BitVec 64 => ⌜IbRoomOK rb top rl ∧ fl.toNat ≤ top.toNat⌝ ∗
    (IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat))) top)
  exact pure_intro ⟨hok, hfl⟩

/-- A 32-bit cell is four owned bytes. -/
theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `k` 32-bit cells are `4 k` owned bytes. -/
theorem words32_region (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; omega)]
    exact sepConj_mono (pts32_region a v) (ih (a + 4#64) (by simp at hk; omega))

theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; omega

/-- **The room put back together**: the list `ib_whnf_tele` left at the old top, its pad, the room above the new top
are the free bytes above the old top. -/
theorem room_merge {top rl : BitVec 64} {n : Nat} {bs : List Handle} (hl : bs.length = n)
    (hr : top.toNat + round8 (4 * n) ≤ rl.toNat) :
    IbList top (u32s bs) ∗ memRegion (top + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗
        memRegion (top + BitVec.ofNat 64 (round8 (4 * n)))
          (rl.toNat - (top + BitVec.ofNat 64 (round8 (4 * n))).toNat) ⊢
      memRegion top (rl.toNat - top.toNat) := by
  have hrl := rl.isLt
  have h8 := round8_ge (4 * n)
  have hw : (top + BitVec.ofNat 64 (round8 (4 * n))).toNat = top.toNat + round8 (4 * n) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hw]
  have hlen : (u32s bs).length = n := by simp [u32s, hl]
  have e1 := memRegion_split top (4 * n) (round8 (4 * n) - 4 * n) (by omega)
  rw [show 4 * n + (round8 (4 * n) - 4 * n) = round8 (4 * n) by omega] at e1
  have e2 := memRegion_split top (round8 (4 * n)) (rl.toNat - top.toNat - round8 (4 * n)) (by omega)
  rw [show round8 (4 * n) + (rl.toNat - top.toNat - round8 (4 * n)) = rl.toNat - top.toNat by omega] at e2
  rw [e2, e1, show rl.toNat - (top.toNat + round8 (4 * n)) = rl.toNat - top.toNat - round8 (4 * n) by omega,
    sepConj_assoc]
  refine sepConj_mono_left ?_
  have := words32_region top (u32s bs) (by omega)
  rwa [hlen] at this

/-! ## The IND CREC's words 2 and 3 -/

theorem words_cell (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ ws.getD j 0#64) ∗
      ((a ↦₆₄* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.words_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

def KRestE (V : KView) (S B : BitVec 64) (x : KImg V) (Y : SepProp) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ Y ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

theorem kcells_E (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestE V S B x (V.envCells S B x.env) := by
  simp only [KCells, StoreCells2, KRestE, sepConj_assoc]

/-- Words `o + 2` and `o + 3` of a word list (the second as its two halves) taken out. -/
theorem words23 {base a : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (ha : a = base + BitVec.ofNat 64 (8 * o))
    (h : o + 3 < ws.length) :
    (base ↦₆₄* ws) = ((a + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
      (((a + 24#64) ↦₃₂ (ws.getD (o + 3) 0#64).extractLsb' 0 32) ∗
      (((a + 28#64) ↦₃₂ (ws.getD (o + 3) 0#64).extractLsb' 32 32) ∗
      ((base ↦₆₄* ws.take (o + 2)) ∗ ((a + 32#64) ↦₆₄* ws.drop (o + 4))))) := by
  rw [words_cell base ws (o + 2) (by omega)]
  rw [List.drop_eq_getElem_cons (show o + 2 + 1 < ws.length by omega), pointsToWords64_cons]
  have e1 : base + BitVec.ofNat 64 (8 * (o + 2)) = a + 16#64 := by
    subst ha; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : a + 16#64 + 8#64 = a + 24#64 := by bv_omega
  have e3 : a + 24#64 + 8#64 = a + 32#64 := by bv_omega
  have e4 : a + 24#64 + 4#64 = a + 28#64 := by bv_omega
  have g : ws[o + 2 + 1] = ws.getD (o + 3) 0#64 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + 3 < ws.length by omega)]
  rw [e1, e2, e3, g, pointsTo64_halves (a + 24#64), e4, show o + 2 + 1 + 1 = o + 4 by omega]
  ac_rfl

/-- The environment's cells with one area's words in front. -/
def envButE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def envButR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem envCells_E (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ envButE S e := by
  simp only [EnvCells, envButE]; ac_rfl

theorem envCells_R (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ envButR S e := by
  simp only [EnvCells, envButR]; ac_rfl

theorem fld0_32 {w : BitVec 64} {n : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = n) :
    (w.setWidth 32).toNat = n := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one] at h ⊢; exact h

theorem fldLo {w : BitVec 64} {n : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = n) :
    (w.extractLsb' 0 32).toNat = n := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.pow_zero,
    Nat.div_one] at h ⊢
  exact h

theorem fldHi {w : BitVec 64} {n : Nat} (h : ConLecheX86.Prove.Store.fld w 32 32 = n) :
    (w.extractLsb' 32 32).toNat = n := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h ⊢; exact h

theorem rd_in [XHost] {base a : BitVec 64} {o len j : Nat} (ha : a = base + BitVec.ofNat 64 (8 * o))
    (hw : WrOK base (8 * len)) (_hg : base.toNat + 8 * len ≤ 2 ^ 64) (hj : 8 * o + j + 4 ≤ 8 * len) :
    RdOK (a + BitVec.ofNat 64 j) 4 := by
  refine RdOK.within_wr hw ?_
  subst ha
  have e : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 j - base = BitVec.ofNat 64 (8 * o + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, BitVec.toNat_ofNat]; omega

/-- **The IND CREC that `env_find` left at `a`**, words 2 and 3 in front of the knot cells, with their read
facts. -/
theorem kcells_ind [XHost] {V : KView} (L : EnvLink V) {S B : BitVec 64} {x : KImg V} {fe : EnvV} {st : Store}
    (hok : V.envOK fe st x.img x.env) (hac : V.envAcc S B x.env) {cv : CValH} {caps : IndCapsH} {a b : BitVec 64}
    (hc : CRecAt (L.img x.env) (.indInfo cv caps) a b) :
    ∃ (w2 : BitVec 64) (u3 v3 : BitVec 32) (Y : SepProp),
      (w2.setWidth 32).toNat = cv.type ∧ u3.toNat = caps.nparams ∧ v3.toNat = caps.nIdx ∧
      RdOK (a + 16#64) 4 ∧ RdOK (a + 24#64) 4 ∧ RdOK (a + 28#64) 4 ∧
      KCells V S B x = ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₃₂ u3) ∗ ((a + 28#64) ↦₃₂ v3) ∗
        ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestE V S B x Y) := by
  have hr := L.ok _ _ _ _ hok
  have hA := L.acc _ _ _ hac
  obtain ⟨o, h⟩ := hc
  have key : ∀ (base : BitVec 64) (ws : List (BitVec 64)) (lim : Nat) (Z : SepProp),
      a = base + BitVec.ofNat 64 (8 * o) → lim ≤ ws.length → WrOK base (8 * ws.length) →
      base.toNat + 8 * ws.length ≤ 2 ^ 64 → CRecOK ws lim o (.indInfo cv caps) →
      EnvCells S (L.img x.env) = (base ↦₆₄* ws) ∗ Z →
      ∃ (w2 : BitVec 64) (u3 v3 : BitVec 32) (Y : SepProp),
        (w2.setWidth 32).toNat = cv.type ∧ u3.toNat = caps.nparams ∧ v3.toNat = caps.nIdx ∧
        RdOK (a + 16#64) 4 ∧ RdOK (a + 24#64) 4 ∧ RdOK (a + 28#64) 4 ∧
        KCells V S B x = ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₃₂ u3) ∗ ((a + 28#64) ↦₃₂ v3) ∗
          ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRestE V S B x Y) := by
    intro base ws lim Z ha hlim hw hg hco
    intro hE
    have h6 := hco.1
    obtain ⟨-, -, -, hty, hk⟩ := hco
    simp only [KindAt] at hk
    obtain ⟨-, -, -, -, hnp, hni, -, -⟩ := hk
    refine ⟨ws.getD (o + 2) 0#64, (ws.getD (o + 3) 0#64).extractLsb' 0 32, (ws.getD (o + 3) 0#64).extractLsb' 32 32,
      ((base ↦₆₄* ws.take (o + 2)) ∗ ((a + 32#64) ↦₆₄* ws.drop (o + 4))) ∗ Z, fld0_32 hty, fldLo hnp, fldHi hni,
      rd_in (j := 16) ha hw hg (by omega), rd_in (j := 24) ha hw hg (by omega), rd_in (j := 28) ha hw hg (by omega),
      ?_⟩
    rw [kcells_E, L.cells, hE, words23 ha (by omega)]
    simp only [KRestE]
    ac_rfl
  rcases h with ⟨ha, -, hco⟩ | ⟨ha, -, hco⟩
  · exact key _ _ _ _ ha hr.et_le hA.1 hr.eb_geom.2 hco (envCells_E S _)
  · exact key _ _ _ _ ha hr.rt_le hA.2.2.2 (Nat.le_of_lt hr.rb_geom.2) hco (envCells_R S _)

/-! ## The tag byte -/

theorem tag8 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e e)) := by
  have ht := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv).1
  have hlt : ConLecheX86.Prove.Store.tagOf (.e e) < 256 := by cases e <;> simp [ConLecheX86.Prove.Store.tagOf]
  have h32 := ConLecheX86.F2.Prove.F5.HLB.tag32u img.us h
  rw [ht] at h32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h32 ⊢
  omega

/-- A live level handle lies below `2^32`. -/
theorem LiveL.lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveL st h) : h < 2 ^ 32 := by
  unfold LiveL Store.viewL? at hl
  split at hl
  · exact (handle_bounds hwf ‹_›).2
  · simp at hl

/-- A live expression node lies inside the arena (second form: units; store's `live_factsF` of FamKey2, the same
proof). -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨-, -, h2, h3, h4⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hu : 3 ≤ (Node.e e).units := by
    unfold Node.units; split
    · omega
    · have : 3 ≤ (Node.e e).words := by
        cases e <;> simp only [Node.words] <;> (try split) <;> omega
      omega
  have := hok.wf2.cap_le
  have := hok.arena.len
  refine ⟨by omega, by omega, by omega, by omega, h4⟩

theorem zx64_mod (v : BitVec 32) : (BitVec.setWidth 64 v).toNat % 2 ^ 32 = v.toNat := by
  simp only [BitVec.toNat_setWidth]; have := v.isLt; omega

theorem zx64 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  simp only [BitVec.toNat_setWidth]; have := v.isLt; omega

section CallRule

variable (V : KView) [XHost]

theorem wpS_callKOX {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {β γ : Type} {sig : KSigO β γ} {m : β → EnvV → Bool → RM γ} {n : Nat}
    {p : KArgs V β → MachineData → Prop}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (xa (rmCO V sig m n) p).Meets 0 f) (y : KArgs V β)
    (hmem : P ⊢ KAt V y y.x y.φ (sig.xcells y.a) s.regs.rsp.toBitVec (sig.inc y.a ∗ F))
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : sig.regs y.σ y.a (callEntry s 0).noMem) (hxa : p y (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ n) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + sig.need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : sig.xacc y.a) (hiacc : sig.incAcc y.a)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : γ) (σ' : RState) (x' : KImg V) (φ' : Nat),
      m y.a y.fe y.e y.σ = .ok (v, σ') → sig.res v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' (sig.xcells y.a) s.regs.rsp.toBitVec
          (sig.outc y.a v (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ sig.xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ sig.inc y.a) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  · refine ⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxa⟩
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    delta xa rmCO at hh1
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨⟨hacc, hxacc, ?_⟩, hiacc⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end CallRule

/-- `fcallKO hc with y (frame := f)`: a call to a function in the form `xa (rmCO ...)` (`wpS_callKOX`). -/
syntax "fcallKO " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| fcallKO $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F11.Leaf.FamTele.wpS_callKOX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15
      ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend)

/-- `fcallK hc with y (frame := f)`: a call to a function in the knot form. -/
syntax "fcallK " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| fcallK $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F7.wpS_callK _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- The room's top cell at another name of its state block. -/
theorem ibRoom_at {S S' rb tp rl : BitVec 64} (h : S' = S) :
    IbRoom S rb tp rl = ((S' + 944#64) ↦₆₄ tp) ∗ (((S + 936#64) ↦₆₄ rb) ∗ ((S + 952#64) ↦₆₄ rl) ∗
      memRegion tp (rl.toNat - tp.toNat)) := by
  subst h; simp only [IbRoom]; ac_rfl

/-! ## The frame and the return memory -/

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem out_xa {α : Type} {c : Contract α} {p : α → MachineData → Prop} {d : Nat} {x : α} {R : SepProp}
    {ra : Int64} {t : MachineData} {st : MachineState} (h : c.Outcome d x R ra t st) :
    (xa c p).Outcome d x R ra t st := h

/-- A give-up reads only the registers, the direction flag and the kept words, so forgetting the memory does not
change it (`MachineData.noMem` keeps `regs`, `df` and what `Kept` reads). -/
theorem giveUp_noMem [XHost] {t : MachineData} {a : Int64} {s : MachineData}
    (h : ConLecheX86.Prove.Exit.GiveUpAt t a s.noMem) : ConLecheX86.Prove.Exit.GiveUpAt t a s := h

/-- The stack area below a lower top `q`: the 8 bytes just below `q` beside the rest. -/
theorem area_below8 {lo q : BitVec 64} (h : lo.toNat + 8 ≤ q.toNat) :
    memRegion lo (q.toNat - lo.toNat) = memRegion (q - 8#64) 8 ∗ memRegion lo ((q - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : q.toNat - 8 - lo.toNat = (q - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := q.isLt; omega
  rw [e]

/-- The stack area at the entry's `r`: the three pushed words beside the rest. -/
theorem frame3 {lo r : BitVec 64} (h : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 24) h, show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + 8)) = r - 24#64 := rfl
  have e2 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e3 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e4 : r.toNat - (8 + (8 + 8)) - lo.toNat = (r - 24#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4]
  simp only [sepConj_assoc]

/-- The four stack cells of the exit as regions. -/
theorem cells_regions {r a b c ra : BitVec 64} {X : SepProp} :
    ((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 8#64) ↦₆₄ c) ∗ (r ↦₆₄ ra) ∗ X ⊢
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗ memRegion r 8 ∗ X :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))

/-- The room from the floor, the room's cells unfolded. -/
theorem ibFrom_intro' {S rb rl fl top : BitVec 64} (hok : IbRoomOK rb top rl) (hfl : fl.toNat ≤ top.toNat) :
    (((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ top) ∗ ((S + 952#64) ↦₆₄ rl) ∗
      memRegion top (rl.toNat - top.toNat)) ∗ memRegion fl (top.toNat - fl.toNat) ⊢ IbFrom S rb rl fl :=
  ibFrom_intro hok hfl

/-- **The return memory**: the room's free bytes `X` made the free bytes above the top, the room from the floor. -/
theorem fin_ent {M K W c1 c2 c3 X X' Mfl Fr R I : SepProp} (hX : X ⊢ X') (hI : (c1 ∗ c2 ∗ c3 ∗ X') ∗ Mfl ⊢ I) :
    M ∗ ((K ∗ W ∗ ((c1 ∗ c2 ∗ c3 ∗ X) ∗ Mfl) ∗ Fr) ∗ R) ⊢ M ∗ ((K ∗ W ∗ I ∗ Fr) ∗ R) :=
  sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (entails_trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hX)))) hI)))))

/-- **The return memory, written out** (the entry region's last step): the four saved stack words become the
stack area again, the room's parts become the room from the floor. Every part is a variable, so that the
unifications of this step stay small; in the region the step is one `exact fin_mem ...`. -/
theorem fin_mem {S rb rl fl top lo rsp a b c ra : BitVec 64} {K W L Pad Above R : SepProp}
    (hroom : L ∗ Pad ∗ Above ⊢ memRegion top (rl.toNat - top.toNat))
    (hok : IbRoomOK rb top rl) (hfl : fl.toNat ≤ top.toNat) (hlo : lo.toNat + 24 ≤ rsp.toNat) :
    ((S + 944#64) ↦₆₄ top) ∗ K ∗ W ∗ L ∗ memRegion lo ((rsp - 24#64).toNat - lo.toNat) ∗
        ((((S + 936#64) ↦₆₄ rb) ∗ ((S + 952#64) ↦₆₄ rl) ∗ Above) ∗ Pad) ∗
          ((rsp - 24#64) ↦₆₄ a) ∗ ((rsp - 16#64) ↦₆₄ b) ∗ ((rsp - 8#64) ↦₆₄ c) ∗ (rsp ↦₆₄ ra) ∗
            memRegion fl (top.toNat - fl.toNat) ∗ R ⊢
      memRegion rsp 8 ∗ ((K ∗ W ∗ IbFrom S rb rl fl ∗ memRegion lo (rsp.toNat - lo.toNat)) ∗ R) := by
  rw [frame3 (lo := lo) (r := rsp) hlo]
  refine entails_trans ?_ (fin_ent hroom (ibFrom_intro' hok hfl))
  refine entails_trans (?_ : _ ⊢ ((rsp - 24#64) ↦₆₄ a) ∗ ((rsp - 16#64) ↦₆₄ b) ∗ ((rsp - 8#64) ↦₆₄ c) ∗
      (rsp ↦₆₄ ra) ∗ (K ∗ W ∗ ((((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ top) ∗ ((S + 952#64) ↦₆₄ rl) ∗
        (L ∗ Pad ∗ Above)) ∗ memRegion fl (top.toNat - fl.toNat)) ∗
        memRegion lo ((rsp - 24#64).toNat - lo.toNat) ∗ R)) ?_
  · xent
  refine entails_trans cells_regions ?_
  xent

/-- A pure fact of a callee's handed-back cells taken out of the memory after the call. -/
theorem wpS_pure5 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {K W C M Z F : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (SepProp.Satisfies (K ∗ W ∗ C ∗ M ∗ (Z ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (K ∗ W ∗ C ∗ M ∗ ((⌜φ⌝ ∗ Z) ∗ F))) :=
  wpS_pure (by ac_rfl) h

/-! ## The cut table: the entry only (no loop) -/

variable [XHost]

inductive Cut | entry

def cuts (T : TierI) (mode : ConLeche.CheckMode) (L : EnvLink T.V) (nd : Nat) (x : KArgs T.V FTA) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_family_telescope"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (famTeleXK T mode L nd).args x s ∧
        (famTeleXK T mode L nd).acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((famTeleXK T mode L nd).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
theorem area_split24 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 24) 24 ∗ (memRegion (r - 32#64) 8 ∗
        memRegion lo ((r - 32#64).toNat - lo.toNat)) := by
  rw [memRegion_split_below (n := 24) (by omega)]
  have hr := r.isLt
  have e : r.toNat - 24 - lo.toNat = (r - 24#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, memRegion_split_below (n := 8) (r := r - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)]
  have e2 : r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e3 : (r - 24#64).toNat - 8 - lo.toNat = (r - 32#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e2, e3]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : TierI) (mode : ConLeche.CheckMode) (L : EnvLink T.V)
    {nd c : Nat} (hnd : 32 + c ≤ nd)
    (hpr : (@piResultC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hwt : (whnfTeleK T c).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (mkSortK T c).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hcl : (closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (x : KArgs T.V FTA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T mode L nd x R ra t).Region ((famTeleXK T mode L nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hlive, hrep, hφn, hφt, hlim, hneed⟩, he, hSS, hcrec⟩,
    ⟨hacc, ⟨hr936, hw944, hr952, hwfl⟩, harea⟩, hrs⟩ := hpre
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hlo32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨w2, u3, v3, Y, hw2, hu3, hv3, hr16, hr24, hr28, hK⟩ :=
    kcells_ind (S := x.S) (B := x.B) L hrep.2.2.1 hacc.2.2.1 hcrec
  refine wpS_ent (P' := IbFrom x.S x.a.rb x.a.rl x.a.fl ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ ((KCells T.V x.S x.B x.x ∗
        KnotWords x.S x.lim x.φ x.e ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat))) ∗ R))) ?_ ?_
  · simp only [famTeleXK, xa, rmC, ftSig, hsp]
    rw [← hsp, area_split24 hlo32, hSS]
    xent
  refine wpS_ibFrom (entails_refl _) fun top hok hfl => ?_
  have hS14 : s.regs.r14.toBitVec = x.S := h14
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14, ← hSS]; exact RdOK.of_wr hw944
  have hw944' : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14, ← hSS]; exact hw944
  obtain ⟨hsr, hsw⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard (by omega)
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 24 ∗
      ((s.regs.rdi.toBitVec + 16#64) ↦₆₄ w2) ∗ ((s.regs.rdi.toBitVec + 24#64) ↦₃₂ u3) ∗
      ((s.regs.rdi.toBitVec + 28#64) ↦₃₂ v3) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ top) ∗
      ((X86WP.Heap.pointsToWords32 x.B x.x.img.us) ∗ KRestE T.V x.S x.B x.x Y ∗ ((x.S + 936#64) ↦₆₄ x.a.rb) ∗
        ((x.S + 952#64) ↦₆₄ x.a.rl) ∗ memRegion top (x.a.rl.toNat - top.toNat) ∗
        memRegion x.a.fl (top.toNat - x.a.fl.toNat) ∗ KnotWords x.S x.lim x.φ x.e ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗ R)) ?_ ?_
  · rw [hK, hS14]; simp only [IbRoom]; xent
  xrun hk
  have hrsp24 : s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have hrsp24b : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; omega
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 32#64) := by
    have h1 := harea.below (n := 32) (by omega)
    exact h1.guard (slack := 0) (by have := h1.1; omega)
  xcallHe hpr with (⟨x.σ, x.x.img⟩ : RArgs RState) (frame := F0)
  case hd => decide
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 24#64 - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64 - 8 - 0#64) 0 ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us) ∗ _)
    rw [memRegion_zero, hrsp24, h15]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [T.store_eq]; exact hrep.1.wf2
    · rw [T.store_eq]; exact hrep.1.arena
    · show ((@IndCtx.store RState T.I x.σ).viewE? ((BitVec.setWidth 64 (BitVec.setWidth 32 w2)).toNat % 2 ^ 32)).isSome
      rw [zx64_mod, hw2, T.store_eq]; exact hlive
  case hacc => show RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length); rw [h15]; exact RdOK.of_wr hacc.1.2.1
  case hstk => show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8); rw [hrsp24]; exact hstk0
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s1 hres
    obtain ⟨r, hpr1, hrax⟩ := hres
    have hpr2 : (@piResult RState T.I coreWalkFuel ((BitVec.setWidth 64 (BitVec.setWidth 32 w2)).toNat % 2 ^ 32)
      x.σ) = .ok (r, x.σ) := hpr1
    rw [zx64_mod, hw2] at hpr2
    have hrax' : s1.regs.rax.toBitVec.toNat = r := hrax
    obtain ⟨-, v, hv⟩ := @FamTeleModel.piResult_live RState T.I coreWalkFuel _ _ _ _ hpr2
    have hv' : x.σ.store.viewE? r = some v := by rw [← T.store_eq]; exact hv
    have hl : LiveE x.σ.store r := by unfold LiveE; rw [hv']; rfl
    obtain ⟨-, -, -, hrl, hr32⟩ := live_facts hrep.1 hl
    have hrl' : s1.regs.rax.toBitVec.toNat < x.x.img.us.length := by omega
    refine wpS_ent (P' := (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
        (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗ (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
        s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ ((s.regs.rdi.toBitVec + 16#64) ↦₆₄ w2) ∗
        ((s.regs.rdi.toBitVec + 24#64) ↦₃₂ u3) ∗ ((s.regs.rdi.toBitVec + 28#64) ↦₃₂ v3) ∗
        ((s.regs.r14.toBitVec + 944#64) ↦₆₄ top) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us) ∗
        KRestE T.V x.S x.B x.x Y ∗ ((x.S + 936#64) ↦₆₄ x.a.rb) ∗
        ((x.S + 952#64) ↦₆₄ x.a.rl) ∗ memRegion top (x.a.rl.toNat - top.toNat) ∗
        memRegion x.a.fl (top.toNat - x.a.fl.toNat) ∗ KnotWords x.S x.lim x.φ x.e ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗ R) ?_ ?_
    · show memRegion (s.regs.rsp.toBitVec - 24#64 - 8) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64 - 8 - 0#64) 0 ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us) ∗ _) ⊢ _
      rw [memRegion_zero, hrsp24]
      xent
    have hacc' : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
    xrun hk
    ·
      have htag : (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) == 3#8) = false := by
        assumption
      have hns : ∀ u, v ≠ .sort u := by
        intro u hu
        subst hu
        rw [hrax', tag8 hrep.1 hv'] at htag
        simp [ConLecheX86.Prove.Store.tagOf] at htag
      have hw2' : w2.toNat % 2 ^ 32 = x.a.cv.type := by rw [← hw2, BitVec.toNat_setWidth]
      have hu3l := u3.isLt
      have hv3l := v3.isLt
      have hok' := hok
      obtain ⟨hok1, hok2, hok3, hok4⟩ := hok'
      have h14s : s.regs.r14 = t.regs.r14 := by
        first | exact hsaved.2.2.2.2.1 | exact hsaved.2.2.2.2.1.symm
      have h15s : s.regs.r15 = t.regs.r15 := by
        first | exact hsaved.2.2.2.2.2 | exact hsaved.2.2.2.2.2.symm
      have harea32 : StackArea x.lo (s.regs.rsp.toBitVec - 32#64) := harea.below (n := 32) (by omega)
      fcallKO hwt with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim,
          ⟨mode, x.a.cv.type, x.a.caps.nparams + x.a.caps.nIdx, 0, x.S, x.a.rb, top, x.a.rl⟩⟩ : KArgs T.V WtA)
        (frame := F1)
      case hmem =>
        simp only [KAt, whnfTeleSig, IbRoom]
        rw [area_below8 (lo := x.lo) (q := s.regs.rsp.toBitVec - 24#64) (by rw [hr24]; omega), hrsp24b, hK]
        rw [hS14, h15]
        xent
      case h14 => exact hS14
      case h15 => exact h15
      case hregs =>
        refine ⟨?_, ?_, rfl, hlive, by show 0 + (x.a.caps.nparams + x.a.caps.nIdx) < 2 ^ 62; omega, hS14, hok⟩
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 w2))).toNat = x.a.cv.type
          rw [← hw2]
          simp only [BitVec.toNat_setWidth]
          have h1 : w2.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide)), Nat.mod_eq_of_lt h1]
        · show (BitVec.setWidth 64 v3 + BitVec.setWidth 64 u3).toNat = x.a.caps.nparams + x.a.caps.nIdx
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
      case hxa => exact he
      case hrep => exact hrep
      case hn => exact hφt
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; rw [hr24]; omega
      case hacc => exact hacc
      case hxacc => trivial
      case hiacc =>
        show IbRoomAcc x.S top x.a.rl
        rw [← hSS]
        refine ⟨hr936, hw944, hr952, hwfl.within ?_⟩
        have : (top - x.a.fl).toNat = top.toNat - x.a.fl.toNat := by
          simp only [BitVec.toNat_sub]; have := top.isLt; have := x.a.fl.isLt; omega
        omega
      case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64); rw [hrsp24b]; exact harea32
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V (giveUp_noMem hg') h14s h15s hkept (end_any hm' (by xent)))))
      case hret =>
        intro s2 vv σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [KAt, whnfTeleSig]
        refine wpS_pure5 fun ⟨hlen, hrdx, hroom⟩ => ?_
        have hrax1 : s2.regs.rax.toBitVec.toNat = vv.2 := hres1.1
        have hrdx' : s2.regs.rdx.toBitVec = top := hrdx
        have hφ1' : φ1 ≤ x.φ := hφ1
        have hl1 : LiveL σ1.store vv.2 := hres1.2.1
        have hlv32 : vv.2 < 2 ^ 32 := LiveL.lt32 hrep1.1.wf hl1
        have hlen' : vv.1.length = x.a.caps.nparams + x.a.caps.nIdx := hlen
        have hroom' : top.toNat + round8 (4 * (x.a.caps.nparams + x.a.caps.nIdx)) ≤ x.a.rl.toNat := hroom
        xrun hk
        fcallK hms with (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨vv.2⟩⟩ : KArgs T.V N1) (frame := F2)
        case hmem => simp only [KAt]; xent
        case h14 => exact hS14
        case h15 => exact h15
        case hregs =>
          refine ⟨?_, hl1⟩
          have hlv : vv.2 < 2 ^ 32 := LiveL.lt32 hrep1.1.wf hl1
          have hrx : s2.regs.rax.toBitVec.toNat = vv.2 := hres1.1
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = vv.2
          simp only [BitVec.toNat_setWidth, hrx]
          rw [Nat.mod_eq_of_lt hlv, Nat.mod_eq_of_lt (Nat.lt_trans hlv (by decide))]
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; omega
        case htop => show φ1 ≤ fuelTop; omega
        case hlo => exact hlim
        case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; rw [hr24]; omega
        case hacc => exact hacc.of_geom hgeo1
        case hxacc => trivial
        case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64); rw [hrsp24b]; exact harea32
        case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V (giveUp_noMem hg') h14s h15s hkept (end_any hm' (by xent)))))
        case hret =>
          intro s3 srt σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt]
          have hrax2 : s3.regs.rax.toBitVec.toNat = srt := hres2.1
          have hl2 : LiveE σ2.store srt := hres2.2
          obtain ⟨-, -, -, -, hs32⟩ := live_facts hrep2.1 hl2
          have hφ2' : φ2 ≤ φ1 := hφ2
          xrun hk
          fcallK hcl with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, ⟨top, vv.1, 0, srt⟩⟩ : KArgs T.V ClA)
            (frame := F3)
          case hmem => simp only [KAt]; xent
          case h14 => exact hS14
          case h15 => exact h15
          case hregs =>
            refine ⟨hrdx', ?_, rfl, ?_, fun d hd => LiveE.ext hext2 (hres1.2.2 d hd), hl2,
              by show vv.1.length < 2 ^ 61; omega⟩
            · show (BitVec.setWidth 64 v3 + BitVec.setWidth 64 u3).toNat = vv.1.length
              simp only [BitVec.toNat_add, BitVec.toNat_setWidth]; omega
            · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec))).toNat = srt
              simp only [BitVec.toNat_setWidth]; omega
          case hrep => exact hrep2
          case hn => show φ2 ≤ fuelTop; omega
          case htop => show φ2 ≤ fuelTop; omega
          case hlo => exact hlim
          case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; rw [hr24]; omega
          case hacc => exact hacc.of_geom (hgeo1.trans hgeo2)
          case hxacc =>
            show RdOK top (4 * vv.1.length)
            refine RdOK.of_wr (hwfl.within ?_)
            have : (top - x.a.fl).toNat = top.toNat - x.a.fl.toNat := by
              simp only [BitVec.toNat_sub]; have := top.isLt; have := x.a.fl.isLt; omega
            have := round8_ge (4 * (x.a.caps.nparams + x.a.caps.nIdx))
            omega
          case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64); rw [hrsp24b]; exact harea32
          case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; rw [hr24]; omega
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (out_xa (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V (giveUp_noMem hg') h14s h15s hkept (end_any hm' (by xent)))))
          case hret =>
            intro s4 ty σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [KAt]
            have hrax3 : s4.regs.rax.toBitVec.toNat = ty := hres3.1
            have hl3 : LiveE σ3.store ty := hres3.2
            have hφ3' : φ3 ≤ φ2 := hφ3
            rw [ibRoom_at (S' := s.regs.r14.toBitVec) hS14]
            xrun hk
            have hfam := @ConLecheX86.F2.Prove.F11.Leaf.FamTeleModel.fam_headed RState T.I mode x.fe x.a.cv x.a.caps x.σ σ1 σ2 σ3 r v hns hpr2 hv
              vv.1 vv.2 srt ty hm1 hm2 hm3
            xend
            refine ConLecheX86.F2.Prove.F7.rmC.out_ret (sig := ftSig nd) (m := fun x fe _ => @familyTelescopeF2 RState T.I mode fe x.cv x.caps)
              (n := fuelTop) T.V ty σ3 x3 φ3 ?_ rfl hsaved hkept
              ⟨hfam, ⟨?_, hl3⟩, hrep3, (hgeo1.trans hgeo2).trans hgeo3, (hext1.trans hext2).trans hext3, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext1.trans hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk)⟩ ?_
            · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
              rw [hsp]
            · show s4.regs.rax.toBitVec.toNat = ty
              exact hrax3
            · have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
              rw [hS14] at hm
              refine SepProp.Satisfies.mono ?_ hm
              show _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V x.S x.B x3 ∗ KnotWords x.S x.lim φ3 x.e ∗
                IbFrom x.a.S x.a.rb x.a.rl x.a.fl ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
              rw [hrt, hSS]
              simp only [wtTop]
              exact fin_mem (room_merge hlen' hroom') hok hfl (by omega)
    ·
      have htag : BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rax.toBitVec.toNat 0#32) = 3#8 := by assumption
      rw [hrax', tag8 hrep.1 hv'] at htag
      have hsort : ∃ u, v = .sort u := by
        cases v with
        | sort u => exact ⟨u, rfl⟩
        | _ => simp [ConLecheX86.Prove.Store.tagOf] at htag
      obtain ⟨u, rfl⟩ := hsort
      have hfam := @ConLecheX86.F2.Prove.F11.Leaf.FamTeleModel.fam_sort RState T.I mode x.fe x.a.cv x.a.caps x.σ r u hpr2 hv
      xend
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret (sig := ftSig nd) (m := fun x fe _ => @familyTelescopeF2 RState T.I mode fe x.cv x.caps)
        (n := fuelTop) T.V x.a.cv.type x.σ x.x x.φ ?_ rfl hsaved hkept
        ⟨hfam, ⟨?_, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 w2)).toNat = _; rw [zx64, hw2]
      · have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
        rw [hS14, h15] at hm
        refine SepProp.Satisfies.mono ?_ hm
        show _ ⊢ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
          IbFrom x.a.S x.a.rb x.a.rl x.a.fl ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)
        rw [hrt, hSS, frame3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega),
          area_below8 (lo := x.lo) (q := s.regs.rsp.toBitVec - 24#64) (by rw [hr24]; omega), hrsp24b]
        refine entails_trans cells_regions ?_
        refine entails_trans ?_ (fin_ent (entails_refl _) (ibFrom_intro' hok hfl))
        rw [hK]
        xent

/-! ## The theorem -/

theorem ib_family_telescope_meets [XHost] (T : TierI) (L : EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_family_telescope k)
    (c nd : Nat) (hnd : 32 + c ≤ nd)
    (hpr : (@piResultC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (hwt : (whnfTeleK T c).Meets 0 (Kraken.Labels.label! "ib_whnf_tele"))
    (hms : (mkSortK T c).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hcl : (closeTeleG T c).Meets 0 (Kraken.Labels.label! "ib_close_tele")) :
    ∀ mode : ConLeche.CheckMode,
      (famTeleXK T mode L nd).Meets 0 (Kraken.Labels.label! "ib_family_telescope") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.FamTeleCode.code_eq_text] at hk
  intro mode x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T mode L nd x R ra t).runs_label (fun
      | .entry => r_entry hk T mode L hnd hpr hwt hms hcl x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11.Leaf.FamTele
