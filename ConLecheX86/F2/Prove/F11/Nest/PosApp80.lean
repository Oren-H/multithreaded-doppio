import ConLecheX86.F2.Prove.F11.Nest.PosCuts
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Prove.F11.Nest.SpineLink146
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Pos
open_if_ns ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Pos

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open ConLecheX86.Prove.F11.G4.P1 (hsRO_eq)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## The model: what `spine_len`'s run says, and the spine's arguments -/

section Model80

open ConLecheX86.Prove.F11.Nest.SpineLink146 (bindOkInv pureOkInv)
open ConLecheX86.F2.Prove.F11.Nest.SpineLink146 (tagOf_danglingI tagOf_appI viewApp_appI tagOf_otherI)
open ConLecheX86.F2.Prove.F5.Spine (app_kids)

omit [XHost] in
/-- **The arguments of a spine are live, and fewer than the fuel**. -/
theorem getAppArgs_live80 {σ : RState} (hwf : σ.store.WF) :
    ∀ (fuel : Nat) {h : Handle} {as : List Handle} {σ' : RState},
      @getAppArgs RState T.I fuel h σ = .ok (as, σ') → (∀ a ∈ as, LiveE σ.store a) ∧ as.length < fuel
  | 0, h, as, σ', hga => by
      exfalso
      rw [@getAppArgs.eq_1 RState T.I] at hga
      first
        | exact Except.noConfusion hga
        | cases hga
        | simp only [fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw, StateT.lift,
            ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at hga
        | simp [fail, CheckError.exit, throw, throwThe, MonadExceptOf.throw, StateT.lift,
            ExceptT.lift, Function.comp_def, bind, Except.bind, pure, Except.pure] at hga
  | fuel + 1, h, as, σ', hga => by
      cases hv : σ.store.viewE? h with
      | none =>
          exfalso
          rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I] at hga
          obtain ⟨tg, σ₂, h1, -⟩ := bindOkInv (m := @tagOf RState T.I h) hga
          exact tagOf_danglingI T.store_eq hv h1
      | some v =>
          by_cases hap : ∃ f a, v = .app f a
          · obtain ⟨f, a, rfl⟩ := hap
            obtain ⟨-, -, -, ha⟩ := app_kids hwf hv
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok (tagOf_appI T.store_eq hv)] at hga
            simp only [beq_self_eq_true, ↓reduceIte] at hga
            rw [ConLecheX86.Prove.F7.RM.bind_ok (viewApp_appI T.store_eq hv)] at hga
            have hga' : (@getAppArgs RState T.I fuel f >>= fun as =>
                (pure (as ++ [a]) : AM RState (List Handle))) σ = .ok (as, σ') := hga
            obtain ⟨as', σ₂, h1, h2⟩ := bindOkInv hga'
            obtain ⟨rfl, -⟩ := pureOkInv h2
            obtain ⟨hl, hlen⟩ := getAppArgs_live80 hwf fuel h1
            refine ⟨fun b hb => ?_, ?_⟩
            · rcases List.mem_append.1 hb with hb | hb
              · exact hl b hb
              · rw [List.mem_singleton] at hb
                subst hb
                exact ha
            · simp only [List.length_append, List.length_cons, List.length_nil]
              omega
          · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
            obtain ⟨tg, ht, hne⟩ := tagOf_otherI T.store_eq hv hna
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok ht] at hga
            simp only [beq_iff_eq, hne, ↓reduceIte] at hga
            have hga' : (pure [] : AM RState (List Handle)) σ = .ok (as, σ') := hga
            obtain ⟨rfl, -⟩ := pureOkInv hga'
            exact ⟨fun b hb => by simp at hb, Nat.succ_pos _⟩

omit [XHost] in
/-- **A run of `getAppFn` leaves the state**. -/
theorem getAppFn_state80 {σ : RState} :
    ∀ (fuel : Nat) {h r : Handle} {σ' : RState},
      @getAppFn RState T.I fuel h σ = .ok (r, σ') → σ' = σ
  | 0, h, r, σ', hgf => by
      exfalso
      rw [@getAppFn.eq_1 RState T.I] at hgf
      first
        | exact Except.noConfusion hgf
        | cases hgf
  | fuel + 1, h, r, σ', hgf => by
      cases hv : σ.store.viewE? h with
      | none =>
          exfalso
          rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I] at hgf
          obtain ⟨tg, σ₂, h1, -⟩ := bindOkInv (m := @tagOf RState T.I h) hgf
          exact tagOf_danglingI T.store_eq hv h1
      | some v =>
          by_cases hap : ∃ f a, v = .app f a
          · obtain ⟨f, a, rfl⟩ := hap
            rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok (tagOf_appI T.store_eq hv)] at hgf
            simp only [beq_self_eq_true, ↓reduceIte] at hgf
            rw [ConLecheX86.Prove.F7.RM.bind_ok (viewApp_appI T.store_eq hv)] at hgf
            have hgf' : @getAppFn RState T.I fuel f σ = .ok (r, σ') := hgf
            exact getAppFn_state80 fuel hgf'
          · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
            obtain ⟨tg, ht, hne⟩ := tagOf_otherI T.store_eq hv hna
            rw [show fuel + 1 = fuel.succ from rfl, @getAppFn.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok ht] at hgf
            simp only [beq_iff_eq, hne, ↓reduceIte] at hgf
            have hgf' : (pure h : AM RState Handle) σ = .ok (r, σ') := hgf
            exact (pureOkInv hgf').2

omit [XHost] in
/-- **A run of `getAppArgs` leaves the state**. -/
theorem getAppArgs_state80 {σ : RState} :
    ∀ (fuel : Nat) {h : Handle} {as : List Handle} {σ' : RState},
      @getAppArgs RState T.I fuel h σ = .ok (as, σ') → σ' = σ
  | 0, h, as, σ', hga => by
      exfalso
      rw [@getAppArgs.eq_1 RState T.I] at hga
      first
        | exact Except.noConfusion hga
        | cases hga
  | fuel + 1, h, as, σ', hga => by
      cases hv : σ.store.viewE? h with
      | none =>
          exfalso
          rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I] at hga
          obtain ⟨tg, σ₂, h1, -⟩ := bindOkInv (m := @tagOf RState T.I h) hga
          exact tagOf_danglingI T.store_eq hv h1
      | some v =>
          by_cases hap : ∃ f a, v = .app f a
          · obtain ⟨f, a, rfl⟩ := hap
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok (tagOf_appI T.store_eq hv)] at hga
            simp only [beq_self_eq_true, ↓reduceIte] at hga
            rw [ConLecheX86.Prove.F7.RM.bind_ok (viewApp_appI T.store_eq hv)] at hga
            have hga' : (@getAppArgs RState T.I fuel f >>= fun as =>
                (pure (as ++ [a]) : AM RState (List Handle))) σ = .ok (as, σ') := hga
            obtain ⟨as', σ₂, h1, h2⟩ := bindOkInv hga'
            obtain ⟨-, rfl⟩ := pureOkInv h2
            exact getAppArgs_state80 fuel h1
          · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
            obtain ⟨tg, ht, hne⟩ := tagOf_otherI T.store_eq hv hna
            rw [show fuel + 1 = fuel.succ from rfl, @getAppArgs.eq_2 RState T.I,
              ConLecheX86.Prove.F7.RM.bind_ok ht] at hga
            simp only [beq_iff_eq, hne, ↓reduceIte] at hga
            have hga' : (pure [] : AM RState (List Handle)) σ = .ok (as, σ') := hga
            exact (pureOkInv hga').2

omit [XHost] in
theorem spineLen_run80 {σ σ1 : RState} {e : Handle} {v : Nat × Handle}
    (h : (do
      let h ← @getAppFn RState T.I coreWalkFuel e
      let as ← @getAppArgs RState T.I coreWalkFuel e
      pure (as.length, h) : RM (Nat × Handle)) σ = .ok (v, σ1)) :
    ∃ as : List Handle, @getAppFn RState T.I coreWalkFuel e σ = .ok (v.2, σ) ∧
      @getAppArgs RState T.I coreWalkFuel e σ = .ok (as, σ) ∧ v.1 = as.length ∧ σ1 = σ := by
  obtain ⟨h0, σa, h1, h2⟩ := bindOkInv h
  obtain ⟨as, σb, h3, h4⟩ := bindOkInv h2
  obtain ⟨e1, e2⟩ := pureOkInv h4
  have ea : σa = σ := getAppFn_state80 T coreWalkFuel h1
  subst ea
  have eb : σb = σa := getAppArgs_state80 T coreWalkFuel h3
  subst eb
  subst e1
  subst e2
  exact ⟨as, h1, h3, rfl, rfl⟩

end Model80

/-! ## Small facts of the region -/

omit [XHost] in
/-- A part of the memory may be left out of the assertion (the matching is on the cells the assertion
names). -/
theorem sat_drop80 {m : DataMem} {P X : SepProp} (h : m ⊨ P ∗ X) : m ⊨ P := by
  obtain ⟨hh, ⟨h1, h2, hd, rfl, hp, -⟩, hk⟩ := h
  refine ⟨h1, hp, fun a c hc => hk a c ?_⟩
  show (h1.phys a).or (h2.phys a) = some c
  rw [hc]
  rfl

omit [XHost] in
theorem end_any80 {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
theorem wordsRO_cell80 (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8, sepConj_left_comm]

omit [XHost] in
private theorem addr_idx80 {a ea : BitVec 64} {off : Nat} (hk : (ea - a).toNat = off) (hal : off % 8 = 0) :
    ea = a + BitVec.ofNat 64 (8 * (off / 8)) := by
  rw [X86WP.eq_add_of_toNat hk]; congr 2; omega

omit [XHost] in
/-- A 64-bit load inside a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in80 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {off : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD (off / 8) 0#64) := by
  rw [addr_idx80 hk hal]
  rw [wordsRO_cell80 a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO h

omit [XHost] in
/-- A load of any width at the start of a word of a read-only word list. -/
@[xside] theorem MemRd.of_words64RO_in_low80 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)}
    {off : Nat} {w : Width} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hk : (ea - a).toNat = off) (hal : off % 8 = 0)
    (hoff : off / 8 < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD (off / 8) 0#64).setWidth w.bits) := by
  rw [addr_idx80 hk hal]
  rw [wordsRO_cell80 a ws _ hoff, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts64RO_low h

omit [XHost] in
/-- A slot word just written. -/
theorem getD_set_eq80 (l : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < l.length) :
    (l.set i w).getD i 0#64 = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]

omit [XHost] in
/-- Another slot word is kept. -/
theorem getD_set_ne80 (l : List (BitVec 64)) (i j : Nat) (w : BitVec 64) (h : j ≠ i) :
    (l.set i w).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

omit [XHost] in
/-- A scaled index of 4 as a byte offset. -/
theorem ix4_addr80 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + BitVec.ofNat 64 (4 * n) = a + idx * 4#64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

omit [XHost] in
/-- Eight bytes further. -/
theorem add8_80 (a : BitVec 64) (n : Nat) : a + BitVec.ofNat 64 n + 8#64 = a + BitVec.ofNat 64 (n + 8) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- **Three units of a unit list at once**: unit `j` (the head's header, its tag), unit `j + 1`, unit `j + 2`
(a constant's name), the rest around them. -/
theorem units3_80 (a : BitVec 64) (us : List (BitVec 32)) (j : Nat) (hj : j + 2 < us.length) :
    X86WP.Heap.pointsToWords32 a us = ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ us.getD j 0#32) ∗
      (X86WP.Heap.pointsToWords32 a (us.take j) ∗
        (((a + BitVec.ofNat 64 (4 * j) + 4#64) ↦₃₂ us.getD (j + 1) 0#32) ∗
          (((a + BitVec.ofNat 64 (4 * j) + 8#64) ↦₃₂ us.getD (j + 2) 0#32) ∗
            X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 12#64) (us.drop (j + 3))))) := by
  have h1 : j + 1 < us.length := by omega
  have e : us.drop (j + 1) = us.getD (j + 1) 0#32 :: (us.getD (j + 2) 0#32 :: us.drop (j + 3)) := by
    rw [List.drop_eq_getElem_cons h1]
    rw [show j + 1 + 1 = j + 2 by omega, List.drop_eq_getElem_cons hj, show j + 2 + 1 = j + 3 by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hj,
      Option.getD_some]
  have e8 : a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64 = a + BitVec.ofNat 64 (4 * j) + 8#64 := by
    rw [BitVec.add_assoc]; first | rfl | decide
  have e12 : a + BitVec.ofNat 64 (4 * j) + 8#64 + 4#64 = a + BitVec.ofNat 64 (4 * j) + 12#64 := by
    rw [BitVec.add_assoc]; first | rfl | decide
  rw [X86WP.Heap.WordList.words32_cell a us j (by omega), e, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_cons, e8, e12]

omit [XHost] in
/-- The tag byte of a header unit IS `n`. -/
theorem tag_is80 {us : List (BitVec 32)} {i n tg : Nat} (ht : (us.getD i 0).toNat % 256 = tg)
    (h : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.ofNat 8 n) (hn : n < 256) : tg = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [← ht]
  have e : (us.getD i 0) = (us.getD i 0#32) := rfl
  rw [e]; omega

omit [XHost] in
/-- The tag byte of a header unit is NOT `n`. -/
theorem tag_isnt80 {us : List (BitVec 32)} {i n tg : Nat} (ht : (us.getD i 0).toNat % 256 = tg)
    (h : (BitVec.setWidth 8 (us.getD i 0#32) == BitVec.ofNat 8 n) = false) (hn : n < 256) : tg ≠ n := by
  intro he
  have : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    have e : (us.getD i 0) = (us.getD i 0#32) := rfl
    rw [e] at ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [this] at h
  simp at h

omit [XHost] in
theorem tag_fvar80 {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

omit [XHost] in
theorem tag_const80 {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 4) : ∃ n us, v = .const n us := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

omit [XHost] in
theorem unit2_lo80 {au : List (BitVec 32)} {i a b : Nat} (hf : u64At au (i + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : (BitVec.setWidth 64 (au.getD (i + 2) 0#32)).toNat = a :=
  ConLecheX86.Prove.Store.unit_val (ConLecheX86.Prove.Store.u64At_pack hf ha hb).1 ha

/-- What the names array of the NCTX says of itself: its handles are u32 and it may be read
(`G4.P1.hsRO_eq`'s pure part), read off a memory that holds it. -/
theorem hsRO_facts80 {m : DataMem} {P X : SepProp} {L : BitVec 64} {hs : List Handle} (hm : m ⊨ P)
    (he : P ⊢ HsRO L hs ∗ X) : (∀ a ∈ hs, a < 2 ^ 32) ∧ RdOK L (4 * hs.length) := by
  obtain ⟨hh, hp, -⟩ := sat_drop80 (SepProp.Satisfies.mono he hm)
  rw [hsRO_eq, pure_sepConj] at hp
  exact hp.1

/-- A fact of every memory the assertion admits may be used in the proof of a step. -/
theorem wpS_fact80 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (hf : ∀ m, m ⊨ P → φ) (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s P.Satisfies :=
  fun m hm => h (hf m hm) m hm

/-! ## The region -/

set_option maxHeartbeats 1600000 in
/-- **`ib_nest_pos__app`: the spine, its buffer, and the head's tag**. -/
theorem r_app80 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Nest.PosFileCode.fnIbNestPos k)
    (c nd f : Nat) (hnd : 112 + c ≤ nd)
    (hc : c + 128 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hsl : (ConLecheX86.F2.Prove.F11.spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (ConLecheX86.F2.Prove.F11.G2.spineFillG T c).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (x : ConLecheX86.F2.Prove.F11.IArgs T ConLecheX86.Prove.F11.Nest.NPA) (R : SepProp) (ra : Int64)
    (t : MachineData)
    (u : WAt T) (q : ConLecheX86.Prove.F11.Nest.Pos.SpAt) (fw : List (BitVec 64)) :
    (cuts T c nd f x R ra t).Region ((npCf T nd f).Outcome 0 x R ra t) (.app u q fw) := by
  xenter hk
  obtain ⟨hregs, hwok, hnp, hslot, hfix⟩ := hpre
  have hlen := hslot.len
  have hneed := hfix.need
  have hndc := hfix.ndc
  have hslk := hfix.slack
  have hcsl := hfix.cslack
  have htl := t.regs.rsp.toBitVec.isLt
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hfix.area.guard h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec by rw [hregs.rbp]] at hsr hsw
  have hfb : t.regs.rsp.toBitVec - 104#64 = s.regs.rbp.toBitVec := hregs.rbp.symm
  have hsp : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hregs.rsp, hregs.rbp]
  have hfbn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hregs.rbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hregs.r14]; exact hfix.S
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hregs.r15]; exact hfix.B
  have hw32 := hwok.w32
  have hφt : u.φ ≤ ConLecheX86.Prove.F7.fuelTop := Nat.le_trans hwok.φle hfix.top
  have harea0 : StackArea x.lo (s.regs.rbp.toBitVec - 8#64) := by
    have := hfix.area.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rbp.toBitVec - 8#64 by
      rw [hregs.rbp]; bv_omega] at this
  simp only [PosMem, ConLecheX86.Prove.F11.Nest.Pos.SlotW, hfb, memRegion_zero, emp_sepConj]
  xrun hk
  xcallK2 hsl with (⟨x.S, x.B, x.fe, u.x, u.σ, u.φ, false, x.lo, x.lim, ⟨u.w⟩⟩ :
      ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.E1) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [hsp]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨ConLecheX86.Prove.F7.zx32 hregs.r13 hw32, hwok.live⟩
  case hrep => exact hwok.rep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hslk
  case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, hfbn]; omega
  case hacc => exact hwok.acc
  case hxacc => trivial
  case harea => show StackArea x.lo (s.regs.rsp.toBitVec - 8#64); rw [hsp]; exact harea0
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp, hfbn]; have := hfix.al; omega
  case hdf => exact hregs.df
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibKWC.out_end_of (T := T) (sig := ConLecheX86.Prove.F11.Nest.npSig nd)
      (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns)) (a := x) (t := t)
      (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
      hg' ?_ ?_ hregs.kept ?_))
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15
    · exact end_any80 hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    obtain ⟨as, hgf, hga, hv1, hσ1⟩ := spineLen_run80 T hm1
    subst hσ1
    obtain ⟨hrax1, hrdx1, hlhd⟩ := hres1
    have hwf : u.σ.store.WF := hwok.rep.1.wf
    obtain ⟨hlive, hlenf⟩ := getAppArgs_live80 T hwf _ hga
    have hlen32 : as.length < 2 ^ 32 := ConLecheX86.F2.Prove.F11.Nest.SpineLink146.getAppArgs_len_lt T hwf hga
    have hhd32 : v1.2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwok.rep.1.wf2 hlhd
    have hrax1' : s1.regs.rax.toBitVec.toNat = as.length := by rw [← hv1]; exact hrax1
    have hrdx1' : s1.regs.rdx.toBitVec.toNat = v1.2 := hrdx1
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwok.acc.1.1
    simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
      ConLecheX86.Prove.F7.TowerCell]
    rw [show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14]]
    xrun hk
    · xend
      exact ibKWC.out_end (T := T) (sig := ConLecheX86.Prove.F11.Nest.npSig nd)
        (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns)) (a := x) (t := t)
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        GiveUp.exhausted hregs.r14 hregs.r15 rfl hregs.kept (end_any80 hm (by xent))
    · xend
      exact ibKWC.out_end (T := T) (sig := ConLecheX86.Prove.F11.Nest.npSig nd)
        (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns)) (a := x) (t := t)
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        GiveUp.exhausted hregs.r14 hregs.r15 rfl hregs.kept (end_any80 hm (by xent))
    rename_i _ hr1 hr2
    have hbs := le_round16 (4 * as.length)
    have hbm := round16_mod (4 * as.length)
    have hbs' : round16 (4 * as.length) ≤ 4 * as.length + 15 := by unfold round16; omega
    have hrcx : (s1.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) =
        BitVec.ofNat 64 (round16 (4 * as.length)) := by
      apply BitVec.eq_of_toNat_eq
      rw [and_m16_toNat']
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrax1', round16]
      omega
    have hbN : (BitVec.ofNat 64 (round16 (4 * as.length))).toNat = round16 (4 * as.length) := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    rw [hrcx] at hr2
    have hg1 : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hr1; exact hr1
    have hg2 : round16 (4 * as.length) ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hr2
      rw [hbN, BitVec.toNat_sub] at hr2
      have := x.lim.isLt
      omega
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by rw [hsp]; exact hfbn
    have hbuf : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))).toNat =
        s.regs.rsp.toBitVec.toNat - round16 (4 * as.length) := by
      rw [BitVec.toNat_sub, hbN]; omega
    have hsplit : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)))
        (round16 (4 * as.length)) =
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))) (4 * as.length) ∗
          memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)) +
            BitVec.ofNat 64 (4 * as.length)) (round16 (4 * as.length) - 4 * as.length) := by
      rw [← memRegion_split _ _ _ (by omega)]
      congr 1; omega
    rw [hrcx]
    rw [bufSplit (lo := x.lo) (b := s.regs.rsp.toBitVec) (bs := round16 (4 * as.length)) (by omega)
      (by omega), hsplit]
    refine ConLecheX86.F2.Prove.F11.wpS_callKO T.V (F := ?Fsf) (by xtgt) hsf
      (⟨x.S, x.B, x.fe, x1, u.σ, φ1, false, x.lo, x.lim,
        ⟨u.w, s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)), as⟩⟩ :
          ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.G2.SfA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
        ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, emp_sepConj]
      rw [h14]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨ConLecheX86.Prove.F7.zx32 hregs.r13 hw32, rfl, ?_, hwok.live, hga, ?_⟩
      · show (((fw.set 5 s1.regs.rax.toBitVec).set 6
          (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec))).getD 5 0#64).toNat = as.length
        rw [getD_set_ne80 _ 6 5 _ (by decide), getD_set_eq80 _ 5 _ (by omega)]
        exact hrax1'
      · show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))).toNat + 4 * as.length ≤ 2 ^ 64
        rw [hbuf]; omega
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφt
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hslk
    case hneed =>
      show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))).toNat
      rw [hbuf]; omega
    case hacc => exact hwok.acc.of_geom hgeo1
    case hxacc => trivial
    case hiacc =>
      show WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))) (4 * as.length)
      refine WrOK.within hfix.area.2.2 ?_
      rw [BitVec.toNat_sub, hbuf]
      have := x.lo.isLt
      omega
    case harea =>
      show StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)) - 8#64)
      have := hfix.area.below (n := 112 + round16 (4 * as.length)) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (112 + round16 (4 * as.length)) =
        s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)) - 8#64 by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega] at this
    case hal =>
      show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length))).toNat % 16 = 0
      rw [hbuf]; have := hfix.al; omega
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibKWC.out_end_of (T := T) (sig := ConLecheX86.Prove.F11.Nest.npSig nd)
        (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns)) (a := x) (t := t)
        (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
        hg' ?_ ?_ hregs.kept ?_))
      · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact hregs.r14
      · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact hregs.r15
      · exact end_any80 hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.Prove.F11.Leaf.u32s]
      have hm2' : (Except.ok ((), u.σ) : Except Exit (Unit × RState)) = .ok (v2, σ2) := hm2
      have hσ2 : σ2 = u.σ := (Prod.mk.inj (Except.ok.inj hm2')).2.symm
      subst σ2
      have hrep2' : ConLecheX86.F2.Prove.F7.KRep T.V x.fe x2 u.σ := hrep2
      have hok2 : ConLecheX86.Prove.Store.StoreImgOK2 u.σ.store x2.img := hrep2'.1
      have hgeo' : IGeom T x.x x2 :=
        IGeom.trans T (IGeom.trans T hwok.geo (IGeom.of_kgeom T hgeo1)) (IGeom.of_kgeom T hgeo2)
      have hacc2 : ConLecheX86.F2.Prove.F7.KAcc T.V x.S x.B x2 := (hwok.acc.of_geom hgeo1).of_geom hgeo2
      have henv2 : x2.env = x.x.env := hgeo2.2.2.1.trans (hgeo1.2.2.1.trans hwok.env)
      have hwok' : WOK T x (⟨u.w, u.σ, x2, φ2, u.rt⟩ : WAt T) :=
        ⟨hwok.run, hrep2', hgeo', hacc2, hwok.ext, Nat.le_trans hφ2 (Nat.le_trans hφ1 hwok.φle),
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hwok.ext (hext1.trans hext2) hwok.ext_pk
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk),
          hwok.rtle, hwok.room, hwok.live, hwok.w32, henv2, hwok.occ⟩
      have hspok : SpOK T x t (⟨u.w, u.σ, x2, φ2, u.rt⟩ : WAt T)
          (⟨v1.2, as, s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)),
            round16 (4 * as.length)⟩ : ConLecheX86.Prove.F11.Nest.Pos.SpAt) :=
        { argsRun := hga, hdRun := hgf, notPi := hnp, hdLive := hlhd, live := hlive,
          a32 := fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwok.rep.1.wf2 (hlive a ha),
          len := Nat.le_of_lt hlenf, bs := rfl,
          sp := by
            show s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)) =
              t.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 (round16 (4 * as.length))
            rw [hsp, hfb]
          room := by
            show x.lim.toNat + round16 (4 * as.length) ≤ (t.regs.rsp.toBitVec - 104#64).toNat
            rw [hfb, hfbn]; omega }
      have hslot' : SlotOK T x ((fw.set 5 s1.regs.rax.toBitVec).set 6
          (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec))) :=
        ⟨by simp only [List.length_set]; exact hlen,
          by rw [getD_set_ne80 _ 6 0 _ (by decide), getD_set_ne80 _ 5 0 _ (by decide)]; exact hslot.fuel,
          by rw [getD_set_ne80 _ 6 1 _ (by decide), getD_set_ne80 _ 5 1 _ (by decide)]; exact hslot.kb,
          by rw [getD_set_ne80 _ 6 2 _ (by decide), getD_set_ne80 _ 5 2 _ (by decide)]; exact hslot.e,
          by rw [getD_set_ne80 _ 6 3 _ (by decide), getD_set_ne80 _ 5 3 _ (by decide)]; exact hslot.hi,
          by rw [getD_set_ne80 _ 6 4 _ (by decide), getD_set_ne80 _ 5 4 _ (by decide)]; exact hslot.prog⟩
      have hspslot' : ConLecheX86.Prove.F11.Nest.Pos.SpSlotOK
          (⟨v1.2, as, s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)),
            round16 (4 * as.length)⟩ : ConLecheX86.Prove.F11.Nest.Pos.SpAt) ((fw.set 5 s1.regs.rax.toBitVec).set 6
          (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec))) :=
        ⟨by rw [getD_set_ne80 _ 6 5 _ (by decide), getD_set_eq80 _ 5 _ (by omega)]; exact hrax1',
          by rw [getD_set_eq80 _ 6 _ (by simp only [List.length_set]; omega)];
             exact ConLecheX86.Prove.F7.zx32 hrdx1' hhd32⟩
      simp only [emp_sepConj, sepConj_assoc, IbList]
      generalize hfw : ((fw.set 5 s1.regs.rax.toBitVec).set 6
          (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec))) = fw' at hslot' hspslot' ⊢
      have hfwl : fw'.length = 9 := hslot'.len
      have hb6 : (fw'.getD 6 0#64).toNat = v1.2 := hspslot'.hd
      obtain ⟨vh, hvh⟩ := Option.isSome_iff_exists.1 hlhd
      have hspan : @LE.le Nat _ (v1.2 + 3) x2.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hok2 hvh
      have hi2 : @LT.lt Nat _ (v1.2 + 2) x2.img.us.length := by omega
      have hha : x.B + BitVec.ofNat 64 (4 * v1.2) = s.regs.r15.toBitVec + fw'.getD 6 0#64 * 4#64 := by
        rw [← h15]; exact ix4_addr80 _ _ _ hb6
      have hBr : RdOK x.B (4 * x2.img.us.length) := RdOK.of_wr hacc2.1.2.1
      have hrdB : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15]; exact hBr
      have hrd0 : RdOK (s.regs.r15.toBitVec + fw'.getD 6 0#64 * 4#64) 4 := by
        rw [← hha]; exact hBr.sub _ _ (by omega)
      have hrd2 : RdOK (s.regs.r15.toBitVec + fw'.getD 6 0#64 * 4#64 + 8#64) 4 := by
        rw [← hha, add8_80]; exact hBr.sub _ _ (by omega)
      have htag := ConLecheX86.F2.Prove.F11.viewE_tag hok2.arena hvh
      have hk32 := hfix.k32
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2]
      rw [units3_80 x.B x2.img.us v1.2 hi2, hha]
      clear hm1 hm2 hm2' hres2 hrax1 hrdx1 hrax1' hrdx1' hgf hga hext1 hext2 hrep1 hrep2 hgeo1 hgeo2 hbs hbm hbs'
        hrcx hbN hg1 hg2 hspn hbuf hsplit hr1 hr2 hlive hlenf harea0 hneed hndc hslk hcsl htl h104
      xstep 3
      · have h2 : ConLecheX86.Prove.Store.tagOf (.e vh) = 2 := by
          first
            | exact tag_is80 htag ‹BitVec.setWidth 8 (x2.img.us.getD v1.2 0#32) = 2#8› (by decide)
            | exact tag_is80 htag (by assumption) (by decide)
        obtain ⟨i, ty, rfl⟩ := tag_fvar80 h2
        xcut (Cut.hole (⟨u.w, u.σ, x2, φ2, u.rt⟩ : WAt T)
          (⟨v1.2, as, s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)),
            round16 (4 * as.length)⟩ : ConLecheX86.Prove.F11.Nest.Pos.SpAt) i fw')
        · exact ⟨⟨rfl, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, rfl, hregs.kept⟩,
            hwok', hspok, ⟨ty, hvh⟩, hslot', hspslot', hfix, hb6⟩
        · refine SepProp.Satisfies.mono ?_ hm
          simp only [PosMem, ConLecheX86.Prove.F11.Nest.Pos.SlotW, ConLecheX86.Prove.F11.Nest.Pos.SpineBuf,
            ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, memRegion_zero, emp_sepConj]
          rw [units3_80 x.B x2.img.us v1.2 hi2, hha, hfb]
          xent
        · simp only [posMeas, lex, mW]; omega
      · have hn2 : ConLecheX86.Prove.Store.tagOf (.e vh) ≠ 2 := by
          first
            | exact tag_isnt80 htag ‹(BitVec.setWidth 8 (x2.img.us.getD v1.2 0#32) == 2#8) = false› (by decide)
            | exact tag_isnt80 htag (by assumption) (by decide)
        simp only [PosRecs, NctxFix]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm]
        refine ConLecheX86.Prove.F11.Nest.Pos.wpS_sepExists fun cw =>
          ConLecheX86.Prove.F11.Nest.Pos.wpS_pureL fun hcw => ?_
        refine wpS_fact80 (fun m hm => hsRO_facts80 (L := cw.getD 1 0#64) (hs := x.a.ctx.names)
          (X := ?nfr80) hm (by xent)) fun hnames => ?_
        have hrdC : RdOK s.regs.rbx.toBitVec 88 := by rw [hregs.rbx]; exact hcw.2.2.2.2.2.2.2.2.2.2.2.2
        have hclose : ((s.regs.rbx.toBitVec ↦₆₄ᵣ* cw) ∗ LpsRO (cw.getD 2 0#64) x.a.ctx.lps ∗
            HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs ∗
            HsRO (cw.getD 6 0#64) (x.a.ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) x.a.nh) ⊢
            ConLecheX86.Prove.F11.Nest.Pos.NctxRest x.a.C x.a.ctx x.a.nh (cw.getD 1 0#64) := by
          rw [hregs.rbx, ConLecheX86.Prove.F11.Nest.Pos.NctxRest]
          refine Entails.sepExists_right cw ?_
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcw
          exact Entails.pure_right ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, rfl⟩
            (entails_refl _)
        have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64))).toNat =
            x.a.ctx.names.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
            have := (BitVec.setWidth 32 (cw.getD 0 0#64)).isLt; omega)]
          exact hcw.2.1
        rw [show (x.a.C ↦₆₄ᵣ* cw) = (s.regs.rbx.toBitVec ↦₆₄ᵣ* cw) by rw [hregs.rbx]]
        xrun hk
        · xend
          exact ibKWC.out_end (T := T) (sig := ConLecheX86.Prove.F11.Nest.npSig nd)
            (wpre := fun y => NsCells y.C y.ns) (w := nestW T (·.ns)) (a := x) (t := t)
            (m := fun y fe => @nestPosF2 RState T.I y.mode fe y.ctx y.fuel y.prog y.dep y.kb y.e y.ns)
            GiveUp.reject hregs.r14 hregs.r15 rfl hregs.kept (end_any80 hm (by xent))
        · have h4 : ConLecheX86.Prove.Store.tagOf (.e vh) = 4 := by
            first
              | exact tag_is80 htag ‹BitVec.setWidth 8 (x2.img.us.getD v1.2 0#32) = 4#8› (by decide)
              | exact tag_is80 htag (by assumption) (by decide)
          obtain ⟨n, lu, rfl⟩ := tag_const80 h4
          have hfl : u64At x2.img.us (v1.2 + 2) = pack n lu :=
            ConLecheX86.F2.Prove.F11.viewE_fields hok2.arena hvh
          have hn := hwf.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hvh) n (by simp [Node.kids])
          have hlu := hwf.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hvh) lu (by simp [Node.kids])
          have hn32 : n < 2 ^ 32 := Nat.lt_trans hn hhd32
          have hlu32 : lu < 2 ^ 32 := Nat.lt_trans hlu hhd32
          have hw1 : (BitVec.setWidth 64 (x2.img.us.getD (v1.2 + 2) 0#32)).toNat = n :=
            unit2_lo80 hfl hn32 hlu32
          have hw1' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x2.img.us.getD (v1.2 + 2) 0#32))).toNat = n := by
            rw [BitVec.setWidth_eq]; exact hw1
          xcut (Cut.mem (⟨u.w, u.σ, x2, φ2, u.rt⟩ : WAt T)
            (⟨v1.2, as, s.regs.rsp.toBitVec - BitVec.ofNat 64 (round16 (4 * as.length)),
              round16 (4 * as.length)⟩ : ConLecheX86.Prove.F11.Nest.Pos.SpAt) n lu 0 (cw.getD 1 0#64) fw')
          · refine ⟨⟨rfl, hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14, hregs.r15, rfl, hregs.kept⟩,
              hwok', hspok, hvh, ⟨Nat.zero_le _, by simp⟩, hslot', hspslot', hfix, ?_, ?_, ?_, ?_,
              ⟨hnames.1, hnames.2⟩⟩
            · first | rfl | simp
            · first | exact hw1 | exact hw1' | simpa using hw1
            · first | rfl | simp
            · first | exact hrdx | simpa using hrdx
          · refine SepProp.Satisfies.mono ?_ hm
            simp only [PosMemN, PosRecsN, ConLecheX86.Prove.F11.Nest.Pos.SlotW,
              ConLecheX86.Prove.F11.Nest.Pos.SpineBuf, ConLecheX86.F2.Prove.F7.KCells,
              ConLecheX86.Prove.Store.StoreCells2, memRegion_zero, emp_sepConj]
            rw [units3_80 x.B x2.img.us v1.2 hi2, hha, hfb]
            refine entails_trans (Q := ((s.regs.rbx.toBitVec ↦₆₄ᵣ* cw) ∗ LpsRO (cw.getD 2 0#64) x.a.ctx.lps ∗
                HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs ∗
                HsRO (cw.getD 6 0#64) (x.a.ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) x.a.nh) ∗ ?fr80)
              ?en80a (entails_trans (sepConj_mono_left hclose) ?en80b)
            case en80a => xent
            case en80b => xent
          · simp only [posMeas, lex, mW]; omega

end ConLecheX86.F2.Prove.F11.Nest.Pos
