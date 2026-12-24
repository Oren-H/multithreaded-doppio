import ConLecheX86.F2.Prove.F7.StructEtaCert
import ConLecheX86.F2.Prove.F7.Spine
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.M3c.Defeq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt BitIs)
open ConLecheX86.F2.Prove.Env (EnvRep nw)

namespace ConLecheX86.F2.Prove.F7.StuckIrrel
open_if_ns ConLecheX86.Prove

/-! ## The model's run -/

/-- The answer of `plainCtorH` for a spine with head `h` and `k` arguments. -/
def plainOf (fe : EnvV) (st : Store) (h k : Nat) : Bool :=
  match st.viewE? h with
  | some (.const c us) =>
    match fe.base.findH st c with
    | some (.ctorInfo cv np nf T) =>
      decide (k = np + nf ∧ st.lsLen? us = some cv.lps.length) &&
        match fe.base.findH st T with
        | some (.indInfo _ caps) => caps.neverZero && !caps.eta
        | _ => false
    | _ => false
  | _ => false

theorem get_run {β : Type} {f : RState → RM β} {σ : RState} : (get >>= f) σ = f σ σ := rfl

theorem lsLen_run {σ : RState} {us n : Nat} (h : σ.store.lsLen? us = some n) : lsLen us σ = .ok (n, σ) := by
  show (match σ.store.lsLen? us with | some x => (Pure.pure x : RM Nat) | none => throw Stop.exhausted) σ = _
  rw [h]; rfl

/-- **The model's run**: the state is untouched, the answer is `plainOf`. -/
theorem plainCtor_run {fe : EnvV} {σ : RState} {e h k : Nat} {v : NodeE} (hh : Red.appFnS σ.store e = some h) (hk : Red.numArgsS σ.store e 0 = some k)
    (hv : σ.store.viewE? h = some v) (hls : ∀ c us, v = .const c us → ∃ L, σ.store.viewLs? us = some L) : plainCtorH fe e σ = .ok (plainOf fe σ.store h k, σ) := by
  have h1 : headViewH e σ = .ok (v, σ) := Spine.hv_run hh hv
  unfold plainCtorH plainOf
  rw [RM.bind_ok h1, hv]
  cases v with
  | const c us =>
    obtain ⟨L, hL⟩ := hls c us rfl
    have hl : σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
    dsimp only
    rw [get_run]
    cases hc : fe.base.findH σ.store c with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo cv np nf T =>
        dsimp only
        have hk' : Red.numArgs e σ = .ok (k, σ) := Spine.readS_run (f := fun x => Red.numArgsS x e 0) hk
        rw [RM.bind_ok hk', RM.bind_ok (lsLen_run hl)]
        by_cases hq : k = np + nf ∧ L.length = cv.lps.length
        · rw [if_pos hq]
          have hq' : k = np + nf ∧ σ.store.lsLen? us = some cv.lps.length := ⟨hq.1, by rw [hl, hq.2]⟩
          rw [decide_eq_true hq', Bool.true_and, get_run]
          cases hT : fe.base.findH σ.store T with
          | none => rfl
          | some cT => cases cT <;> rfl
        · rw [if_neg hq]
          have hq' : ¬ (k = np + nf ∧ σ.store.lsLen? us = some cv.lps.length) := fun h' => hq ⟨h'.1, by have := h'.2; rw [hl] at this; exact Option.some.inj this⟩
          rw [decide_eq_false hq', Bool.false_and]
          rfl
      | _ => rfl
  | _ => rfl

theorem pair_first {fe : EnvV} {σ : RState} {a b : Nat} (h : plainCtorH fe a σ = .ok (false, σ)) : plainPairH fe a b σ = .ok (false, σ) := by
  unfold plainPairH; rw [RM.bind_ok h]; rfl

theorem pair_second {fe : EnvV} {σ : RState} {a b : Nat} {r : Bool} (h : plainCtorH fe a σ = .ok (true, σ)) (h2 : plainCtorH fe b σ = .ok (r, σ)) :
    plainPairH fe a b σ = .ok (r, σ) := by
  unfold plainPairH; rw [RM.bind_ok h]; exact h2

/-- A level list that decodes is a list node. -/
theorem ls_of_dec {st : Store} {us : Nat} (h : (st.decodeLs us).isSome) : ∃ L, st.viewLs? us = some L := by
  obtain ⟨Ls, hL⟩ := Option.isSome_iff_exists.mp h
  unfold Store.decodeLs at hL
  cases hv : st.viewLs? us with
  | none => rw [hv] at hL; cases hL
  | some L => exact ⟨L, rfl⟩

/-- A level list's word: its length. -/
theorem ls_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} {L : List Handle} (h : st.viewLs? us = some L) :
    u64At img.us (us + 2) = BitVec.ofNat 64 L.length ∧ us + 4 + L.length ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  have hn : st.node? us = some (.ls L) := by
    unfold Store.viewLs? at h
    split at h
    · rename_i L' hL; cases h; exact hL
    · cases h
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 + L.length ≤ (Node.ls L).units := by simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]; omega
  exact ⟨hF.1, by simp only [Handle] at h1 ⊢; omega, ConLecheX86.F2.Prove.Env.ws_cap_nat hok⟩

/-! ## A constant's record by its name's link -/

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Nat} {v : NodeN}

theorem link_none (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n = 0) : V.base.findH st n = none :=
  ConLecheX86.F2.Prove.Env.findH_none hr hn hw

theorem link_some (hr : EnvRep st V img e) (hn : st.node? n = some (.n v)) (hw : nw img.us n ≠ 0) :
    ∃ c, V.base.findH st n = some c ∧ V.findV st n = some c ∧ CRecOK e.ews e.et (nw img.us n) c := by
  obtain ⟨c, h1, h2⟩ := ConLecheX86.F2.Prove.Env.findV_P hr hn hw
  refine ⟨c, ?_, h1, h2⟩
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hjn := ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j hjn).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV at h1
  rw [hovl] at h1
  exact h1

/-! ## The loads -/

/-- The low byte of a live expression node's header is its tag. -/
theorem tag8 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE} (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have h1 := congrArg BitVec.toNat (StructEtaCert.tag_valS har hv)
  apply BitVec.eq_of_toNat_eq
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have h2 := (BitVec.setWidth 8 (us.getD h 0#32)).isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  rw [BitVec.toNat_ofNat]
  omega

/-- A load of at most four bytes at unit `j` of the arena, the address as the text computes it. -/
theorem unit_rd {P F : SepProp} {B idx ea : BitVec 64} {us : List (BitVec 32)} {j : Nat} {w : Width} (h : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (c : Nat)
    (hea : ea = B + idx * 4#64 + BitVec.ofNat 64 (4 * c)) (hj : idx.toNat + c = j) (hb : j < us.length) (hw : w.bytes ≤ 4) :
    X86WP.MemRd (Satisfies P) ea w ((us.getD j 0#32).setWidth w.bits) := by
  subst hea
  rw [WordList.ix4_addr B idx (4 * c) (by omega), show idx.toNat + 4 * c / 4 = j by omega]
  rw [WordList.words32_cell B us _ hb, sepConj_assoc] at h
  exact MemRd.of_pts32_low h hw

/-- The two units `j`, `j + 1` as one word. -/
theorem pair_rd {P F : SepProp} {B idx ea : BitVec 64} {us : List (BitVec 32)} {j : Nat} (h : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (c : Nat)
    (hea : ea = B + idx * 4#64 + BitVec.ofNat 64 (4 * c)) (hj : idx.toNat + c = j) (hb : j + 1 < us.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At us j) := by
  subst hea
  rw [WordList.ix4_addr B idx (4 * c) (by omega), show idx.toNat + 4 * c / 4 = j by omega]
  rw [ConLecheX86.F2.Flush.Rehash.words32_pair B us j hb, sepConj_assoc] at h
  exact MemRd.of_pts64 h

theorem unit_ok [XHost] {B idx ea : BitVec 64} {N j : Nat} (h : RdOK B (4 * N)) (c m : Nat) (hea : ea = B + idx * 4#64 + BitVec.ofNat 64 (4 * c)) (hj : idx.toNat + c = j)
    (hb : 4 * j + m ≤ 4 * N) : RdOK ea m := by
  subst hea
  rw [WordList.ix4_addr B idx (4 * c) (by omega), show idx.toNat + 4 * c / 4 = j by omega]
  exact h.sub (4 * j) m hb

/-- The low half (or its bytes) of word `o` of the environment. -/
theorem word_lo {P F : SepProp} {E idx ea : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width} (h : P ⊢ (E ↦₆₄* ws) ∗ F) (c : Nat)
    (hea : ea = E + idx * 8#64 + BitVec.ofNat 64 (8 * c)) (hj : idx.toNat + c = o) (hb : o < ws.length) (hN : 8 * ws.length ≤ 2 ^ 64) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD o 0#64).setWidth w.bits) := by
  have hi := idx.isLt
  have hk : (ea - E).toNat = 8 * o := by
    subst hea
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have h1 := ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := w) h hk (by omega) (by omega)
  rwa [show 8 * o / 8 = o by omega] at h1

/-- The high half of word `o` of the environment. -/
theorem word_hi {P F : SepProp} {E idx ea : BitVec 64} {ws : List (BitVec 64)} {o : Nat} (h : P ⊢ (E ↦₆₄* ws) ∗ F) (c : Nat)
    (hea : ea = E + idx * 8#64 + BitVec.ofNat 64 (8 * c + 4)) (hj : idx.toNat + c = o) (hb : o < ws.length) (hN : 8 * ws.length ≤ 2 ^ 64) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD o 0#64 >>> 32).setWidth 32) := by
  have hi := idx.isLt
  have hk : (ea - E).toNat = 8 * o + 4 := by
    subst hea
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have h1 := ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) h hk (by omega) (by simp only [Width.bytes]; omega) (by omega)
  rwa [show (8 * o + 4) / 8 = o by omega, show 8 * ((8 * o + 4) % 8) = 32 by omega] at h1

theorem word_ok [XHost] {E idx ea : BitVec 64} {N : Nat} (h : WrOK E (8 * N)) (d m : Nat) (hea : ea = E + idx * 8#64 + BitVec.ofNat 64 d)
    (hb : 8 * idx.toNat + d + m ≤ 8 * N) : RdOK ea m := by
  have e1 : ea = E + BitVec.ofNat 64 (8 * idx.toNat + d) := by
    subst hea
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e1]
  exact RdOK.of_wr (h.sub _ m hb)

/-- A mask, byte by byte. -/
theorem land_step {a b x y : Nat} (ha : a < 256) (hb : b < 256) : (a + 256 * x) &&& (b + 256 * y) = (a &&& b) + 256 * (x &&& y) := by
  have h1 : ∀ {c z : Nat}, c < 256 → c + 256 * z = z <<< 8 ||| c := fun {c z} hc => by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show c < 2 ^ 8 from hc), Nat.shiftLeft_eq]; omega
  have hab : a &&& b < 256 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  rw [h1 ha, h1 hb, h1 hab]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : 8 ≤ i
  · have ha' : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (show 0 < 2 by decide) hi))
    have hb' : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (show 0 < 2 by decide) hi))
    simp [hi, ha', hb']
  · simp [hi]

/-- The kind's byte with the two bits above it, as the text tests them. -/
theorem mask_word (w : BitVec 64) : (BitVec.setWidth 32 w &&& 196863#32 = 131076#32) ↔ fld w 0 8 = 4 ∧ fld w 16 1 = 0 ∧ fld w 17 1 = 1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  obtain ⟨n, hn⟩ : ∃ n, n = w.toNat := ⟨_, rfl⟩
  have e1 : n % 2 ^ 32 = n % 256 + 256 * (n / 256 % 256 + 256 * (n / 65536 % 256 + 256 * (n / 16777216 % 256))) := by omega
  have e2 : (196863 % 2 ^ 32 : Nat) = 255 + 256 * (0 + 256 * (3 + 256 * 0)) := by decide
  have e3 : n % 256 &&& 255 = n % 256 := by rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e4 : n / 65536 % 256 &&& 3 = n / 65536 % 4 := by rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [← hn, e1, e2, land_step (by omega) (by decide), land_step (by omega) (by decide), land_step (by omega) (by decide), e3, e4, Nat.and_zero, Nat.and_zero]
  simp only [ConLecheX86.Prove.Store.fld, ← hn]
  omega

/-- The family's word: the kind's byte 'inductive' with the bits 'never a proposition' set and 'structure law' clear. -/
theorem fam_word {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) :
    (BitVec.setWidth 32 (ws.getD o 0#64) &&& 196863#32 = 131076#32) ↔ ∃ cv caps, c = .indInfo cv caps ∧ (caps.neverZero && !caps.eta) = true := by
  rw [mask_word]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨cv, caps, rfl⟩ := StructEtaCert.kind4 hc h1
    obtain ⟨-, -, -, -, -, he, hz, -⟩ := hc
    refine ⟨cv, caps, rfl, ?_⟩
    have he' : fld (ws.getD o 0#64) 16 1 = caps.eta.toNat := he
    have hz' : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hz
    have h4 : caps.eta = false := by
      cases h : caps.eta with
      | false => rfl
      | true => rw [h2, h] at he'; exact absurd he' (by decide)
    have h5 : caps.neverZero = true := by
      cases h : caps.neverZero with
      | true => rfl
      | false => rw [h3, h] at hz'; exact absurd hz' (by decide)
    rw [h4, h5]; rfl
  · rintro ⟨cv, caps, rfl, h⟩
    obtain ⟨-, -, -, -, hk, he, hz, -⟩ := hc
    have he' : fld (ws.getD o 0#64) 16 1 = caps.eta.toNat := he
    have hz' : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hz
    obtain ⟨h5, h4⟩ : caps.neverZero = true ∧ caps.eta = false := by
      cases h4 : caps.eta <;> cases h5 : caps.neverZero <;> rw [h4, h5] at h <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)
    refine ⟨hk, ?_, ?_⟩
    · rw [he', h4]; rfl
    · rw [hz', h5]; rfl

end ConLecheX86.F2.Prove.F7.StuckIrrel
