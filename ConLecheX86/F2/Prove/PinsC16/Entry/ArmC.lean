import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Gen.HideBV
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16 ConLecheX86.Prove.PinsC16.Entry
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK TabDec WholeNext decodeN_old decodeN_top_name intern_decl intern_ext name_word_lt node_of_viewN node_span pnBlobC pnEntryC pnIdnameC viewN_of_decodeN whole_of_bvar whole_of_gen whole_of_hot whole_of_llist whole_of_mkApp whole_of_mkLam whole_of_mkPi
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

namespace ArmC

/-! ## M6's reader of the `c` arguments -/

theorem lit_comma : lit "," = [44] := by unfold lit; decide +kernel
theorem lit_lbr : lit "[" = [91] := by unfold lit; decide +kernel
theorem lit_rbr : lit "]" = [93] := by unfold lit; decide +kernel

/-- `strip` leaves a suffix. -/
theorem strip_len : ∀ {p xs ys : List UInt8}, strip p xs = some ys → ys.length ≤ xs.length
  | [], xs, ys, h => by
    simp only [strip, Option.some.injEq] at h
    subst h; exact Nat.le_refl _
  | p :: ps, x :: xs, ys, h => by
    simp only [strip] at h
    split at h
    · have := strip_len h
      simp only [List.length_cons]; omega
    · cases h
  | _ :: _, [], _, h => by simp [strip] at h

theorem digits_len : ∀ (acc : Nat) (xs : List UInt8), (digits acc xs).2.length ≤ xs.length
  | acc, x :: xs => by
    simp only [digits]
    split
    · have := digits_len (acc * 10 + (x.toNat - 48)) xs
      simp only [List.length_cons]; omega
    · exact Nat.le_refl _
  | acc, [] => by simp [digits]

theorem rdNat_len {xs ys : List UInt8} {n : Nat} (h : rdNat xs = some (n, ys)) : ys.length ≤ xs.length := by
  match xs, h with
  | x :: xs, h =>
    simp only [rdNat] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          simp only [List.length_cons]; omega
        · cases h
      · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [List.length_cons]; omega
      · split at h
        · simp only [Option.some.injEq] at h
          have := digits_len (x.toNat - 48) xs
          rw [h] at this
          simp only [List.length_cons]; simp only at this; omega
        · cases h

theorem rdRef_len {xs ys : List UInt8} {r : PRef} (h : rdRef xs = some (r, ys)) : ys.length ≤ xs.length := by
  unfold rdRef at h
  split at h
  · rename_i r' hs
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact strip_len hs
  · split at h
    · rename_i r' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact strip_len hs
    · obtain ⟨⟨n, zs⟩, hn, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact rdNat_len hn

/-- More fuel gives the same reading. -/
theorem rdRefsTailF_mono : ∀ {f f' : Nat} {ys : List UInt8} {v : List PRef × List UInt8},
    rdRefsTailF f ys = some v → f ≤ f' → rdRefsTailF f' ys = some v
  | 0, _, _, _, h, _ => by simp [rdRefsTailF] at h
  | f + 1, f' + 1, y :: ys, v, h, hf => by
    simp only [rdRefsTailF] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ite_true]; exact h
    · rename_i hy
      simp only [hy, Bool.false_eq_true, ite_false]
      split at h
      · rename_i hy'
        simp only [hy', ite_true]
        split at h
        · obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp h
          rw [rdRefsTailF_mono hw (by omega)]
          exact he ▸ rfl
        · cases h
      · cases h
  | f + 1, 0, _, _, _, hf => by omega
  | f + 1, _ + 1, [], _, h, _ => by simp [rdRefsTailF] at h

/-- The loop's step at a comma: the references after the comma, behind the one just read. -/
theorem refs_comma {A B : List UInt8} {r : PRef} {n : Nat} (hr : rdRef A = some (r, A.drop n))
    (hA : A.drop n = 44 :: B) {rs : List PRef} {zs : List UInt8} (hB : refsFrom B = some (rs, zs)) :
    refsFrom A = some (r :: rs, zs) := by
  unfold refsFrom at hB ⊢
  obtain ⟨⟨r2, z2⟩, h2, hB⟩ := Option.bind_eq_some_iff.mp hB
  obtain ⟨⟨rs2, zs2⟩, h3, hB⟩ := Option.bind_eq_some_iff.mp hB
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hB
  obtain ⟨rfl, rfl⟩ := hB
  have hl := rdRef_len h2
  have h3' : rdRefsTailF (B.length + 1) z2 = some (rs2, zs2) := rdRefsTailF_mono h3 (by omega)
  simp only [hr, hA, Option.bind_eq_bind, Option.bind_some, List.length_cons]
  simp only [rdRefsTailF, show ((44 : UInt8) == 93) = false from rfl, Bool.false_eq_true, ite_false,
    show ((44 : UInt8) == 44) = true from rfl, ite_true, h2]
  rw [h3']
  rfl

/-- The loop's step at a `]`: the list ends with the reference just read. -/
theorem refs_close {A C : List UInt8} {r : PRef} {n : Nat} (hr : rdRef A = some (r, A.drop n))
    (hA : A.drop n = 93 :: C) : refsFrom A = some ([r], C) := by
  unfold refsFrom
  simp only [hr, hA, Option.bind_eq_bind, Option.bind_some, List.length_cons, rdRefsTailF,
    show ((93 : UInt8) == 93) = true from rfl, ite_true]
  rfl

/-- M6's reader of the `c` arguments after the name REF and `,[`. -/
theorem rdArgs_c {X D : List UInt8} {nr : PRef} {n0 : Nat} (hr : rdRef X = some (nr, X.drop n0))
    (hX : X.drop n0 = 44 :: 91 :: D) :
    rdArgs "c" (44 :: X) = (rdRefs (91 :: D)).bind fun p =>
      (strip (lit "]") p.2).map fun zs => (PEnt.c nr p.1, zs) := by
  simp (config := { decide := true }) only [rdArgs]
  simp only [cRef, lit_comma, strip, show ((44 : UInt8) == 44) = true from rfl, ite_true, hr, hX,
    Option.bind_eq_bind, Option.bind_some, ite_false]

/-- The `c` arm when `]` follows `,[` at once: the empty level list. -/
theorem rdRefs_nil {E : List UInt8} : rdRefs (91 :: 93 :: E) = some ([], E) := by
  simp only [rdRefs, lit_lbr, lit_rbr, strip, show ((91 : UInt8) == 91) = true from rfl,
    show ((93 : UInt8) == 93) = true from rfl, ite_true, Option.bind_eq_bind, Option.bind_some]

/-- The `c` arm when no `]` follows `,[`: the nonempty reader. -/
theorem rdRefs_cons {D : List UInt8} (hD : strip (lit "]") D = none) : rdRefs (91 :: D) = refsFrom D := by
  simp only [rdRefs, lit_lbr, strip, show ((91 : UInt8) == 91) = true from rfl, ite_true,
    Option.bind_eq_bind, Option.bind_some, hD]
  rfl

/-! ## Lines and bytes (copies of `ArmNat`'s, H4) -/

/-- No LF in the first `a` bytes and in the `b` bytes after them: none in the first `a + b`. -/
theorem noLF_add {L : List (BitVec 8)} {a b : Nat} (h1 : 0x0A#8 ∉ L.take a) (h2 : 0x0A#8 ∉ (L.drop a).take b) :
    0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 h
  · exact h2 h

/-- The line invariant's LF lies after a run of `m` bytes without one, and 7 bytes follow it. -/
theorem lt_len_of_noLF {L : List (BitVec 8)} {m : Nat} (hL : LineInv L) (h : 0x0A#8 ∉ L.take m) :
    m + 8 ≤ L.length := by
  obtain ⟨⟨e, he, he8⟩, -⟩ := hL
  have hel : e < L.length := by omega
  rcases Nat.lt_or_ge e m with h1 | h1
  · exfalso
    apply h
    rw [List.mem_iff_getElem]
    refine ⟨e, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take]
    rw [List.getElem?_eq_getElem hel] at he
    exact Option.some.inj he
  · omega

/-- The line after `n` bytes without a LF. -/
theorem line_drop_eq {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    (line L).drop n = line (L.drop n) := by
  rw [line_take_drop h hn, List.drop_append]
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; omega
  rw [hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- A byte read as the 8-bit word of a one-byte list, at `i`. -/
theorem byte_of_wob {L : List (BitVec 8)} {i : Nat} {b : BitVec 8} (hi : i < L.length)
    (h : wordOfBytes Width.W8 (List.take 1 (L.drop i)) = b) : L[i] = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← wob8_at hi, h]

/-- No LF in the first `j` bytes and none at `j`: none in the first `j + 1`. -/
theorem noLF_succ {L : List (BitVec 8)} {j : Nat} (h : 0x0A#8 ∉ L.take j) (hj : j < L.length)
    (hne : L[j] ≠ 0x0A#8) : 0x0A#8 ∉ L.take (j + 1) := by
  refine noLF_add h ?_
  rw [take1_of_lt hj]
  simp only [List.mem_singleton]
  exact fun e => hne e.symm

/-- The line at a byte `b` that is not a LF: `b`, then the line after it. -/
theorem line_at {L : List (BitVec 8)} {j : Nat} {b : UInt8} (hj : j < L.length) (hb : L[j] = b.toBitVec)
    (hne : b ≠ 10) : line (L.drop j) = b :: line (L.drop (j + 1)) := by
  have hne' : L[j] ≠ 0x0A#8 := by
    rw [hb]; intro h; apply hne; exact UInt8.toBitVec_inj.mp (by rw [h]; rfl)
  rw [line_of_ne hj hne', hb]

/-- A machine handle with a sort above it: `r ||| (c << 32)` is the slot word `pack h c`. -/
theorem or_pack {r : BitVec 64} {h : Nat} (c : Nat) (hr : r.toNat = h) (hh : h < 2 ^ 32) (hc : c < 2 ^ 32) :
    r ||| BitVec.ofNat 64 (c * 2 ^ 32) = pack h c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, hr, BitVec.toNat_ofNat, pack, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c * 2 ^ 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h + c * 2 ^ 32 < 2 ^ 64),
    Nat.or_comm, ← Nat.shiftLeft_eq, Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt hh]

/-- The slot word of an expression handle. -/
theorem or_slotE {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    r ||| 12884901888#64 = slotOf (.e h) :=
  or_pack 3 hr hh (by decide)

/-- The table with one more expression entry that decodes. -/
theorem tabDec_pushE {st : Store} {tab : Array HVal} {h : Handle} (ht : TabDec st tab)
    (hd : (st.decodeE h).isSome = true) : TabDec st (tab.push (.e h)) := by
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j tab.size with h1 | h1
  · rw [Array.getElem_push_lt h1]; exact ht j h1
  · have e : j = tab.size := by omega
    subst e
    rw [Array.getElem_push_eq]
    exact hd

/-- `a.ult n` as a fact on `a.toNat`. -/
theorem ult_lt {a : BitVec 64} {n : Nat} (h : a.ult (BitVec.ofNat 64 n) = true) (hn : n < 2 ^ 64) :
    a.toNat < n := by
  have := of_decide_eq_true h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this

/-! ## Handles -/

/-- A level handle that decodes is below `2^32`. -/
theorem lvl_lt {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeL h).isSome = true) : h < 2 ^ 32 := by
  cases hv : st.viewL? h with
  | none =>
    have h0 : st.decodeL h = none := by rw [Store.decodeL.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w =>
    unfold Store.viewL? at hv
    split at hv
    · rename_i v hn
      exact (handle_bounds hwf hn).2
    · cases hv

/-- A name handle that decodes is below `2^32`. -/
theorem name_lt {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeN h).isSome = true) : h < 2 ^ 32 := by
  obtain ⟨w, hw⟩ := viewN_of_decodeN hd
  exact (handle_bounds hwf (node_of_viewN hw)).2

/-! ## `mapM` over the level REFs -/

theorem mapM_cons_some {α β : Type} {f : α → Option β} {u : α} {us : List α} {hs : List β}
    (e : (u :: us).mapM f = some hs) : ∃ b bs, f u = some b ∧ us.mapM f = some bs ∧ hs = b :: bs := by
  cases hf : f u with
  | none => simp [List.mapM_cons, hf] at e
  | some b =>
    cases hm : us.mapM f with
    | none => simp [List.mapM_cons, hf, hm] at e
    | some bs =>
      simp [List.mapM_cons, hf, hm] at e
      exact ⟨b, bs, rfl, rfl, e.symm⟩

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {us : List α} {hs : List β}, us.mapM f = some hs → ∀ h ∈ hs, ∃ u, f u = some h
  | [], hs, e => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e
    subst e
    intro h hh
    cases hh
  | u :: us, hs, e => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some e
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ⟨u, hb⟩
    · exact mapM_mem hbs h hh

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {us : List α} {hs : List β}, us.mapM f = some hs → hs.length = us.length
  | [], hs, e => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e
    subst e
    rfl
  | u :: us, hs, e => by
    obtain ⟨b, bs, -, hbs, rfl⟩ := mapM_cons_some e
    simp only [List.length_cons, mapM_length hbs]

theorem mapM_snoc {α β : Type} {f : α → Option β} {r : α} {h : β} (hr : f r = some h) :
    ∀ {us : List α} {hs : List β}, us.mapM f = some hs → (us ++ [r]).mapM f = some (hs ++ [h])
  | [], hs, e => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at e
    subst e
    simp [List.mapM_cons, hr]
  | u :: us, hs, e => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_some e
    have ih := mapM_snoc hr hbs
    simp [List.mapM_cons, hb, ih]

/-! ## PNLL -/

/-- The cells after one more level handle at index `|hs|`. -/
theorem ll_set_facts {ll : List (BitVec 32)} {hs : List Handle} {h : Handle} (hk : hs.length < ll.length)
    (hll : ∀ j (hj : j < hs.length), ll.getD j 0 = BitVec.ofNat 32 hs[j]) :
    ∀ j (hj : j < (hs ++ [h]).length),
      (ll.set hs.length (BitVec.ofNat 32 h)).getD j 0 = BitVec.ofNat 32 (hs ++ [h])[j] := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j hs.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      ← List.getD_eq_getElem?_getD]
    exact hll j h1
  · have e : j = hs.length := by omega
    subst e
    rw [List.getElem_append_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hk]

/-- PNLL's first `|hs|` cells, as numbers, are the handles `hs`. -/
theorem ll_take_map {ll : List (BitVec 32)} {hs : List Handle} (hk : hs.length ≤ ll.length)
    (hll : ∀ j (hj : j < hs.length), ll.getD j 0 = BitVec.ofNat 32 hs[j]) (h32 : ∀ h ∈ hs, h < 2 ^ 32) :
    (ll.take hs.length).map (·.toNat) = hs := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take]; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_take]
    have := hll j h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (h32 _ (List.getElem_mem _))

/-! ## Memory -/

theorem line_split (a : BitVec 64) (L : List (BitVec 8)) (m : Nat) (hm : m ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take m) ∗ ((a + BitVec.ofNat 64 m) ↦ᵣ L.drop m) := by
  conv => lhs; rw [← List.take_append_drop m L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hm]

theorem ll_split (a : BitVec 64) (ll : List (BitVec 32)) (k : Nat) (hk : k ≤ ll.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a ll =
      ConLecheX86.Prove.Store.pointsToWords32 a (ll.take k) ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * k)) (ll.drop k) := by
  conv => lhs; rw [← List.take_append_drop k ll]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, List.length_take, Nat.min_eq_left hk]

/-- One ghost opened under a pure fact (`pn_ref`'s post) inside `A ∗ (post ∗ F)`. -/
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- Three ghosts opened under a pure fact inside `A ∗ ((post ∗ C) ∗ F)` (`GenMadePost`, alone or beside the
caller's cells). -/
theorem sat_open3l {α β γ : Type} {A C F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ C) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ ((D a b c ∗ C) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝) (D a b c) C, sepConj_assoc (⌜φ a b c⌝) (D a b c ∗ C) F,
    sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- `sat_open3l` with no caller's cells beside the post. -/
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (D a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-! ## The readers at the jumps -/

/-- No `]` at `m`: `]` cannot be stripped from the line there. -/
theorem strip_rbr_none {L : List (BitVec 8)} {m : Nat} (hm : m < L.length) (h : L[m] ≠ 93#8) :
    strip (lit "]") (line (L.drop m)) = none := by
  rw [lit_rbr]
  by_cases hl : L[m] = 0x0A#8
  · rw [line_of_lf hm hl]; rfl
  · rw [line_of_ne hm hl]
    have hne : ((93 : UInt8) == UInt8.ofBitVec L[m]) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      apply h
      have := congrArg UInt8.toBitVec he
      exact this.symm
    simp only [strip, hne, Bool.false_eq_true, ite_false]

/-- At `]]` (`m`, `m + 1`), the reader `rdEntry` of the `c` entry ends there. -/
theorem cend_reader {L : List (BitVec 8)} {m : Nat} {nr : PRef} {us : List PRef}
    (hlf : 0x0A#8 ∉ L.take m) (hm2 : m + 2 ≤ L.length) (h0 : L[m] = 93#8) (h1 : L[m + 1] = 93#8)
    (hrd : ∀ (hm : m < L.length), L[m] = 0x5D#8 →
      rdEntry (line L) = (strip (lit "]") (line (L.drop (m + 1)))).map fun ws => (PEnt.c nr us, ws)) :
    rdEntry (line L) = some (PEnt.c nr us, (line L).drop (m + 2)) ∧ 0x0A#8 ∉ L.take (m + 2) := by
  have hlf1 := noLF_succ hlf (by omega) (by rw [h0]; decide)
  have hlf2 := noLF_succ hlf1 (by omega) (by rw [h1]; decide)
  refine ⟨?_, hlf2⟩
  rw [hrd (by omega) h0, line_at (b := 93) (j := m + 1) (by omega) h1 (by decide), lit_rbr,
    line_drop_eq hlf2 hm2]
  rfl

/-- The `c` entry after the name REF (`n` bytes from 5) and `,[`: the reader of the rest. -/
theorem c_reader {L : List (BitVec 8)} {nr : PRef} {n : Nat} (htag : TagAt L "c" 5)
    (hlfn : 0x0A#8 ∉ (L.drop 5).take n) (hle : 5 + n + 2 ≤ L.length)
    (hr : rdRef (line (L.drop 5)) = some (nr, (line (L.drop 5)).drop n)) (h44 : L[5 + n] = 44#8)
    (h91 : L[5 + n + 1] = 91#8) :
    rdEntry (line L) = (rdRefs (91 :: line (L.drop (5 + n + 2)))).bind fun p =>
      (strip (lit "]") p.2).map fun zs => (PEnt.c nr p.1, zs) := by
  rw [htag.entry (by decide)]
  apply rdArgs_c hr
  rw [line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop,
    line_at (b := 44) (j := 5 + n) (by omega) h44 (by decide),
    line_at (b := 91) (j := 5 + n + 1) (by omega) h91 (by decide)]

/-- M6's maker step of the `c` entry. -/
theorem entH_c {anonH lzH : Handle} {tab : Array HVal} {nr : PRef} {us : List PRef} {st st1 st2 : Store}
    {hn hl hc : Handle} {hs : List Handle}
    (hnr : getNH anonH tab nr = some hn) (hhs : us.mapM (getLH lzH tab) = some hs)
    (h1 : st.internLsC2 hs = some (hl, st1)) (h2 : st1.mkConst2 hn hl = some (hc, st2)) :
    entHMkF2 anonH lzH tab (.c nr us) st = some (.e hc, st2) := by
  simp [entHMkF2, hnr, hhs, need, lift, h1, h2, StateT.bind, Pure.pure, StateT.pure, Bind.bind]

/-- The handles of the level REFs decode (the table's handles do, `TabDec`). -/
theorem lvls_ok {st : Store} {lzH anonH : Handle} {tab : Array HVal} {us : List PRef} {hs : List Handle}
    (hin : ConLecheX86.Link.InlineOK st anonH lzH) (ht : TabDec st tab) (hhs : us.mapM (getLH lzH tab) = some hs) :
    ∀ h ∈ hs, (st.decodeL h).isSome = true := by
  intro h hh
  obtain ⟨u, hu⟩ := mapM_mem hhs h hh
  exact ht.lDec hin hu

/-- The byte at `a + b`, read as `b` bytes into the bytes from `a`. -/
theorem byte_drop {L : List (BitVec 8)} {a b j : Nat} (hj : j = a + b) (hjl : j < L.length) {c : BitVec 8}
    (h : wordOfBytes Width.W8 (List.take 1 (List.drop b (List.drop a L))) = c) : L[j] = c := by
  subst hj
  exact byte_of_wob hjl (by rwa [List.drop_drop] at h)

/-- `byte_drop` for a byte compared unequal. -/
theorem byte_drop_ne {L : List (BitVec 8)} {a b j : Nat} (hj : j = a + b) (hjl : j < L.length) {c : BitVec 8}
    (h : (wordOfBytes Width.W8 (List.take 1 (List.drop b (List.drop a L))) == c) = false) : L[j] ≠ c := by
  intro hc
  subst hj
  rw [List.drop_drop, take1_of_lt hjl, hc] at h
  have : wordOfBytes Width.W8 [c] = c := by
    apply BitVec.eq_of_toNat_eq; rw [wob8_toNat]
  rw [this] at h
  simp at h
variable [XHost]

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

theorem wpS_open3l {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ ((D a b c ∗ C) ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ C) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3l hm; h a b c hφ m hm'

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ (D a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- The stack of a callee of reservation `d` called from a frame whose room of `G` bytes is below `r`. -/
theorem stk_room {r : BitVec 64} {G d : Nat} (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G)
    (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    StackAt d (r - 8#64) := by
  have e : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hr.within (by rw [e]; omega), hw.within (by rw [e]; omega)⟩

/-- A read of read-only bytes inside the memory of a `wpS` goal, as a hypothesis of the rest. -/
theorem wpS_rdRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_at off w h hoff haddr)

/-- A 32-bit store at cell `j` of a list of 32-bit cells inside the memory of a `wpS` goal, as a hypothesis of
the rest (the stepping tactic takes it from the context; its own search of the list gives a kernel "deep
recursion" here). -/
theorem wpS_wr32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} (j : Nat) (v : BitVec 32)
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 a vs ∗ F) (hj : j < vs.length) (hj64 : 4 * j < 2 ^ 64)
    (hea : ea = a + BitVec.ofNat 64 (4 * j))
    (k : X86WP.MemWr (SepProp.Satisfies P) ea .W32 v (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 a (vs.set j v) ∗ F)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  refine k ?_
  have hk : (ea - a).toNat = 4 * j := by
    rw [hea, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  have := ConLecheX86.Prove.Store.MemWr.of_words32_in (v := v) h hk (by omega) (by omega)
  rwa [show 4 * j / 4 = j by omega] at this

end ArmC

open ConLecheX86.F2.Prove.PinsC16.Entry.ArmC

variable [XHost]

/-! ## `pn_entry__cend` -/

/-- **At `pn_entry__cend`** (jumped to from the `c` arm when `]` follows `,[`, and from the loop after a REF not
followed by `,`), after the level REFs `us` (`k = |us|` in `r13`, `k ≤ 4096`), the image `w'` and the reader's
cells `e'` as they stand: the frame; the cursor `rbx = p + m`, no LF before it; the name REF `nr` read, its handle
`hn` in `r12`; the handles `hs` of `us` in PNLL's first `k` cells; and M6's entry reader gives `.c nr us` up to
the byte after `m` when the byte at `m` is `]`. The store facts as at the loop head. -/
def CEndPre (G : Nat) (x : EntArgs) (t : MachineData) (w' : WholeImg2) (e' : Env) (us : List PRef)
    (s : MachineData) : Prop :=
  FrameRegs G t s ∧ s.regs.r13.toBitVec.toNat = us.length ∧ us.length ≤ 4096 ∧
    (∃ (m : Nat) (nr : PRef) (hn : Handle) (hs : List Handle),
      s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 m ∧ m ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take m ∧
      getNH x.anonH x.tab nr = some hn ∧ s.regs.r12.toBitVec.toNat = hn ∧
      us.mapM (getLH x.lzH x.tab) = some hs ∧
      (∀ j (hj : j < hs.length), e'.scr.ll.getD j 0 = BitVec.ofNat 32 hs[j]) ∧
      ∀ (hm : m < x.L.length), x.L[m] = 0x5D#8 →
        rdEntry (line x.L) = (strip (lit "]") (line (x.L.drop (m + 1)))).map fun ws => (PEnt.c nr us, ws)) ∧
    StoreOK x.st w' x.anonH x.lzH ∧ StoreEnvOK x.st w' e' ∧ WGrow2 x.w w' ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧ EnvKeep x.e e' ∧ WGeo x.w w' ∧
    (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 x.st w'.img.us)

/-- The memory at `pn_entry__cend`: the loop head's (`Base.cuts`, `.clist w' e' _`). -/
def CEndMem (G : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w' : WholeImg2) (e' : Env)
    (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∗
    (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      EnvCells t.regs.r14.toBitVec e') ∗ R)

/-- The cut table of `pn_entry__cend` alone (one cut, at the ghosts `w'`, `e'`, `us`; no loop: measure 0). -/
def cendCuts (G : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w' : WholeImg2) (e' : Env)
    (us : List PRef) : Cuts Unit where
  lab _ := "pn_entry__cend"
  pre _ s := CEndPre G x t w' e' us s
  mem _ s := SepProp.Satisfies (CEndMem G x R ra t w' e' s)
  meas _ _ := 0

/-- **The region of `pn_entry__cend`**: `]]` checked, the level list made from PNLL's first `k` cells, the constant
made, its slot word returned. -/
theorem r_cend {k : Nat} (hk : XInfixAt code k) {G dL dC : Nat}
    (hmkl : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets dL (Kraken.Labels.label! "st_mk_llist"))
    (hmkc : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets dC (Kraken.Labels.label! "st_mk_const"))
    (hL : 8 + dL ≤ G) (hC : 8 + dC ≤ G) (hG : G + 56 < 2 ^ 64)
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem)
    (w' : WholeImg2) (e' : Env) (us : List PRef) :
    (cendCuts G x R ra t w' e' us).Region (pnEntryC.Outcome (G + 56) x R ra t) () := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrf, hwf, hrg, hwg⟩, hk13, hkle, hex, hok, hsok, hgr,
    hwacc, heok, hkeep, hgeo, hpads⟩ := hpre
  obtain ⟨mm, nr, hn, hs, hbx, hmL, hlf, hnr, h12, hhs, hll, hrd⟩ := hex
  obtain ⟨hdi0, hsi0, hline, hok0, hsok0, heok0, htmp, hsize, htab⟩ := hargs
  obtain ⟨hrL, hwacc0, henv⟩ := hacc
  simp only [CEndMem, WholeCells2, EnvCells, ScratchCells] at hmem ⊢
  rw [← h14, ← h15] at hwacc ⊢
  have hlen : e'.scr.ll.length = 4096 := heok.1.1
  have hmL8 : mm + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
  have hlenhs : hs.length = us.length := mapM_length hhs
  have hwll : X86WP.WrOK (e'.W + 16384#64) (4 * 4096) := by rw [hkeep.1]; exact henv.2.1
  have hrd840 : X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8 := by rw [h14]; exact henv.1
  have hr0 : X86WP.RdOK s.regs.rbx.toBitVec 1 := by rw [hbx]; exact hrL.sub mm 1 (by omega)
  have hb1 : s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (mm + 1) := by
    rw [hbx, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hr1 : X86WP.RdOK (s.regs.rbx.toBitVec + 1#64) 1 := by rw [hb1]; exact hrL.sub (mm + 1) 1 (by omega)
  have hdecL := lvls_ok hok.2 htab hhs
  have h32s : ∀ h ∈ hs, h < 2 ^ 32 := fun h hh => lvl_lt hok.1.wf (hdecL h hh)
  have htm : (e'.scr.ll.take us.length).map (·.toNat) = hs := by
    rw [← hlenhs]; exact ll_take_map (by omega) hll h32s
  rw [ll_split (e'.W + 16384#64) e'.scr.ll us.length (by omega)]
  refine wpS_rdRO (a := x.p) (L := x.L) mm .W8 (by xent) (by simp only [Width.bytes]; omega) hbx (fun hb0 => ?_)
  refine wpS_rdRO (a := x.p) (L := x.L) (addr := s.regs.rbx.toBitVec + 1#64) (mm + 1) .W8 (by xent)
    (by simp only [Width.bytes]; omega) hb1 (fun hb1' => ?_)
  xrunH hk
  ·
    xend
    exact ent_exh h14 h15 hdf hkept (any_of (by xent) hm)
  ·
    xend
    exact ent_exh h14 h15 hdf hkept (any_of (by xent) hm)
  · have hb0e : wordOfBytes Width.W8 (List.take 1 (List.drop mm x.L)) = 93#8 := by assumption
    have hb1e : wordOfBytes Width.W8 (List.take 1 (List.drop (mm + 1) x.L)) = 93#8 := by assumption
    have hy0 : x.L[mm] = 93#8 := byte_of_wob (by omega) hb0e
    have hy1 : x.L[mm + 1] = 93#8 := byte_of_wob (by omega) hb1e
    obtain ⟨hrdE, hlf2⟩ := cend_reader hlf (by omega) hy0 hy1 hrd
    refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w'.img, w'.g, e'.scr.ll.take us.length⟩ : ConLecheX86.F2.Prove.Store.MkLList.Args))
      (F := ?frame) (D := G) (by xtgt) hmkl ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hroom => exact hL
    case hD => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkLList.mkLListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkLList.mkLListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok.1.img, hok.1.gen, hok.1.pay⟩, ?_, ?_⟩
      · intro h hh
        exact hdecL _ (htm ▸ List.mem_map_of_mem hh)
      · rw [List.length_take]; omega
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkLList.mkLListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hwacc.1, hwacc.2.1, ?_⟩
      rw [List.length_take]
      intro j hj
      exact X86WP.RdOK.of_wr hwll j (by omega)
    case hstk => exact stk_room hrg hwg hL (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Store.MkLList.mkLListC, GenMadePost2]
      refine wpS_open3l (fun st1 img1 g1 hφ => ?_)
      obtain ⟨hmk, hok1, hg1, hp1, hgr1, hb1, hlg1, -, hpad1⟩ := hφ
      have hpz1 : ConLecheX86.Model.Store.PadsOK2 x.st w'.img.us → ConLecheX86.Model.Store.PadsOK2 st1 img1.us :=
        ConLecheX86.Model.Store.PadsOK2.internC2_ok hok.1.img (by rfl) hmk hgr1 hpad1
      simp only [X86WP.afterCall] at hmk
      rw [htm] at hmk
      have hW1 := whole_of_llist hok hsok hwacc hmk hok1 hg1 hp1 hgr1 hb1 hlg1
      have hdLL : (x.st.decodeLList hs).isSome = true := by
        rw [ConLecheX86.Link.decodeLList_isSome]; exact List.all_eq_true.mpr hdecL
      obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.mp hdLL
      obtain ⟨hwf1, hX1, hdls⟩ := ConLecheX86.Link.internLsC2_spec hok.1.wf hlus hmk
      have hdn : (x.st.decodeN hn).isSome = true := htab.nDec hok.2 hnr
      have hdn1 : (st1.decodeN hn).isSome = true := ConLecheX86.Link.isSome_decodeN_ext hX1 hdn
      obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.mp hdn1
      simp only [callEntry, X86WP.afterCall, Reg64s.get64, Reg64s.set64]
      xrunH hk
      refine X86WP.Mech.wpS_callR' (x := (⟨st1, img1, g1, hn, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkConst.Args))
        (F := ?frame2) (D := G) (by xtgt) hmkc ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hC
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.MkConst.mkConstC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.MkConst.mkConstC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨hok1, hg1, hp1⟩, hW1.2.1.2.1, hdn1, by rw [hdls]; rfl, h12, trivial⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.MkConst.mkConstC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hW1.2.2.2.1.1, hW1.2.2.2.1.2.1⟩
      case hstk => exact stk_room hrg hwg hC (by omega)
      case hend =>
        intro ra' a' s' hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
          hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.MkConst.mkConstC, GenMadePost2]
        refine wpS_open3 (fun st2 img2 g2 hφ => ?_)
        obtain ⟨hmk2, hok2, hg2, hp2, hgr2, hb2, hlg2, hfw2, hpad2⟩ := hφ
        have hpz2 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us :=
          ConLecheX86.Model.Store.PadsOK2.intern2_ok hok1 hmk2 hgr2 hpad2
        simp only [X86WP.afterCall] at hmk2
        have hW2 := whole_of_gen (v := .e (.const hn s2.regs.rax.toBitVec.toNat)) hW1.1 hW1.2.1 hW1.2.2.2.1
          (fun i e => by cases e) (Or.inl fun p e => by cases e) hmk2 hok2 hg2 hp2 hgr2 hb2 hlg2
        have hW := hW1.trans hW2
        have hgeoC : WGeo x.w ⟨img2, g2, w'.bv⟩ :=
          hgeo.trans ((ConLecheX86.F2.Prove.Pins.WGeo.gen (img' := img1) hb1 hlg1).trans
            (ConLecheX86.F2.Prove.Pins.WGeo.gen (w := ⟨img1, g1, w'.bv⟩) (img' := img2) hb2 hlg2))
        have hfr : F2.Compose.Bridge.FreshFrom x.st st2 img2 :=
          ((F2.Compose.Bridge.FreshFrom.refl x.st w'.img).intern (v := .ls hs) hok.1.img hmk hgr1
            (fun w hw => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hw)).intern
            (v := .e (.const hn s2.regs.rax.toBitVec.toNat)) hok1 ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk2)
            hgr2 (fun w hw => hfw2 w (by simpa [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords,
              ConLecheX86.Model.Node.small] using hw))
        obtain ⟨-, -, hdc⟩ := ConLecheX86.Link.mkConst2_spec hwf1 hnn hdls hmk2
        have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok2 (by rw [hdc]; rfl)).2.2
        simp only [callEntry, X86WP.afterCall, Reg64s.get64, Reg64s.set64]
        xrunH hk
        xend
        refine ent_ret hG hsp (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hsp]; bv_omega) rfl
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st2 ⟨img2, g2, w'.bv⟩ e'
          ⟨⟨mm + 2, .c nr us, .e s3.regs.rax.toBitVec.toNat, hrdE, by omega, hlf2, entH_c hnr hhs hmk hmk2, h32,
            tabDec_pushE (htab.ext hW.2.2.2.2) (by rw [hdc]; rfl), or_slotE rfl h32, ?_⟩,
            hW.1, hW.2.1, WGrow2.trans hgr hW.2.2.1, by rw [← h14, ← h15]; exact hW.2.2.2.1, heok, hkeep, hW.2.2.2.2, hfr, hgeoC,
            fun hz => hpz2 (hpz1 (hpads hz))⟩ ?_
        · show s.regs.rbx.toBitVec + 2#64 = _
          rw [hbx, BitVec.add_assoc, ← BitVec.ofNat_add]
        · try rw [← h14, ← h15]
          simp only [WholeCells2, EnvCells, ScratchCells]
          rw [ll_split (e'.W + 16384#64) e'.scr.ll us.length (by omega)]
          xsep hm

/-- **Every run from `pn_entry__cend`** ends in the contract's outcome (`r_cend` through the fixpoint of its
table): the form the regions `r_c` and `r_clist` use at their jumps there (`exit_runs`). -/
theorem cend_runs {k : Nat} (hk : XInfixAt code k) {G dL dC : Nat}
    (hmkl : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets dL (Kraken.Labels.label! "st_mk_llist"))
    (hmkc : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets dC (Kraken.Labels.label! "st_mk_const"))
    (hL : 8 + dL ≤ G) (hC : 8 + dC ≤ G) (hG : G + 56 < 2 ^ 64)
    {x : EntArgs} {R : SepProp} {ra : Int64} {t : MachineData}
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem)
    {w' : WholeImg2} {e' : Env} {us : List PRef} {s : MachineData} {m : DataMem}
    (hpre : CEndPre G x t w' e' us s) (hm : m ⊨ CEndMem G x R ra t w' e' s) :
    X86WP.Runs (Kraken.Labels.label! "pn_entry__cend") { s with dmem := m }
      (pnEntryC.Outcome (G + 56) x R ra t) :=
  (cendCuts G x R ra t w' e' us).runs_label
    (fun _ => r_cend hk hmkl hmkc hL hC hG x R ra t hargs hacc w' e' us) () rfl hpre hm

/-! ## The loop head `pn_entry__clist` -/

/-- **The region of the loop head** `pn_entry__clist` (`.clist w' e' us`): at most 4096 level REFs; one more read
by `pn_ref` (sort 2) and its handle stored in PNLL's cell `|us|`; then back to the loop head after a `,` (one
byte further, the measure smaller), or on to `pn_entry__cend`. -/
theorem r_clist {k : Nat} (hk : XInfixAt code k) {G dR dL dC : Nat}
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmkl : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets dL (Kraken.Labels.label! "st_mk_llist"))
    (hmkc : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets dC (Kraken.Labels.label! "st_mk_const"))
    (hR : 8 + dR ≤ G) (hL : 8 + dL ≤ G) (hC : 8 + dC ≤ G) (hG : G + 56 < 2 ^ 64)
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem)
    (w' : WholeImg2) (e' : Env) (us : List PRef) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) (.clist w' e' us) := by
  xenter hk
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hrf, hwf, hrg, hwg⟩, hbp, hk13, hkle, hex, hok, hsok, hgr,
    hwacc, heok, hkeep, hslot, hgeo, hpads⟩ := hpre
  obtain ⟨mm, nr, hn, hs, hbx, hmL, hlf, hnr, h12, hhs, hll, hrd⟩ := hex
  obtain ⟨hdi0, hsi0, hline, hok0, hsok0, heok0, htmp, hsize, htab⟩ := hargs
  obtain ⟨hrL, hwacc0, henv⟩ := hacc
  simp only [WholeCells2, EnvCells, ScratchCells] at hmem ⊢
  rw [← h14, ← h15] at hwacc ⊢
  rw [line_split x.p x.L mm hmL]
  have hrd840 : X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8 := by rw [h14]; exact henv.1
  have hwll : X86WP.WrOK (e'.W + 16384#64) (4 * 4096) := by rw [hkeep.1]; exact henv.2.1
  have hWb : e'.W.toNat + 2 ^ 23 < 2 ^ 64 := heok.2.2.2
  have hlen : e'.scr.ll.length = 4096 := heok.1.1
  have hmL8 : mm + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
  have hLlt : x.L.length < 2 ^ 64 := hline.2
  have hlenhs : hs.length = us.length := mapM_length hhs
  xrunH hk
  ·
    xend
    exact ent_exh h14 h15 hdf hkept (any_of (by xent) hm)
  · rename_i hult
    have hk4 : s.regs.r13.toBitVec.toNat < 4096 := ult_lt hult (by decide)
    refine X86WP.Mech.wpS_callR' (x := (⟨x.p + BitVec.ofNat 64 mm, x.L.drop mm, x.i, 2, x.st, w', x.anonH, x.lzH,
      e'.W, e'.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args)) (F := ?frame) (D := G) (by xtgt) href
      ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hroom => exact hR
    case hD => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, WholeCells2, ScratchCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hbx, hbp, rfl, lineInv_drop hline hlf, hok, heok.1, ?_, hsize, by omega⟩
      rw [hkeep.2.1]; exact htmp
    case hend =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, hrd840, ?_, hwacc⟩
      · rw [List.length_drop]; exact hrL.sub mm _ (by omega)
      · rw [hkeep.1]; exact X86WP.RdOK.of_wr henv.2.2.1
    case hstk => exact stk_room hrg hwg hR (by omega)
    case hret =>
      intro s' hres
      obtain ⟨n, r, h, hrr, hnL, hlfn, hget, hrax, hrdx⟩ := hres
      simp only [X86WP.afterCall] at hrax hrdx
      simp only [List.length_drop] at hnL
      simp only [Ref.getRef, show (2 : Nat) = 1 ↔ False by decide, ite_false, ite_true] at hget
      have hdl : (x.st.decodeL h).isSome = true := htab.lDec hok.2 hget
      have hh32 : h < 2 ^ 32 := lvl_lt hok.1.wf hdl
      have hlfm : 0x0A#8 ∉ x.L.take (mm + n) := noLF_add hlf hlfn
      have hmn8 : mm + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlfm
      have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
        rw [hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrL.sub (mm + n) 1 (by omega)
      simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
      refine wpS_open1 (fun w2 hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hok2, hgr2, hwacc2, hgeo2⟩ := hφ
      simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, ScratchCells, X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64]
      have hea : e'.W + s.regs.r13.toBitVec * 4#64 + 16384#64 =
          e'.W + 16384#64 + BitVec.ofNat 64 (4 * us.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hk13]
        omega
      have hwr4 : X86WP.WrOK (e'.W + s.regs.r13.toBitVec * 4#64 + 16384#64) 4 := by
        rw [hea]; exact hwll.sub _ _ (by omega)
      xstep 1
      refine wpS_wr32 (a := e'.W + 16384#64) (vs := e'.scr.ll)
        (ea := e'.W + s.regs.r13.toBitVec * 4#64 + 16384#64) us.length
        (BitVec.setWidth 32 s'.regs.rax.toBitVec) (by xent) (by omega) (by omega) hea (fun hwr => ?_)
      xstep 3
      refine wpS_rdRO (a := x.p + BitVec.ofNat 64 mm) (L := x.L.drop mm) n .W8 (by xent)
        (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrb => ?_)
      have hrr' : rdRef (line (x.L.drop mm)) = some (r, (line (x.L.drop mm)).drop n) := hrr
      have hj : mm + n < x.L.length := by omega
      have hv32 : BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 h := by
        rw [hrax]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hdx1 : s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (mm + n + 1) := by
        rw [hrdx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xrunH hk stops ["pn_entry__cend"]
      ·
        have hb44 : (wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop mm x.L))) == 44#8) = false := by
          assumption
        refine exit_runs (fun m hm => X86WP.Runs.mono (cend_runs hk hmkl hmkc hL hC hG hargs0 hacc0
          (w' := w2) (e' := ⟨e'.W, ⟨e'.scr.ll.set us.length (BitVec.setWidth 32 s'.regs.rax.toBitVec), e'.scr.tmp⟩,
            e'.slot, e'.sbase, e'.sbuf, e'.lr, e'.cap⟩) (us := us ++ [r]) ?_ ?_) (fun _ h => Or.inl h))
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hrf, hwf, hrg, hwg⟩, ?_, ?_,
            ⟨mm + n, nr, hn, hs ++ [h], ?_, by omega, hlfm, hnr, h12, mapM_snoc hget hhs, ?_, ?_⟩, hok2,
            (StoreEnvOK.of_grow hsok hok hgr2).of_lr rfl, WGrow2.trans hgr hgr2,
            by rw [← h14, ← h15]; exact hwacc2, ⟨⟨by rw [List.length_set]; exact hlen, heok.1.2⟩, heok.2⟩, hkeep,
            hgeo.trans hgeo2, fun hz => Pads.wgrow hok.1 hgr2 (hpads hz)⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat = (us ++ [r]).length
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_singleton]
            omega
          · simp only [List.length_append, List.length_singleton]; omega
          · show s'.regs.rdx.toBitVec = _
            rw [hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]
          · show ∀ j (hj : j < (hs ++ [h]).length), (e'.scr.ll.set us.length (BitVec.setWidth 32 s'.regs.rax.toBitVec)).getD j 0 = _
            rw [hv32, ← hlenhs]
            exact ll_set_facts (by omega) hll
          · intro hml hb93
            have hA : (line (x.L.drop mm)).drop n = 93 :: line (x.L.drop (mm + n + 1)) := by
              rw [line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop,
                line_at (b := 93) hj hb93 (by decide)]
            rw [hrd _ _ (refs_close hrr' hA)]
        · simp only [CEndMem, WholeCells2, EnvCells, ScratchCells]
          rw [← h14, ← h15, line_split x.p x.L mm hmL]
          simp only [WholeCells2] at hm
          xsep hm
      ·
        have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop mm x.L))) = 44#8 := by bv_hideK; assumption
        have hbyte : x.L[mm + n] = 44#8 := byte_of_wob hj (by rwa [List.drop_drop] at hb44)
        xcut (.clist w2 ⟨e'.W, ⟨e'.scr.ll.set us.length (BitVec.setWidth 32 s'.regs.rax.toBitVec), e'.scr.tmp⟩,
          e'.slot, e'.sbase, e'.sbuf, e'.lr, e'.cap⟩ (us ++ [r]))
        · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hrf, hwf, hrg, hwg⟩, hbp, ?_, ?_,
            ⟨mm + n + 1, nr, hn, hs ++ [h], hdx1, by omega, noLF_succ hlfm hj (by rw [hbyte]; decide), hnr, h12,
              mapM_snoc hget hhs, ?_, ?_⟩, hok2, (StoreEnvOK.of_grow hsok hok hgr2).of_lr rfl, WGrow2.trans hgr hgr2,
            by rw [← h14, ← h15]; exact hwacc2, ⟨⟨by rw [List.length_set]; exact hlen, heok.1.2⟩, heok.2⟩, hkeep, hslot,
            hgeo.trans hgeo2, fun hz => Pads.wgrow hok.1 hgr2 (hpads hz)⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat = (us ++ [r]).length
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, List.length_singleton]
            omega
          · simp only [List.length_append, List.length_singleton]; omega
          · show ∀ j (hj : j < (hs ++ [h]).length), (e'.scr.ll.set us.length (BitVec.setWidth 32 s'.regs.rax.toBitVec)).getD j 0 = _
            rw [hv32, ← hlenhs]
            exact ll_set_facts (by omega) hll
          · intro rs zs hB
            have hA : (line (x.L.drop mm)).drop n = 44 :: line (x.L.drop (mm + n + 1)) := by
              rw [line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop,
                line_at (b := 44) hj (by rw [hbyte]; rfl) (by decide)]
            rw [hrd _ _ (refs_comma hrr' hA hB), List.append_assoc]
            rfl
        · simp only [WholeCells2, EnvCells, ScratchCells]
          rw [← h14, ← h15, line_split x.p x.L mm hmL]
          simp only [WholeCells2] at hm
          xsep hm
        · show x.L.length - (s'.regs.rdx.toBitVec + 1#64 - x.p).toNat < x.L.length - (s.regs.rbx.toBitVec - x.p).toNat
          rw [hdx1, hbx, off_toNat (by omega), off_toNat (by omega)]
          omega

/-! ## The arm `pn_entry__c` -/

/-- **The region of the arm `c`** (`.c`, the tag `["c",` matched): the name REF read by `pn_ref` (sort 1), its
handle kept in `r12`; `,[` checked; then on to `pn_entry__cend` if `]` follows (no level), else to the loop head
with no level read yet. -/
theorem r_c {k : Nat} (hk : XInfixAt code k) {G dR dL dC : Nat}
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmkl : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets dL (Kraken.Labels.label! "st_mk_llist"))
    (hmkc : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets dC (Kraken.Labels.label! "st_mk_const"))
    (hR : 8 + dR ≤ G) (hL : 8 + dL ≤ G) (hC : 8 + dC ≤ G) (hG : G + 56 < 2 ^ 64)
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .c := by
  xenter hk
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨⟨hsp, hal, h14, h15, hdf, hkept, hrf, hwf, hrg, hwg⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, hsok, heok, htmp, hsize, htab⟩ := hargs
  obtain ⟨hrL, hwacc, henv⟩ := hacc
  have hL5 : 5 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 5 := htag.2.1
  have hLlt : x.L.length < 2 ^ 64 := hline.2
  have hwacc' : WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w := by rw [h14, h15]; exact hwacc
  have hrd840 : X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8 := by rw [h14]; exact henv.1
  simp only [WholeCells2, EnvCells, ScratchCells] at hmem ⊢
  rw [← h14, ← h15]
  rw [line_split x.p x.L 5 hL5]
  xrunH hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 5#64, x.L.drop 5, x.i, 1, x.st, x.w, x.anonH, x.lzH,
    x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args)) (F := ?frame) (D := G) (by xtgt) href
    ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, WholeCells2, ScratchCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [hbx], hbp, rfl, lineInv_drop hline hlf5, hok, heok.1, htmp, hsize, ?_⟩
    have := heok.2.2.2
    omega
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hrd840, X86WP.RdOK.of_wr henv.2.2.1, hwacc'⟩
    rw [List.length_drop]; exact hrL.sub 5 _ (by omega)
  case hstk => exact stk_room hrg hwg hR (by omega)
  case hret =>
    intro s' hres
    obtain ⟨n, r, h, hrr, hnL, hlfn, hget, hrax, hrdx⟩ := hres
    simp only [X86WP.afterCall] at hrax hrdx
    simp only [List.length_drop] at hnL
    simp only [Ref.getRef, ↓reduceIte] at hget
    have hdn : (x.st.decodeN h).isSome = true := htab.nDec hok.2 hget
    have hh32 : h < 2 ^ 32 := name_lt hok.1.wf hdn
    have hlfm : 0x0A#8 ∉ x.L.take (5 + n) := noLF_add hlf5 hlfn
    have hmn8 : 5 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlfm
    have hrr' : rdRef (line (x.L.drop 5)) = some (r, (line (x.L.drop 5)).drop n) := hrr
    have hd0 : s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (5 + n) := by
      rw [hrdx, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hd1 : s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (5 + n + 1) := by
      rw [hd0]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hd2 : s'.regs.rdx.toBitVec + 2#64 = x.p + BitVec.ofNat 64 (5 + n + 2) := by
      rw [hd0]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hr0 : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by rw [hd0]; exact hrL.sub _ 1 (by omega)
    have hr1 : X86WP.RdOK (s'.regs.rdx.toBitVec + 1#64) 1 := by rw [hd1]; exact hrL.sub _ 1 (by omega)
    have hr2 : X86WP.RdOK (s'.regs.rdx.toBitVec + 2#64) 1 := by rw [hd2]; exact hrL.sub _ 1 (by omega)
    have ha1 : s'.regs.rdx.toBitVec + 1#64 = x.p + 5#64 + BitVec.ofNat 64 (n + 1) := by
      rw [hrdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha2 : s'.regs.rdx.toBitVec + 2#64 = x.p + 5#64 + BitVec.ofNat 64 (n + 2) := by
      rw [hrdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h12' : s'.regs.rax.toBitVec.toNat = h := by
      rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh32 (by decide))
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w2 hφ => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hok2, hgr2, hwacc2, hgeo2⟩ := hφ
    simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, ScratchCells, X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64]
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) n .W8 (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hb0 => ?_)
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) (addr := s'.regs.rdx.toBitVec + 1#64) (n + 1) .W8
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) ha1 (fun hb1 => ?_)
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) (addr := s'.regs.rdx.toBitVec + 2#64) (n + 2) .W8
      (by xent) (by simp only [Width.bytes, List.length_drop]; omega) ha2 (fun hb2 => ?_)
    have hj0 : 5 + n < x.L.length := by omega
    xrunH hk stops ["pn_entry__cend"]
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb0e : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 5 x.L))) = 44#8 := by assumption
      have hb1e : wordOfBytes Width.W8 (List.take 1 (List.drop (n + 1) (List.drop 5 x.L))) = 91#8 := by
        assumption
      have h44 : x.L[5 + n] = 44#8 := byte_drop rfl hj0 hb0e
      have h91 : x.L[5 + n + 1] = 91#8 := byte_drop (by omega) (by omega) hb1e
      have hlf7 : 0x0A#8 ∉ x.L.take (5 + n + 2) :=
        noLF_succ (noLF_succ hlfm hj0 (by rw [h44]; decide)) (by omega) (by rw [h91]; decide)
      refine exit_runs (fun m hm => X86WP.Runs.mono (cend_runs hk hmkl hmkc hL hC hG hargs0 hacc0
        (w' := w2) (e' := x.e) (us := []) ?_ ?_) (fun _ h => Or.inl h))
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hrf, hwf, hrg, hwg⟩, rfl, by simp,
          ⟨5 + n + 2, r, h, [], hd2, by omega, hlf7, hget, h12', rfl, fun j hj => absurd hj (by simp), ?_⟩, hok2,
          StoreEnvOK.of_grow hsok hok hgr2, hgr2, by rw [← h14, ← h15]; exact hwacc2, heok,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hgeo2, Pads.wgrow hok.1 hgr2⟩
        intro hml h93
        rw [c_reader htag hlfn (by omega) hrr' h44 h91, line_at (b := 93) hml h93 (by decide), rdRefs_nil]
        rfl
      · simp only [CEndMem, WholeCells2, EnvCells, ScratchCells]
        rw [← h14, ← h15, line_split x.p x.L 5 hL5]
        simp only [WholeCells2] at hm
        xsep hm
    ·
      have hb0e : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 5 x.L))) = 44#8 := by assumption
      have hb1e : wordOfBytes Width.W8 (List.take 1 (List.drop (n + 1) (List.drop 5 x.L))) = 91#8 := by
        assumption
      have hb2e : (wordOfBytes Width.W8 (List.take 1 (List.drop (n + 2) (List.drop 5 x.L))) == 93#8) = false := by
        assumption
      have h44 : x.L[5 + n] = 44#8 := byte_drop rfl hj0 hb0e
      have h91 : x.L[5 + n + 1] = 91#8 := byte_drop (by omega) (by omega) hb1e
      have hn93 : x.L[5 + n + 2] ≠ 93#8 := byte_drop_ne (by omega) (by omega) hb2e
      have hlf7 : 0x0A#8 ∉ x.L.take (5 + n + 2) :=
        noLF_succ (noLF_succ hlfm hj0 (by rw [h44]; decide)) (by omega) (by rw [h91]; decide)
      xcut (.clist w2 x.e [])
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hrf, hwf, hrg, hwg⟩, hbp, rfl, by simp,
          ⟨5 + n + 2, r, h, [], hd2, by omega, hlf7, hget, h12', rfl, fun j hj => absurd hj (by simp), ?_⟩, hok2,
          StoreEnvOK.of_grow hsok hok hgr2, hgr2, by rw [← h14, ← h15]; exact hwacc2, heok,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hgeo2, Pads.wgrow hok.1 hgr2⟩
        intro rs zs hB
        rw [c_reader htag hlfn (by omega) hrr' h44 h91, rdRefs_cons (strip_rbr_none (by omega) hn93), hB]
        rfl
      · simp only [WholeCells2, EnvCells, ScratchCells]
        rw [← h14, ← h15, line_split x.p x.L 5 hL5]
        simp only [WholeCells2] at hm
        xsep hm
      · show x.L.length - (s'.regs.rdx.toBitVec + 2#64 - x.p).toNat < 2 ^ 65
        omega

end ConLecheX86.F2.Prove.PinsC16.Entry
