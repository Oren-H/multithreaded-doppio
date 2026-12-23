import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry.ArmLvl
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16 ConLecheX86.Prove.PinsC16.Entry
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK TabDec WholeNext decodeN_old decodeN_top_name intern_decl intern_ext name_word_lt node_of_viewN node_span pnBlobC pnEntryC pnIdnameC viewN_of_decodeN whole_of_bvar whole_of_gen whole_of_hot whole_of_llist whole_of_mkApp whole_of_mkLam whole_of_mkPi
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16 ConLecheX86.F2.Prove.PinsC16.Entry

/-! ## M6's readers on the bytes of an arm -/

theorem lit_comma : lit "," = [44] := by decide +kernel
theorem lit_close : lit "]" = [93] := by decide +kernel

theorem strip_comma (ys : List UInt8) : strip (lit ",") (44 :: ys) = some ys := by
  rw [lit_comma]; rfl

theorem strip_close (ys : List UInt8) : strip (lit "]") (93 :: ys) = some ys := by
  rw [lit_close]; rfl

theorem rdArgs_ls {ys zs : List UInt8} {u : PRef} (hr : rdRef ys = some (u, 93 :: zs)) :
    rdArgs "ls" (44 :: ys) = some (.ls u, zs) := by
  simp [rdArgs, cRef, strip_comma, hr, strip_close]

theorem rdArgs_lp {ys zs : List UInt8} {u : PRef} (hr : rdRef ys = some (u, 93 :: zs)) :
    rdArgs "lp" (44 :: ys) = some (.lp u, zs) := by
  simp [rdArgs, cRef, strip_comma, hr, strip_close]

theorem rdArgs_s {ys zs : List UInt8} {u : PRef} (hr : rdRef ys = some (u, 93 :: zs)) :
    rdArgs "s" (44 :: ys) = some (.s u, zs) := by
  simp [rdArgs, cRef, strip_comma, hr, strip_close]

theorem rdArgs_lM {ys ys2 zs : List UInt8} {u v : PRef} (hr : rdRef ys = some (u, 44 :: ys2))
    (hr2 : rdRef ys2 = some (v, 93 :: zs)) : rdArgs "lM" (44 :: ys) = some (.lM u v, zs) := by
  simp [rdArgs, cRef, strip_comma, hr, hr2, strip_close]

theorem rdArgs_lI {ys ys2 zs : List UInt8} {u v : PRef} (hr : rdRef ys = some (u, 44 :: ys2))
    (hr2 : rdRef ys2 = some (v, 93 :: zs)) : rdArgs "lI" (44 :: ys) = some (.lI u v, zs) := by
  simp [rdArgs, cRef, strip_comma, hr, hr2, strip_close]

/-! ## M6's entry steps -/

theorem entH_ls {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u : PRef} {hu h : Handle}
    (hg : getLH lzH tab u = some hu) (hm : st.mkLSucc2 hu = some (h, st')) :
    entHMkF2 anonH lzH tab (.ls u) st = some (.l h, st') := by
  simp only [entHMkF2]
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hu, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  exact ⟨h, st', hm, rfl⟩

theorem entH_lp {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u : PRef} {hu h : Handle}
    (hg : getNH anonH tab u = some hu) (hm : st.mkLParam2 hu = some (h, st')) :
    entHMkF2 anonH lzH tab (.lp u) st = some (.l h, st') := by
  simp only [entHMkF2]
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hu, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  exact ⟨h, st', hm, rfl⟩

theorem entH_s {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u : PRef} {hu h : Handle}
    (hg : getLH lzH tab u = some hu) (hm : st.mkSort2 hu = some (h, st')) :
    entHMkF2 anonH lzH tab (.s u) st = some (.e h, st') := by
  simp only [entHMkF2]
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hu, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  exact ⟨h, st', hm, rfl⟩

theorem entH_lM {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u v : PRef} {hu hv h : Handle}
    (hg : getLH lzH tab u = some hu) (hg2 : getLH lzH tab v = some hv) (hm : st.mkLMax2 hu hv = some (h, st')) :
    entHMkF2 anonH lzH tab (.lM u v) st = some (.l h, st') := by
  simp only [entHMkF2]
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hu, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hv, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg2, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  exact ⟨h, st', hm, rfl⟩

theorem entH_lI {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {u v : PRef} {hu hv h : Handle}
    (hg : getLH lzH tab u = some hu) (hg2 : getLH lzH tab v = some hv) (hm : st.mkLIMax2 hu hv = some (h, st')) :
    entHMkF2 anonH lzH tab (.lI u v) st = some (.l h, st') := by
  simp only [entHMkF2]
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hu, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  refine ⟨hv, st, ConLecheX86.Link.need_eq_some.mpr ⟨hg2, rfl⟩, ?_⟩
  rw [ConLecheX86.Link.sb_bind_eq_some]
  exact ⟨h, st', hm, rfl⟩

/-- `pn_ref`'s lookup at a level slot (sort 2) is M6's `getLH`; at a name slot (sort 1) `getNH`. -/
theorem getRef_l {anonH lzH : Handle} {tab : Array HVal} {r : PRef} {h : Handle}
    (hg : Ref.getRef anonH lzH tab 2 r = some h) : getLH lzH tab r = some h := by
  simpa [Ref.getRef] using hg

theorem getRef_n {anonH lzH : Handle} {tab : Array HVal} {r : PRef} {h : Handle}
    (hg : Ref.getRef anonH lzH tab 1 r = some h) : getNH anonH tab r = some h := by
  simpa [Ref.getRef] using hg

/-! ## The bytes of the line -/

/-- No LF in the first `a` bytes and in the `b` bytes after them: none in the first `a + b`. -/
theorem noLF_add {L : List (BitVec 8)} {a b : Nat} (h1 : 0x0A#8 ∉ L.take a) (h2 : 0x0A#8 ∉ (L.drop a).take b) :
    0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 h
  · exact h2 h

/-- A run of `m` bytes without a LF ends inside the bytes (the line invariant's LF comes after it). -/
theorem lt_of_noLF {L : List (BitVec 8)} {m : Nat} (hL : LineInv L) (h : 0x0A#8 ∉ L.take m) : m < L.length := by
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

/-- A byte `b` (not a LF) at `m`: the line from `m` on is `b` and the line after it. -/
theorem line_cons_at {L : List (BitVec 8)} {m : Nat} {b : BitVec 8} (hm : m < L.length) (hb : L[m] = b)
    (hne : b ≠ 0x0A#8) : line (L.drop m) = UInt8.ofBitVec b :: line (L.drop (m + 1)) := by
  have hl : 1 ≤ (L.drop m).length := by rw [List.length_drop]; omega
  have h1 := line_drop (L := L.drop m) (k := 1) hl (fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [List.getElem_drop]; simpa [hb] using hne)
  rw [h1, take1_of_lt (by omega), List.drop_drop]
  simp [bytesU, hb]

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

/-- **The byte after a REF**: `pn_ref` read the REF `rf` in `n` bytes from `off` (no LF among them), and the byte
at `off + n` is `b` (not a LF): M6's `rdRef` leaves `b` and the line after it. -/
theorem ref_next {L : List (BitVec 8)} {off n : Nat} {rf : PRef} {b : BitVec 8}
    (hr : rdRef (line (L.drop off)) = some (rf, (line (L.drop off)).drop n))
    (hlf : 0x0A#8 ∉ (L.drop off).take n) (hn : n ≤ (L.drop off).length) (hlt : off + n < L.length)
    (hb : L[off + n] = b) (hne : b ≠ 0x0A#8) :
    rdRef (line (L.drop off)) = some (rf, UInt8.ofBitVec b :: line (L.drop (off + n + 1))) := by
  rw [hr, line_drop_eq hlf hn, List.drop_drop, line_cons_at hlt hb hne]

/-- The cursor after `off + n` bytes and one more. -/
theorem cur_next {p : BitVec 64} {off n : Nat} : p + BitVec.ofNat 64 off + BitVec.ofNat 64 n + 1#64 =
    p + BitVec.ofNat 64 (off + n + 1) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, Nat.add_assoc]

/-! ## The store -/

/-- A level handle that decodes is a live level node. -/
theorem node_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome = true) :
    ∃ w, st.node? h = some (.l w) := by
  cases hv : st.viewL? h with
  | none =>
    have h0 : st.decodeL h = none := by rw [Store.decodeL.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w =>
    refine ⟨w, ?_⟩
    unfold Store.viewL? at hv
    split at hv
    · rename_i v hn
      cases hv
      exact hn
    · cases hv

/-- A live node's handle is a u32. -/
theorem node_lt32 {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hn : st.node? h = some v) : h < 2 ^ 32 := by
  have h1 := (node_span hwf hn).2
  have h3 : h < st.top := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.words_pos v)) h1
  exact Nat.lt_of_lt_of_le h3 (Nat.le_trans hwf.top_le hwf.cap_le)

theorem decodeL_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeL h).isSome = true) : h < 2 ^ 32 :=
  let ⟨_, hn⟩ := node_of_decodeL hd
  node_lt32 hwf hn

theorem decodeN_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeN h).isSome = true) : h < 2 ^ 32 := by
  have h1 : h < st.top := Nat.lt_of_le_of_lt (Nat.le_add_right h 2) (name_word_lt hwf hd)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans hwf.top_le hwf.cap_le)

theorem intern_node {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hi : st.intern2 v = some (h, st')) :
    st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

/-- The table with one more level entry that decodes. -/
theorem tabDec_pushL {st : Store} {tab : Array HVal} {h : Handle} (ht : TabDec st tab)
    (hd : (st.decodeL h).isSome = true) : TabDec st (tab.push (.l h)) := by
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j tab.size with h1 | h1
  · rw [Array.getElem_push_lt h1]; exact ht j h1
  · have e : j = tab.size := by omega
    subst e
    rw [Array.getElem_push_eq]
    exact hd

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

/-! ## The slot words -/

theorem or_lvl {r : BitVec 64} (hr : r.toNat < 2 ^ 32) : r ||| 8589934592#64 = slotOf (.l r.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, slotOf, hdlOf, sortOf, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.or_comm,
    show (8589934592 : Nat) % 2 ^ 64 = 2 ^ 32 * 2 by decide, ← Nat.two_pow_add_eq_or_of_lt hr]
  omega

theorem or_expr {r : BitVec 64} (hr : r.toNat < 2 ^ 32) : r ||| 12884901888#64 = slotOf (.e r.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, slotOf, hdlOf, sortOf, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.or_comm,
    show (12884901888 : Nat) % 2 ^ 64 = 2 ^ 32 * 3 by decide, ← Nat.two_pow_add_eq_or_of_lt hr]
  omega

/-! ## Memory -/

theorem split_room {r : BitVec 64} {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 G) G =
      memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 G) (G - (8 + d)) := by
  rw [memRegion_split_top (n := 8 + d) (by omega) hG,
    memRegion_split_top (r := r) (d := 8 + d) (n := 8) (by omega) (by omega), show 8 + d - 8 = d by omega,
    sepConj_assoc]
  congr 3
  rw [BitVec.ofNat_add]; bv_omega

theorem split_bytes (a : BitVec 64) (L : List (BitVec 8)) {off : Nat} (h : off ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take off) ∗ ((a + BitVec.ofNat 64 off) ↦ᵣ L.drop off) := by
  conv => lhs; rw [← List.take_append_drop off L]
  rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left h]

theorem room_off {r : BitVec 64} {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    ((r - (8 : BitVec 64) - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - (8 + d) := by
  have h1 : r - (8 : BitVec 64) - BitVec.ofNat 64 d - (r - BitVec.ofNat 64 G) = BitVec.ofNat 64 (G - (8 + d)) := by
    have e8 : (8 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    rw [e8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r.isLt
    omega
  rw [h1, BitVec.toNat_ofNat]; omega

/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

abbrev ArmMem (r : BitVec 64) (G : Nat) (x : EntArgs) (ra : Int64) (t : MachineData) (w : WholeImg2)
    (e : Env) (R : SepProp) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r + 8#64) 16 ∗
    memRegion (r - BitVec.ofNat 64 G) G ∗
    (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
      EnvCells t.regs.r14.toBitVec e) ∗ R)

/-- The ghost value of a `pn_ref` call at `off` bytes after the cursor, for a slot of sort `srt`. -/
def refArgs (x : EntArgs) (off srt : Nat) (w : WholeImg2) (e : Env) : ConLecheX86.F2.Prove.Pins.Ref.Args :=
  ⟨x.p + BitVec.ofNat 64 off, x.L.drop off, x.i, srt, x.st, w, x.anonH, x.lzH, e.W, e.scr, x.tab⟩

/-- The target of a direct call. -/
theorem tgtL {aw : Width} {s : MachineData} {l : String} :
    ∀ m pr, @TargetIs _ (.mk aw) (.rel (.sub (.label l) .after_current_instruction)) { s with dmem := m } pr
      (Kraken.Labels.label! l).toBitVec :=
  fun m pr => X86WP.tgt_label (M := fun _ => True) m trivial pr

set_option maxHeartbeats 4000000 in
theorem ref_call {G dR : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n0 : Nat}
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {w : WholeImg2} {e : Env} (off srt : Nat)
    (htgt : ∀ m pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "pn_ref").toBitVec)
    (hdR : 8 + dR ≤ G) (hG : G + 56 < 2 ^ 64)
    (hfr : FrameRegs G t s)
    (hdi : s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 off) (hsi : s.regs.rsi.toBitVec.toNat = x.i)
    (hdx : s.regs.rdx.toBitVec.toNat = srt)
    (hoff : off ≤ x.L.length) (hlf : 0x0A#8 ∉ x.L.take off)
    (hL : LineInv x.L) (hst : StoreOK x.st w x.anonH x.lzH) (henv : EnvOK e) (htmp : TmpOK e.scr.tmp x.tab)
    (hsz : x.tab.size = x.i) (hrd : X86WP.RdOK x.p x.L.length)
    (hwacc : WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w) (heacc : EnvAcc t.regs.r14.toBitVec e)
    (hret : ∀ (s' : MachineData) (n : Nat) (rf : PRef) (h : Handle) (w' : WholeImg2),
      rdRef (line (x.L.drop off)) = some (rf, (line (x.L.drop off)).drop n) → n ≤ (x.L.drop off).length →
      0x0A#8 ∉ (x.L.drop off).take n → Ref.getRef x.anonH x.lzH x.tab srt rf = some h →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 h →
      s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 off + BitVec.ofNat 64 n →
      StoreOK x.st w' x.anonH x.lzH → WGrow2 w w' → WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' → WGeo w w' →
      wpS rest Q (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0))
        (afterCall s s') (Satisfies (ArmMem s.regs.rsp.toBitVec G x ra t w' e R))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0)) s
      (Satisfies (ArmMem s.regs.rsp.toBitVec G x ra t w e R)) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hrf, hwf, hrg, hwg⟩ := hfr
  refine X86WP.wpS_callHe (x := refArgs x off srt w e) (F := ?frame) (fun m _ pr => htgt m pr) href
    (by omega) ?hmem hal hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hmem =>
    simp only [ArmMem, ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, refArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      EnvCells]
    rw [split_room (r := s.regs.rsp.toBitVec) hdR (by omega), split_bytes x.p x.L hoff, h14, h15]
    xent
  case hargs =>
    refine ⟨?_, ?_, ?_, lineInv_drop hL hlf, hst, henv.1, htmp, hsz,
      by show e.W.toNat + 2 ^ 21 < 2 ^ 64; have := henv.2.2.2; omega⟩
    · simp only [callEntry, Reg64s.set64, refArgs]; exact hdi
    · simp only [callEntry, Reg64s.set64, refArgs]; exact hsi
    · simp only [callEntry, Reg64s.set64, refArgs]; exact hdx
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, refArgs, callEntry, MachineData.noMem, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hrd.sub off _ (by rw [List.length_drop]; omega), heacc.1, RdOK.of_wr heacc.2.2.1, hwacc⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hrg.within ?_, hwg.within ?_⟩ <;> (rw [room_off hdR (by omega)]; omega)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    simp only [callEntry, MachineData.noMem, Reg64s.set64] at h14' h15' hdf' hk'
    refine X86WP.Runs.done (Or.inl (ent_end hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') ?_))
    exact any_of (by xent) hm'
  case hret =>
    intro s' hres m hm
    obtain ⟨n, rf, h, hrd', hn, hlf', hget, hrax, hrdx⟩ := hres
    obtain ⟨w', ⟨hst', hgr', hacc', hgeo'⟩, hm'⟩ := sat_open1 hm
    simp only [callEntry, Reg64s.set64, Reg64s.get64, ConLecheX86.F2.Prove.Pins.Ref.cells, refArgs] at hm' hst' hgr' hacc' hgeo'
    rw [h14, h15] at hm' hacc'
    refine hret s' n rf h w' hrd' hn hlf' hget hrax hrdx hst' hgr' hacc' hgeo' m ?_
    refine SepProp.Satisfies.mono ?_ hm'
    simp only [ArmMem, EnvCells]
    rw [split_room (r := s.regs.rsp.toBitVec) hdR (by omega), split_bytes x.p x.L hoff]
    xent

/-- The arm's own give-up: a jump to `cl_exhausted`, the caller's frame kept. -/
theorem arm_exh {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n0 : Nat}
    {s : MachineData} {r : BitVec 64} {w : WholeImg2} {e : Env}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s) :
    ExitS (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0))
      (Kraken.Labels.label! "cl_exhausted") s (Satisfies (ArmMem r G x ra t w e R)) := by
  intro m hm
  exact X86WP.Runs.done (Or.inl (ent_exh h14 h15 hdf hkept (any_of (by simp only [ArmMem]; xent) hm)))

theorem arm_ret {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n0 : Nat}
    {st : MachineData} {r : BitVec 64} {w' : WholeImg2} {e' : Env} (st' : Store) (hG : G + 56 < 2 ^ 64)
    (hr : t.regs.rsp.toBitVec = r + 56#64) (hrsp : st.regs.rsp.toBitVec = r + 64#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : EntRes x st' st.regs.rax.toBitVec st.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      EnvOK e' ∧ EnvKeep x.e e' ∧ Store.Ext x.st st' ∧
      F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us)) :
    ExitS (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0))
      ra st (Satisfies (ArmMem r G x ra t w' e' R)) := by
  intro m hm
  have hrsp' : ({ st with dmem := m } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 := by
    show st.regs.rsp.toBitVec = _
    rw [hrsp, hr]; bv_omega
  exact X86WP.Runs.done (Or.inl (ent_ret hG hr hrsp' hdf hsaved hkept st' w' e' hφ hm))

set_option maxHeartbeats 4000000 in
theorem gen_call {α : Type} {c : Contract α} {dM : Nat} {lab : String}
    (hc : c.Meets dM (Kraken.Labels.label! lab)) (y : α)
    {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t : MachineData} {n0 : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {s : MachineData} {w : WholeImg2} {e : Env} {mres : Option (Handle × Store)} {fw : List Nat}
    (hpre : ∀ t', c.pre y t' = StoreCells2 t'.regs.r15.toBitVec t'.regs.r14.toBitVec w.img ∗
      GenCells t'.regs.r14.toBitVec w.g)
    (hpost : ∀ t' s', c.post y t' s' = GenMadePost2 mres w.img w.g fw s'.regs.rax.toBitVec.toNat t' s')
    (hends : ∀ t' a s', c.ends y t' a s' → MakerEnds t' a s')
    (htgt : ∀ m pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! lab).toBitVec)
    (hdM : 8 + dM ≤ G) (hG : G + 56 < 2 ^ 64) (hfr : FrameRegs G t s)
    (hargs : c.args y (callEntry s 0).noMem) (hacc : c.acc y (callEntry s 0).noMem)
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (g' : GenImg),
      mres = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → GenOKx st' g' →
      PayloadOK2 st' img'.us → Grow2 w.img img' → g'.base = w.g.base → g'.lg = w.g.lg →
      (∀ k ∈ fw, Fresh02 w.img img' s'.regs.rax.toBitVec.toNat k) → Pad02 w.img img' s'.regs.rax.toBitVec.toNat →
      wpS rest Q (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0))
        (afterCall s s') (Satisfies (ArmMem s.regs.rsp.toBitVec G x ra t ⟨img', g', w.bv⟩ e R))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => X86WP.Runs a s' ((cuts G x R ra t).Tgt (pnEntryC.Outcome (G + 56) x R ra t) n0)) s
      (Satisfies (ArmMem s.regs.rsp.toBitVec G x ra t w e R)) := by
  obtain ⟨hrsp, hal, h14, h15, hdf, hkept, hrf, hwf, hrg, hwg⟩ := hfr
  refine X86WP.wpS_callHe (x := y) (F := ?frame) (fun m _ pr => htgt m pr) hc
    (by omega) ?hmem hal hdf hargs ?hret ?hend hacc ?hstk
  case hmem =>
    rw [hpre]
    simp only [ArmMem, WholeCells2, callEntry, Reg64s.get64, Reg64s.set64]
    rw [split_room (r := s.regs.rsp.toBitVec) hdM (by omega), h14, h15]
    xent
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hrg.within ?_, hwg.within ?_⟩ <;> (rw [room_off hdM (by omega)]; omega)
  case hend =>
    intro ra' a' s' hends' hm'
    obtain ⟨⟨hg, h14', h15', hdf', hk'⟩, -, -⟩ := hends _ _ _ hends'
    simp only [callEntry, MachineData.noMem, Reg64s.set64] at h14' h15' hdf' hk'
    refine X86WP.Runs.done (Or.inl (ent_end hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hk') ?_))
    exact any_of (by xent) hm'
  case hret =>
    intro s' _ m hm
    rw [hpost] at hm
    obtain ⟨st', img', g', ⟨hm1, hok', hgen', hpay', hgr', hgb, hgl, hfr0, hpad⟩, hm'⟩ := sat_open3 hm
    simp only [callEntry, Reg64s.set64, Reg64s.get64] at hm' hm1 hfr0 hpad
    rw [h14, h15] at hm'
    refine hret s' st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad m ?_
    refine SepProp.Satisfies.mono ?_ hm'
    simp only [ArmMem, WholeCells2]
    rw [split_room (r := s.regs.rsp.toBitVec) hdM (by omega)]
    xent

end ConLecheX86.F2.Prove.PinsC16.Entry.ArmLvl

namespace ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16 ConLecheX86.Prove.PinsC16.Entry
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK TabDec WholeNext decodeN_old decodeN_top_name intern_decl intern_ext name_word_lt node_of_viewN node_span pnBlobC pnEntryC pnIdnameC viewN_of_decodeN whole_of_bvar whole_of_gen whole_of_hot whole_of_llist whole_of_mkApp whole_of_mkLam whole_of_mkPi
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1 ConLecheX86.F2.Prove.PinsC16.Entry.ArmLvl
open_if_ns ConLecheX86.F2.Prove.PinsC16

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The `ls` arm** (`["ls",u]`): `pn_ref` at a level slot, `]`, `st_mk_lsucc`, the level's slot word. -/
theorem r_ls {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets dM (Kraken.Labels.label! "st_mk_lsucc"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .ls := by
  xenter hk
  obtain ⟨⟨hfr, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨-, -, hL, hst, hse, henv, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrd, hwacc, heacc⟩ := hacc
  have hfr' := hfr
  obtain ⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩ := hfr'
  xrun hk
  refine ref_call href 6 2 tgtL hdR hG hfr (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) hbp rfl
    htag.1 htag.2.1 hL hst henv htmp hsz hrd hwacc heacc ?_
  intro s1 n rf hu w1 hrd1 hn1 hlf1 hget1 hrax1 hrdx1 hst1 hgr1 hacc1 hgeo1
  have hlf6 : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add htag.2.1 hlf1
  have hlt : 6 + n < x.L.length := lt_of_noLF hL hlf6
  have r0 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w1 x.e R) (a := x.p) (L := x.L)
    (addr := s1.regs.rdx.toBitVec) (6 + n) .W8 (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra0 : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb93
  have hb : x.L[6 + n] = 93#8 := byte_of_wob hlt hb93
  have hgl1 := getRef_l hget1
  have hdec : (x.st.decodeL hu).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl1
  have hu32 : hu < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec
  have hacc1' := hacc1
  rw [← h14, ← h15] at hacc1'
  refine gen_call hmk ⟨x.st, w1.img, w1.g, hu⟩ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) tgtL hdM hG
    ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ⟨⟨hst1.1.img, hst1.1.gen, hst1.1.pay⟩, hdec, ?_⟩ ⟨hacc1'.1, hacc1'.2.1⟩ ?_
  · show s1.regs.rax.toBitVec.toNat = hu
    rw [hrax1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by decide) (by decide)))
  intro s3 st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad
  have hW := whole_of_gen (v := .l (.succ hu)) hst1 (StoreEnvOK.of_grow hse hst hgr1) hacc1
    (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok' hgen' hpay' hgr' hgb hgl
  have hwf' : st'.WF := hok'.wf
  have hnode := intern_node (v := .l (.succ hu)) hst1.1.wf hm1
  have hh32 := node_lt32 hwf' hnode
  have hdec' : (st'.decodeL s3.regs.rax.toBitVec.toNat).isSome = true := hwf'.decodes_of_node hnode
  simp only [ArmMem]
  xrun hk
  refine arm_ret st' hG hr56 rfl rfl
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hW.1, hW.2.1, WGrow2.trans hgr1 hW.2.2.1, hW.2.2.2.1, henv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
      F2.Prove.Pins.fresh_of_internW hst1 ((Store.internC2_fixed rfl).trans hm1) hgr' hfr0,
      ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl),
      fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .l (.succ hu)) hst1.1.img hm1 hgr' hpad (Pads.wgrow hst.1 hgr1 hz)⟩
  have hr1 := ref_next hrd1 hlf1 hn1 hlt hb (by decide)
  refine ⟨6 + n + 1, .ls rf, .l s3.regs.rax.toBitVec.toNat, ?_, by omega, noLF_succ hlf6 hlt (by rw [hb]; decide),
    entH_ls hgl1 hm1, hh32, tabDec_pushL (htab.ext hW.2.2.2.2) hdec', or_lvl hh32, ?_⟩
  · rw [ConLecheX86.F2.Prove.PinsC16.Entry.TagAt.entry htag (by decide), rdArgs_ls hr1, line_drop_eq (noLF_succ hlf6 hlt (by rw [hb]; decide)) (by omega)]
  · show s1.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx1, cur_next]

set_option maxHeartbeats 4000000 in
/-- **The `lp` arm** (`["lp",u]`): `pn_ref` at a name slot, `]`, `st_mk_lparam`, the level's slot word. -/
theorem r_lp {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets dM (Kraken.Labels.label! "st_mk_lparam"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .lp := by
  xenter hk
  obtain ⟨⟨hfr, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨-, -, hL, hst, hse, henv, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrd, hwacc, heacc⟩ := hacc
  have hfr' := hfr
  obtain ⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩ := hfr'
  xrun hk
  refine ref_call href 6 1 tgtL hdR hG hfr (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) hbp rfl
    htag.1 htag.2.1 hL hst henv htmp hsz hrd hwacc heacc ?_
  intro s1 n rf hu w1 hrd1 hn1 hlf1 hget1 hrax1 hrdx1 hst1 hgr1 hacc1 hgeo1
  have hlf6 : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add htag.2.1 hlf1
  have hlt : 6 + n < x.L.length := lt_of_noLF hL hlf6
  have r0 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w1 x.e R) (a := x.p) (L := x.L)
    (addr := s1.regs.rdx.toBitVec) (6 + n) .W8 (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra0 : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb93
  have hb : x.L[6 + n] = 93#8 := byte_of_wob hlt hb93
  have hgl1 := getRef_n hget1
  have hdec : (x.st.decodeN hu).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.nDec htab hst.2 hgl1
  have hu32 : hu < 2 ^ 32 := decodeN_lt32 hst.1.wf hdec
  have hacc1' := hacc1
  rw [← h14, ← h15] at hacc1'
  refine gen_call hmk ⟨x.st, w1.img, w1.g, hu⟩ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) tgtL hdM hG
    ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ⟨⟨hst1.1.img, hst1.1.gen, hst1.1.pay⟩, hdec, ?_⟩ ⟨hacc1'.1, hacc1'.2.1⟩ ?_
  · show s1.regs.rax.toBitVec.toNat = hu
    rw [hrax1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by decide) (by decide)))
  intro s3 st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad
  have hW := whole_of_gen (v := .l (.param hu)) hst1 (StoreEnvOK.of_grow hse hst hgr1) hacc1
    (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok' hgen' hpay' hgr' hgb hgl
  have hwf' : st'.WF := hok'.wf
  have hnode := intern_node (v := .l (.param hu)) hst1.1.wf hm1
  have hh32 := node_lt32 hwf' hnode
  have hdec' : (st'.decodeL s3.regs.rax.toBitVec.toNat).isSome = true := hwf'.decodes_of_node hnode
  simp only [ArmMem]
  xrun hk
  refine arm_ret st' hG hr56 rfl rfl
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hW.1, hW.2.1, WGrow2.trans hgr1 hW.2.2.1, hW.2.2.2.1, henv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
      F2.Prove.Pins.fresh_of_internW hst1 ((Store.internC2_fixed rfl).trans hm1) hgr' hfr0,
      ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl),
      fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .l (.param hu)) hst1.1.img hm1 hgr' hpad (Pads.wgrow hst.1 hgr1 hz)⟩
  have hr1 := ref_next hrd1 hlf1 hn1 hlt hb (by decide)
  have hlfE := noLF_succ hlf6 hlt (by rw [hb]; decide)
  refine ⟨6 + n + 1, .lp rf, .l s3.regs.rax.toBitVec.toNat, ?_, by omega, hlfE,
    entH_lp hgl1 hm1, hh32, tabDec_pushL (htab.ext hW.2.2.2.2) hdec', or_lvl hh32, ?_⟩
  · rw [ConLecheX86.F2.Prove.PinsC16.Entry.TagAt.entry htag (by decide), rdArgs_lp hr1, line_drop_eq hlfE (by omega)]
  · show s1.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx1, cur_next]

set_option maxHeartbeats 4000000 in
/-- **The `s` arm** (`["s",u]`): `pn_ref` at a level slot, `]`, `st_mk_sort`, the expression's slot word. -/
theorem r_s {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets dM (Kraken.Labels.label! "st_mk_sort"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .s := by
  xenter hk
  obtain ⟨⟨hfr, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨-, -, hL, hst, hse, henv, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrd, hwacc, heacc⟩ := hacc
  have hfr' := hfr
  obtain ⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩ := hfr'
  xrun hk
  refine ref_call href 5 2 tgtL hdR hG hfr (by show s.regs.rbx.toBitVec + 5#64 = _; rw [hbx]) hbp rfl
    htag.1 htag.2.1 hL hst henv htmp hsz hrd hwacc heacc ?_
  intro s1 n rf hu w1 hrd1 hn1 hlf1 hget1 hrax1 hrdx1 hst1 hgr1 hacc1 hgeo1
  have hlf6 : 0x0A#8 ∉ x.L.take (5 + n) := noLF_add htag.2.1 hlf1
  have hlt : 5 + n < x.L.length := lt_of_noLF hL hlf6
  have r0 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w1 x.e R) (a := x.p) (L := x.L)
    (addr := s1.regs.rdx.toBitVec) (5 + n) .W8 (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra0 : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (5 + n) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb93
  have hb : x.L[5 + n] = 93#8 := byte_of_wob hlt hb93
  have hgl1 := getRef_l hget1
  have hdec : (x.st.decodeL hu).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl1
  have hu32 : hu < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec
  have hacc1' := hacc1
  rw [← h14, ← h15] at hacc1'
  refine gen_call hmk ⟨x.st, w1.img, w1.g, hu⟩ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) tgtL hdM hG
    ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ⟨⟨hst1.1.img, hst1.1.gen, hst1.1.pay⟩, hdec, ?_⟩ ⟨hacc1'.1, hacc1'.2.1⟩ ?_
  · show s1.regs.rax.toBitVec.toNat = hu
    rw [hrax1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by decide) (by decide)))
  intro s3 st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad
  have hW := whole_of_gen (v := .e (.sort hu)) hst1 (StoreEnvOK.of_grow hse hst hgr1) hacc1
    (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok' hgen' hpay' hgr' hgb hgl
  have hwf' : st'.WF := hok'.wf
  have hnode := intern_node (v := .e (.sort hu)) hst1.1.wf hm1
  have hh32 := node_lt32 hwf' hnode
  have hdec' : (st'.decodeE s3.regs.rax.toBitVec.toNat).isSome = true := hwf'.decodes_of_node hnode
  simp only [ArmMem]
  xrun hk
  refine arm_ret st' hG hr56 rfl rfl
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hW.1, hW.2.1, WGrow2.trans hgr1 hW.2.2.1, hW.2.2.2.1, henv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
      F2.Prove.Pins.fresh_of_internW hst1 ((Store.internC2_fixed rfl).trans hm1) hgr' hfr0,
      ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl),
      fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .e (.sort hu)) hst1.1.img hm1 hgr' hpad (Pads.wgrow hst.1 hgr1 hz)⟩
  have hr1 := ref_next hrd1 hlf1 hn1 hlt hb (by decide)
  have hlfE := noLF_succ hlf6 hlt (by rw [hb]; decide)
  refine ⟨5 + n + 1, .s rf, .e s3.regs.rax.toBitVec.toNat, ?_, by omega, hlfE,
    entH_s hgl1 hm1, hh32, tabDec_pushE (htab.ext hW.2.2.2.2) hdec', or_expr hh32, ?_⟩
  · rw [ConLecheX86.F2.Prove.PinsC16.Entry.TagAt.entry htag (by decide), rdArgs_s hr1, line_drop_eq hlfE (by omega)]
  · show s1.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx1, cur_next]

set_option maxHeartbeats 4000000 in
/-- **The `lmax` arm** (`["lM",u,v]`): `pn_ref` at a level slot, `,`, `pn_ref` at a level slot (the first
handle kept in `r12`), `]`, `st_mk_lmax`, the level's slot word. -/
theorem r_lmax {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets dM (Kraken.Labels.label! "st_mk_lmax"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .lmax := by
  xenter hk
  obtain ⟨⟨hfr, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨-, -, hL, hst, hse, henv, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrd, hwacc, heacc⟩ := hacc
  have hfr' := hfr
  obtain ⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩ := hfr'
  xrun hk
  refine ref_call href 6 2 tgtL hdR hG hfr (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) hbp rfl
    htag.1 htag.2.1 hL hst henv htmp hsz hrd hwacc heacc ?_
  intro s1 n rf hu w1 hrd1 hn1 hlf1 hget1 hrax1 hrdx1 hst1 hgr1 hacc1 hgeo1
  have hlf6 : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add htag.2.1 hlf1
  have hlt : 6 + n < x.L.length := lt_of_noLF hL hlf6
  have r0 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w1 x.e R) (a := x.p) (L := x.L)
    (addr := s1.regs.rdx.toBitVec) (6 + n) .W8 (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra0 : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb44
  have hb : x.L[6 + n] = 44#8 := byte_of_wob hlt hb44
  have hlf7 : 0x0A#8 ∉ x.L.take (6 + n + 1) := noLF_succ hlf6 hlt (by rw [hb]; decide)
  refine ref_call href (6 + n + 1) 2 tgtL hdR hG ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ?_ hbp rfl (by omega) hlf7 hL hst1 henv htmp hsz hrd hacc1 heacc ?_
  · show s1.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx1, cur_next]
  intro s2 n2 rf2 hv w2 hrd2 hn2 hlf2 hget2 hrax2 hrdx2 hst2 hgr2 hacc2 hgeo2
  have hlf8 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2) := noLF_add hlf7 hlf2
  have hlt2 : 6 + n + 1 + n2 < x.L.length := lt_of_noLF hL hlf8
  have r1 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w2 x.e R) (a := x.p) (L := x.L)
    (addr := s2.regs.rdx.toBitVec) (6 + n + 1 + n2) .W8 (by simp only [ArmMem]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hrdx2, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra1 : RdOK s2.regs.rdx.toBitVec 1 := by
    rw [hrdx2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n + 1 + n2) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb93
  have hb2 : x.L[6 + n + 1 + n2] = 93#8 := byte_of_wob hlt2 hb93
  have hgl1 := getRef_l hget1
  have hgl2 := getRef_l hget2
  have hdec : (x.st.decodeL hu).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl1
  have hdec2 : (x.st.decodeL hv).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl2
  have hu32 : hu < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec
  have hv32 : hv < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec2
  have hacc2' := hacc2
  rw [← h14, ← h15] at hacc2'
  refine gen_call hmk ⟨x.st, w2.img, w2.g, hu, hv⟩ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) tgtL hdM hG
    ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ⟨⟨hst2.1.img, hst2.1.gen, hst2.1.pay⟩, hdec, hdec2, ?_, ?_⟩ ⟨hacc2'.1, hacc2'.2.1⟩ ?_
  · show s1.regs.rax.toBitVec.toNat = hu
    rw [hrax1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by decide) (by decide)))
  · show s2.regs.rax.toBitVec.toNat = hv
    rw [hrax2, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv32 (Nat.pow_le_pow_right (by decide) (by decide)))
  intro s3 st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad
  have hgr12 := WGrow2.trans hgr1 hgr2
  have hW := whole_of_gen (v := .l (.max hu hv)) hst2 (StoreEnvOK.of_grow hse hst hgr12) hacc2
    (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok' hgen' hpay' hgr' hgb hgl
  have hwf' : st'.WF := hok'.wf
  have hnode := intern_node (v := .l (.max hu hv)) hst2.1.wf hm1
  have hh32 := node_lt32 hwf' hnode
  have hdec' : (st'.decodeL s3.regs.rax.toBitVec.toNat).isSome = true := hwf'.decodes_of_node hnode
  simp only [ArmMem]
  xrun hk
  refine arm_ret st' hG hr56 rfl rfl
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hW.1, hW.2.1, WGrow2.trans hgr12 hW.2.2.1, hW.2.2.2.1, henv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
      F2.Prove.Pins.fresh_of_internW hst2 ((Store.internC2_fixed rfl).trans hm1) hgr' hfr0,
      ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo2 (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl)),
      fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .l (.max hu hv)) hst2.1.img hm1 hgr' hpad
        (Pads.wgrow hst1.1 hgr2 (Pads.wgrow hst.1 hgr1 hz))⟩
  have hr1 := ref_next hrd1 hlf1 hn1 hlt hb (by decide)
  have hr2 := ref_next hrd2 hlf2 hn2 hlt2 hb2 (by decide)
  have hlfE := noLF_succ hlf8 hlt2 (by rw [hb2]; decide)
  refine ⟨6 + n + 1 + n2 + 1, .lM rf rf2, .l s3.regs.rax.toBitVec.toNat, ?_, by omega, hlfE,
    entH_lM hgl1 hgl2 hm1, hh32, tabDec_pushL (htab.ext hW.2.2.2.2) hdec', or_lvl hh32, ?_⟩
  · rw [ConLecheX86.F2.Prove.PinsC16.Entry.TagAt.entry htag (by decide), rdArgs_lM hr1 hr2, line_drop_eq hlfE (by omega)]
  · show s2.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx2, cur_next]

set_option maxHeartbeats 4000000 in
/-- **The `limax` arm** (`["lI",u,v]`): `pn_ref` at a level slot, `,`, `pn_ref` at a level slot (the first
handle kept in `r12`), `]`, `st_mk_limax`, the level's slot word. -/
theorem r_limax {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets dM (Kraken.Labels.label! "st_mk_limax"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .limax := by
  xenter hk
  obtain ⟨⟨hfr, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨-, -, hL, hst, hse, henv, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrd, hwacc, heacc⟩ := hacc
  have hfr' := hfr
  obtain ⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩ := hfr'
  xrun hk
  refine ref_call href 6 2 tgtL hdR hG hfr (by show s.regs.rbx.toBitVec + 6#64 = _; rw [hbx]) hbp rfl
    htag.1 htag.2.1 hL hst henv htmp hsz hrd hwacc heacc ?_
  intro s1 n rf hu w1 hrd1 hn1 hlf1 hget1 hrax1 hrdx1 hst1 hgr1 hacc1 hgeo1
  have hlf6 : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add htag.2.1 hlf1
  have hlt : 6 + n < x.L.length := lt_of_noLF hL hlf6
  have r0 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w1 x.e R) (a := x.p) (L := x.L)
    (addr := s1.regs.rdx.toBitVec) (6 + n) .W8 (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra0 : RdOK s1.regs.rdx.toBitVec 1 := by
    rw [hrdx1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb44
  have hb : x.L[6 + n] = 44#8 := byte_of_wob hlt hb44
  have hlf7 : 0x0A#8 ∉ x.L.take (6 + n + 1) := noLF_succ hlf6 hlt (by rw [hb]; decide)
  refine ref_call href (6 + n + 1) 2 tgtL hdR hG ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ?_ hbp rfl (by omega) hlf7 hL hst1 henv htmp hsz hrd hacc1 heacc ?_
  · show s1.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx1, cur_next]
  intro s2 n2 rf2 hv w2 hrd2 hn2 hlf2 hget2 hrax2 hrdx2 hst2 hgr2 hacc2 hgeo2
  have hlf8 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2) := noLF_add hlf7 hlf2
  have hlt2 : 6 + n + 1 + n2 < x.L.length := lt_of_noLF hL hlf8
  have r1 := rd_at (Q := ArmMem s.regs.rsp.toBitVec G x ra t w2 x.e R) (a := x.p) (L := x.L)
    (addr := s2.regs.rdx.toBitVec) (6 + n + 1 + n2) .W8 (by simp only [ArmMem]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hrdx2, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
  have ra1 : RdOK s2.regs.rdx.toBitVec 1 := by
    rw [hrdx2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact hrd.sub (6 + n + 1 + n2) 1 (by omega)
  simp only [ArmMem]
  xrun hk
  · exact arm_exh h14 h15 rfl hkept
  rename_i hb93
  have hb2 : x.L[6 + n + 1 + n2] = 93#8 := byte_of_wob hlt2 hb93
  have hgl1 := getRef_l hget1
  have hgl2 := getRef_l hget2
  have hdec : (x.st.decodeL hu).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl1
  have hdec2 : (x.st.decodeL hv).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.lDec htab hst.2 hgl2
  have hu32 : hu < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec
  have hv32 : hv < 2 ^ 32 := decodeL_lt32 hst.1.wf hdec2
  have hacc2' := hacc2
  rw [← h14, ← h15] at hacc2'
  refine gen_call hmk ⟨x.st, w2.img, w2.g, hu, hv⟩ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h) tgtL hdM hG
    ⟨hr56, hal, h14, h15, rfl, hkept, hrd64, hwr64, hrdG, hwrG⟩
    ⟨⟨hst2.1.img, hst2.1.gen, hst2.1.pay⟩, hdec, hdec2, ?_, ?_⟩ ⟨hacc2'.1, hacc2'.2.1⟩ ?_
  · show s1.regs.rax.toBitVec.toNat = hu
    rw [hrax1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hu32 (Nat.pow_le_pow_right (by decide) (by decide)))
  · show s2.regs.rax.toBitVec.toNat = hv
    rw [hrax2, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv32 (Nat.pow_le_pow_right (by decide) (by decide)))
  intro s3 st' img' g' hm1 hok' hgen' hpay' hgr' hgb hgl hfr0 hpad
  have hgr12 := WGrow2.trans hgr1 hgr2
  have hW := whole_of_gen (v := .l (.imax hu hv)) hst2 (StoreEnvOK.of_grow hse hst hgr12) hacc2
    (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok' hgen' hpay' hgr' hgb hgl
  have hwf' : st'.WF := hok'.wf
  have hnode := intern_node (v := .l (.imax hu hv)) hst2.1.wf hm1
  have hh32 := node_lt32 hwf' hnode
  have hdec' : (st'.decodeL s3.regs.rax.toBitVec.toNat).isSome = true := hwf'.decodes_of_node hnode
  simp only [ArmMem]
  xrun hk
  refine arm_ret st' hG hr56 rfl rfl
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨?_, hW.1, hW.2.1, WGrow2.trans hgr12 hW.2.2.1, hW.2.2.2.1, henv,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
      F2.Prove.Pins.fresh_of_internW hst2 ((Store.internC2_fixed rfl).trans hm1) hgr' hfr0,
      ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo2 (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hgl)),
      fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .l (.imax hu hv)) hst2.1.img hm1 hgr' hpad
        (Pads.wgrow hst1.1 hgr2 (Pads.wgrow hst.1 hgr1 hz))⟩
  have hr1 := ref_next hrd1 hlf1 hn1 hlt hb (by decide)
  have hr2 := ref_next hrd2 hlf2 hn2 hlt2 hb2 (by decide)
  have hlfE := noLF_succ hlf8 hlt2 (by rw [hb2]; decide)
  refine ⟨6 + n + 1 + n2 + 1, .lI rf rf2, .l s3.regs.rax.toBitVec.toNat, ?_, by omega, hlfE,
    entH_lI hgl1 hgl2 hm1, hh32, tabDec_pushL (htab.ext hW.2.2.2.2) hdec', or_lvl hh32, ?_⟩
  · rw [ConLecheX86.F2.Prove.PinsC16.Entry.TagAt.entry htag (by decide), rdArgs_lI hr1 hr2, line_drop_eq hlfE (by omega)]
  · show s2.regs.rdx.toBitVec + 1#64 = _
    rw [hrdx2, cur_next]

end ConLecheX86.F2.Prove.PinsC16.Entry
