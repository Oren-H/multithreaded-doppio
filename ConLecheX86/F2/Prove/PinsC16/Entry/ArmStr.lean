import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.Prove.PinsC16.StrSpec
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.Prove.Store.MkApp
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
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry.ArmStr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16 ConLecheX86.Prove.PinsC16.Entry
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK TabDec WholeNext intern_decl intern_ext name_word_lt node_of_viewN node_span viewN_of_decodeN
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1 ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.F2.Prove.PinsC16

variable [XHost]

/-! ## The frame across a call -/

omit [XHost] in
/-- The callees' room of `G` bytes below the frame's `rsp` `r`, as a call of reservation `d` uses it: its return
cell, its reservation, the rest. -/
theorem room_call (r : BitVec 64) {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 G) G =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 d) d ∗
        memRegion (r - BitVec.ofNat 64 G) (G - 8 - d)) := by
  rw [memRegion_split_top (n := 8) (by lia) hG]
  have e1 : r - BitVec.ofNat 64 G = (r - 8#64) - BitVec.ofNat 64 (G - 8) := by
    have : BitVec.ofNat 64 G = BitVec.ofNat 64 (G - 8) + 8#64 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (by lia)]
    rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, memRegion_split_top (r := r - 8#64) (n := d) (d := G - 8) (by lia) (by lia)]

/-- The stack of a callee of reservation `d` called from the frame's `rsp` `r`. -/
theorem stack_call {r : BitVec 64} {G d : Nat} (hd : 8 + d ≤ G) (hG : G < 2 ^ 64)
    (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G) (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) :
    StackAt d (r - 8#64) := by
  have ho : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have e : (r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G) = BitVec.ofNat 64 (G - 8 - d) := by
      have : BitVec.ofNat 64 G = BitVec.ofNat 64 (G - 8 - d) + BitVec.ofNat 64 d + 8#64 := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; lia
      rw [this]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; lia
  exact ⟨hr.within (by lia), hw.within (by lia)⟩

/-- **The memory of an arm** at the frame's `rsp` `r`, the image `w` and the reader's cells `e`: the cut's memory
(`cuts`, the arms' entry) at other ghosts. -/
def ArmMem (G : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (w : WholeImg2) (e : Env) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r + 8#64) 16 ∗
    memRegion (r - BitVec.ofNat 64 G) G ∗
    (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w ∗
      EnvCells t.regs.r14.toBitVec e) ∗ R)

/-! ## WP helpers -/

/-- Weakening of the memory assertion, as an entailment. -/
theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : X86WP.wpS p Q E s (SepProp.Satisfies P')) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  X86WP.wpS_conseq (fun _ hm => SepProp.Satisfies.mono h hm) k

/-- A load inside read-only bytes of the assertion, as a hypothesis of the rest of the WP. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width)
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_at off w h hoff haddr)

omit [XHost] in
/-- Three ghosts opened under a pure fact, the existential inside a call's post `(∃ .. ∗ C) ∗ F`. -/
theorem sat_open3c {α β γ : Type} {A B C F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ C) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ ((D a b c ∗ C) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝) (D a b c) C, sepConj_assoc (⌜φ a b c⌝) (D a b c ∗ C) F,
    sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3c {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((D a b c ∗ C) ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ C) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3c hm; h a b c hφ m hm'

omit [XHost] in
/-- Three ghosts opened under a pure fact, the existential a call's whole post `(∃ ..) ∗ F`. -/
theorem sat_open3b {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (D a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝) (D a b c) F, sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3b {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {D : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (D a b c ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ D a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3b hm; h a b c hφ m hm'

omit [XHost] in
/-- One ghost opened under a pure fact, the existential a call's whole post `(∃ ..) ∗ F` (`pnRefC`'s form). -/
theorem sat_open1b {α : Type} {A B F : SepProp} {φ : α → Prop} {D : α → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ D a) ∗ F)) :
    ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (D a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝) (D a) F, sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open1b {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {D : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (D a ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ D a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1b hm; h a hφ m hm'

/-! ## The line and the M6 reader -/

section
omit [XHost]

theorem rdArgs_lstr (xs : List UInt8) :
    rdArgs "lstr" xs = (do let (s, xs) ← cStr xs; (strip (lit "]") xs).map fun zs => (PEnt.lstr s, zs)) := by
  simp only [rdArgs]
  rfl

theorem rdArgs_ns_of {xs ys zs : List UInt8} {p : PRef} {s : String} (h1 : cRef xs = some (p, ys))
    (h2 : cStr ys = some (s, zs)) :
    rdArgs "ns" xs = (strip (lit "]") zs).map fun ws => (PEnt.ns p s, ws) := by
  simp only [rdArgs, ↓reduceIte, h1]
  show Option.bind (cStr ys) _ = _
  rw [h2]
  rfl

theorem rdArgs_lstr_of {xs zs : List UInt8} {s : String} (h2 : cStr xs = some (s, zs)) :
    rdArgs "lstr" xs = (strip (lit "]") zs).map fun ws => (PEnt.lstr s, ws) := by
  rw [rdArgs_lstr, h2]
  rfl

theorem strip_comma (ys : List UInt8) : strip (lit ",") (44 :: ys) = some ys := by
  rw [show lit "," = [44] by decide +kernel]; rfl

theorem strip_rb (ys : List UInt8) : strip (lit "]") (93 :: ys) = some ys := by
  rw [show lit "]" = [93] by decide +kernel]; rfl

theorem toUTF8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [PsStr.toList_eq, Array.length_toList, String.toUTF8_eq_toByteArray, ← String.size_toByteArray]
  rfl

theorem utf8Bytes_eq (s : String) : utf8Bytes s = s.toUTF8.toList := by
  rw [utf8Bytes, PsStr.toList_eq, String.toUTF8_eq_toByteArray]

theorem bytesU_map (L : List (BitVec 8)) : (bytesU L).map UInt8.toBitVec = L := by
  simp [bytesU, Function.comp_def]
theorem lf_take_add {L : List (BitVec 8)} {a b : Nat} (h1 : 0x0A#8 ∉ L.take a)
    (h2 : 0x0A#8 ∉ (L.drop a).take b) : 0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add, List.mem_append]
  rintro (h | h)
  · exact h1 h
  · exact h2 h

theorem lf_take_succ {L : List (BitVec 8)} {a : Nat} (h1 : 0x0A#8 ∉ L.take a) (ha : a < L.length)
    (hne : L[a] ≠ 0x0A#8) : 0x0A#8 ∉ L.take (a + 1) := by
  refine lf_take_add h1 ?_
  rw [List.drop_eq_getElem_cons ha, List.take_succ_cons, List.take_zero, List.mem_singleton]
  exact fun h => hne h.symm

theorem line_drop_eq {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    (line L).drop n = line (L.drop n) := by
  rw [line_take_drop h hn, List.drop_append]
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; lia
  rw [hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by lia), List.nil_append]

theorem lstr_read {L : List (BitVec 8)} {n2 : Nat} {str : String} (htag : TagAt L "lstr" 8)
    (hrd : rdStr (line (L.drop 8)) = some (str, (line (L.drop 8)).drop n2))
    (hlf2 : 0x0A#8 ∉ (L.drop 8).take n2) (hn2 : n2 < L.length - 8) (hb : L[8 + n2]'(by lia) = 93#8) :
    rdEntry (line L) = some (.lstr str, (line L).drop (8 + n2 + 1)) ∧ 8 + n2 + 1 ≤ L.length ∧
      0x0A#8 ∉ L.take (8 + n2 + 1) := by
  have hlf8 := htag.2.1
  have hall : 0x0A#8 ∉ L.take (8 + n2 + 1) :=
    lf_take_succ (lf_take_add hlf8 hlf2) (by lia) (by rw [hb]; decide)
  refine ⟨?_, by lia, hall⟩
  rw [htag.entry (by decide)]
  have hc : cStr (44 :: line (L.drop 8)) = some (str, (line (L.drop 8)).drop n2) := by
    simp only [cStr, strip_comma]; exact hrd
  rw [rdArgs_lstr_of hc, line_drop_eq hlf2 (by rw [List.length_drop]; lia), List.drop_drop,
    line_of_ne (by lia) (by rw [hb]; decide), hb, line_drop_eq hall (by lia)]
  rw [show UInt8.ofBitVec 93#8 = 93 from rfl, strip_rb]
  rfl

theorem or_tag {r : BitVec 64} {h c : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) (hc : c < 2 ^ 32) :
    r ||| BitVec.ofNat 64 (c * 2 ^ 32) = pack h c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, hr, pack, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : c * 2 ^ 32 < 2 ^ 64 := by
    have : c * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hc (by decide)
    simpa using this
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by lia), Nat.or_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hh, Nat.add_comm]

theorem tabDec_push {st : Store} {tab : Array HVal} {v : HVal} (ht : TabDec st tab)
    (hv : match v with
      | .n h => (st.decodeN h).isSome = true
      | .l h => (st.decodeL h).isSome = true
      | .e h => (st.decodeE h).isSome = true) : TabDec st (tab.push v) := by
  intro j hj
  rw [Array.size_push] at hj
  by_cases hlt : j < tab.size
  · rw [Array.getElem_push_lt hlt]; exact ht j hlt
  · have hj' : j = tab.size := by lia
    subst hj'
    rw [Array.getElem_push_eq]; exact hv

theorem entH_lstr {anonH lzH : Handle} {tab : Array HVal} {st st1 st2 : Store} {str : String} {h1 h2 : Handle}
    (hm1 : st.internSC2 str = some (h1, st1)) (hm2 : st1.mkStrLit2 h1 = some (h2, st2)) :
    entHMkF2 anonH lzH tab (.lstr str) st = some (.e h2, st2) := by
  simp [entHMkF2, lift, hm1, hm2, bind, StateT.bind, Pure.pure, StateT.pure]

theorem entH_ns {anonH lzH : Handle} {tab : Array HVal} {st st1 st2 : Store} {r : PRef} {str : String}
    {hp h1 h2 : Handle} (hg : getNH anonH tab r = some hp) (hm1 : st.internSC2 str = some (h1, st1))
    (hm2 : st1.mkNStr2 hp h1 = some (h2, st2)) :
    entHMkF2 anonH lzH tab (.ns r str) st = some (.n h2, st2) := by
  simp [entHMkF2, lift, need, hg, hm1, hm2, bind, StateT.bind, Pure.pure, StateT.pure]

/-- A cursor with no LF before it, in a line that has one, is inside the bytes. -/
theorem lt_of_lineInv {L : List (BitVec 8)} {n : Nat} (hL : LineInv L) (hlf : 0x0A#8 ∉ L.take n) :
    n < L.length := by
  obtain ⟨⟨e, he, he8⟩, -⟩ := hL
  have hle : n ≤ e := by
    rcases Nat.lt_or_ge e n with h1 | h1
    · exfalso; apply hlf
      rw [List.mem_iff_getElem]
      have hel : e < L.length := by lia
      refine ⟨e, by rw [List.length_take]; lia, ?_⟩
      rw [List.getElem_take]
      rw [List.getElem?_eq_getElem hel] at he
      exact Option.some.inj he
    · exact h1
  lia

/-- The read-only bytes cut at `o`. -/
theorem ro_cut (a : BitVec 64) (L : List (BitVec 8)) (o : Nat) (ho : o ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take o) ∗ ((a + BitVec.ofNat 64 o) ↦ᵣ L.drop o) := by
  have h := pointsToBytesRO_append a (L.take o) (L.drop o)
  rw [List.take_append_drop, List.length_take_of_le ho] at h
  exact h

/-- A name handle that decodes is below `2^32`. -/
theorem nm_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeN h).isSome = true) : h < 2 ^ 32 := by
  have h1 := name_word_lt hok.wf hd
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  simp only [Handle] at *
  lia

theorem getRef_one' {anonH lzH : Handle} {tab : Array HVal} {r : PRef} :
    Ref.getRef anonH lzH tab 1 r = getNH anonH tab r := by
  simp [Ref.getRef]

/-- M6 reads the `ns` entry: the tag, the name REF `r` (`n1` bytes from byte 6), the comma, the string (`n2`
bytes from byte `7 + n1`), the `]`. -/
theorem ns_read {L : List (BitVec 8)} {n1 n2 : Nat} {r : PRef} {str : String} (htag : TagAt L "ns" 6)
    (hrd1 : rdRef (line (L.drop 6)) = some (r, (line (L.drop 6)).drop n1))
    (hlf1 : 0x0A#8 ∉ (L.drop 6).take n1) (hn1 : n1 < L.length - 6) (hc : L[6 + n1]'(by lia) = 44#8)
    (hrd2 : rdStr (line (L.drop (7 + n1))) = some (str, (line (L.drop (7 + n1))).drop n2))
    (hlf2 : 0x0A#8 ∉ (L.drop (7 + n1)).take n2) (hn2 : n2 < L.length - (7 + n1))
    (hb : L[7 + n1 + n2]'(by lia) = 93#8) :
    rdEntry (line L) = some (.ns r str, (line L).drop (7 + n1 + n2 + 1)) ∧ 7 + n1 + n2 + 1 ≤ L.length ∧
      0x0A#8 ∉ L.take (7 + n1 + n2 + 1) := by
  have hlf6 := htag.2.1
  have hall7 : 0x0A#8 ∉ L.take (7 + n1) := by
    have := lf_take_succ (lf_take_add hlf6 hlf1) (by lia) (by rw [hc]; decide)
    rwa [show 6 + n1 + 1 = 7 + n1 by lia] at this
  have hall : 0x0A#8 ∉ L.take (7 + n1 + n2 + 1) :=
    lf_take_succ (lf_take_add hall7 hlf2) (by lia) (by rw [hb]; decide)
  refine ⟨?_, by lia, hall⟩
  rw [htag.entry (by decide)]
  have hc1 : cRef (44 :: line (L.drop 6)) = some (r, 44 :: line (L.drop (7 + n1))) := by
    simp only [cRef, strip_comma]
    show rdRef (line (L.drop 6)) = _
    rw [hrd1, line_drop_eq hlf1 (by rw [List.length_drop]; lia), List.drop_drop,
      line_of_ne (by lia) (by rw [hc]; decide), hc, show 6 + n1 + 1 = 7 + n1 by lia]
    rfl
  have hc2 : cStr (44 :: line (L.drop (7 + n1))) = some (str, 93 :: line (L.drop (7 + n1 + n2 + 1))) := by
    simp only [cStr, strip_comma]
    show rdStr (line (L.drop (7 + n1))) = _
    rw [hrd2, line_drop_eq hlf2 (by rw [List.length_drop]; lia), List.drop_drop,
      line_of_ne (by lia) (by rw [hb]; decide), hb]
    rfl
  rw [rdArgs_ns_of hc1 hc2, strip_rb, line_drop_eq hall (by lia)]
  rfl

end

end ConLecheX86.F2.Prove.PinsC16.Entry.ArmStr

namespace ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16 ConLecheX86.Prove.PinsC16.Entry
open ConLecheX86.Prove.Pins hiding DeclLive EntArgs Env EnvCells StoreEnvOK TabDec WholeNext intern_decl intern_ext name_word_lt node_of_viewN node_span viewN_of_decodeN
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1 ConLecheX86.F2.Prove.PinsC16.Entry.ArmStr
open_if_ns ConLecheX86.F2.Prove.PinsC16

variable [XHost]

/-! ## Two sums of addresses, over variables -/

omit [XHost] in
/-- The entry's `rsp` behind the return: 56 bytes of frame and the return cell. -/
theorem rsp_out (r : BitVec 64) : r + 64#64 = r + 56#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
/-- The line's place behind `["ns",REF,STR]`. -/
theorem ns_end (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (7 + a) + BitVec.ofNat 64 b + 1#64 = p + BitVec.ofNat 64 (7 + a + b + 1) := by
  rw [BitVec.ofNat_add (7 + a + b) 1, BitVec.ofNat_add (7 + a) b, ← BitVec.add_assoc, ← BitVec.add_assoc]

/-! ## The lstr arm -/

set_option maxHeartbeats 8000000 in
theorem r_lstr {k : Nat} (hk : XInfixAt code k) {G dS dI dL : Nat}
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hlit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets dL (Kraken.Labels.label! "st_mk_strlit"))
    (hS : 8 + dS ≤ G) (hI : 8 + dI ≤ G) (hL : 8 + dL ≤ G) (hG : G + 56 < 2 ^ 64)
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .lstr := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  have hargs' : pnEntryC.args x t := hargs
  have hacc' : pnEntryC.acc x t := hacc
  obtain ⟨hdi, hsi, hline, hsok, hseok, heok, htmp, hsize, htab⟩ := hargs'
  obtain ⟨hrdL, hwacc, heacc⟩ := hacc'
  obtain ⟨hn8, hlf8, hc8, xs, hxs, hrds⟩ := htag
  obtain ⟨w0, w1, hsl⟩ : ∃ w0 w1, x.e.slot = [w0, w1] := by
    have h2 := heok.2.1
    match hs : x.e.slot, h2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hL8 : x.L = x.L.take 8 ++ x.L.drop 8 := (List.take_append_drop 8 x.L).symm
  have hsplit : (x.p ↦ᵣ x.L) = (x.p ↦ᵣ x.L.take 8) ∗ ((x.p + 8#64) ↦ᵣ x.L.drop 8) := by
    conv => lhs; rw [hL8]
    rw [pointsToBytesRO_append, List.length_take, Nat.min_eq_left hn8]
  have hLd8 := lineInv_drop hline hlf8
  rw [hsplit, room_call _ hS (by lia)] at hmem ⊢
  simp only [EnvCells] at hmem ⊢
  rw [hsl] at hmem ⊢
  xrun hk
  xcallHe hstr with (⟨⟨x.p + 8#64, x.L.drop 8, t.regs.r14.toBitVec, w0, w1, x.e.sbase, x.e.sbuf⟩, x.e.cap⟩ : ConLecheX86.Prove.Pins.StrC16.Args)
    (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    try xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [hbx], h14 ▸ rfl, hLd8, heok.2.2.1.1, heok.2.2.1.2.2, heok.2.2.1.2.1⟩
  case hacc =>
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := heacc
    exact ⟨by rw [List.length_drop]; exact hrdL.sub 8 _ (by lia), a7, a5, a4, a6,
      X86WP.RdOK.of_wr (hwacc.1.1.sub 2176 8 (by lia))⟩
  case hstk => exact stack_call hS (by lia) hrdG hwrG
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.StrAt, X86WP.afterCall, MachineData.noMem] at hres
    obtain ⟨n2, str, hrd2, hn2le, hlf2, hrdx, hrax, hbytes⟩ := hres
    refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec x.w
      ⟨x.e.W, x.e.scr, [x.p + 9#64, s'.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
    · simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells, ArmMem, EnvCells, callEntry, X86WP.afterCall, MachineData.noMem,
        Reg64s.get64, Reg64s.set64]
      rw [room_call _ hS (by lia), hsplit, show x.p + 8#64 + 1#64 = x.p + 9#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    have hn2 : n2 < (x.L.drop 8).length := by
      obtain ⟨⟨e, he, he8⟩, -⟩ := hLd8
      have hle : n2 ≤ e := by
        rcases Nat.lt_or_ge e n2 with h1 | h1
        · exfalso; apply hlf2
          rw [List.mem_iff_getElem]
          have hel : e < (x.L.drop 8).length := by lia
          refine ⟨e, by rw [List.length_take]; lia, ?_⟩
          rw [List.getElem_take]
          rw [List.getElem?_eq_getElem hel] at he
          exact Option.some.inj he
        · exact h1
      lia
    rw [List.length_drop] at hn2
    refine wpS_rd (a := x.p) (L := x.L) (addr := s'.regs.rdx.toBitVec) (8 + n2) .W8 (by simp only [ArmMem]; xent)
      (by simp only [Width.bytes]; lia) (by rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]) ?_
    intro r0
    have hrd1 : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      have := hrdL.sub (8 + n2) 1 (by lia)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← hrdx] at this
    simp only [Width.bytes] at r0
    xrun hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by simp only [ArmMem]; xent) hm)
    have hb93 : x.L[8 + n2]'(by lia) = 93#8 := by
      have hw : wordOfBytes Width.W8 (List.take 1 (List.drop (8 + n2) x.L)) = 93#8 := by assumption
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat hw
      rw [wob8_at (by lia)] at this
      rw [this]
    obtain ⟨hent, hnL, hlfn⟩ := lstr_read (L := x.L) (n2 := n2) (str := str)
      ⟨hn8, hlf8, hc8, xs, hxs, hrds⟩ hrd2 hlf2 hn2 hb93
    have hlen : (bytesU ((x.L.drop 9).take str.utf8ByteSize)).length = str.utf8ByteSize := by
      rw [List.drop_drop] at hbytes
      rw [hbytes, toUTF8_length]
    rw [bytesU_length, List.length_take, List.length_drop] at hlen
    have hlen9 : 9 + str.utf8ByteSize ≤ x.L.length := by lia
    have hbs : (x.L.drop 9).take str.utf8ByteSize = (utf8Bytes str).map UInt8.toBitVec := by
      rw [utf8Bytes_eq, ← bytesU_map ((x.L.drop 9).take str.utf8ByteSize)]
      rw [List.drop_drop] at hbytes
      rw [hbytes]
    have hwin := pointsToBytesRO_window x.p x.L 9 str.utf8ByteSize hlen9
    have hlen64 : str.utf8ByteSize < 2 ^ 64 := by have := hline.2; lia
    xcallHe hint with (⟨x.st, x.w.img, x.w.g, str, (x.L.drop 9).take str.utf8ByteSize⟩ : ConLecheX86.F2.Prove.Store.InternStr.Args)
      (frame := F2)
    case hd => lia
    case hmem =>
      simp only [ArmMem, ConLecheX86.F2.Prove.Store.InternStr.internStrC, WholeCells2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [h15, h14, hbx, room_call _ hI (by lia), hwin]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hsok.1.img, hsok.1.gen, hsok.1.pay⟩, hbs, ?_⟩
      rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, List.length_take, List.length_drop]
      exact hlen.symm
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h15, h14, hbx]
      refine ⟨hwacc.1, hwacc.2.1, ?_⟩
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by lia)]
      exact hrdL.sub 9 _ (by lia)
    case hstk => exact stack_call hI (by lia) hrdG hwrG
    case hend =>
      intro ra' a' s2 hends hm'
      exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
        hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, GenMadePost2]
      refine wpS_open3c (fun st1 img1 g1 hφ => ?_)
      obtain ⟨hm1, hok1, hg1, hp1, hgr1, hb1, hlg1, -, hpad1⟩ := hφ
      have hpz1 : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st1 img1.us :=
        ConLecheX86.Model.Store.PadsOK2.internC2_ok (v := .s str) hsok.1.img rfl hm1 hgr1 hpad1
      simp only [X86WP.afterCall, MachineData.noMem] at hm1
      refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec ⟨img1, g1, x.w.bv⟩
        ⟨x.e.W, x.e.scr, [x.p + 9#64, s'.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
      · simp only [ArmMem, WholeCells2, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h15, h14, hbx, room_call _ hI (by lia), hwin]
        xent
      have W1 := whole_of_genC2 (v := .s str) (B := t.regs.r15.toBitVec) (S := t.regs.r14.toBitVec) hsok hseok hwacc
        (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok1 hg1 hp1 hgr1 hb1 hlg1
      obtain ⟨-, -, hdec1⟩ := ConLecheX86.Link.internSC2_spec hsok.1.wf hm1
      xrun hk
      xcallHe hlit with (⟨st1, img1, g1, s2.regs.rax.toBitVec.toNat, x.e.lr⟩ : ConLecheX86.F2.Prove.Store.MkStrLit.Args) (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ArmMem, ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC, WholeCells2, EnvCells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [h15, h14, room_call _ hL (by lia)]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok1, hg1, hp1⟩, W1.2.1.1, by rw [hdec1]; rfl, ?_⟩
        first | trivial | rfl
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h15, h14]
        exact ⟨W1.2.2.2.1.1, W1.2.2.2.1.2.1⟩
      case hstk => exact stack_call hL (by lia) hrdG hwrG
      case hend =>
        intro ra' a' s3 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
          hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC, GenMadePost2]
        refine wpS_open3c (fun st2 img2 g2 hφ => ?_)
        obtain ⟨hm2, hok2, hg2, hp2, hgr2, hb2, hlg2, hfr2, hpad2⟩ := hφ
        have hpz2 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us :=
          ConLecheX86.Model.Store.PadsOK2.intern2_ok hok1 hm2 hgr2 hpad2
        simp only [X86WP.afterCall, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64] at hm2
        have W2 := whole_of_gen (v := .e (.strLit s2.regs.rax.toBitVec.toNat)) W1.1 W1.2.1 W1.2.2.2.1
          (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm2 hok2 hg2 hp2 hgr2 hb2 hlg2
        refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec ⟨img2, g2, x.w.bv⟩
          ⟨x.e.W, x.e.scr, [x.p + 9#64, s'.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
        · simp only [ArmMem, WholeCells2, EnvCells, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [h15, h14, room_call _ hL (by lia)]
          xent
        simp only [ArmMem]
        xrun hk
        xend
        have Part12 := WholeNext.trans W1 W2
        obtain ⟨-, -, hdec2⟩ := ConLecheX86.Link.mkStrLit2_spec hok1.wf hdec1 hm2
        have hdec2' : (st2.decodeE s3.regs.rax.toBitVec.toNat).isSome = true := by rw [hdec2]; rfl
        have h32 := (MkApp.kid_facts2 hok2 hdec2').2.2
        refine ent_ret (r := s.regs.rsp.toBitVec) hG hrsp ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st2
          ⟨img2, g2, x.w.bv⟩ ⟨x.e.W, x.e.scr, [x.p + 9#64, s'.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩
          ⟨⟨8 + n2 + 1, .lstr str, .e s3.regs.rax.toBitVec.toNat, hent, hnL, hlfn, entH_lstr hm1 hm2, h32,
            tabDec_push (htab.ext Part12.2.2.2.2) hdec2', ?_, ?_⟩,
            Part12.1, StoreEnvOK.of_lr Part12.2.1 rfl, Part12.2.2.1, Part12.2.2.2.1, ⟨heok.1, rfl, heok.2.2.1, heok.2.2.2⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Part12.2.2.2.2,
            F2.Prove.Pins.fresh_after (v := .e (.strLit s2.regs.rax.toBitVec.toNat))
              (F2.Prove.Pins.fresh_after (v := .s str) (F2.Prove.Pins.fresh_refl x.st x.w.img) hsok hm1 W1.2.2.1
                (fun _ hk => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hk))
              W1.1 ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hm2) W2.2.2.1 hfr2,
            (F2.Prove.Pins.WGeo.gen (img' := img1) hb1 hlg1).trans (F2.Prove.Pins.WGeo.gen hb2 hlg2),
            fun hz => hpz2 (hpz1 hz)⟩ hm
        · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
          rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show s3.regs.rax.toBitVec ||| BitVec.ofNat 64 (3 * 2 ^ 32) = _
          exact or_tag rfl h32 (by decide)
        · show s'.regs.rdx.toBitVec + 1#64 = _
          rw [hrdx, BitVec.ofNat_add, BitVec.ofNat_add]
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The ns arm -/

set_option maxHeartbeats 8000000 in
theorem r_ns {k : Nat} (hk : XInfixAt code k) {G dR dS dI dN : Nat}
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hstr : ConLecheX86.Prove.Pins.StrC16.pnStrC.Meets dS (Kraken.Labels.label! "pn_str"))
    (hint : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets dI (Kraken.Labels.label! "st_intern_str"))
    (hnstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets dN (Kraken.Labels.label! "st_mk_nstr"))
    (hR : 8 + dR ≤ G) (hS : 8 + dS ≤ G) (hI : 8 + dI ≤ G) (hN : 8 + dN ≤ G) (hG : G + 56 < 2 ^ 64)
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .ns := by
  xenter hk
  obtain ⟨⟨⟨hrsp, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  have hargs' : pnEntryC.args x t := hargs
  have hacc' : pnEntryC.acc x t := hacc
  obtain ⟨hdi, hsi, hline, hsok, hseok, heok, htmp, hsize, htab⟩ := hargs'
  obtain ⟨hrdL, hwacc, heacc⟩ := hacc'
  have hn6 : 6 ≤ x.L.length := htag.1
  have hlf6 : 0x0A#8 ∉ x.L.take 6 := htag.2.1
  obtain ⟨sw0, sw1, hsl⟩ : ∃ sw0 sw1, x.e.slot = [sw0, sw1] := by
    have h2 := heok.2.1
    match hs : x.e.slot, h2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  have hsplit : (x.p ↦ᵣ x.L) = (x.p ↦ᵣ x.L.take 6) ∗ ((x.p + 6#64) ↦ᵣ x.L.drop 6) := ro_cut x.p x.L 6 hn6
  have hLd6 := lineInv_drop hline hlf6
  rw [hsplit, room_call _ hR (by lia)] at hmem ⊢
  simp only [EnvCells] at hmem ⊢
  xrun hk
  xcallHe href with (⟨x.p + 6#64, x.L.drop 6, x.i, 1, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ :
      ConLecheX86.F2.Prove.Pins.Ref.Args) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    try xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [hbx], hbp, rfl, hLd6, hsok, heok.1, htmp, hsize, by have := heok.2.2.2; lia⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := heacc
    exact ⟨by rw [List.length_drop]; exact hrdL.sub 6 _ (by lia), a1, X86WP.RdOK.of_wr a3, hwacc⟩
  case hstk => exact stack_call hR (by lia) hrdG hwrG
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s1 hres
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, X86WP.afterCall, MachineData.noMem] at hres
    obtain ⟨n1, r, hp, hrd1, hn1le, hlf1, hget, hrax1, hrdx1⟩ := hres
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1b (fun w1 hφ => ?_)
    obtain ⟨hok1, hwg1, hwacc1, hgeo1⟩ := hφ
    simp only [callEntry, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc1
    refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec w1 x.e) ?_ ?_
    · simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, ArmMem, EnvCells, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, h14, h15]
      rw [room_call _ hR (by lia), hsplit]
      xent
    have hn1 : n1 < (x.L.drop 6).length := lt_of_lineInv hLd6 hlf1
    rw [List.length_drop] at hn1
    refine wpS_rd (a := x.p) (L := x.L) (addr := s1.regs.rdx.toBitVec) (6 + n1) .W8 (by simp only [ArmMem]; xent)
      (by simp only [Width.bytes]; lia) (by rw [hrdx1, BitVec.ofNat_add, BitVec.add_assoc]) ?_
    intro r0
    have hrdc : X86WP.RdOK s1.regs.rdx.toBitVec 1 := by
      have := hrdL.sub (6 + n1) 1 (by lia)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← hrdx1] at this
    simp only [Width.bytes] at r0
    xrun hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by simp only [ArmMem]; xent) hm)
    have hc44 : x.L[6 + n1]'(by lia) = 44#8 := by
      have hw : wordOfBytes Width.W8 (List.take 1 (List.drop (6 + n1) x.L)) = 44#8 := by assumption
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat hw
      rw [wob8_at (by lia)] at this
      rw [this]
    have hlf7 : 0x0A#8 ∉ x.L.take (7 + n1) := by
      have := lf_take_succ (lf_take_add hlf6 hlf1) (by lia) (by rw [hc44]; decide)
      rwa [show 6 + n1 + 1 = 7 + n1 by lia] at this
    have hn7 : 7 + n1 ≤ x.L.length := by lia
    obtain ⟨p2, hp2⟩ : ∃ p2, p2 = x.p + BitVec.ofNat 64 (7 + n1) := ⟨_, rfl⟩
    have hsplit2 : (x.p ↦ᵣ x.L) = (x.p ↦ᵣ x.L.take (7 + n1)) ∗ (p2 ↦ᵣ x.L.drop (7 + n1)) := by
      rw [hp2]; exact ro_cut x.p x.L (7 + n1) hn7
    have hLd7 := lineInv_drop hline hlf7
    xcallHe hstr with (⟨⟨p2, x.L.drop (7 + n1), t.regs.r14.toBitVec, sw0, sw1, x.e.sbase, x.e.sbuf⟩, x.e.cap⟩ : ConLecheX86.Prove.Pins.StrC16.Args)
      (frame := F2)
    case hd => lia
    case hmem =>
      simp only [ArmMem, EnvCells, ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [hsl, room_call _ hS (by lia), hsplit2]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, h14 ▸ rfl, hLd7, heok.2.2.1.1, heok.2.2.1.2.2, heok.2.2.1.2.1⟩
      show (s1.regs.rdx.toBitVec + 1#64 : BitVec 64) = p2
      rw [hrdx1, hp2]
      simp only [BitVec.ofNat_add]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hacc =>
      simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := heacc
      exact ⟨by rw [List.length_drop, hp2]; exact hrdL.sub (7 + n1) _ (by lia), a7, a5, a4, a6,
        X86WP.RdOK.of_wr (hwacc.1.1.sub 2176 8 (by lia))⟩
    case hstk => exact stack_call hS (by lia) hrdG hwrG
    case hend =>
      intro ra' a' s' hends hm'
      exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
        (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
    case hret =>
      intro s2 hres
      simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.StrAt, X86WP.afterCall, MachineData.noMem] at hres
      obtain ⟨n2, str, hrd2, hn2le, hlf2, hrdx2, hrax2, hbytes⟩ := hres
      refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec w1
        ⟨x.e.W, x.e.scr, [p2 + 1#64, s2.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
      · simp only [ConLecheX86.Prove.Pins.StrC16.pnStrC, ConLecheX86.Prove.Pins.StrC16.cells, ArmMem, EnvCells, callEntry, X86WP.afterCall, MachineData.noMem,
          Reg64s.get64, Reg64s.set64]
        rw [room_call _ hS (by lia), hsplit2]
        xent
      have hn2 : n2 < (x.L.drop (7 + n1)).length := lt_of_lineInv hLd7 hlf2
      rw [List.length_drop] at hn2
      refine wpS_rd (a := x.p) (L := x.L) (addr := s2.regs.rdx.toBitVec) (7 + n1 + n2) .W8
        (by simp only [ArmMem]; xent) (by simp only [Width.bytes]; lia)
        (by rw [hrdx2, hp2, BitVec.ofNat_add (7 + n1) n2, BitVec.add_assoc]) ?_
      intro r0'
      have hrdb : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
        have := hrdL.sub (7 + n1 + n2) 1 (by lia)
        rwa [BitVec.ofNat_add (7 + n1) n2, ← BitVec.add_assoc, ← hp2, ← hrdx2] at this
      simp only [Width.bytes] at r0'
      xrun hk
      ·
        xend
        exact ent_exh h14 h15 rfl hkept (any_of (by simp only [ArmMem]; xent) hm)
      have hb93 : x.L[7 + n1 + n2]'(by lia) = 93#8 := by
        have hw : wordOfBytes Width.W8 (List.take 1 (List.drop (7 + n1 + n2) x.L)) = 93#8 := by assumption
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat hw
        rw [wob8_at (by lia)] at this
        rw [this]
      obtain ⟨hent, hnL, hlfn⟩ := ns_read (L := x.L) (n1 := n1) (n2 := n2) (r := r) (str := str)
        htag hrd1 hlf1 hn1 hc44 hrd2 hlf2 hn2 hb93
      have hd81 : List.drop 1 (List.drop (7 + n1) x.L) = List.drop (8 + n1) x.L := by
        rw [List.drop_drop]; congr 1; lia
      rw [hd81] at hbytes
      have hlen : (bytesU ((x.L.drop (8 + n1)).take str.utf8ByteSize)).length = str.utf8ByteSize := by
        rw [hbytes, toUTF8_length]
      rw [bytesU_length, List.length_take, List.length_drop] at hlen
      have hlen8 : 8 + n1 + str.utf8ByteSize ≤ x.L.length := by lia
      have hbs : (x.L.drop (8 + n1)).take str.utf8ByteSize = (utf8Bytes str).map UInt8.toBitVec := by
        rw [utf8Bytes_eq, ← bytesU_map ((x.L.drop (8 + n1)).take str.utf8ByteSize), hbytes]
      obtain ⟨q, hq⟩ : ∃ q, q = x.p + BitVec.ofNat 64 (8 + n1) := ⟨_, rfl⟩
      have hwin : (x.p ↦ᵣ x.L) = (q ↦ᵣ ((x.L.drop (8 + n1)).take str.utf8ByteSize)) ∗
          ((x.p ↦ᵣ x.L.take (8 + n1)) ∗
            ((q + BitVec.ofNat 64 str.utf8ByteSize) ↦ᵣ x.L.drop (8 + n1 + str.utf8ByteSize))) := by
        rw [hq]; exact pointsToBytesRO_window x.p x.L (8 + n1) str.utf8ByteSize hlen8
      have hr13 : s1.regs.rdx.toBitVec + 2#64 = q := by
        rw [hq, hrdx1]
        simp only [BitVec.ofNat_add]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hlen64 : str.utf8ByteSize < 2 ^ 64 := by have := hline.2; lia
      xcallHe hint with (⟨x.st, w1.img, w1.g, str, (x.L.drop (8 + n1)).take str.utf8ByteSize⟩ : ConLecheX86.F2.Prove.Store.InternStr.Args)
        (frame := F3)
      case hd => lia
      case hmem =>
        simp only [ArmMem, ConLecheX86.F2.Prove.Store.InternStr.internStrC, WholeCells2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [h15, h14, hr13, room_call _ hI (by lia), hwin]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hok1.1.img, hok1.1.gen, hok1.1.pay⟩, hbs, ?_⟩
        rw [hrax2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, List.length_take, List.length_drop]
        exact hlen.symm
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h15, h14, hr13]
        refine ⟨hwacc1.1, hwacc1.2.1, ?_⟩
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by lia), hq]
        exact hrdL.sub (8 + n1) _ (by lia)
      case hstk => exact stack_call hI (by lia) hrdG hwrG
      case hend =>
        intro ra' a' s3 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
          hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Store.InternStr.internStrC, GenMadePost2]
        refine wpS_open3c (fun st1 img1 g1 hφ => ?_)
        obtain ⟨hm1, hok1', hg1, hp1, hgr1, hb1, hlg1, -, hpad1⟩ := hφ
        have hpz1 : ConLecheX86.Model.Store.PadsOK2 x.st w1.img.us → ConLecheX86.Model.Store.PadsOK2 st1 img1.us :=
          ConLecheX86.Model.Store.PadsOK2.internC2_ok (v := .s str) hok1.1.img rfl hm1 hgr1 hpad1
        simp only [X86WP.afterCall] at hm1
        refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec ⟨img1, g1, w1.bv⟩
          ⟨x.e.W, x.e.scr, [p2 + 1#64, s2.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
        · simp only [ArmMem, WholeCells2, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [h15, h14, hr13, room_call _ hI (by lia), hwin]
          xent
        have W1 := whole_of_genC2 (v := .s str) (B := t.regs.r15.toBitVec) (S := t.regs.r14.toBitVec) hok1
          (StoreEnvOK.of_grow hseok hsok hwg1) hwacc1
          (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hm1 hok1' hg1 hp1 hgr1 hb1 hlg1
        obtain ⟨-, -, hdec1⟩ := ConLecheX86.Link.internSC2_spec hsok.1.wf hm1
        have hget' : getNH x.anonH x.tab r = some hp := by rw [← getRef_one']; exact hget
        have hn0 : (x.st.decodeN hp).isSome = true := ConLecheX86.Prove.PinsC16.TabDec.nDec htab hsok.2 hget'
        obtain ⟨np, hnp⟩ := Option.isSome_iff_exists.mp hn0
        have hnp1 : st1.decodeN hp = some np := ConLecheX86.Link.decodeN_ext W1.2.2.2.2 hnp
        have hp32 : hp < 2 ^ 32 := nm_lt hsok.1.img hn0
        xrun hk
        xcallHe hnstr with (⟨st1, img1, g1, hp, s3.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkNStr.Args) (frame := F4)
        case hd => lia
        case hmem =>
          simp only [ArmMem, ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, WholeCells2, EnvCells, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [h15, h14, room_call _ hN (by lia)]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨hok1', hg1, hp1⟩, by rw [hnp1]; rfl, by rw [hdec1]; rfl, ?_, ?_⟩
          · have h64 : (hp : Nat) < 2 ^ 64 := Nat.lt_trans hp32 (by decide)
            rw [hrax1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
          · first | trivial | rfl
        case hacc =>
          simp only [ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h15, h14]
          exact ⟨W1.2.2.2.1.1, W1.2.2.2.1.2.1⟩
        case hstk => exact stack_call hN (by lia) hrdG hwrG
        case hend =>
          intro ra' a' s4 hends hm'
          exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
            hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
        case hret =>
          intro s4 _
          simp only [ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC, GenMadePost2]
          refine wpS_open3b (fun st2 img2 g2 hφ => ?_)
          obtain ⟨hm2, hok2, hg2, hp2', hgr2, hb2, hlg2, hfr2, hpad2⟩ := hφ
          have hpz2 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us :=
            ConLecheX86.Model.Store.PadsOK2.intern2_ok hok1' hm2 hgr2 hpad2
          simp only [X86WP.afterCall] at hm2
          have W2 := whole_of_gen (v := .n (.str hp s3.regs.rax.toBitVec.toNat)) W1.1 W1.2.1 W1.2.2.2.1
            (fun _ e => by cases e) (Or.inr (hfr2 2 (by simp))) hm2 hok2 hg2 hp2' hgr2 hb2 hlg2
          refine wpS_ent (P' := ArmMem G x R ra t s.regs.rsp.toBitVec ⟨img2, g2, w1.bv⟩
            ⟨x.e.W, x.e.scr, [p2 + 1#64, s2.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩) ?_ ?_
          · simp only [ArmMem, WholeCells2, EnvCells, callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64]
            rw [h15, h14, room_call _ hN (by lia)]
            xent
          simp only [ArmMem]
          xrun hk
          xend
          have Part12 := WholeNext.trans W1 W2
          obtain ⟨-, -, hdecN2⟩ := ConLecheX86.Link.mkNStr2_spec hok1'.wf hnp1 hdec1 hm2
          have hdec2' : (st2.decodeN s4.regs.rax.toBitVec.toNat).isSome = true := by rw [hdecN2]; rfl
          have h32 := nm_lt hok2 hdec2'
          refine ent_ret (r := s.regs.rsp.toBitVec) hG hrsp ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st2
            ⟨img2, g2, w1.bv⟩ ⟨x.e.W, x.e.scr, [p2 + 1#64, s2.regs.rax.toBitVec], x.e.sbase, x.e.sbuf, x.e.lr, x.e.cap⟩
            ⟨⟨7 + n1 + n2 + 1, .ns r str, .n s4.regs.rax.toBitVec.toNat, hent, hnL, hlfn, entH_ns hget' hm1 hm2,
              h32, tabDec_push (htab.ext Part12.2.2.2.2) hdec2', ?_, ?_⟩,
              Part12.1, StoreEnvOK.of_lr Part12.2.1 rfl, WGrow2.trans hwg1 Part12.2.2.1, Part12.2.2.2.1,
              ⟨heok.1, rfl, heok.2.2.1, heok.2.2.2⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Part12.2.2.2.2,
              F2.Prove.Pins.fresh_after (v := .n (.str hp s3.regs.rax.toBitVec.toNat))
                (F2.Prove.Pins.fresh_after (v := .s str) (F2.Prove.Pins.fresh_refl x.st w1.img) hok1 hm1 W1.2.2.1
                  (fun _ hk => by simp [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords] at hk))
                W1.1 ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hm2) W2.2.2.1 hfr2,
              (hgeo1.trans (F2.Prove.Pins.WGeo.gen (img' := img1) hb1 hlg1)).trans (F2.Prove.Pins.WGeo.gen hb2 hlg2),
              fun hz => hpz2 (hpz1 (Pads.wgrow hsok.1 hwg1 hz))⟩ hm
          · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
            rw [hrsp]; exact rsp_out _
          · show s4.regs.rax.toBitVec ||| _ = _
            exact or_tag (c := 1) rfl h32 (by decide)
          · show s2.regs.rdx.toBitVec + 1#64 = _
            rw [hrdx2, hp2]
            exact ns_end _ n1 n2

end ConLecheX86.F2.Prove.PinsC16.Entry
