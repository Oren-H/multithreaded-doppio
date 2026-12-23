import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.Prove.Store.AccGrow
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2C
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
import ConLecheX86.F2.Gen.HideBV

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
open ConLecheX86.Prove.F1.PsNat (psNatC NatRes)

namespace ArmNat

theorem lit_comma : lit "," = [44] := by decide +kernel
theorem lit_rbrack : lit "]" = [93] := by decide +kernel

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

/-- A byte `c` (not a LF) at `j`, stripped from the line there. -/
theorem strip_byte {L : List (BitVec 8)} {j : Nat} {c : String} {b : UInt8} (hc : lit c = [b])
    (hj : j < L.length) (hb : L[j] = b.toBitVec) (hne : b ≠ 10) :
    strip (lit c) (line (L.drop j)) = some (line (L.drop (j + 1))) := by
  have hne' : L[j] ≠ 0x0A#8 := by
    rw [hb]; intro h; apply hne; exact UInt8.toBitVec_inj.mp (by rw [h]; rfl)
  rw [line_of_ne hj hne', hc]
  have : UInt8.ofBitVec L[j] = b := by rw [hb]
  simp [strip, this]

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

/-- The slot word of a name handle. -/
theorem or_slotN {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    r ||| 4294967296#64 = slotOf (.n h) :=
  or_pack 1 hr hh (by decide)

/-- The table with one more expression entry that decodes. -/
theorem TabDec.pushE {st : Store} {tab : Array HVal} {h : Handle} (ht : TabDec st tab)
    (hd : (st.decodeE h).isSome = true) : TabDec st (tab.push (.e h)) := by
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j tab.size with h1 | h1
  · rw [Array.getElem_push_lt h1]; exact ht j h1
  · have e : j = tab.size := by omega
    subst e
    rw [Array.getElem_push_eq]
    exact hd

/-- The table with one more name entry that decodes. -/
theorem TabDec.pushN {st : Store} {tab : Array HVal} {h : Handle} (ht : TabDec st tab)
    (hd : (st.decodeN h).isSome = true) : TabDec st (tab.push (.n h)) := by
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.lt_or_ge j tab.size with h1 | h1
  · rw [Array.getElem_push_lt h1]; exact ht j h1
  · have e : j = tab.size := by omega
    subst e
    rw [Array.getElem_push_eq]
    exact hd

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

theorem ro_split (a : BitVec 64) (L : List (BitVec 8)) (o : Nat) (ho : o ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take o) ∗ ((a + BitVec.ofNat 64 o) ↦ᵣ L.drop o) := by
  have h := pointsToBytesRO_append a (L.take o) (L.drop o)
  rw [List.take_append_drop, List.length_take_of_le ho] at h
  exact h

/-- The memory after a call whose post opens three ghost values under a pure fact (`xcallR`'s form). -/
theorem sat_open3 {α β γ : Type} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- A run of read-only bytes from offset `o` on, split after `m` more bytes (at the offset `o' = o + m`). -/
theorem ro_split2 (a : BitVec 64) (L : List (BitVec 8)) (o m o' : Nat) (he : o + m = o') (hm : o' ≤ L.length) :
    ((a + BitVec.ofNat 64 o) ↦ᵣ L.drop o) =
      ((a + BitVec.ofNat 64 o) ↦ᵣ (L.drop o).take m) ∗ ((a + BitVec.ofNat 64 o') ↦ᵣ L.drop o') := by
  rw [ro_split (a + BitVec.ofNat 64 o) (L.drop o) m (by rw [List.length_drop]; omega), List.drop_drop,
    BitVec.add_assoc, ← BitVec.ofNat_add, he]

/-- The memory after a call whose post opens one ghost value under a pure fact (`pnRefC`'s form). -/
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) :
    ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- A name handle that decodes is below `2^32`. -/
theorem nameH_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeN h).isSome = true) : h < 2 ^ 32 := by
  have h1 := name_word_lt hok.wf hd
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  simp only [Handle] at *
  omega

/-- A slot lookup of sort 1 is a name lookup. -/
theorem getRef_one {anonH lzH : Handle} {tab : Array HVal} {r : PRef} :
    Ref.getRef anonH lzH tab 1 r = getNH anonH tab r := by
  simp [Ref.getRef]

/-- A slot lookup of sort 3 is an expression lookup. -/
theorem getRef_three {anonH lzH : Handle} {tab : Array HVal} {r : PRef} :
    Ref.getRef anonH lzH tab 3 r = getEH tab r := by
  simp [Ref.getRef]

/-- M6's step of an `nn` entry: the prefix's handle, then `mkNNum`. -/
theorem entH_nn {anonH lzH : Handle} {tab : Array HVal} {p : PRef} {i : Nat} {hp h : Handle} {st st' : Store}
    (hg : getNH anonH tab p = some hp) (hm : st.mkNNum2 hp i = some (h, st')) :
    entHMkF2 anonH lzH tab (.nn p i) st = some (.n h, st') := by
  simp [entHMkF2, hg, need, lift, StateT.bind, StateT.pure, hm, Bind.bind, Pure.pure]

/-- M6's step of an `f` entry: the type's handle, then `mkFVar`. -/
theorem entH_f {anonH lzH : Handle} {tab : Array HVal} {ty : PRef} {i : Nat} {ht h : Handle} {st st' : Store}
    (hg : getEH tab ty = some ht) (hm : st.mkFVar2 i ht = some (h, st')) :
    entHMkF2 anonH lzH tab (.f i ty) st = some (.e h, st') := by
  simp [entHMkF2, hg, need, lift, StateT.bind, StateT.pure, hm, Bind.bind, Pure.pure]

/-- M6's step of a `p` entry: the structure name's handle, the expression's, then `mkProj`. -/
theorem entH_p {anonH lzH : Handle} {tab : Array HVal} {sn e : PRef} {i : Nat} {hs he h : Handle}
    {st st' : Store} (hg1 : getNH anonH tab sn = some hs) (hg2 : getEH tab e = some he)
    (hm : st.mkProj2 hs i he = some (h, st')) :
    entHMkF2 anonH lzH tab (.p sn i e) st = some (.e h, st') := by
  simp [entHMkF2, hg1, hg2, need, lift, StateT.bind, StateT.pure, hm, Bind.bind, Pure.pure]

/-- M6's step of an `le` entry: the three expressions' handles, then `mkLetE`. -/
theorem entH_le {anonH lzH : Handle} {tab : Array HVal} {ty v b : PRef} {ht hv hb h : Handle}
    {st st' : Store} (hg1 : getEH tab ty = some ht) (hg2 : getEH tab v = some hv) (hg3 : getEH tab b = some hb)
    (hm : st.mkLetE2 ht hv hb = some (h, st')) :
    entHMkF2 anonH lzH tab (.le ty v b) st = some (.e h, st') := by
  simp [entHMkF2, hg1, hg2, hg3, need, lift, StateT.bind, StateT.pure, hm, Bind.bind, Pure.pure]

/-- The `rsp` at `retq` (the frame's `rsp + 64`) is the entry's `rsp + 8` (proved apart: `bv_omega` in an arm's
large context is slow). -/
theorem rsp_ret {r : BitVec 64} : r + 64#64 = r + 56#64 + 8#64 := by bv_omega

variable [XHost]

/-- `sat_open3` under a WP judgement. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ (C a b c ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-- `sat_open1` under a WP judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

/-- `wpS_open3` for a post with one more cell `D` after the opened part (`mkNatLitC`'s `LitCell`). -/
theorem wpS_open3L {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A D F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → X86WP.wpS p Q E s (Satisfies (A ∗ (C a b c ∗ (D ∗ F))))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ D) ∗ F))) := by
  rw [sepConj_assoc _ D F]
  exact wpS_open3 h

/-- The stack of a callee of reservation `d` called from a frame whose room of `G` bytes is below `r`. -/
theorem stk_room {r : BitVec 64} {G d : Nat} (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G)
    (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    StackAt d (r - 8#64) := by
  have e : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hr.within (by rw [e]; omega), hw.within (by rw [e]; omega)⟩

/-- A read of read-only bytes inside the memory of a `wpS` goal. -/
theorem wpS_rdRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_at off w h hoff haddr)

set_option maxHeartbeats 4000000 in
theorem r_b {k : Nat} (hk : XInfixAt code k) {G dN dB : Nat} (hG : G + 56 < 2 ^ 64) (hdN : 8 + dN ≤ G)
    (hdB : 8 + dB ≤ G)
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hbv : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets dB (Kraken.Labels.label! "st_mk_bvar"))
    (hnat_m : ∀ (l l' : List UInt8) (v : Nat), ConLeche.Json.parseNumber l = some ((v : Int), l') →
      rdNat l = some (v, l'))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .b := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 5 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 5 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 5#64, x.L.drop 5⟩ : LineArgs)) (F := ?frame) (D := G) (by xtgt) hnat
    ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdN
  case hD => omega
  case hmem =>
    simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [ro_split x.p x.L 5 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop hline hlf5⟩
    show s.regs.rbx.toBitVec + 5#64 = x.p + 5#64
    rw [hbx]
  case hacc =>
    show X86WP.RdOK (x.p + 5#64) (x.L.drop 5).length
    rw [List.length_drop]
    exact hrL.sub 5 _ (by omega)
  case hstk => exact stk_room hrdG hwrG hdN (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hrax, hv19, hnL, hlfn, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (5 + n) := noLF_add hlf5 hlfn
    have hlt : 5 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 5#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (5 + n) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (5 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) n .W8 (by simp only [psNatC]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 5 x.L))) = 93#8 := by assumption
      refine X86WP.Mech.wpS_callR' (x := (⟨x.st, x.w.img, x.w.bv, v⟩ : ConLecheX86.F2.Prove.Store.MkBVar.Args)) (F := ?frame2) (D := G)
        (by xtgt) hbv ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdB
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2, h14, h15]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨hok.1.img, hok.1.bv, ?_⟩
        show s'.regs.rax.toBitVec.toNat = v
        rw [hrax, BitVec.toNat_ofNat]; omega
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        exact ⟨hwacc.1, hwacc.2.2⟩
      case hstk => exact stk_room hrdG hwrG hdB (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
          hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 _
        simp only [ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC]
        refine wpS_open3 (fun st' img' bv' hφ => ?_)
        obtain ⟨hmk, hok', hbv', hgr, hbase⟩ := hφ
        have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
          fresh_of_intern1 hok.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl hbase.2.1
        have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
          fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok hok.1.img hmk hgr hbase.2.2 hz
        xrunH hk
        xend
        simp only [X86WP.afterCall] at hmk
        have hwf := hok.1.wf
        have hdec := (ConLecheX86.Link.mkBVar2_spec hwf hmk).2.2
        have h32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec]; rfl)).2.2
        have hW := whole_of_bvar hok henv hwacc hmk hok' hbv' hgr hbase.1
        have hj : 5 + n < x.L.length := by omega
        have hb : x.L[5 + n] = 93#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb93)
        have hlf6 : 0x0A#8 ∉ x.L.take (5 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
        refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', x.w.g, bv'⟩ x.e
          ⟨⟨5 + n + 1, .b v, .e s2.regs.rax.toBitVec.toNat, ?_, by omega, hlf6, ?_, h32,
            TabDec.pushE (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl), or_slotE rfl h32, ?_⟩,
            hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hW.2.2.2.2, hfr, ConLecheX86.F2.Prove.Pins.WGeo.bvar hbase.1, hpz⟩ ?_
        ·
          rw [htag.entry (by decide)]
          have hr1 : rdNat (line (x.L.drop 5)) = some (v, line (x.L.drop (5 + n))) := by
            rw [hnat_m _ _ v hparse, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
          have hr2 : strip (lit "]") (line (x.L.drop (5 + n))) = some (line (x.L.drop (5 + n + 1))) :=
            strip_byte (c := "]") (b := 93) lit_rbrack hj hb (by decide)
          rw [line_drop_eq hlf6 (by omega)]
          rw [lit_rbrack] at hr2
          simp [rdArgs, cNat, lit_comma, lit_rbrack, strip, hr1, hr2]
        ·
          simp only [entHMkF2, lift]
          show (StateT.bind (fun st => st.mkBVar2 v) (fun h => pure (HVal.e h))) x.st = _
          simp only [StateT.bind, hmk]
          rfl
        · show s'.regs.rdx.toBitVec + 1#64 = _
          rw [hrdx]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · simp only [psNatC, h14, h15] at hm
          rw [ro_split x.p x.L 5 hL5]
          simp only [WholeCells2]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_ln {k : Nat} (hk : XInfixAt code k) {G dN dL : Nat} (hG : G + 56 < 2 ^ 64) (hdN : 8 + dN ≤ G)
    (hdL : 8 + dL ≤ G)
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hnl : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets dL (Kraken.Labels.label! "st_mk_natlit"))
    (hnat_m : ∀ (l l' : List UInt8) (v : Nat), ConLeche.Json.parseNumber l = some ((v : Int), l') →
      rdNat l = some (v, l'))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .ln := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL6 : 6 ≤ x.L.length := htag.1
  have hlf6 : 0x0A#8 ∉ x.L.take 6 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 6#64, x.L.drop 6⟩ : LineArgs)) (F := ?frame) (D := G) (by xtgt) hnat
    ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdN
  case hD => omega
  case hmem =>
    simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [ro_split x.p x.L 6 hL6]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop hline hlf6⟩
    show s.regs.rbx.toBitVec + 6#64 = x.p + 6#64
    rw [hbx]
  case hacc =>
    show X86WP.RdOK (x.p + 6#64) (x.L.drop 6).length
    rw [List.length_drop]
    exact hrL.sub 6 _ (by omega)
  case hstk => exact stk_room hrdG hwrG hdN (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hrax, hv19, hnL, hlfn, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add hlf6 hlfn
    have hlt : 6 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 6#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (6 + n) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (6 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 6#64) (L := x.L.drop 6) n .W8 (by simp only [psNatC]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 6 x.L))) = 93#8 := by assumption
      refine X86WP.Mech.wpS_callR' (x := (⟨x.st, x.w.img, x.w.g, v, x.e.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args)) (F := ?frame2)
        (D := G) (by xtgt) hnl ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdL
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2,
          EnvCells, h14, h15]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨⟨hok.1.img, hok.1.gen, hok.1.pay⟩, henv.1, ?_⟩
        show s'.regs.rax.toBitVec.toNat = v
        rw [hrax, BitVec.toNat_ofNat]; omega
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        exact ⟨hwacc.1, hwacc.2.1⟩
      case hstk => exact stk_room hrdG hwrG hdL (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
          hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 _
        simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, GenMadePost2]
        refine wpS_open3L (fun st' img' g' hφ => ?_)
        obtain ⟨hmk, hok', hg', hp', hgr, hgb, hglg, hfw0, hpad⟩ := hφ
        have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
          fresh_of_intern1 (v := .e (.natLit v)) hok.1.img hmk hgr rfl (hfw0 2 (by simp))
        have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us := by
          have hmk0 := hmk
          rw [ConLecheX86.Model.Store.mkNatLitC2_small (v := v) (by omega)] at hmk0
          exact ConLecheX86.Model.Store.PadsOK2.intern2_ok (v := .e (.natLit v)) hok.1.img hmk0 hgr hpad
        xrunH hk
        xend
        simp only [X86WP.afterCall] at hmk
        have hmk2 := hmk
        rw [ConLecheX86.Model.Store.mkNatLitC2_small (v := v) (by omega)] at hmk2
        have hwf := hok.1.wf
        have hdec := (ConLecheX86.Link.mkNatLit2_spec hwf hmk2).2.2
        have h32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec]; rfl)).2.2
        have hW := whole_of_gen (v := .e (.natLit v)) hok henv hwacc (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hmk2 hok' hg'
          hp' hgr hgb hglg
        have hj : 6 + n < x.L.length := by omega
        have hb : x.L[6 + n] = 93#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb93)
        have hlf7 : 0x0A#8 ∉ x.L.take (6 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
        refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', g', x.w.bv⟩ x.e
          ⟨⟨6 + n + 1, .ln v, .e s2.regs.rax.toBitVec.toNat, ?_, by omega, hlf7, ?_, h32,
            TabDec.pushE (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl), or_slotE rfl h32, ?_⟩,
            hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hW.2.2.2.2, hfr, ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hglg, hpz⟩ ?_
        ·
          rw [htag.entry (by decide)]
          have hr1 : rdNat (line (x.L.drop 6)) = some (v, line (x.L.drop (6 + n))) := by
            rw [hnat_m _ _ v hparse, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
          have hr2 : strip (lit "]") (line (x.L.drop (6 + n))) = some (line (x.L.drop (6 + n + 1))) :=
            strip_byte (c := "]") (b := 93) lit_rbrack hj hb (by decide)
          rw [line_drop_eq hlf7 (by omega)]
          rw [lit_rbrack] at hr2
          simp [rdArgs, cNat, lit_comma, lit_rbrack, strip, hr1, hr2]
        ·
          simp only [entHMkF2, lift]
          first
            | (show (StateT.bind (fun st => st.mkNatLitC2 v) (fun h => pure (HVal.e h))) x.st = _
               simp only [StateT.bind, hmk]
               rfl)
            | (show (StateT.bind (fun st => st.mkNatLit2 v) (fun h => pure (HVal.e h))) x.st = _
               simp only [StateT.bind, hmk2]
               rfl)
        · show s'.regs.rdx.toBitVec + 1#64 = _
          rw [hrdx]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · simp only [psNatC, h14, h15] at hm
          rw [ro_split x.p x.L 6 hL6]
          simp only [WholeCells2, EnvCells]
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_nn {k : Nat} (hk : XInfixAt code k) {G dR dN dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdN : 8 + dN ≤ G) (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hnn : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets dM (Kraken.Labels.label! "st_mk_nnum"))
    (hnat_m : ∀ (l l' : List UInt8) (v : Nat), ConLeche.Json.parseNumber l = some ((v : Int), l') →
      rdNat l = some (v, l'))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .nn := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL6 : 6 ≤ x.L.length := htag.1
  have hlf6 : 0x0A#8 ∉ x.L.take 6 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 6#64, x.L.drop 6, x.i, 1, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14,
      h15]
    rw [ro_split x.p x.L 6 hL6]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hbp, rfl, lineInv_drop hline hlf6, hok, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
    show s.regs.rbx.toBitVec + 6#64 = x.p + 6#64
    rw [hbx]
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    exact ⟨by rw [List.length_drop]; exact hrL.sub 6 _ (by omega), heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hwacc⟩
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n, r, h, hrd, hnL, hlfn, hget, hrax, hrdx⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ => ?_)
    obtain ⟨hok1, hwg1, hwacc1, hgeo1⟩ := hφ
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc1
    try dsimp only at hrd hnL hlfn hget
    rw [getRef_one] at hget
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add hlf6 hlfn
    have hlt : 6 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 6#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (6 + n) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (6 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 6#64) (L := x.L.drop 6) n .W8 (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd1 => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 6 x.L))) = 44#8 := by assumption
      have hj : 6 + n < x.L.length := by omega
      have hb : x.L[6 + n] = 44#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb44)
      have hlf7 : 0x0A#8 ∉ x.L.take (6 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
      have hL7 : 6 + n + 1 ≤ x.L.length := by omega
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + BitVec.ofNat 64 (6 + n + 1), x.L.drop (6 + n + 1)⟩ : LineArgs))
        (F := ?frame2) (D := G) (by xtgt) hnat ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdN
      case hD => omega
      case hmem =>
        simp only [psNatC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        rw [ro_split2 x.p x.L 6 (n + 1) (6 + n + 1) (by omega) hL7]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop hline hlf7⟩
        show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (6 + n + 1)
        rw [hrdx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      case hacc =>
        show X86WP.RdOK (x.p + BitVec.ofNat 64 (6 + n + 1)) (x.L.drop (6 + n + 1)).length
        rw [List.length_drop]
        exact hrL.sub (6 + n + 1) _ (by omega)
      case hstk => exact stk_room hrdG hwrG hdN (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
          hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 hres2
        obtain ⟨⟨n2, v, hrdx2, hrax2, hv19, hnL2, hlfn2, hparse⟩, -⟩ := hres2
        simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2
        try dsimp only at hnL2 hlfn2 hparse
        rw [List.length_drop] at hnL2
        have hlf8 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2) := noLF_add hlf7 hlfn2
        have hlt2 : 6 + n + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf8
        have ha2 : x.p + BitVec.ofNat 64 (6 + n + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (6 + n + 1 + n2) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hrdb2 : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, ha2]; exact hrL.sub (6 + n + 1 + n2) 1 (by omega)
        refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (6 + n + 1)) (L := x.L.drop (6 + n + 1)) n2 .W8
          (by simp only [psNatC]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx2
          (fun hrd2 => ?_)
        xrunH hk
        ·
          xend
          exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
        ·
          have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (6 + n + 1) x.L))) = 93#8 := by
            assumption
          obtain ⟨np, hnp⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Prove.PinsC16.TabDec.nDec htab hok.2 hget)
          have hh32 : h < 2 ^ 32 := nameH_lt hok.1.img (by rw [hnp]; rfl)
          refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w1.img, w1.g, h, v⟩ : ConLecheX86.F2.Prove.Store.MkNNum.Args)) (F := ?frame3)
            (D := G) (by xtgt) hnn ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
          case hroom => exact hdM
          case hD => omega
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2,
              h14, h15]
            xent
          case hal => exact hal
          case hdf => rfl
          case hargs =>
            refine ⟨⟨hok1.1.img, hok1.1.gen, hok1.1.pay⟩, by rw [hnp]; rfl, ?_, ?_⟩
            · show s'.regs.rax.toBitVec.toNat = h
              rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh32 (by decide))
            · show s2.regs.rax.toBitVec.toNat = v
              rw [hrax2, BitVec.toNat_ofNat]; omega
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            exact ⟨hwacc1.1, hwacc1.2.1⟩
          case hstk => exact stk_room hrdG hwrG hdM (by omega)
          case hend =>
            intro ra' a' s3 hends hm'
            exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
              hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
          case hret =>
            intro s3 _
            simp only [ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC, GenMadePost2]
            refine wpS_open3 (fun st' img' g' hφ => ?_)
            obtain ⟨hmk, hok', hg', hp', hgr, hgb, hglg, hfw, hpad⟩ := hφ
            have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
              fresh_of_intern1 hok1.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl (hfw 2 (by simp))
            have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
              fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok hok1.1.img hmk hgr hpad (Pads.wgrow hok.1 hwg1 hz)
            xrunH hk
            xend
            simp only [X86WP.afterCall] at hmk hfw
            have hwf := hok.1.wf
            have hdec := (ConLecheX86.Link.mkNNum2_spec hwf hnp hmk).2.2
            have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := nameH_lt hok' (by rw [hdec]; rfl)
            have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hwg1
            have hW := whole_of_gen hok1 henv1 hwacc1 (fun _ e => by cases e)
              (Or.inr (hfw 2 (List.mem_singleton_self 2))) hmk hok' hg' hp' hgr hgb hglg
            have hj2 : 6 + n + 1 + n2 < x.L.length := by omega
            have hb2 : x.L[6 + n + 1 + n2] = 93#8 := byte_of_wob hj2 (by rw [← List.drop_drop]; exact hb93)
            have hlf9 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2 + 1) := noLF_succ hlf8 hj2 (by rw [hb2]; decide)
            refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
              ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', g', w1.bv⟩ x.e
              ⟨⟨6 + n + 1 + n2 + 1, .nn r v, .n s3.regs.rax.toBitVec.toNat, ?_, by omega, hlf9, ?_, h32,
                TabDec.pushN (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl), or_slotN rfl h32, ?_⟩,
                hW.1, hW.2.1, hwg1.trans hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                hW.2.2.2.2, hfr, hgeo1.trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hglg), hpz⟩ ?_
            ·
              rw [htag.entry (by decide)]
              have hr1 : rdRef (line (x.L.drop 6)) = some (r, line (x.L.drop (6 + n))) := by
                rw [hrd, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
              have hr2 : strip (lit ",") (line (x.L.drop (6 + n))) = some (line (x.L.drop (6 + n + 1))) :=
                strip_byte (c := ",") (b := 44) lit_comma hj hb (by decide)
              have hr3 : rdNat (line (x.L.drop (6 + n + 1))) = some (v, line (x.L.drop (6 + n + 1 + n2))) := by
                rw [hnat_m _ _ v hparse, line_drop_eq hlfn2 (by rw [List.length_drop]; omega), List.drop_drop]
              have hr4 : strip (lit "]") (line (x.L.drop (6 + n + 1 + n2))) =
                  some (line (x.L.drop (6 + n + 1 + n2 + 1))) :=
                strip_byte (c := "]") (b := 93) lit_rbrack hj2 hb2 (by decide)
              rw [line_drop_eq hlf9 (by omega)]
              rw [lit_comma] at hr2
              rw [lit_rbrack] at hr4
              simp [rdArgs, cRef, cNat, lit_comma, lit_rbrack, strip, hr1, hr2, hr3, hr4]
            ·
              exact entH_nn hget hmk
            · show s2.regs.rdx.toBitVec + 1#64 = _
              rw [hrdx2]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · simp only [psNatC, ConLecheX86.F2.Prove.Pins.Ref.cells, h14, h15] at hm
              rw [ro_split x.p x.L 6 hL6, ro_split2 x.p x.L 6 (n + 1) (6 + n + 1) (by omega) hL7]
              simp only [WholeCells2, EnvCells]
              xsep hm

set_option maxHeartbeats 4000000 in
theorem r_f {k : Nat} (hk : XInfixAt code k) {G dN dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdN : 8 + dN ≤ G)
    (hdR : 8 + dR ≤ G) (hdM : 8 + dM ≤ G)
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hfv : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets dM (Kraken.Labels.label! "st_mk_fvar"))
    (hnat_m : ∀ (l l' : List UInt8) (v : Nat), ConLeche.Json.parseNumber l = some ((v : Int), l') →
      rdNat l = some (v, l'))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .f := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 5 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 5 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR' (x := (⟨x.p + 5#64, x.L.drop 5⟩ : LineArgs)) (F := ?frame) (D := G) (by xtgt) hnat
    ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdN
  case hD => omega
  case hmem =>
    simp only [psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [ro_split x.p x.L 5 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, lineInv_drop hline hlf5⟩
    show s.regs.rbx.toBitVec + 5#64 = x.p + 5#64
    rw [hbx]
  case hacc =>
    show X86WP.RdOK (x.p + 5#64) (x.L.drop 5).length
    rw [List.length_drop]
    exact hrL.sub 5 _ (by omega)
  case hstk => exact stk_room hrdG hwrG hdN (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨⟨n, v, hrdx, hrax, hv19, hnL, hlfn, hparse⟩, -⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    try dsimp only at hnL hlfn hparse
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (5 + n) := noLF_add hlf5 hlfn
    have hlt : 5 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 5#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (5 + n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (5 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) n .W8 (by simp only [psNatC]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd0 => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 5 x.L))) = 44#8 := by assumption
      have hj : 5 + n < x.L.length := by omega
      have hb : x.L[5 + n] = 44#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb44)
      have hlf7 : 0x0A#8 ∉ x.L.take (5 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
      have hL7 : 5 + n + 1 ≤ x.L.length := by omega
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + BitVec.ofNat 64 (5 + n + 1), x.L.drop (5 + n + 1), x.i, 3, x.st, x.w, x.anonH, x.lzH, x.e.W,
          x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
        (F := ?frame2) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdR
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          EnvCells, h14, h15]
        rw [ro_split2 x.p x.L 5 (n + 1) (5 + n + 1) (by omega) hL7]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨?_, hbp, rfl, lineInv_drop hline hlf7, hok, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
        show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (5 + n + 1)
        rw [hrdx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        exact ⟨by rw [List.length_drop]; exact hrL.sub (5 + n + 1) _ (by omega), heacc.1,
          X86WP.RdOK.of_wr heacc.2.2.1, hwacc⟩
      case hstk => exact stk_room hrdG hwrG hdR (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
          hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 hres2
        obtain ⟨n2, r, h, hrd, hnL2, hlfn2, hget, hrax2, hrdx2⟩ := hres2
        simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
        refine wpS_open1 (fun w1 hφ => ?_)
        obtain ⟨hok1, hwg1, hwacc1, hgeo1⟩ := hφ
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc1
        try dsimp only at hrd hnL2 hlfn2 hget
        rw [getRef_three] at hget
        rw [List.length_drop] at hnL2
        have hlf8 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2) := noLF_add hlf7 hlfn2
        have hlt2 : 5 + n + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf8
        have ha2 : x.p + BitVec.ofNat 64 (5 + n + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (5 + n + 1 + n2) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hrdb2 : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, ha2]; exact hrL.sub (5 + n + 1 + n2) 1 (by omega)
        refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (5 + n + 1)) (L := x.L.drop (5 + n + 1)) n2 .W8
          (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx2
          (fun hrd2 => ?_)
        xrunH hk
        ·
          xend
          exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
        ·
          have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (5 + n + 1) x.L))) = 93#8 := by
            assumption
          have hde := ConLecheX86.Prove.PinsC16.TabDec.eDec htab hget
          obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp hde
          have hh32 : h < 2 ^ 32 := (MkApp.kid_facts2 hok.1.img hde).2.2
          refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w1.img, w1.g, v, h⟩ : ConLecheX86.F2.Prove.Store.MkFVar.Args)) (F := ?frame3)
            (D := G) (by xtgt) hfv ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
          case hroom => exact hdM
          case hD => omega
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              WholeCells2, h14, h15]
            xent
          case hal => exact hal
          case hdf => rfl
          case hargs =>
            refine ⟨⟨hok1.1.img, hok1.1.gen, hok1.1.pay⟩, hde, ?_, ?_⟩
            · show s'.regs.rax.toBitVec.toNat = v
              rw [hrax, BitVec.toNat_ofNat]; omega
            · show s2.regs.rax.toBitVec.toNat = h
              rw [hrax2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh32 (by decide))
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            exact ⟨hwacc1.1, hwacc1.2.1⟩
          case hstk => exact stk_room hrdG hwrG hdM (by omega)
          case hend =>
            intro ra' a' s3 hends hm'
            exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14) (hends.1.2.2.1.trans h15)
              hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2) (any_of (by xent) hm')))
          case hret =>
            intro s3 _
            simp only [ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC, GenMadePost2]
            refine wpS_open3 (fun st' img' g' hφ => ?_)
            obtain ⟨hmk, hok', hg', hp', hgr, hgb, hglg, hfw0, hpad⟩ := hφ
            have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
              fresh_of_intern1 hok1.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl (hfw0 2 (by simp))
            have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
              fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok hok1.1.img hmk hgr hpad (Pads.wgrow hok.1 hwg1 hz)
            xrunH hk
            xend
            simp only [X86WP.afterCall] at hmk
            have hwf := hok.1.wf
            have hdec := (ConLecheX86.Link.mkFVar2_spec hwf het hmk).2.2
            have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec]; rfl)).2.2
            have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hwg1
            have hW := whole_of_gen hok1 henv1 hwacc1 (fun _ e => by cases e) (Or.inl fun _ e => by cases e) hmk
              hok' hg' hp' hgr hgb hglg
            have hj2 : 5 + n + 1 + n2 < x.L.length := by omega
            have hb2 : x.L[5 + n + 1 + n2] = 93#8 := byte_of_wob hj2 (by rw [← List.drop_drop]; exact hb93)
            have hlf9 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2 + 1) := noLF_succ hlf8 hj2 (by rw [hb2]; decide)
            refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
              ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', g', w1.bv⟩ x.e
              ⟨⟨5 + n + 1 + n2 + 1, .f v r, .e s3.regs.rax.toBitVec.toNat, ?_, by omega, hlf9,
                entH_f hget hmk, h32, TabDec.pushE (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl), or_slotE rfl h32,
                ?_⟩,
                hW.1, hW.2.1, hwg1.trans hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                hW.2.2.2.2, hfr, hgeo1.trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hglg), hpz⟩ ?_
            ·
              rw [htag.entry (by decide)]
              have hr1 : rdNat (line (x.L.drop 5)) = some (v, line (x.L.drop (5 + n))) := by
                rw [hnat_m _ _ v hparse, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
              have hr2 : strip (lit ",") (line (x.L.drop (5 + n))) = some (line (x.L.drop (5 + n + 1))) :=
                strip_byte (c := ",") (b := 44) lit_comma hj hb (by decide)
              have hr3 : rdRef (line (x.L.drop (5 + n + 1))) = some (r, line (x.L.drop (5 + n + 1 + n2))) := by
                rw [hrd, line_drop_eq hlfn2 (by rw [List.length_drop]; omega), List.drop_drop]
              have hr4 : strip (lit "]") (line (x.L.drop (5 + n + 1 + n2))) =
                  some (line (x.L.drop (5 + n + 1 + n2 + 1))) :=
                strip_byte (c := "]") (b := 93) lit_rbrack hj2 hb2 (by decide)
              rw [line_drop_eq hlf9 (by omega)]
              rw [lit_comma] at hr2
              rw [lit_rbrack] at hr4
              simp [rdArgs, cRef, cNat, lit_comma, lit_rbrack, strip, hr1, hr2, hr3, hr4]
            · show s2.regs.rdx.toBitVec + 1#64 = _
              rw [hrdx2]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · simp only [psNatC, ConLecheX86.F2.Prove.Pins.Ref.cells, h14, h15] at hm
              rw [ro_split x.p x.L 5 hL5, ro_split2 x.p x.L 5 (n + 1) (5 + n + 1) (by omega) hL7]
              simp only [WholeCells2, EnvCells]
              xsep hm

set_option maxHeartbeats 8000000 in
theorem r_p {k : Nat} (hk : XInfixAt code k) {G dR dN dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdN : 8 + dN ≤ G) (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hnat : psNatC.Meets dN (Kraken.Labels.label! "ps_nat"))
    (hpj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets dM (Kraken.Labels.label! "st_mk_proj"))
    (hnat_m : ∀ (l l' : List UInt8) (v : Nat), ConLeche.Json.parseNumber l = some ((v : Int), l') →
      rdNat l = some (v, l'))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .p := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 5 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 5 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 5#64, x.L.drop 5, x.i, 1, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14,
      h15]
    rw [ro_split x.p x.L 5 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hbp, rfl, lineInv_drop hline hlf5, hok, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
    show s.regs.rbx.toBitVec + 5#64 = x.p + 5#64
    rw [hbx]
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    exact ⟨by rw [List.length_drop]; exact hrL.sub 5 _ (by omega), heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hwacc⟩
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n, r1, h1, hrd, hnL, hlfn, hget1, hrax, hrdx⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ => ?_)
    obtain ⟨hok1, hwg1, hwacc1, hgeo1⟩ := hφ
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc1
    try dsimp only at hrd hnL hlfn hget1
    rw [getRef_one] at hget1
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (5 + n) := noLF_add hlf5 hlfn
    have hlt : 5 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 5#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (5 + n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (5 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) n .W8 (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd1 => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 5 x.L))) = 44#8 := by assumption
      have hj : 5 + n < x.L.length := by omega
      have hb : x.L[5 + n] = 44#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb44)
      have hlf7 : 0x0A#8 ∉ x.L.take (5 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
      have hL7 : 5 + n + 1 ≤ x.L.length := by omega
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + BitVec.ofNat 64 (5 + n + 1), x.L.drop (5 + n + 1)⟩ : LineArgs))
        (F := ?frame2) (D := G) (by xtgt) hnat ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdN
      case hD => omega
      case hmem =>
        simp only [psNatC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        rw [ro_split2 x.p x.L 5 (n + 1) (5 + n + 1) (by omega) hL7]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, lineInv_drop hline hlf7⟩
        show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (5 + n + 1)
        rw [hrdx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      case hacc =>
        show X86WP.RdOK (x.p + BitVec.ofNat 64 (5 + n + 1)) (x.L.drop (5 + n + 1)).length
        rw [List.length_drop]
        exact hrL.sub (5 + n + 1) _ (by omega)
      case hstk => exact stk_room hrdG hwrG hdN (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
          hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 hres2
        obtain ⟨⟨n2, v, hrdx2, hrax2, hv19, hnL2, hlfn2, hparse⟩, -⟩ := hres2
        simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2
        try dsimp only at hnL2 hlfn2 hparse
        rw [List.length_drop] at hnL2
        have hlf8 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2) := noLF_add hlf7 hlfn2
        have hlt2 : 5 + n + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf8
        have ha2 : x.p + BitVec.ofNat 64 (5 + n + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (5 + n + 1 + n2) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hrdb2 : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, ha2]; exact hrL.sub (5 + n + 1 + n2) 1 (by omega)
        refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (5 + n + 1)) (L := x.L.drop (5 + n + 1)) n2 .W8
          (by simp only [psNatC]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx2
          (fun hrd2 => ?_)
        xrunH hk
        ·
          xend
          exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
        ·
          have hb44' : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (5 + n + 1) x.L))) = 44#8 := by
            assumption
          have hj2 : 5 + n + 1 + n2 < x.L.length := by omega
          have hb2 : x.L[5 + n + 1 + n2] = 44#8 := byte_of_wob hj2 (by rw [← List.drop_drop]; exact hb44')
          have hlf9 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2 + 1) := noLF_succ hlf8 hj2 (by rw [hb2]; decide)
          have hL9 : 5 + n + 1 + n2 + 1 ≤ x.L.length := by omega
          refine X86WP.Mech.wpS_callR'
            (x := (⟨x.p + BitVec.ofNat 64 (5 + n + 1 + n2 + 1), x.L.drop (5 + n + 1 + n2 + 1), x.i, 3, x.st, w1,
              x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
            (F := ?frame3) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
          case hroom => exact hdR
          case hD => omega
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, psNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
              h14, h15]
            rw [ro_split2 x.p x.L (5 + n + 1) (n2 + 1) (5 + n + 1 + n2 + 1) (by omega) hL9]
            xent
          case hal => exact hal
          case hdf => rfl
          case hargs =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨?_, hbp, rfl, lineInv_drop hline hlf9, hok1, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
            show s2.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (5 + n + 1 + n2 + 1)
            rw [hrdx2]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            exact ⟨by rw [List.length_drop]; exact hrL.sub (5 + n + 1 + n2 + 1) _ (by omega), heacc.1,
              X86WP.RdOK.of_wr heacc.2.2.1, hwacc1⟩
          case hstk => exact stk_room hrdG hwrG hdR (by omega)
          case hend =>
            intro ra' a' s3 hends hm'
            exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
              hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
          case hret =>
            intro s3 hres3
            obtain ⟨n3, r3, h3, hrd3, hnL3, hlfn3, hget3, hrax3, hrdx3⟩ := hres3
            simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx3 hrax3
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
            refine wpS_open1 (fun w2 hφ => ?_)
            obtain ⟨hok2, hwg2, hwacc2, hgeo2⟩ := hφ
            simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc2
            try dsimp only at hrd3 hnL3 hlfn3 hget3
            rw [getRef_three] at hget3
            rw [List.length_drop] at hnL3
            have hlf10 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2 + 1 + n3) := noLF_add hlf9 hlfn3
            have hlt3 : 5 + n + 1 + n2 + 1 + n3 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf10
            have ha3 : x.p + BitVec.ofNat 64 (5 + n + 1 + n2 + 1) + BitVec.ofNat 64 n3 =
                x.p + BitVec.ofNat 64 (5 + n + 1 + n2 + 1 + n3) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have hrdb3 : X86WP.RdOK s3.regs.rdx.toBitVec 1 := by
              rw [hrdx3, ha3]; exact hrL.sub (5 + n + 1 + n2 + 1 + n3) 1 (by omega)
            refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (5 + n + 1 + n2 + 1)) (L := x.L.drop (5 + n + 1 + n2 + 1))
              n3 .W8 (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx3
              (fun hrd3' => ?_)
            xrunH hk
            ·
              xend
              exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
            ·
              have hb93 : wordOfBytes Width.W8
                  (List.take 1 (List.drop n3 (List.drop (5 + n + 1 + n2 + 1) x.L))) = 93#8 := by
                assumption
              have hdn := ConLecheX86.Prove.PinsC16.TabDec.nDec htab hok.2 hget1
              obtain ⟨nn, hnn⟩ := Option.isSome_iff_exists.mp hdn
              have hde := ConLecheX86.Prove.PinsC16.TabDec.eDec htab hget3
              obtain ⟨ee, hee⟩ := Option.isSome_iff_exists.mp hde
              have hh1 : h1 < 2 ^ 32 := nameH_lt hok.1.img hdn
              have hh3 : h3 < 2 ^ 32 := (MkApp.kid_facts2 hok.1.img hde).2.2
              have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hwg1
              have henv2 : StoreEnvOK x.st w2 x.e := StoreEnvOK.of_grow henv1 hok1 hwg2
              refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w2.img, w2.g, h1, v, h3⟩ : ConLecheX86.F2.Prove.Store.MkProj.Args)) (F := ?frame4)
                (D := G) (by xtgt) hpj ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
              case hroom => exact hdM
              case hD => omega
              case hmem =>
                simp only [ConLecheX86.F2.Prove.Store.MkProj.mkProjC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
                  WholeCells2, h14, h15]
                xent
              case hal => exact hal
              case hdf => rfl
              case hargs =>
                refine ⟨⟨hok2.1.img, hok2.1.gen, hok2.1.pay⟩, henv2.2.1, hdn, hde, ?_, ?_, ?_⟩
                · show s'.regs.rax.toBitVec.toNat = h1
                  rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh1 (by decide))
                · show s2.regs.rax.toBitVec.toNat = v
                  rw [hrax2, BitVec.toNat_ofNat]; omega
                · show s3.regs.rax.toBitVec.toNat = h3
                  rw [hrax3, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh3 (by decide))
              case hacc =>
                simp only [ConLecheX86.F2.Prove.Store.MkProj.mkProjC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
                exact ⟨hwacc2.1, hwacc2.2.1⟩
              case hstk => exact stk_room hrdG hwrG hdM (by omega)
              case hend =>
                intro ra' a' s4 hends hm'
                exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14)
                  (hends.1.2.2.1.trans h15) hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2)
                  (any_of (by xent) hm')))
              case hret =>
                intro s4 _
                simp only [ConLecheX86.F2.Prove.Store.MkProj.mkProjC, GenMadePost2]
                refine wpS_open3 (fun st' img' g' hφ => ?_)
                obtain ⟨hmk, hok', hg', hp', hgr, hgb, hglg, hfw0, hpad⟩ := hφ
                have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
                  fresh_of_intern1 hok2.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl (hfw0 2 (by simp))
                have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
                  fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok hok2.1.img hmk hgr hpad (Pads.wgrow hok1.1 hwg2 (Pads.wgrow hok.1 hwg1 hz))
                xrunH hk
                xend
                simp only [X86WP.afterCall] at hmk
                have hwf := hok.1.wf
                have hdec := (ConLecheX86.Link.mkProj2_spec hwf hnn hee hmk).2.2
                have h32 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec]; rfl)).2.2
                have hW := whole_of_gen hok2 henv2 hwacc2 (fun _ e => by cases e) (Or.inl fun _ e => by cases e)
                  hmk hok' hg' hp' hgr hgb hglg
                have hj3 : 5 + n + 1 + n2 + 1 + n3 < x.L.length := by omega
                have hb3 : x.L[5 + n + 1 + n2 + 1 + n3] = 93#8 :=
                  byte_of_wob hj3 (by rw [← List.drop_drop]; exact hb93)
                have hlf11 : 0x0A#8 ∉ x.L.take (5 + n + 1 + n2 + 1 + n3 + 1) :=
                  noLF_succ hlf10 hj3 (by rw [hb3]; decide)
                refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
                  ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', g', w2.bv⟩ x.e
                  ⟨⟨5 + n + 1 + n2 + 1 + n3 + 1, .p r1 v r3, .e s4.regs.rax.toBitVec.toNat, ?_, by omega, hlf11,
                    entH_p hget1 hget3 hmk, h32, TabDec.pushE (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl),
                    or_slotE rfl h32, ?_⟩,
                    hW.1, hW.2.1, (hwg1.trans hwg2).trans hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
                    hW.2.2.2.2, hfr, (hgeo1.trans hgeo2).trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hglg), hpz⟩ ?_
                ·
                  rw [htag.entry (by decide)]
                  have hr1 : rdRef (line (x.L.drop 5)) = some (r1, line (x.L.drop (5 + n))) := by
                    rw [hrd, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr2 : strip (lit ",") (line (x.L.drop (5 + n))) = some (line (x.L.drop (5 + n + 1))) :=
                    strip_byte (c := ",") (b := 44) lit_comma hj hb (by decide)
                  have hr3 : rdNat (line (x.L.drop (5 + n + 1))) = some (v, line (x.L.drop (5 + n + 1 + n2))) := by
                    rw [hnat_m _ _ v hparse, line_drop_eq hlfn2 (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr4 : strip (lit ",") (line (x.L.drop (5 + n + 1 + n2))) =
                      some (line (x.L.drop (5 + n + 1 + n2 + 1))) :=
                    strip_byte (c := ",") (b := 44) lit_comma hj2 hb2 (by decide)
                  have hr5 : rdRef (line (x.L.drop (5 + n + 1 + n2 + 1))) =
                      some (r3, line (x.L.drop (5 + n + 1 + n2 + 1 + n3))) := by
                    rw [hrd3, line_drop_eq hlfn3 (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr6 : strip (lit "]") (line (x.L.drop (5 + n + 1 + n2 + 1 + n3))) =
                      some (line (x.L.drop (5 + n + 1 + n2 + 1 + n3 + 1))) :=
                    strip_byte (c := "]") (b := 93) lit_rbrack hj3 hb3 (by decide)
                  rw [line_drop_eq hlf11 (by omega)]
                  rw [lit_comma] at hr2 hr4
                  rw [lit_rbrack] at hr6
                  simp [rdArgs, cRef, cNat, lit_comma, lit_rbrack, strip, hr1, hr2, hr3, hr4, hr5, hr6]
                · show s3.regs.rdx.toBitVec + 1#64 = _
                  rw [hrdx3]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  omega
                · simp only [psNatC, ConLecheX86.F2.Prove.Pins.Ref.cells, h14, h15] at hm
                  rw [ro_split x.p x.L 5 hL5, ro_split2 x.p x.L 5 (n + 1) (5 + n + 1) (by omega) hL7,
                    ro_split2 x.p x.L (5 + n + 1) (n2 + 1) (5 + n + 1 + n2 + 1) (by omega) hL9]
                  simp only [WholeCells2, EnvCells]
                  xsep hm

set_option maxHeartbeats 8000000 in
theorem r_le {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hlet : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets dM (Kraken.Labels.label! "st_mk_let"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .le := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL6 : 6 ≤ x.L.length := htag.1
  have hlf6 : 0x0A#8 ∉ x.L.take 6 := htag.2.1
  xrunH hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 6#64, x.L.drop 6, x.i, 3, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14,
      h15]
    rw [ro_split x.p x.L 6 hL6]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, hbp, rfl, lineInv_drop hline hlf6, hok, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
    show s.regs.rbx.toBitVec + 6#64 = x.p + 6#64
    rw [hbx]
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
    exact ⟨by rw [List.length_drop]; exact hrL.sub 6 _ (by omega), heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hwacc⟩
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n, r1, h1, hrd, hnL, hlfn, hget1, hrax, hrdx⟩ := hres
    simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx hrax
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ => ?_)
    obtain ⟨hok1, hwg1, hwacc1, hgeo1⟩ := hφ
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc1
    try dsimp only at hrd hnL hlfn hget1
    rw [getRef_three] at hget1
    rw [List.length_drop] at hnL
    have hlf : 0x0A#8 ∉ x.L.take (6 + n) := noLF_add hlf6 hlfn
    have hlt : 6 + n + 8 ≤ x.L.length := lt_len_of_noLF hline hlf
    have ha : x.p + 6#64 + BitVec.ofNat 64 n = x.p + BitVec.ofNat 64 (6 + n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrdb : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by
      rw [hrdx, ha]; exact hrL.sub (6 + n) 1 (by omega)
    refine wpS_rdRO (a := x.p + 6#64) (L := x.L.drop 6) n .W8 (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx (fun hrd1 => ?_)
    xrunH hk
    ·
      xend
      exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
    ·
      have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n (List.drop 6 x.L))) = 44#8 := by assumption
      have hj : 6 + n < x.L.length := by omega
      have hb : x.L[6 + n] = 44#8 := byte_of_wob hj (by rw [← List.drop_drop]; exact hb44)
      have hlf7 : 0x0A#8 ∉ x.L.take (6 + n + 1) := noLF_succ hlf hj (by rw [hb]; decide)
      have hL7 : 6 + n + 1 ≤ x.L.length := by omega
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + BitVec.ofNat 64 (6 + n + 1), x.L.drop (6 + n + 1), x.i, 3, x.st, w1, x.anonH, x.lzH, x.e.W,
          x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
        (F := ?frame2) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hroom => exact hdR
      case hD => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        rw [ro_split2 x.p x.L 6 (n + 1) (6 + n + 1) (by omega) hL7]
        xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨?_, hbp, rfl, lineInv_drop hline hlf7, hok1, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
        show s'.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (6 + n + 1)
        rw [hrdx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
        exact ⟨by rw [List.length_drop]; exact hrL.sub (6 + n + 1) _ (by omega), heacc.1,
          X86WP.RdOK.of_wr heacc.2.2.1, hwacc1⟩
      case hstk => exact stk_room hrdG hwrG hdR (by omega)
      case hend =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
          hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret =>
        intro s2 hres2
        obtain ⟨n2, r2, h2, hrd2, hnL2, hlfn2, hget2, hrax2, hrdx2⟩ := hres2
        simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
        refine wpS_open1 (fun w2 hφ => ?_)
        obtain ⟨hok2, hwg2, hwacc2, hgeo2⟩ := hφ
        simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc2
        try dsimp only at hrd2 hnL2 hlfn2 hget2
        rw [getRef_three] at hget2
        rw [List.length_drop] at hnL2
        have hlf8 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2) := noLF_add hlf7 hlfn2
        have hlt2 : 6 + n + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf8
        have ha2 : x.p + BitVec.ofNat 64 (6 + n + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (6 + n + 1 + n2) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hrdb2 : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, ha2]; exact hrL.sub (6 + n + 1 + n2) 1 (by omega)
        refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (6 + n + 1)) (L := x.L.drop (6 + n + 1)) n2 .W8
          (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx2
          (fun hrd2' => ?_)
        xrunH hk
        ·
          xend
          exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
        ·
          have hb44' : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (6 + n + 1) x.L))) = 44#8 := by
            assumption
          have hj2 : 6 + n + 1 + n2 < x.L.length := by omega
          have hb2 : x.L[6 + n + 1 + n2] = 44#8 := byte_of_wob hj2 (by rw [← List.drop_drop]; exact hb44')
          have hlf9 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2 + 1) := noLF_succ hlf8 hj2 (by rw [hb2]; decide)
          have hL9 : 6 + n + 1 + n2 + 1 ≤ x.L.length := by omega
          refine X86WP.Mech.wpS_callR'
            (x := (⟨x.p + BitVec.ofNat 64 (6 + n + 1 + n2 + 1), x.L.drop (6 + n + 1 + n2 + 1), x.i, 3, x.st, w2,
              x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
            (F := ?frame3) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
          case hroom => exact hdR
          case hD => omega
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            rw [ro_split2 x.p x.L (6 + n + 1) (n2 + 1) (6 + n + 1 + n2 + 1) (by omega) hL9]
            xent
          case hal => exact hal
          case hdf => rfl
          case hargs =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨?_, hbp, rfl, lineInv_drop hline hlf9, hok2, heok.1, htmp, hsz, by have := heok.2.2.2; omega⟩
            show s2.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (6 + n + 1 + n2 + 1)
            rw [hrdx2]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
            exact ⟨by rw [List.length_drop]; exact hrL.sub (6 + n + 1 + n2 + 1) _ (by omega), heacc.1,
              X86WP.RdOK.of_wr heacc.2.2.1, hwacc2⟩
          case hstk => exact stk_room hrdG hwrG hdR (by omega)
          case hend =>
            intro ra' a' s3 hends hm'
            exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
              hends.2.2.2.1 (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
          case hret =>
            intro s3 hres3
            obtain ⟨n3, r3, h3, hrd3, hnL3, hlfn3, hget3, hrax3, hrdx3⟩ := hres3
            simp only [X86WP.afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrdx3 hrax3
            simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
            refine wpS_open1 (fun w3 hφ => ?_)
            obtain ⟨hok3, hwg3, hwacc3, hgeo3⟩ := hφ
            simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15] at hwacc3
            try dsimp only at hrd3 hnL3 hlfn3 hget3
            rw [getRef_three] at hget3
            rw [List.length_drop] at hnL3
            have hlf10 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2 + 1 + n3) := noLF_add hlf9 hlfn3
            have hlt3 : 6 + n + 1 + n2 + 1 + n3 + 8 ≤ x.L.length := lt_len_of_noLF hline hlf10
            have ha3 : x.p + BitVec.ofNat 64 (6 + n + 1 + n2 + 1) + BitVec.ofNat 64 n3 =
                x.p + BitVec.ofNat 64 (6 + n + 1 + n2 + 1 + n3) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have hrdb3 : X86WP.RdOK s3.regs.rdx.toBitVec 1 := by
              rw [hrdx3, ha3]; exact hrL.sub (6 + n + 1 + n2 + 1 + n3) 1 (by omega)
            xrunH hk
            refine wpS_rdRO (a := x.p + BitVec.ofNat 64 (6 + n + 1 + n2 + 1)) (L := x.L.drop (6 + n + 1 + n2 + 1))
              n3 .W8 (by simp only [ConLecheX86.F2.Prove.Pins.Ref.cells]; xent) (by simp only [Width.bytes, List.length_drop]; omega) hrdx3
              (fun hrd3' => ?_)
            xrunH hk
            ·
              xend
              exact ent_exh h14 h15 rfl hkept (any_of (by xent) hm)
            ·
              have hb93 : wordOfBytes Width.W8
                  (List.take 1 (List.drop n3 (List.drop (6 + n + 1 + n2 + 1) x.L))) = 93#8 := by
                assumption
              have hde1 := ConLecheX86.Prove.PinsC16.TabDec.eDec htab hget1
              obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp hde1
              have hde2 := ConLecheX86.Prove.PinsC16.TabDec.eDec htab hget2
              obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hde2
              have hde3 := ConLecheX86.Prove.PinsC16.TabDec.eDec htab hget3
              obtain ⟨e3, he3⟩ := Option.isSome_iff_exists.mp hde3
              have hh1 : h1 < 2 ^ 32 := (MkApp.kid_facts2 hok.1.img hde1).2.2
              have hh2 : h2 < 2 ^ 32 := (MkApp.kid_facts2 hok.1.img hde2).2.2
              have hh3 : h3 < 2 ^ 32 := (MkApp.kid_facts2 hok.1.img hde3).2.2
              have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hwg1
              have henv2 : StoreEnvOK x.st w2 x.e := StoreEnvOK.of_grow henv1 hok1 hwg2
              have henv3 : StoreEnvOK x.st w3 x.e := StoreEnvOK.of_grow henv2 hok2 hwg3
              refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w3.img, w3.g, h1, h2, h3⟩ : ConLecheX86.F2.Prove.Store.MkLet.Args)) (F := ?frame4)
                (D := G) (by xtgt) hlet ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
              case hroom => exact hdM
              case hD => omega
              case hmem =>
                simp only [ConLecheX86.F2.Prove.Store.MkLet.mkLetC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
                  WholeCells2, h14, h15]
                xent
              case hal => exact hal
              case hdf => rfl
              case hargs =>
                refine ⟨⟨hok3.1.img, hok3.1.gen, hok3.1.pay⟩, hde1, hde2, hde3, ?_, ?_, ?_⟩
                · show s'.regs.rax.toBitVec.toNat = h1
                  rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh1 (by decide))
                · show s2.regs.rax.toBitVec.toNat = h2
                  rw [hrax2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh2 (by decide))
                · show s3.regs.rax.toBitVec.toNat = h3
                  rw [hrax3, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hh3 (by decide))
              case hacc =>
                simp only [ConLecheX86.F2.Prove.Store.MkLet.mkLetC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15]
                exact ⟨hwacc3.1, hwacc3.2.1⟩
              case hstk => exact stk_room hrdG hwrG hdM (by omega)
              case hend =>
                intro ra' a' s4 hends hm'
                exact X86WP.Runs.done (Or.inl (ent_end hends.1.1 (hends.1.2.1.trans h14)
                  (hends.1.2.2.1.trans h15) hends.1.2.2.2.1 (kept_trans hkept hends.1.2.2.2.2)
                  (any_of (by xent) hm')))
              case hret =>
                intro s4 _
                simp only [ConLecheX86.F2.Prove.Store.MkLet.mkLetC, GenMadePost2]
                refine wpS_open3 (fun st' img' g' hφ => ?_)
                obtain ⟨hmk, hok', hg', hp', hgr, hgb, hglg, hfw0, hpad⟩ := hφ
                have hfr : F2.Compose.Bridge.FreshFrom x.st st' img' :=
                  fresh_of_intern1 hok3.1.img ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk) hgr rfl (hfw0 2 (by simp))
                have hpz : ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us :=
                  fun hz => ConLecheX86.Model.Store.PadsOK2.intern2_ok hok3.1.img hmk hgr hpad (Pads.wgrow hok2.1 hwg3 (Pads.wgrow hok1.1 hwg2 (Pads.wgrow hok.1 hwg1 hz)))
                xrunH hk
                xend
                simp only [X86WP.afterCall] at hmk
                have hwf := hok.1.wf
                have hdec := (ConLecheX86.Link.mkLetE2_spec hwf he1 he2 he3 hmk).2.2
                have h32 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' (by rw [hdec]; rfl)).2.2
                have hW := whole_of_gen hok3 henv3 hwacc3 (fun _ e => by cases e) (Or.inl fun _ e => by cases e)
                  hmk hok' hg' hp' hgr hgb hglg
                have hj3 : 6 + n + 1 + n2 + 1 + n3 < x.L.length := by omega
                have hb3 : x.L[6 + n + 1 + n2 + 1 + n3] = 93#8 :=
                  byte_of_wob hj3 (by rw [← List.drop_drop]; exact hb93)
                have hlf11 : 0x0A#8 ∉ x.L.take (6 + n + 1 + n2 + 1 + n3 + 1) :=
                  noLF_succ hlf10 hj3 (by rw [hb3]; decide)
                refine ent_ret hG hr56 (by show s.regs.rsp.toBitVec + 64#64 = _; rw [hr56]; exact rsp_ret) rfl
                  ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept st' ⟨img', g', w3.bv⟩ x.e
                  ⟨⟨6 + n + 1 + n2 + 1 + n3 + 1, .le r1 r2 r3, .e s4.regs.rax.toBitVec.toNat, ?_, by omega, hlf11,
                    entH_le hget1 hget2 hget3 hmk, h32, TabDec.pushE (htab.ext hW.2.2.2.2) (by rw [hdec]; rfl),
                    or_slotE rfl h32, ?_⟩,
                    hW.1, hW.2.1, ((hwg1.trans hwg2).trans hwg3).trans hW.2.2.1, hW.2.2.2.1, heok, ⟨rfl, rfl, rfl,
                    rfl, rfl, rfl⟩,
                    hW.2.2.2.2, hfr, ((hgeo1.trans hgeo2).trans hgeo3).trans (ConLecheX86.F2.Prove.Pins.WGeo.gen hgb hglg), hpz⟩ ?_
                ·
                  rw [htag.entry (by decide)]
                  have hr1 : rdRef (line (x.L.drop 6)) = some (r1, line (x.L.drop (6 + n))) := by
                    rw [hrd, line_drop_eq hlfn (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr2 : strip (lit ",") (line (x.L.drop (6 + n))) = some (line (x.L.drop (6 + n + 1))) :=
                    strip_byte (c := ",") (b := 44) lit_comma hj hb (by decide)
                  have hr3 : rdRef (line (x.L.drop (6 + n + 1))) = some (r2, line (x.L.drop (6 + n + 1 + n2))) := by
                    rw [hrd2, line_drop_eq hlfn2 (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr4 : strip (lit ",") (line (x.L.drop (6 + n + 1 + n2))) =
                      some (line (x.L.drop (6 + n + 1 + n2 + 1))) :=
                    strip_byte (c := ",") (b := 44) lit_comma hj2 hb2 (by decide)
                  have hr5 : rdRef (line (x.L.drop (6 + n + 1 + n2 + 1))) =
                      some (r3, line (x.L.drop (6 + n + 1 + n2 + 1 + n3))) := by
                    rw [hrd3, line_drop_eq hlfn3 (by rw [List.length_drop]; omega), List.drop_drop]
                  have hr6 : strip (lit "]") (line (x.L.drop (6 + n + 1 + n2 + 1 + n3))) =
                      some (line (x.L.drop (6 + n + 1 + n2 + 1 + n3 + 1))) :=
                    strip_byte (c := "]") (b := 93) lit_rbrack hj3 hb3 (by decide)
                  rw [line_drop_eq hlf11 (by omega)]
                  rw [lit_comma] at hr2 hr4
                  rw [lit_rbrack] at hr6
                  simp [rdArgs, cRef, lit_comma, lit_rbrack, strip, hr1, hr2, hr3, hr4, hr5, hr6]
                · show s3.regs.rdx.toBitVec + 1#64 = _
                  rw [hrdx3]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                  omega
                · simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, h14, h15] at hm
                  rw [ro_split x.p x.L 6 hL6, ro_split2 x.p x.L 6 (n + 1) (6 + n + 1) (by omega) hL7,
                    ro_split2 x.p x.L (6 + n + 1) (n2 + 1) (6 + n + 1 + n2 + 1) (by omega) hL9]
                  simp only [WholeCells2, EnvCells]
                  xsep hm

end ArmNat

end ConLecheX86.F2.Prove.PinsC16.Entry
