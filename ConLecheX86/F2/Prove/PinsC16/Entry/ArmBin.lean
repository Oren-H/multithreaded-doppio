import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.RefSpec
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Prove.Store.MakerC
import X86WP.Mech.CallRoom
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.Fresh
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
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

namespace ArmBin

theorem lit_comma : lit "," = [44] := by decide +kernel
theorem lit_rbrack : lit "]" = [93] := by decide +kernel

theorem rdArgs_a (xs : List UInt8) : rdArgs "a" xs = (do
    let (f, xs) ← cRef xs; let (x, xs) ← cRef xs; (strip (lit "]") xs).map fun zs => (PEnt.a f x, zs)) := by
  simp only [rdArgs]
  rfl

theorem rdArgs_lam (xs : List UInt8) : rdArgs "lam" xs = (do
    let (f, xs) ← cRef xs; let (x, xs) ← cRef xs; (strip (lit "]") xs).map fun zs => (PEnt.lam f x, zs)) := by
  simp only [rdArgs]
  rfl

theorem rdArgs_fa (xs : List UInt8) : rdArgs "fa" xs = (do
    let (f, xs) ← cRef xs; let (x, xs) ← cRef xs; (strip (lit "]") xs).map fun zs => (PEnt.fa f x, zs)) := by
  simp only [rdArgs]
  rfl

/-- **M6's reader on `[" tag ",` REF `,` REF `]`.** -/
theorem rd_two {L : List (BitVec 8)} {tag : String} {n0 n1 n2 : Nat} {C : PRef → PRef → PEnt} {r1 r2 : PRef}
    (hA : ∀ xs, rdArgs tag xs = (do
      let (f, xs) ← cRef xs; let (x, xs) ← cRef xs; (strip (lit "]") xs).map fun zs => (C f x, zs)))
    (htag : TagAt L tag n0) (hn0 : 1 ≤ n0)
    (hr1 : rdRef (line (L.drop n0)) = some (r1, line (L.drop (n0 + n1))))
    (hc1 : strip [44] (line (L.drop (n0 + n1))) = some (line (L.drop (n0 + n1 + 1))))
    (hr2 : rdRef (line (L.drop (n0 + n1 + 1))) = some (r2, line (L.drop (n0 + n1 + 1 + n2))))
    (hc2 : strip [93] (line (L.drop (n0 + n1 + 1 + n2))) = some (line (L.drop (n0 + n1 + 1 + n2 + 1)))) :
    rdEntry (line L) = some (C r1 r2, line (L.drop (n0 + n1 + 1 + n2 + 1))) := by
  rw [htag.entry hn0, hA]
  simp only [cRef, lit_comma, lit_rbrack, strip, beq_self_eq_true, ite_true, hr1, hc1, hr2, hc2, Option.bind_eq_bind,
    Option.bind_some, Option.map_some]

theorem entH_a {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {r1 r2 : PRef} {h1 h2 h : Handle}
    (hg1 : getEH tab r1 = some h1) (hg2 : getEH tab r2 = some h2) (hmk : st.mkApp2 h1 h2 = some (h, st')) :
    entHMkF2 anonH lzH tab (.a r1 r2) st = some (.e h, st') := by
  simp only [entHMkF2, hg1, hg2, need]
  show (StateT.bind (fun st => st.mkApp2 h1 h2) (fun h => pure (HVal.e h))) st = _
  simp only [StateT.bind, hmk]
  rfl

theorem entH_lam {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {r1 r2 : PRef} {h1 h2 h : Handle}
    (hg1 : getEH tab r1 = some h1) (hg2 : getEH tab r2 = some h2) (hmk : st.mkLam2 h1 h2 = some (h, st')) :
    entHMkF2 anonH lzH tab (.lam r1 r2) st = some (.e h, st') := by
  simp only [entHMkF2, hg1, hg2, need]
  show (StateT.bind (fun st => st.mkLam2 h1 h2) (fun h => pure (HVal.e h))) st = _
  simp only [StateT.bind, hmk]
  rfl

theorem entH_fa {anonH lzH : Handle} {tab : Array HVal} {st st' : Store} {r1 r2 : PRef} {h1 h2 h : Handle}
    (hg1 : getEH tab r1 = some h1) (hg2 : getEH tab r2 = some h2) (hmk : st.mkForallE2 h1 h2 = some (h, st')) :
    entHMkF2 anonH lzH tab (.fa r1 r2) st = some (.e h, st') := by
  simp only [entHMkF2, hg1, hg2, need]
  show (StateT.bind (fun st => st.mkForallE2 h1 h2) (fun h => pure (HVal.e h))) st = _
  simp only [StateT.bind, hmk]
  rfl

theorem noLF_add {L : List (BitVec 8)} {a b : Nat} (h1 : 0x0A#8 ∉ L.take a) (h2 : 0x0A#8 ∉ (L.drop a).take b) :
    0x0A#8 ∉ L.take (a + b) := by
  rw [List.take_add]
  intro hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 h
  · exact h2 h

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

theorem line_drop_eq {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    (line L).drop n = line (L.drop n) := by
  rw [line_take_drop h hn, List.drop_append]
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; omega
  rw [hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by omega), List.nil_append]

theorem strip_byte {L : List (BitVec 8)} {j : Nat} {c : String} {b : UInt8} (hc : lit c = [b])
    (hj : j < L.length) (hb : L[j] = b.toBitVec) (hne : b ≠ 10) :
    strip (lit c) (line (L.drop j)) = some (line (L.drop (j + 1))) := by
  have hne' : L[j] ≠ 0x0A#8 := by
    rw [hb]; intro h; apply hne; exact UInt8.toBitVec_inj.mp (by rw [h]; rfl)
  rw [line_of_ne hj hne', hc]
  have : UInt8.ofBitVec L[j] = b := by rw [hb]
  simp [strip, this]

theorem or_pack {r : BitVec 64} {h : Nat} (c : Nat) (hr : r.toNat = h) (hh : h < 2 ^ 32) (hc : c < 2 ^ 32) :
    r ||| BitVec.ofNat 64 (c * 2 ^ 32) = pack h c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, hr, BitVec.toNat_ofNat, pack, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c * 2 ^ 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : h + c * 2 ^ 32 < 2 ^ 64),
    Nat.or_comm, ← Nat.shiftLeft_eq, Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt hh]

theorem or_slotE {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) :
    r ||| 12884901888#64 = slotOf (.e h) :=
  or_pack 3 hr hh (by decide)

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

theorem byte_of_wob {L : List (BitVec 8)} {i : Nat} {b : BitVec 8} (hi : i < L.length)
    (h : wordOfBytes Width.W8 (List.take 1 (L.drop i)) = b) : L[i] = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← wob8_at hi, h]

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

/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem sat_open2 {α β : Type} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → X86WP.wpS p Q E s (Satisfies (A ∗ (C a b ∗ F)))) :
    X86WP.wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

theorem stk_room {r : BitVec 64} {G d : Nat} (hr : X86WP.RdOK (r - BitVec.ofNat 64 G) G)
    (hw : X86WP.WrOK (r - BitVec.ofNat 64 G) G) (hd : 8 + d ≤ G) (hG : G < 2 ^ 64) :
    StackAt d (r - 8#64) := by
  have e : ((r - 8#64 - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 G)).toNat = G - 8 - d := by
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hr.within (by rw [e]; omega), hw.within (by rw [e]; omega)⟩

theorem wpS_rdRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) (w : Width) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off + w.bytes ≤ L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w (wordOfBytes w ((L.drop off).take w.bytes)) →
      X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) :=
  k (rd_at off w h hoff haddr)

end ArmBin

open ConLecheX86.F2.Prove.PinsC16.Entry.ArmBin

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region of the arm `a`** (cut `.a`): `pn_ref` twice (sort 3), `,` and `]` checked, `st_mk_app` on the two
handles, the slot word `h ||| 3 << 32` and the cursor after `]`; every other way out is a give-up. -/
theorem r_a {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : MkApp.mkAppC2.Meets dM (Kraken.Labels.label! "st_mk_app"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .a := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 5 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 5 := htag.2.1
  xrun hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 5#64, x.L.drop 5, x.i, 3, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14, h15]
    rw [ro_split x.p x.L 5 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, ?_, lineInv_drop hline hlf5, hok, heok.1, htmp, hsz, show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
    · show s.regs.rbx.toBitVec + 5#64 = x.p + 5#64
      rw [hbx]
    · exact hbp
    · rfl
  case hacc =>
    refine ⟨?_, ?_, X86WP.RdOK.of_wr heacc.2.2.1, ?_⟩
    · show X86WP.RdOK (x.p + 5#64) (x.L.drop 5).length
      rw [List.length_drop]
      exact hrL.sub 5 _ (by omega)
    · show X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8
      rw [h14]; exact heacc.1
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w
      rw [h14, h15]; exact hwacc
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n1, r1, h1, hrd1, hn1, hlf1, hg1, hrax1, hrdx1⟩ := hres
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ1 => ?_)
    obtain ⟨hok1, hgr1, hacc1, hgeo1⟩ := hφ1
    simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx1 hrax1 hacc1
    dsimp only at hrd1 hlf1 hg1
    have hg1' : getEH x.tab r1 = some h1 := by simpa [Ref.getRef] using hg1
    rw [List.length_drop] at hn1
    rw [h14, h15] at hacc1
    have hlfA : 0x0A#8 ∉ x.L.take (5 + n1) := noLF_add hlf5 hlf1
    have hltA : 5 + n1 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfA
    have haA : x.p + 5#64 + BitVec.ofNat 64 n1 = x.p + BitVec.ofNat 64 (5 + n1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdbA : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by rw [hrdx1, haA]; exact hrL.sub (5 + n1) 1 (by omega)
    simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64, h14, h15]
    refine wpS_rdRO (a := x.p + 5#64) (L := x.L.drop 5) n1 .W8 (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx1 (fun hrdA => ?_)
    xrun hk
    · xend
      exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
    · have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n1 (List.drop 5 x.L))) = 44#8 := by assumption
      have hjA : 5 + n1 < x.L.length := by omega
      have hbA : x.L[5 + n1] = 44#8 := byte_of_wob hjA (by rw [← List.drop_drop]; exact hb44)
      have hlfB : 0x0A#8 ∉ x.L.take (5 + n1 + 1) := noLF_succ hlfA hjA (by rw [hbA]; decide)
      have hLd : n1 + 1 ≤ (x.L.drop 5).length := by rw [List.length_drop]; omega
      have hdd : (x.L.drop 5).drop (n1 + 1) = x.L.drop (5 + n1 + 1) := by
        rw [List.drop_drop, show 5 + (n1 + 1) = 5 + n1 + 1 by omega]
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + 5#64 + BitVec.ofNat 64 (n1 + 1), (x.L.drop 5).drop (n1 + 1), x.i, 3, x.st, w1, x.anonH,
          x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
        (F := ?frame2) (D := G) (by xtgt) href ?hroom2 ?hD2 ?hmem2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
      case hroom2 => exact hdR
      case hD2 => omega
      case hmem2 =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [ro_split (x.p + 5#64) (x.L.drop 5) (n1 + 1) hLd]
        xent
      case hal2 => exact hal
      case hdf2 => rfl
      case hargs2 =>
        refine ⟨?_, hbp, rfl, ?_, hok1, heok.1, htmp, hsz,
          show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
        · show s'.regs.rdx.toBitVec + 1#64 = x.p + 5#64 + BitVec.ofNat 64 (n1 + 1)
          rw [hrdx1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · show LineInv ((x.L.drop 5).drop (n1 + 1))
          rw [hdd]; exact lineInv_drop hline hlfB
      case hacc2 =>
        refine ⟨?_, heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hacc1⟩
        show X86WP.RdOK (x.p + 5#64 + BitVec.ofNat 64 (n1 + 1)) ((x.L.drop 5).drop (n1 + 1)).length
        rw [hdd, List.length_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hrL.sub (5 + (n1 + 1)) _ (by omega)
      case hstk2 => exact stk_room hrdG hwrG hdR (by omega)
      case hend2 =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 hends.2.1 hends.2.2.1 hends.2.2.2.1
          (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret2 =>
        intro s2 hres
        obtain ⟨n2, r2, h2, hrd2, hn2, hlf2, hg2, hrax2, hrdx2⟩ := hres
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
        refine wpS_open1 (fun w2 hφ2 => ?_)
        obtain ⟨hok2, hgr2, hacc2, hgeo2⟩ := hφ2
        simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2 hacc2
        dsimp only at hrd2 hlf2 hg2 hn2
        have hg2' : getEH x.tab r2 = some h2 := by simpa [Ref.getRef] using hg2
        rw [hdd] at hrd2 hlf2
        rw [List.length_drop] at hn2
        have hlfC : 0x0A#8 ∉ x.L.take (5 + n1 + 1 + n2) := noLF_add hlfB hlf2
        have hltC : 5 + n1 + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfC
        have haC : x.p + 5#64 + BitVec.ofNat 64 (n1 + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (5 + n1 + 1 + n2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have hrdbC : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, haC]; exact hrL.sub (5 + n1 + 1 + n2) 1 (by omega)
        simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64]
        refine wpS_rdRO (a := x.p + 5#64 + BitVec.ofNat 64 (n1 + 1)) (L := (x.L.drop 5).drop (n1 + 1)) n2 .W8
          (by xent) (by rw [hdd]; simp only [Width.bytes, List.length_drop]; omega) hrdx2 (fun hrdC => ?_)
        xrun hk
        · xend
          exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
        · have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (n1 + 1) (List.drop 5 x.L)))) =
              93#8 := by assumption
          rw [hdd, List.drop_drop] at hb93
          have hjC : 5 + n1 + 1 + n2 < x.L.length := by omega
          have hbC : x.L[5 + n1 + 1 + n2] = 93#8 := byte_of_wob hjC hb93
          have hlfD : 0x0A#8 ∉ x.L.take (5 + n1 + 1 + n2 + 1) := noLF_succ hlfC hjC (by rw [hbC]; decide)
          have hd1 := htab.eDec hg1'
          have hd2 := htab.eDec hg2'
          have hk1 := MkApp.kid_facts2 hok2.1.img hd1
          have hk2 := MkApp.kid_facts2 hok2.1.img hd2
          refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w2.img, h1, h2⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame3) (D := G)
            (by xtgt) hmk ?hroom3 ?hD3 ?hmem3 ?hal3 ?hdf3 ?hargs3 ?hret3 ?hend3 ?hacc3 ?hstk3
          case hroom3 => exact hdM
          case hD3 => omega
          case hmem3 =>
            simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2]
            xent
          case hal3 => exact hal
          case hdf3 => rfl
          case hargs3 =>
            refine ⟨hok2.1.img, hd1, hd2, ?_, ?_⟩
            · show s'.regs.rax.toBitVec.toNat = h1
              rw [hrax1, BitVec.toNat_ofNat]; omega
            · show s2.regs.rax.toBitVec.toNat = h2
              rw [hrax2, BitVec.toNat_ofNat]; omega
          case hacc3 =>
            simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2.1
          case hstk3 => exact stk_room hrdG hwrG hdM (by omega)
          case hend3 =>
            intro ra' a' s3 hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            subst ha'
            exact X86WP.Runs.done (Or.inl (ent_exh h14' h15' hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
          case hret3 =>
            intro s3 _
            simp only [MkApp.mkAppC2]
            refine wpS_open2 (fun st' img' hφ => ?_)
            obtain ⟨hmk', hok', hgr'⟩ := hφ
            xrun hk
            xend
            simp only [X86WP.afterCall] at hmk'
            have hwf := hok.1.wf
            obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp hd1
            obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hd2
            have hspec := ConLecheX86.Link.mkApp2_spec hwf he1 he2 hmk'
            have hdec : (st'.decodeE s3.regs.rax.toBitVec.toNat).isSome = true := by rw [hspec.2.2]; rfl
            have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' hdec).2.2
            have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hgr1
            have henv2 : StoreEnvOK x.st w2 x.e := StoreEnvOK.of_grow henv1 hok1 hgr2
            have hW := whole_of_mkApp hok2 henv2 hacc2 hmk' hok' hgr'
            have hlen : 5 + n1 + 1 + n2 + 1 ≤ x.L.length := by omega
            refine ent_ret hG hr56 (by rw [hr56]; dsimp only; rw [BitVec.add_assoc]; rfl) rfl
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept st' { w2 with img := img' } x.e
              ⟨⟨5 + n1 + 1 + n2 + 1, .a r1 r2, .e s3.regs.rax.toBitVec.toNat, ?_, hlen, hlfD, ?_, h32,
                TabDec.pushE (htab.ext hW.2.2.2.2) hdec, or_slotE rfl h32, ?_⟩,
                hW.1, hW.2.1, WGrow2.trans hgr1 (WGrow2.trans hgr2 hW.2.2.1), hW.2.2.2.1, heok,
                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
                ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.app h1 h2)) hok2.1.img
                  ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk') hgr' rfl,
                ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo2 (ConLecheX86.F2.Prove.Pins.WGeo.img w2 img')),
                fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.app h1 h2)) hok2.1.img rfl (fun _ h => by cases h)
                  hmk' hgr' (Pads.wgrow hok1.1 hgr2 (Pads.wgrow hok.1 hgr1 hz))⟩ ?_
            ·
              have hr1 : rdRef (line (x.L.drop 5)) = some (r1, line (x.L.drop (5 + n1))) := by
                rw [hrd1, line_drop_eq hlf1 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc1 : strip (lit ",") (line (x.L.drop (5 + n1))) = some (line (x.L.drop (5 + n1 + 1))) :=
                strip_byte (c := ",") (b := 44) lit_comma hjA hbA (by decide)
              have hr2' : rdRef (line (x.L.drop (5 + n1 + 1))) =
                  some (r2, line (x.L.drop (5 + n1 + 1 + n2))) := by
                rw [hrd2, line_drop_eq hlf2 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc2 : strip (lit "]") (line (x.L.drop (5 + n1 + 1 + n2))) =
                  some (line (x.L.drop (5 + n1 + 1 + n2 + 1))) :=
                strip_byte (c := "]") (b := 93) lit_rbrack hjC hbC (by decide)
              rw [lit_comma] at hc1
              rw [lit_rbrack] at hc2
              rw [line_drop_eq hlfD hlen]
              exact rd_two rdArgs_a htag (by decide) hr1 hc1 hr2' hc2
            · exact entH_a hg1' hg2' hmk'
            · show s2.regs.rdx.toBitVec + 1#64 = _
              rw [hrdx2]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · rw [ro_split x.p x.L 5 hL5, ro_split (x.p + 5#64) (x.L.drop 5) (n1 + 1) hLd]
              simp only [WholeCells2, EnvCells]
              xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of the arm `lam`** (cut `.lam`): `pn_ref` twice (sort 3), `,` and `]` checked, `st_mk_lam` on the two
handles, the slot word `h ||| 3 << 32` and the cursor after `]`; every other way out is a give-up. -/
theorem r_lam {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dM (Kraken.Labels.label! "st_mk_lam"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .lam := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 7 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 7 := htag.2.1
  xrun hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 7#64, x.L.drop 7, x.i, 3, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14, h15]
    rw [ro_split x.p x.L 7 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, ?_, lineInv_drop hline hlf5, hok, heok.1, htmp, hsz, show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
    · show s.regs.rbx.toBitVec + 7#64 = x.p + 7#64
      rw [hbx]
    · exact hbp
    · rfl
  case hacc =>
    refine ⟨?_, ?_, X86WP.RdOK.of_wr heacc.2.2.1, ?_⟩
    · show X86WP.RdOK (x.p + 7#64) (x.L.drop 7).length
      rw [List.length_drop]
      exact hrL.sub 7 _ (by omega)
    · show X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8
      rw [h14]; exact heacc.1
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w
      rw [h14, h15]; exact hwacc
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n1, r1, h1, hrd1, hn1, hlf1, hg1, hrax1, hrdx1⟩ := hres
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ1 => ?_)
    obtain ⟨hok1, hgr1, hacc1, hgeo1⟩ := hφ1
    simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx1 hrax1 hacc1
    dsimp only at hrd1 hlf1 hg1
    have hg1' : getEH x.tab r1 = some h1 := by simpa [Ref.getRef] using hg1
    rw [List.length_drop] at hn1
    rw [h14, h15] at hacc1
    have hlfA : 0x0A#8 ∉ x.L.take (7 + n1) := noLF_add hlf5 hlf1
    have hltA : 7 + n1 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfA
    have haA : x.p + 7#64 + BitVec.ofNat 64 n1 = x.p + BitVec.ofNat 64 (7 + n1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdbA : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by rw [hrdx1, haA]; exact hrL.sub (7 + n1) 1 (by omega)
    simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64, h14, h15]
    refine wpS_rdRO (a := x.p + 7#64) (L := x.L.drop 7) n1 .W8 (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx1 (fun hrdA => ?_)
    xrun hk
    · xend
      exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
    · have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n1 (List.drop 7 x.L))) = 44#8 := by assumption
      have hjA : 7 + n1 < x.L.length := by omega
      have hbA : x.L[7 + n1] = 44#8 := byte_of_wob hjA (by rw [← List.drop_drop]; exact hb44)
      have hlfB : 0x0A#8 ∉ x.L.take (7 + n1 + 1) := noLF_succ hlfA hjA (by rw [hbA]; decide)
      have hLd : n1 + 1 ≤ (x.L.drop 7).length := by rw [List.length_drop]; omega
      have hdd : (x.L.drop 7).drop (n1 + 1) = x.L.drop (7 + n1 + 1) := by
        rw [List.drop_drop, show 7 + (n1 + 1) = 7 + n1 + 1 by omega]
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + 7#64 + BitVec.ofNat 64 (n1 + 1), (x.L.drop 7).drop (n1 + 1), x.i, 3, x.st, w1, x.anonH,
          x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
        (F := ?frame2) (D := G) (by xtgt) href ?hroom2 ?hD2 ?hmem2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
      case hroom2 => exact hdR
      case hD2 => omega
      case hmem2 =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [ro_split (x.p + 7#64) (x.L.drop 7) (n1 + 1) hLd]
        xent
      case hal2 => exact hal
      case hdf2 => rfl
      case hargs2 =>
        refine ⟨?_, hbp, rfl, ?_, hok1, heok.1, htmp, hsz,
          show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
        · show s'.regs.rdx.toBitVec + 1#64 = x.p + 7#64 + BitVec.ofNat 64 (n1 + 1)
          rw [hrdx1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · show LineInv ((x.L.drop 7).drop (n1 + 1))
          rw [hdd]; exact lineInv_drop hline hlfB
      case hacc2 =>
        refine ⟨?_, heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hacc1⟩
        show X86WP.RdOK (x.p + 7#64 + BitVec.ofNat 64 (n1 + 1)) ((x.L.drop 7).drop (n1 + 1)).length
        rw [hdd, List.length_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hrL.sub (7 + (n1 + 1)) _ (by omega)
      case hstk2 => exact stk_room hrdG hwrG hdR (by omega)
      case hend2 =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 hends.2.1 hends.2.2.1 hends.2.2.2.1
          (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret2 =>
        intro s2 hres
        obtain ⟨n2, r2, h2, hrd2, hn2, hlf2, hg2, hrax2, hrdx2⟩ := hres
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
        refine wpS_open1 (fun w2 hφ2 => ?_)
        obtain ⟨hok2, hgr2, hacc2, hgeo2⟩ := hφ2
        simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2 hacc2
        dsimp only at hrd2 hlf2 hg2 hn2
        have hg2' : getEH x.tab r2 = some h2 := by simpa [Ref.getRef] using hg2
        rw [hdd] at hrd2 hlf2
        rw [List.length_drop] at hn2
        have hlfC : 0x0A#8 ∉ x.L.take (7 + n1 + 1 + n2) := noLF_add hlfB hlf2
        have hltC : 7 + n1 + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfC
        have haC : x.p + 7#64 + BitVec.ofNat 64 (n1 + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (7 + n1 + 1 + n2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have hrdbC : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, haC]; exact hrL.sub (7 + n1 + 1 + n2) 1 (by omega)
        simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64]
        refine wpS_rdRO (a := x.p + 7#64 + BitVec.ofNat 64 (n1 + 1)) (L := (x.L.drop 7).drop (n1 + 1)) n2 .W8
          (by xent) (by rw [hdd]; simp only [Width.bytes, List.length_drop]; omega) hrdx2 (fun hrdC => ?_)
        xrun hk
        · xend
          exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
        · have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (n1 + 1) (List.drop 7 x.L)))) =
              93#8 := by assumption
          rw [hdd, List.drop_drop] at hb93
          have hjC : 7 + n1 + 1 + n2 < x.L.length := by omega
          have hbC : x.L[7 + n1 + 1 + n2] = 93#8 := byte_of_wob hjC hb93
          have hlfD : 0x0A#8 ∉ x.L.take (7 + n1 + 1 + n2 + 1) := noLF_succ hlfC hjC (by rw [hbC]; decide)
          have hd1 := htab.eDec hg1'
          have hd2 := htab.eDec hg2'
          have hk1 := MkApp.kid_facts2 hok2.1.img hd1
          have hk2 := MkApp.kid_facts2 hok2.1.img hd2
          refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w2.img, h1, h2⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame3) (D := G)
            (by xtgt) hmk ?hroom3 ?hD3 ?hmem3 ?hal3 ?hdf3 ?hargs3 ?hret3 ?hend3 ?hacc3 ?hstk3
          case hroom3 => exact hdM
          case hD3 => omega
          case hmem3 =>
            simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2]
            xent
          case hal3 => exact hal
          case hdf3 => rfl
          case hargs3 =>
            refine ⟨hok2.1.img, hd1, hd2, ?_, ?_⟩
            · show s'.regs.rax.toBitVec.toNat = h1
              rw [hrax1, BitVec.toNat_ofNat]; omega
            · show s2.regs.rax.toBitVec.toNat = h2
              rw [hrax2, BitVec.toNat_ofNat]; omega
          case hacc3 =>
            simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2.1
          case hstk3 => exact stk_room hrdG hwrG hdM (by omega)
          case hend3 =>
            intro ra' a' s3 hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            subst ha'
            exact X86WP.Runs.done (Or.inl (ent_exh h14' h15' hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
          case hret3 =>
            intro s3 _
            simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
            refine wpS_open2 (fun st' img' hφ => ?_)
            obtain ⟨hmk', hok', hgr'⟩ := hφ
            xrun hk
            xend
            simp only [X86WP.afterCall] at hmk'
            have hwf := hok.1.wf
            obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp hd1
            obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hd2
            have hspec := ConLecheX86.Link.mkLam2_spec hwf he1 he2 hmk'
            have hdec : (st'.decodeE s3.regs.rax.toBitVec.toNat).isSome = true := by rw [hspec.2.2]; rfl
            have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' hdec).2.2
            have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hgr1
            have henv2 : StoreEnvOK x.st w2 x.e := StoreEnvOK.of_grow henv1 hok1 hgr2
            have hW := whole_of_mkLam hok2 henv2 hacc2 hmk' hok' hgr'
            have hlen : 7 + n1 + 1 + n2 + 1 ≤ x.L.length := by omega
            refine ent_ret hG hr56 (by rw [hr56]; dsimp only; rw [BitVec.add_assoc]; rfl) rfl
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept st' { w2 with img := img' } x.e
              ⟨⟨7 + n1 + 1 + n2 + 1, .lam r1 r2, .e s3.regs.rax.toBitVec.toNat, ?_, hlen, hlfD, ?_, h32,
                TabDec.pushE (htab.ext hW.2.2.2.2) hdec, or_slotE rfl h32, ?_⟩,
                hW.1, hW.2.1, WGrow2.trans hgr1 (WGrow2.trans hgr2 hW.2.2.1), hW.2.2.2.1, heok,
                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
                ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.lam h1 h2)) hok2.1.img
                  ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk') hgr' rfl,
                ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo2 (ConLecheX86.F2.Prove.Pins.WGeo.img w2 img')),
                fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.lam h1 h2)) hok2.1.img rfl (fun _ h => by cases h)
                  hmk' hgr' (Pads.wgrow hok1.1 hgr2 (Pads.wgrow hok.1 hgr1 hz))⟩ ?_
            ·
              have hr1 : rdRef (line (x.L.drop 7)) = some (r1, line (x.L.drop (7 + n1))) := by
                rw [hrd1, line_drop_eq hlf1 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc1 : strip (lit ",") (line (x.L.drop (7 + n1))) = some (line (x.L.drop (7 + n1 + 1))) :=
                strip_byte (c := ",") (b := 44) lit_comma hjA hbA (by decide)
              have hr2' : rdRef (line (x.L.drop (7 + n1 + 1))) =
                  some (r2, line (x.L.drop (7 + n1 + 1 + n2))) := by
                rw [hrd2, line_drop_eq hlf2 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc2 : strip (lit "]") (line (x.L.drop (7 + n1 + 1 + n2))) =
                  some (line (x.L.drop (7 + n1 + 1 + n2 + 1))) :=
                strip_byte (c := "]") (b := 93) lit_rbrack hjC hbC (by decide)
              rw [lit_comma] at hc1
              rw [lit_rbrack] at hc2
              rw [line_drop_eq hlfD hlen]
              exact rd_two rdArgs_lam htag (by decide) hr1 hc1 hr2' hc2
            · exact entH_lam hg1' hg2' hmk'
            · show s2.regs.rdx.toBitVec + 1#64 = _
              rw [hrdx2]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · rw [ro_split x.p x.L 7 hL5, ro_split (x.p + 7#64) (x.L.drop 7) (n1 + 1) hLd]
              simp only [WholeCells2, EnvCells]
              xsep hm

set_option maxHeartbeats 4000000 in
/-- **The region of the arm `fa`** (cut `.fa`): `pn_ref` twice (sort 3), `,` and `]` checked, `st_mk_pi` on the two
handles, the slot word `h ||| 3 << 32` and the cursor after `]`; every other way out is a give-up. -/
theorem r_fa {k : Nat} (hk : XInfixAt code k) {G dR dM : Nat} (hG : G + 56 < 2 ^ 64) (hdR : 8 + dR ≤ G)
    (hdM : 8 + dM ≤ G)
    (href : ConLecheX86.F2.Prove.Pins.Ref.pnRefC.Meets dR (Kraken.Labels.label! "pn_ref"))
    (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dM (Kraken.Labels.label! "st_mk_pi"))
    (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .fa := by
  xenter hk
  obtain ⟨⟨⟨hr56, hal, h14, h15, hdf, hkept, hrd64, hwr64, hrdG, hwrG⟩, hbx, hbp⟩, htag⟩ := hpre
  obtain ⟨hdi0, hsi0, hline, hok, henv, heok, htmp, hsz, htab⟩ := hargs
  obtain ⟨hrL, hwacc, heacc⟩ := hacc
  have hL5 : 6 ≤ x.L.length := htag.1
  have hlf5 : 0x0A#8 ∉ x.L.take 6 := htag.2.1
  xrun hk
  refine X86WP.Mech.wpS_callR'
    (x := (⟨x.p + 6#64, x.L.drop 6, x.i, 3, x.st, x.w, x.anonH, x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
    (F := ?frame) (D := G) (by xtgt) href ?hroom ?hD ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hroom => exact hdR
  case hD => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, EnvCells, h14, h15]
    rw [ro_split x.p x.L 6 hL5]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, ?_, ?_, lineInv_drop hline hlf5, hok, heok.1, htmp, hsz, show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
    · show s.regs.rbx.toBitVec + 6#64 = x.p + 6#64
      rw [hbx]
    · exact hbp
    · rfl
  case hacc =>
    refine ⟨?_, ?_, X86WP.RdOK.of_wr heacc.2.2.1, ?_⟩
    · show X86WP.RdOK (x.p + 6#64) (x.L.drop 6).length
      rw [List.length_drop]
      exact hrL.sub 6 _ (by omega)
    · show X86WP.RdOK (s.regs.r14.toBitVec + 840#64) 8
      rw [h14]; exact heacc.1
    · show WholeAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.w
      rw [h14, h15]; exact hwacc
  case hstk => exact stk_room hrdG hwrG hdR (by omega)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ent_end hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15) hends.2.2.2.1
      (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
  case hret =>
    intro s' hres
    obtain ⟨n1, r1, h1, hrd1, hn1, hlf1, hg1, hrax1, hrdx1⟩ := hres
    simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
    refine wpS_open1 (fun w1 hφ1 => ?_)
    obtain ⟨hok1, hgr1, hacc1, hgeo1⟩ := hφ1
    simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx1 hrax1 hacc1
    dsimp only at hrd1 hlf1 hg1
    have hg1' : getEH x.tab r1 = some h1 := by simpa [Ref.getRef] using hg1
    rw [List.length_drop] at hn1
    rw [h14, h15] at hacc1
    have hlfA : 0x0A#8 ∉ x.L.take (6 + n1) := noLF_add hlf5 hlf1
    have hltA : 6 + n1 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfA
    have haA : x.p + 6#64 + BitVec.ofNat 64 n1 = x.p + BitVec.ofNat 64 (6 + n1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hrdbA : X86WP.RdOK s'.regs.rdx.toBitVec 1 := by rw [hrdx1, haA]; exact hrL.sub (6 + n1) 1 (by omega)
    simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64, h14, h15]
    refine wpS_rdRO (a := x.p + 6#64) (L := x.L.drop 6) n1 .W8 (by xent)
      (by simp only [Width.bytes, List.length_drop]; omega) hrdx1 (fun hrdA => ?_)
    xrun hk
    · xend
      exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
    · have hb44 : wordOfBytes Width.W8 (List.take 1 (List.drop n1 (List.drop 6 x.L))) = 44#8 := by assumption
      have hjA : 6 + n1 < x.L.length := by omega
      have hbA : x.L[6 + n1] = 44#8 := byte_of_wob hjA (by rw [← List.drop_drop]; exact hb44)
      have hlfB : 0x0A#8 ∉ x.L.take (6 + n1 + 1) := noLF_succ hlfA hjA (by rw [hbA]; decide)
      have hLd : n1 + 1 ≤ (x.L.drop 6).length := by rw [List.length_drop]; omega
      have hdd : (x.L.drop 6).drop (n1 + 1) = x.L.drop (6 + n1 + 1) := by
        rw [List.drop_drop, show 6 + (n1 + 1) = 6 + n1 + 1 by omega]
      refine X86WP.Mech.wpS_callR'
        (x := (⟨x.p + 6#64 + BitVec.ofNat 64 (n1 + 1), (x.L.drop 6).drop (n1 + 1), x.i, 3, x.st, w1, x.anonH,
          x.lzH, x.e.W, x.e.scr, x.tab⟩ : ConLecheX86.F2.Prove.Pins.Ref.Args))
        (F := ?frame2) (D := G) (by xtgt) href ?hroom2 ?hD2 ?hmem2 ?hal2 ?hdf2 ?hargs2 ?hret2 ?hend2 ?hacc2 ?hstk2
      case hroom2 => exact hdR
      case hD2 => omega
      case hmem2 =>
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC, ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [ro_split (x.p + 6#64) (x.L.drop 6) (n1 + 1) hLd]
        xent
      case hal2 => exact hal
      case hdf2 => rfl
      case hargs2 =>
        refine ⟨?_, hbp, rfl, ?_, hok1, heok.1, htmp, hsz,
          show x.e.W.toNat + 2 ^ 21 < 2 ^ 64 by have := heok.2.2.2; omega⟩
        · show s'.regs.rdx.toBitVec + 1#64 = x.p + 6#64 + BitVec.ofNat 64 (n1 + 1)
          rw [hrdx1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · show LineInv ((x.L.drop 6).drop (n1 + 1))
          rw [hdd]; exact lineInv_drop hline hlfB
      case hacc2 =>
        refine ⟨?_, heacc.1, X86WP.RdOK.of_wr heacc.2.2.1, hacc1⟩
        show X86WP.RdOK (x.p + 6#64 + BitVec.ofNat 64 (n1 + 1)) ((x.L.drop 6).drop (n1 + 1)).length
        rw [hdd, List.length_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hrL.sub (6 + (n1 + 1)) _ (by omega)
      case hstk2 => exact stk_room hrdG hwrG hdR (by omega)
      case hend2 =>
        intro ra' a' s2 hends hm'
        exact X86WP.Runs.done (Or.inl (ent_end hends.1 hends.2.1 hends.2.2.1 hends.2.2.2.1
          (kept_trans hkept hends.2.2.2.2) (any_of (by xent) hm')))
      case hret2 =>
        intro s2 hres
        obtain ⟨n2, r2, h2, hrd2, hn2, hlf2, hg2, hrax2, hrdx2⟩ := hres
        simp only [ConLecheX86.F2.Prove.Pins.Ref.pnRefC]
        refine wpS_open1 (fun w2 hφ2 => ?_)
        obtain ⟨hok2, hgr2, hacc2, hgeo2⟩ := hφ2
        simp only [X86WP.afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hrdx2 hrax2 hacc2
        dsimp only at hrd2 hlf2 hg2 hn2
        have hg2' : getEH x.tab r2 = some h2 := by simpa [Ref.getRef] using hg2
        rw [hdd] at hrd2 hlf2
        rw [List.length_drop] at hn2
        have hlfC : 0x0A#8 ∉ x.L.take (6 + n1 + 1 + n2) := noLF_add hlfB hlf2
        have hltC : 6 + n1 + 1 + n2 + 8 ≤ x.L.length := lt_len_of_noLF hline hlfC
        have haC : x.p + 6#64 + BitVec.ofNat 64 (n1 + 1) + BitVec.ofNat 64 n2 =
            x.p + BitVec.ofNat 64 (6 + n1 + 1 + n2) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have hrdbC : X86WP.RdOK s2.regs.rdx.toBitVec 1 := by
          rw [hrdx2, haC]; exact hrL.sub (6 + n1 + 1 + n2) 1 (by omega)
        simp only [ConLecheX86.F2.Prove.Pins.Ref.cells, callEntry, Reg64s.get64, Reg64s.set64]
        refine wpS_rdRO (a := x.p + 6#64 + BitVec.ofNat 64 (n1 + 1)) (L := (x.L.drop 6).drop (n1 + 1)) n2 .W8
          (by xent) (by rw [hdd]; simp only [Width.bytes, List.length_drop]; omega) hrdx2 (fun hrdC => ?_)
        xrun hk
        · xend
          exact ent_exh rfl rfl rfl hkept (any_of (by xent) hm)
        · have hb93 : wordOfBytes Width.W8 (List.take 1 (List.drop n2 (List.drop (n1 + 1) (List.drop 6 x.L)))) =
              93#8 := by assumption
          rw [hdd, List.drop_drop] at hb93
          have hjC : 6 + n1 + 1 + n2 < x.L.length := by omega
          have hbC : x.L[6 + n1 + 1 + n2] = 93#8 := byte_of_wob hjC hb93
          have hlfD : 0x0A#8 ∉ x.L.take (6 + n1 + 1 + n2 + 1) := noLF_succ hlfC hjC (by rw [hbC]; decide)
          have hd1 := htab.eDec hg1'
          have hd2 := htab.eDec hg2'
          have hk1 := MkApp.kid_facts2 hok2.1.img hd1
          have hk2 := MkApp.kid_facts2 hok2.1.img hd2
          refine X86WP.Mech.wpS_callR' (x := (⟨x.st, w2.img, h1, h2⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)) (F := ?frame3) (D := G)
            (by xtgt) hmk ?hroom3 ?hD3 ?hmem3 ?hal3 ?hdf3 ?hargs3 ?hret3 ?hend3 ?hacc3 ?hstk3
          case hroom3 => exact hdM
          case hD3 => omega
          case hmem3 =>
            simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WholeCells2]
            xent
          case hal3 => exact hal
          case hdf3 => rfl
          case hargs3 =>
            refine ⟨hok2.1.img, hd1, hd2, ?_, ?_⟩
            · show s'.regs.rax.toBitVec.toNat = h1
              rw [hrax1, BitVec.toNat_ofNat]; omega
            · show s2.regs.rax.toBitVec.toNat = h2
              rw [hrax2, BitVec.toNat_ofNat]; omega
          case hacc3 =>
            simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact hacc2.1
          case hstk3 => exact stk_room hrdG hwrG hdM (by omega)
          case hend3 =>
            intro ra' a' s3 hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            subst ha'
            exact X86WP.Runs.done (Or.inl (ent_exh h14' h15' hdf' (kept_trans hkept hk') (any_of (by xent) hm')))
          case hret3 =>
            intro s3 _
            simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC]
            refine wpS_open2 (fun st' img' hφ => ?_)
            obtain ⟨hmk', hok', hgr'⟩ := hφ
            xrun hk
            xend
            simp only [X86WP.afterCall] at hmk'
            have hwf := hok.1.wf
            obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp hd1
            obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hd2
            have hspec := ConLecheX86.Link.mkForallE2_spec hwf he1 he2 hmk'
            have hdec : (st'.decodeE s3.regs.rax.toBitVec.toNat).isSome = true := by rw [hspec.2.2]; rfl
            have h32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := (MkApp.kid_facts2 hok' hdec).2.2
            have henv1 : StoreEnvOK x.st w1 x.e := StoreEnvOK.of_grow henv hok hgr1
            have henv2 : StoreEnvOK x.st w2 x.e := StoreEnvOK.of_grow henv1 hok1 hgr2
            have hW := whole_of_mkPi hok2 henv2 hacc2 hmk' hok' hgr'
            have hlen : 6 + n1 + 1 + n2 + 1 ≤ x.L.length := by omega
            refine ent_ret hG hr56 (by rw [hr56]; dsimp only; rw [BitVec.add_assoc]; rfl) rfl
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept st' { w2 with img := img' } x.e
              ⟨⟨6 + n1 + 1 + n2 + 1, .fa r1 r2, .e s3.regs.rax.toBitVec.toNat, ?_, hlen, hlfD, ?_, h32,
                TabDec.pushE (htab.ext hW.2.2.2.2) hdec, or_slotE rfl h32, ?_⟩,
                hW.1, hW.2.1, WGrow2.trans hgr1 (WGrow2.trans hgr2 hW.2.2.1), hW.2.2.2.1, heok,
                ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW.2.2.2.2,
                ConLecheX86.F2.Prove.Pins.fresh_of_intern0 (v := .e (.forallE h1 h2)) hok2.1.img
                  ((ConLecheX86.Model.Store.internC2_fixed rfl).trans hmk') hgr' rfl,
                ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo1 (ConLecheX86.F2.Prove.Pins.WGeo.trans hgeo2 (ConLecheX86.F2.Prove.Pins.WGeo.img w2 img')),
                fun hz => ConLecheX86.Model.Store.PadsOK2.hot_ok (v := .e (.forallE h1 h2)) hok2.1.img rfl (fun _ h => by cases h)
                  hmk' hgr' (Pads.wgrow hok1.1 hgr2 (Pads.wgrow hok.1 hgr1 hz))⟩ ?_
            ·
              have hr1 : rdRef (line (x.L.drop 6)) = some (r1, line (x.L.drop (6 + n1))) := by
                rw [hrd1, line_drop_eq hlf1 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc1 : strip (lit ",") (line (x.L.drop (6 + n1))) = some (line (x.L.drop (6 + n1 + 1))) :=
                strip_byte (c := ",") (b := 44) lit_comma hjA hbA (by decide)
              have hr2' : rdRef (line (x.L.drop (6 + n1 + 1))) =
                  some (r2, line (x.L.drop (6 + n1 + 1 + n2))) := by
                rw [hrd2, line_drop_eq hlf2 (by rw [List.length_drop]; omega), List.drop_drop]
              have hc2 : strip (lit "]") (line (x.L.drop (6 + n1 + 1 + n2))) =
                  some (line (x.L.drop (6 + n1 + 1 + n2 + 1))) :=
                strip_byte (c := "]") (b := 93) lit_rbrack hjC hbC (by decide)
              rw [lit_comma] at hc1
              rw [lit_rbrack] at hc2
              rw [line_drop_eq hlfD hlen]
              exact rd_two rdArgs_fa htag (by decide) hr1 hc1 hr2' hc2
            · exact entH_fa hg1' hg2' hmk'
            · show s2.regs.rdx.toBitVec + 1#64 = _
              rw [hrdx2]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            · rw [ro_split x.p x.L 6 hL5, ro_split (x.p + 6#64) (x.L.drop 6) (n1 + 1) hLd]
              simp only [WholeCells2, EnvCells]
              xsep hm

end ConLecheX86.F2.Prove.PinsC16.Entry
