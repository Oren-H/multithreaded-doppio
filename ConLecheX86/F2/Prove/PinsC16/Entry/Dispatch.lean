import ConLecheX86.F2.Prove.PinsC16.Entry.Base
import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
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
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK TabDec pnBlobC pnEntryC pnIdnameC
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

/-! ## The value of the loaded word -/

/-- The little-endian value of a byte list. -/
def leN : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leN l

theorem leN_lt : ∀ l : List (BitVec 8), leN l < 2 ^ (8 * l.length)
  | [] => by decide
  | b :: l => by
    have h1 := leN_lt l
    have h2 := b.isLt
    have e : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 256 := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add]
    rw [e]
    show b.toNat + 256 * leN l < _
    omega

theorem leN_append : ∀ (a b : List (BitVec 8)), leN (a ++ b) = leN a + 2 ^ (8 * a.length) * leN b
  | [], b => by simp [leN]
  | x :: a, b => by
    have ih := leN_append a b
    have e : 2 ^ (8 * (x :: a).length) = 256 * 2 ^ (8 * a.length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e, List.cons_append]
    show x.toNat + 256 * leN (a ++ b) = x.toNat + 256 * leN a + 256 * 2 ^ (8 * a.length) * leN b
    rw [ih, Nat.mul_add, Nat.mul_assoc]
    omega

theorem leN_inj : ∀ {a b : List (BitVec 8)}, a.length = b.length → leN a = leN b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, he => by
    have hx := x.isLt
    have hy := y.isLt
    change x.toNat + 256 * leN a = y.toNat + 256 * leN b at he
    have h1 : x.toNat = y.toNat := by omega
    have h2 : leN a = leN b := by omega
    rw [BitVec.eq_of_toNat_eq h1, leN_inj (by simpa using hl) h2]

private theorem ofBytes_map (l : List (BitVec 8)) : Int.ofBytes (l.map UInt8.ofBitVec) = (leN l : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, Int.ofBytes_cons, ih]
    have : (UInt8.ofBitVec b).toNat = b.toNat := rfl
    rw [this]
    show _ = ((b.toNat + 256 * leN l : Nat) : Int)
    omega

/-- The value of an 8-byte load from at most 8 bytes. -/
theorem wob64_toNat {l : List (BitVec 8)} (h : l.length ≤ 8) : (wordOfBytes .W64 l).toNat = leN l := by
  unfold wordOfBytes
  rw [BitVec.toNat_ofInt, ofBytes_map]
  have h1 := leN_lt l
  have h2 : 2 ^ (8 * l.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : ((leN l : Int) % ((2 ^ 64 : Nat) : Int)) = (leN l : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [show Width.W64.bits = 64 from rfl, h3]
  rfl

/-- The first `n` bytes from the loaded word modulo `2^(8n)`. -/
theorem take_of_mask {L c : List (BitVec 8)} {n : Nat} (h8 : 8 ≤ L.length) (hn : n ≤ 8)
    (hc : c.length = n) (h : (wordOfBytes .W64 (L.take 8)).toNat % 2 ^ (8 * n) = leN c) : L.take n = c := by
  have e8 : L.take 8 = L.take n ++ (L.drop n).take (8 - n) := by
    rw [← List.take_add, Nat.add_sub_cancel' hn]
  have hl : (L.take n).length = n := by rw [List.length_take]; omega
  rw [wob64_toNat (by rw [List.length_take]; omega), e8, leN_append, hl] at h
  have hlt := leN_lt (L.take n)
  rw [hl] at hlt
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
  exact leN_inj (by rw [hl, hc]) h

/-- A masked compare that matched (`and` with `2^(8n) - 1`, then equal): the first `n` bytes. -/
theorem take_of_and {L c : List (BitVec 8)} {n : Nat} {m k : BitVec 64} (h8 : 8 ≤ L.length) (hn : n ≤ 8)
    (hc : c.length = n) (hm : m = BitVec.ofNat 64 (2 ^ (8 * n) - 1)) (hk : k.toNat = leN c)
    (h : m &&& wordOfBytes .W64 (L.take 8) = k) : L.take n = c := by
  apply take_of_mask h8 hn hc
  rw [← hk, ← h, BitVec.toNat_and, hm, BitVec.toNat_ofNat]
  have hp : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hp0 : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  have e1 : (2 ^ (8 * n) - 1) % 2 ^ 64 = 2 ^ (8 * n) - 1 := Nat.mod_eq_of_lt (by omega)
  rw [e1, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

/-- A full-word compare that matched: the first 8 bytes. -/
theorem take_of_eq8 {L c : List (BitVec 8)} {k : BitVec 64} (h8 : 8 ≤ L.length) (hc : c.length = 8)
    (hk : k.toNat = leN c) (h : wordOfBytes .W64 (L.take 8) = k) : L.take 8 = c := by
  apply take_of_mask h8 (Nat.le_refl 8) hc
  rw [h, hk, Nat.mod_eq_of_lt]
  have := leN_lt c
  rw [hc] at this
  exact this

theorem lit_lbrack : lit "[" = [91] := by decide +kernel

/-- `TagAt` from the first `n` bytes. -/
theorem tagAt_of_take {L c : List (BitVec 8)} {tag : String} {n : Nat} (hc : c.length = n)
    (ht : L.take n = c) (hnl : 0x0A#8 ∉ c) (hlast : c[n - 1]? = some 0x2C#8)
    (hs : ∀ rest, ∃ xs, strip [91] (bytesU c ++ rest) = some xs ∧
      rdStr xs = some (tag, (bytesU c ++ rest).drop (n - 1))) : TagAt L tag n := by
  have hn : n ≤ L.length := by
    have := congrArg List.length ht; rw [List.length_take, hc] at this; omega
  have hnl' : 0x0A#8 ∉ L.take n := by rw [ht]; exact hnl
  refine ⟨hn, hnl', ?_, ?_⟩
  · have hlt : n - 1 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; rw [List.eq_nil_of_length_eq_zero hc] at hlast; simp at hlast
      · omega
    rw [← hlast, ← ht, List.getElem?_take_of_lt hlt]
  · rw [line_take_drop hnl' hn, ht, lit_lbrack]
    exact hs _

/-! ## The 17 tags: a matched compare gives `TagAt` -/

theorem tag_a {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189555352155#64) : TagAt L "a" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 97#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_lam {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 72057594037927935#64 &&& wordOfBytes .W64 (L.take 8) = 12422752156525147#64) : TagAt L "lam" 7 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 97#8, 109#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_ns {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526477107803#64) : TagAt L "ns" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 110#8, 115#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_c {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189555483227#64) : TagAt L "c" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 99#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_fa {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526174593627#64) : TagAt L "fa" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 102#8, 97#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_b {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189555417691#64) : TagAt L "b" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 98#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_p {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189556335195#64) : TagAt L "p" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 112#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_ln {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526393090651#64) : TagAt L "ln" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 110#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_s {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189556531803#64) : TagAt L "s" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 115#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_ls {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526476976731#64) : TagAt L "ls" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 115#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_nn {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526393221723#64) : TagAt L "nn" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 110#8, 110#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_lp {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526426645083#64) : TagAt L "lp" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 112#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_f {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 1099511627775#64 &&& wordOfBytes .W64 (L.take 8) = 189555679835#64) : TagAt L "f" 5 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 102#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_le {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48526242095707#64) : TagAt L "le" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 101#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_lmax {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48525839442523#64) : TagAt L "lM" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 77#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_limax {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : 281474976710655#64 &&& wordOfBytes .W64 (L.take 8) = 48525772333659#64) : TagAt L "lI" 6 :=
  tagAt_of_take rfl (take_of_and (c := [91#8, 34#8, 108#8, 73#8, 34#8, 44#8]) h8 (by decide) rfl rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)
theorem tag_lstr {L : List (BitVec 8)} (h8 : 8 ≤ L.length)
    (h : wordOfBytes .W64 (L.take 8) = 3180230131355230811#64) : TagAt L "lstr" 8 :=
  tagAt_of_take rfl (take_of_eq8 (c := [91#8, 34#8, 108#8, 115#8, 116#8, 114#8, 34#8, 44#8]) h8 rfl rfl h) (by decide) rfl (fun _ => ⟨_, rfl, rfl⟩)

/-! ## The frame after the pushes -/

variable [XHost]

omit [XHost] in
/-- A load of the first `w.bytes` bytes of a read-only byte list (the cursor's word); a side lemma of
`xstep` in this file only. -/
@[local xside] theorem MemRd.of_bytesRO_head {P F : SepProp} {a ea : BitVec 64} {bs : List (BitVec 8)}
    {w : Width} (h : P ⊢ (a ↦ᵣ bs) ∗ F) (ha : ea = a) (hoff : w.bytes ≤ bs.length) :
    X86WP.MemRd (Satisfies P) ea w (wordOfBytes w (bs.take w.bytes)) := by
  have := X86WP.Heap.MemRd.of_bytesRO_at (off := 0) (w := w) h (by omega)
  rw [BitVec.add_zero, List.drop_zero] at this
  rw [ha]; exact this

omit [XHost] in
theorem stk_win {r : BitVec 64} {G : Nat} (hG : G + 64 < 2 ^ 64) :
    ((r - 56#64) - (r - BitVec.ofNat 64 (G + 56))).toNat = G := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem stk_low {r : BitVec 64} {G : Nat} :
    ((r - 56#64 - BitVec.ofNat 64 G) - (r - BitVec.ofNat 64 (G + 56))).toNat = 0 := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The registers of an arm's cut** after the pushes of the entry (`s` the entry, `s'` at the arm). -/
theorem arm_pre {G : Nat} {x : EntArgs} {t s s' : MachineData} (hG : G + 64 < 2 ^ 64)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdi : s.regs.rdi.toBitVec = x.p)
    (hsi : s.regs.rsi.toBitVec.toNat = x.i) (hstk : StackAt (G + 56) s.regs.rsp.toBitVec)
    (e_rsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64) (e_rbx : s'.regs.rbx = s.regs.rdi)
    (e_rbp : s'.regs.rbp = s.regs.rsi) (e14 : s'.regs.r14 = s.regs.r14) (e15 : s'.regs.r15 = s.regs.r15)
    (edf : s'.df = s.df) (ek : Kept s s') : ArmPre G x t s' := by
  have hr := s.regs.rsp.toBitVec.isLt
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, kept_trans hkept ek, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [e_rsp, ← hsp]; exact (BitVec.sub_add_cancel _ _).symm
  · rw [e_rsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · rw [e14]; exact hsaved.2.2.2.2.1
  · rw [e15]; exact hsaved.2.2.2.2.2
  · rw [edf]; exact hdf
  · rw [e_rsp]; exact hstk.1.within (by rw [stk_win hG]; omega)
  · rw [e_rsp]; exact hstk.2.within (by rw [stk_win hG]; omega)
  · rw [e_rsp]; exact hstk.1.within (by rw [stk_low]; omega)
  · rw [e_rsp]; exact hstk.2.within (by rw [stk_low]; omega)
  · rw [e_rbx]; exact hdi
  · rw [e_rbp]; exact hsi

omit [XHost] in
/-- **The memory of an arm's cut** from the memory after the pushes: the saved registers' cells hold the entry's
values, the 24 bytes of locals split as 8 + 16. -/
theorem arm_mem {m : DataMem} {t s : MachineData} {r ra : BitVec 64} {X : SepProp} (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hm : m ⊨ ((r - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ memRegion (r - 56#64) 24 ∗
      ((r - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((r - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((r - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (r ↦₆₄ ra) ∗ X) :
    m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 56#64) 8 ∗
      memRegion (r - 48#64) 16 ∗ X := by
  rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
  have e8 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by
    have := r.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e : memRegion (r - 56#64) 24 = memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 16 := by
    rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide), e8]
  rw [e] at hm
  xsep hm

/-! ## The region -/

/-- **The dispatch region of `pn_entry`** (cut `.entry`): from the entry, every run reaches an arm's cut with
`ArmPre` and the arm's `TagAt` (each of the 17 compares), or `cl_exhausted` (a give-up end). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (G : Nat) (hG : G + 64 < 2 ^ 64) (x : EntArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (hargs : pnEntryC.args x t.noMem) (hacc : pnEntryC.acc x t.noMem) :
    (cuts G x R ra t).Region (pnEntryC.Outcome (G + 56) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hdi, hsi, hstk⟩ := hpre
  have hLI : LineInv x.L := hargs.2.2.1
  have h8 : 8 ≤ x.L.length := by obtain ⟨⟨e, -, he⟩, -⟩ := hLI; omega
  have e : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 56)) (G + 56) =
      memRegion (s.regs.rsp.toBitVec - 56#64) 56 ∗
        memRegion (s.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 G) G := by
    rw [X86WP.region_top_split (n := 56) (by omega) (by omega), show G + 56 - 56 = G by omega]
  have epre : pnEntryC.pre x t.noMem = ((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
      EnvCells t.regs.r14.toBitVec x.e) := rfl
  rw [e, epre]
  have hr56 : X86WP.RdOK (s.regs.rsp.toBitVec - 56#64) 64 := hstk.1.within (by rw [stk_win hG]; omega)
  have hw56 : X86WP.WrOK (s.regs.rsp.toBitVec - 56#64) 64 := hstk.2.within (by rw [stk_win hG]; omega)
  have hrp : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
    rw [hdi]; exact hacc.1.within (by simp only [BitVec.sub_self, BitVec.toNat_zero] <;> omega)
  xrun hk
  · xcut .a
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_a h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .lam
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_lam h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .ns
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_ns h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .c
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_c h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .fa
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_fa h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .b
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_b h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .p
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_p h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .ln
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_ln h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .s
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_s h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .ls
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_ls h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .nn
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_nn h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .lp
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_lp h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .f
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_f h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .le
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_le h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .lmax
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_lmax h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .limax
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_limax h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xcut .lstr
    · exact ⟨arm_pre hG hsp hsaved hdf hkept hal hdi hsi hstk rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩,
        tag_lstr h8 (by assumption)⟩
    · exact arm_mem hsaved hm
  · xend
    exact ent_exh hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)

end ConLecheX86.F2.Prove.PinsC16.Entry
