import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.Bits
import AsmRead
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.GenMk

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## The generic part: one entry cut, the tail jump -/

omit [XHost] in
/-- A tail jump's entry state is a call state of the callee with no grant. -/
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- `MakerEnds` of the jump state is `MakerEnds` of the maker's entry, when the jump state keeps the entry's
stack pointer, `r14`, `r15` and machine constants. -/
theorem makerEnds_entry {t s : MachineData} {a : Int64} {u : MachineData} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (h : MakerEnds s.noMem a u) : MakerEnds t.noMem a u := by
  obtain ⟨⟨hg, h14', h15', hdf', hk'⟩, ha, hsp'⟩ := h
  refine ⟨⟨hg, ?_, ?_, hdf', ?_⟩, ha, ?_⟩
  · simp only [MachineData.noMem] at h14' ⊢; rw [h14', h14]
  · simp only [MachineData.noMem] at h15' ⊢; rw [h15', h15]
  · obtain ⟨k1, k2, k3, k4⟩ := hk'
    obtain ⟨j1, j2, j3, j4⟩ := hkept
    exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · simp only [MachineData.noMem] at hsp' ⊢; rw [hsp', hsp]

/-- **The exit to `cl_exhausted`**: the maker's give-up end, with the frame unchanged. -/
theorem exh_out {A : Type} {C : Contract A} {x : A} {R : SepProp} {ra : Int64} {t st : MachineData}
    {P Q : SepProp} (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ (Q ∗ R)) :
    C.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨hends _ _ (MakerEnds.of_exh hsp h14 h15 hdf hkept), ?_⟩
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem live_of_decodeL {st : Store} {h : Handle} (hd : (st.decodeL h).isSome) :
    ∃ v, st.node? h = some (.l v) := by
  have hne : st.viewL? h ≠ none := by
    intro h0
    rw [Store.decodeL, h0] at hd
    simp at hd
  unfold Store.viewL? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

theorem live_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

theorem live_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ us, st.node? h = some (.ls us) := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

theorem live_of_decodeS {st : Store} {h : Handle} (hd : (st.decodeS h).isSome) :
    ∃ x, st.node? h = some (.s x) := by
  have hne : st.viewS? h ≠ none := by
    intro h0
    rw [Store.decodeS, h0] at hd
    simp at hd
  unfold Store.viewS? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-! ## Bit arithmetic of the header's low half -/

theorem and512 (z : Nat) : z &&& 512 = z / 2 ^ 9 % 2 ^ 1 * 2 ^ 9 := and_mask z 9 1
theorem and1536 (z : Nat) : z &&& 1536 = z / 2 ^ 9 % 2 ^ 2 * 2 ^ 9 := and_mask z 9 2

/-- A 32-bit header word zero-extended lies below `2^32`. -/
theorem hdr32 (y : BitVec 32) : (BitVec.setWidth 64 y).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]; have := y.isLt; omega

/-- A handle below `2^32` in a register is `pack h 0`. -/
theorem pack0_of {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32) : r = pack h 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [hr, pack, BitVec.toNat_ofNat]
  omega

/-- The low half of a word, as a number. -/
theorem lo32 (w : BitVec 64) : (BitVec.setWidth 32 w).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth]

theorem bit9_lo (z : Nat) : z % 2 ^ 32 / 2 ^ 9 % 2 ^ 1 = z / 2 ^ 9 % 2 ^ 1 := by omega

/-- A header word whose value is a tag, the height class 1 (bit 12, machine only) and three flag bits. -/
theorem hdrOK_of {w : BitVec 64} {v : Node} {hd : Hdr} {res : Bool} {b8 b9 b10 : Nat}
    (e : w.toNat = tagOf v + 4096 + 256 * b8 + 512 * b9 + 1024 * b10) (htag : tagOf v < 256)
    (h8 : b8 < 2) (h9 : b9 < 2) (h10 : b10 < 2)
    (hf8 : (b8 = 1) = (hd.fv = true)) (hf9 : (b9 = 1) = (hd.lp = true)) (hf10 : (b10 = 1) = (res = false))
    (hl : hd.lbr = 0) : HdrOK w v hd res := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold fld <;> rw [e]
  · omega
  · rw [← hf8]; apply propext; omega
  · rw [← hf9]; apply propext; omega
  · rw [← hf10]; apply propext; omega
  · rw [hl]; omega

/-- `z &&& 512` is bit 9 in place. -/
theorem and512' (z : Nat) : z % 2 ^ 32 &&& 512 = 512 * (z / 512 % 2) := by
  rw [and512]; omega

/-- `z &&& 1536` is bits 9 and 10 in place. -/
theorem and1536' (z : Nat) : z % 2 ^ 32 &&& 1536 = 512 * (z / 512 % 2) + 1024 * (z / 1024 % 2) := by
  rw [and1536]; omega

/-! ## `st_mk_sort` -/

theorem hdr_sort {w : BitVec 64} {st : Store} {u : Nat} (hlp : (fld w 9 1 = 1) = ((st.hdrD u).lp = true)) :
    HdrOK (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 512#32 ||| 4099#32)) (.e (.sort u))
      (hdrOf st (.e (.sort u))) (st.resOf (.e (.sort u))) := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 512#32 ||| 4099#32)).toNat =
      (w.toNat / 2 ^ 9 % 2 ^ 1 * 2 ^ 9) ||| 4099 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, lo32]
    rw [show (512#32).toNat = 512 from rfl, show (4099#32).toNat = 4099 from rfl, and512, bit9_lo]
    have : (w.toNat / 2 ^ 9 % 2 ^ 1 * 2 ^ 9 ||| 4099) < 2 ^ 64 := by
      rcases Nat.mod_two_eq_zero_or_one (w.toNat / 2 ^ 9) with h | h <;>
        · rw [show w.toNat / 2 ^ 9 % 2 ^ 1 = w.toNat / 2 ^ 9 % 2 by rfl, h]; decide
    omega
  have hb : fld w 9 1 = w.toNat / 2 ^ 9 % 2 ^ 1 := rfl
  rw [← hb] at e
  have hd : hdrOf st (.e (.sort u)) = { lp := (st.hdrD u).lp } := rfl
  have hr : st.resOf (.e (.sort u)) = true := rfl
  rw [hd, hr]
  have h01 : fld w 9 1 < 2 := Nat.mod_lt _ (by decide)
  generalize fld w 9 1 = b at hlp e h01
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold fld <;> rw [e] <;>
    (rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl) <;> simp_all [tagOf]

/-! ## `st_mk_const` -/

/-- Bit 9 of a word, as `fld`. -/
theorem fld9 (w : BitVec 64) : w.toNat / 512 % 2 = fld w 9 1 := by unfold fld; omega
theorem fld10 (w : BitVec 64) : w.toNat / 1024 % 2 = fld w 10 1 := by unfold fld; omega

theorem toNat_c4100 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 512#32 ||| 4100#32)).toNat = 4100 + 512 * fld w 9 1 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, lo32]
  simp only [BitVec.toNat_ofNat]
  rw [show 512 % 2 ^ 32 = 512 from rfl, show 4100 % 2 ^ 32 = 4100 from rfl, and512', fld9]
  have h01 : fld w 9 1 < 2 := Nat.mod_lt _ (by decide)
  generalize fld w 9 1 = b at h01 ⊢
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

theorem toNat_c5124 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 512#32 ||| 1024#32 ||| 4100#32)).toNat =
      4100 + 512 * fld w 9 1 + 1024 * 1 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_and, lo32]
  simp only [BitVec.toNat_ofNat]
  rw [show 512 % 2 ^ 32 = 512 from rfl, show 1024 % 2 ^ 32 = 1024 from rfl, show 4100 % 2 ^ 32 = 4100 from rfl,
    and512', fld9]
  have h01 : fld w 9 1 < 2 := Nat.mod_lt _ (by decide)
  generalize fld w 9 1 = b at h01 ⊢
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide

theorem hdr_const {w : BitVec 64} {st : Store} {n us : Nat} {b10 : Nat} (hb10 : b10 < 2)
    (hlp : (fld w 9 1 = 1) = ((st.hdrD us).lp = true)) (hres : (b10 = 1) = ((st.declOf n != 0) = false))
    {y : BitVec 64} (ey : y.toNat = 4100 + 512 * fld w 9 1 + 1024 * b10) :
    HdrOK y (.e (.const n us)) (hdrOf st (.e (.const n us))) (st.resOf (.e (.const n us))) := by
  have h9 : fld w 9 1 < 2 := Nat.mod_lt _ (by decide)
  refine hdrOK_of (b8 := 0) (b9 := fld w 9 1) (b10 := b10) ?_ (by show 4 < 256; decide) (by decide) h9 hb10 ?_ hlp hres rfl
  · rw [ey]; show _ = 4 + 4096 + 256 * 0 + 512 * fld w 9 1 + 1024 * b10; omega
  · show (0 = 1) = (false = true); simp

theorem lt32_of_shr {r : BitVec 64} (h : r >>> 32 = 0#64) : r.toNat < 2 ^ 32 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0] at this
  have := Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 32) |>.mp this
  exact this

theorem toNat_c4354 (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 1536#32 ||| 4354#32)).toNat =
      4354 + 512 * fld w 9 1 + 1024 * fld w 10 1 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_and, lo32]
  simp only [BitVec.toNat_ofNat]
  rw [show 1536 % 2 ^ 32 = 1536 from rfl, show 4354 % 2 ^ 32 = 4354 from rfl, and1536', fld9, fld10]
  have h9 : fld w 9 1 < 2 := Nat.mod_lt _ (by decide)
  have h10 : fld w 10 1 < 2 := Nat.mod_lt _ (by decide)
  generalize fld w 9 1 = b at h9 ⊢
  generalize fld w 10 1 = c at h10 ⊢
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> decide

/-! ## `st_mk_fvar` -/

/-! ## `st_mk_natlit` -/

/-- The literal flag bits `testb $1` / `testb $2` read of `S_LIT_RES`. -/
theorem lit_and1 (lr : BitVec 64) : (BitVec.setWidth 8 lr &&& 1#8).toNat = fld lr 0 1 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (1#8).toNat = 1 from rfl, Nat.and_one_is_mod]
  unfold fld; omega

theorem lit_and2 (lr : BitVec 64) : (BitVec.setWidth 8 lr &&& 2#8).toNat = 2 * fld lr 1 1 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (2#8).toNat = (2 ^ 1 - 1) <<< 1 from rfl, and_mask]
  unfold fld; omega

theorem fld1_lt (w : BitVec 64) (i : Nat) : fld w i 1 < 2 := Nat.mod_lt _ (by decide)

/-- `testb $b` found the flag set: the resolution flag is true; clear: false. -/
theorem flag_set {lr : BitVec 64} {i : Nat} {y : BitVec 8} {c : Nat} (hy : y.toNat = c * fld lr i 1)
    (hc : 0 < c) (h : (y == 0#8) = false) {r : Bool} (hr : fld lr i 1 = 1 ↔ r = true) :
    (0 = 1) = (r = false) := by
  have hne : y ≠ 0#8 := fun h0 => by rw [h0] at h; exact absurd h (by decide)
  have hn : y.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have h1 : fld lr i 1 = 1 := by
    have := fld1_lt lr i
    rcases (show fld lr i 1 = 0 ∨ fld lr i 1 = 1 by omega) with h0 | h0
    · rw [h0, Nat.mul_zero] at hy; exact absurd hy hn
    · exact h0
  simp [hr.mp h1]

theorem flag_clear {lr : BitVec 64} {i : Nat} {y : BitVec 8} {c : Nat} (hy : y.toNat = c * fld lr i 1)
    (hc : 0 < c) (h : y = 0#8) {r : Bool} (hr : fld lr i 1 = 1 ↔ r = true) :
    (1 = 1) = (r = false) := by
  have h0 : fld lr i 1 = 0 := by
    rw [h] at hy
    have : c * fld lr i 1 = 0 := by rw [← hy]; rfl
    rcases Nat.mul_eq_zero.mp this with h' | h'
    · omega
    · exact h'
  have : r ≠ true := fun hr' => by rw [hr.mpr hr'] at h0; exact absurd h0 (by decide)
  cases r <;> simp_all

/-- The header of a literal node: the tag, the height class 1, `F_NRES` iff the literal does not resolve. -/
theorem hdr_lit {v : Node} {st : Store} {res : Bool} {w : BitVec 64} {b10 : Nat} (hb : b10 < 2)
    (e : w.toNat = tagOf v + 4096 + 1024 * b10) (htag : tagOf v < 256) (hhd : hdrOf st v = {})
    (hres : (b10 = 1) = (res = false)) : HdrOK w v (hdrOf st v) res := by
  rw [hhd]
  refine hdrOK_of (b8 := 0) (b9 := 0) (b10 := b10) (by omega) htag (by decide) (by decide) hb
    (by simp) (by simp) hres rfl

theorem limbs_le_one {v : Nat} (hv : v < 2 ^ 64) : limbs v ≤ 1 := by
  unfold limbs
  split
  · omega
  · have := (Nat.log2_lt (by assumption)).mpr hv
    omega

theorem freshW_natLit {v : Nat} (hv : v < 2 ^ 64) : freshW (.e (.natLit v)) = [2] := by
  simp [freshW, genFixed, hv, Node.words]

/-- The frame of a literal maker, reassociated for `st_gen_fix`'s call. -/
theorem sat_lit {m : DataMem} {A P L R : SepProp} (h : m ⊨ A ∗ ((P ∗ L) ∗ R)) : m ⊨ A ∗ (P ∗ (L ∗ R)) := by
  rwa [sepConj_assoc P L R] at h

/-! ## `st_mk_strlit` -/

/-! ## The five makers on the pinned text, given `st_gen_fix`'s contract -/

end ConLecheX86.Prove.Store.GenMk
