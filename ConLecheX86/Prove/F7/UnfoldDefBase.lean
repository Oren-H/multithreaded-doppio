import ConLecheX86.Prove.F7.UnfoldDefM
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Env.Base
import X86WP.Loop.Tactic
import ConLecheX86Text.G7c1

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvRep CRecAt CRecOK KindAt kindOf ckOf u32At ListAt
  listWords)

namespace ConLecheX86.Prove.F7.UnfoldDef

/-! ## Small facts: the state, the frame, the buffer -/

theorem wpS_rax_rdx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

theorem sub_toNat (r : BitVec 64) (n : Nat) (h : n ≤ r.toNat) : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- One 8-byte cell taken off the top of the stack area. -/
theorem step8 {lo r : BitVec 64} {k : Nat} (h : lo.toNat + k + 8 ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 (k + 8)) 8 ∗
        memRegion lo ((r - BitVec.ofNat 64 (k + 8)).toNat - lo.toNat) := by
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := sub_toNat r k (by omega)
  have e2 : (r - BitVec.ofNat 64 (k + 8)).toNat = r.toNat - (k + 8) := sub_toNat r (k + 8) (by omega)
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (k + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [memRegion_split_below (lo := lo) (r := r - BitVec.ofNat 64 k) (n := 8) (by rw [e1]; omega), e3, e1, e2,
    show r.toNat - k - 8 = r.toNat - (k + 8) from by omega]

/-- **The frame of `unfold_def`**: the four pushed registers, the 8 bytes of padding, and the rest of the
stack area. -/
theorem frame_split40 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have e0 : memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 0).toNat - lo.toNat) := by
    rw [show r - BitVec.ofNat 64 0 = r by apply BitVec.eq_of_toNat_eq; simp]
  rw [e0, step8 (k := 0) (by omega), step8 (k := 8) (by omega), step8 (k := 16) (by omega),
    step8 (k := 24) (by omega), step8 (k := 32) (by omega)]

/-- A callee's give-up: the caller's frame is dropped into `anyHeap`, `R` stays. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

/-! ## The buffer: a region of `4k` bytes as `k` u32 cells and back -/

/-! ## The spine's count -/

/-- The count of a spine is read in every extension of the store. -/
theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') (h : Nat) :
    ∀ {n j : Nat}, Red.numArgsS st h n = some j → Red.numArgsS st' h n = some j := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n j hh
    rw [Red.numArgsS] at hh ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hh; cases hh
    | some v =>
      rw [hv] at hh
      rw [hx.viewE? hv]
      cases v with
      | app f a =>
        simp only at hh ⊢
        split at hh
        · rename_i hf
          simp only [hf, ite_true]
          exact ih f hf hh
        · cases hh
      | _ => exact hh

/-! ## The nodes the text reads -/

/-! ## The CREC `env_find` found, in one word list -/

section Crec

variable [XHost]

/-- The eight state words of the environment's cells. -/
def EnvW (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

omit [XHost] in
/-- The kind byte of the CREC at word `o` (`cmpb $k, 0(%rax)` with `rax = base + ob * 8`). -/
theorem kind8 {ws : List (BitVec 64)} {ob : BitVec 64} {o lim : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c) :
    BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = BitVec.ofNat 8 (ckOf c) := by
  have e : (ob * 8#64).toNat / 8 = o := by
    rw [BitVec.toNat_mul, hob, BitVec.toNat_ofNat]; omega
  rw [e]
  have hk : (ws.getD o 0#64).toNat / 2 ^ 0 % 2 ^ 8 = ckOf c := hcr.kind
  have hlt : ckOf c < 256 := by cases c <;> simp [ckOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ck_eq {ws : List (BitVec 64)} {ob : BitVec 64} {o lim k : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c)
    (h : BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) = BitVec.ofNat 8 k) (hk : k < 256) :
    ckOf c = k := by
  rw [kind8 hob hb hcr] at h
  have h' := congrArg BitVec.toNat h
  have hlt : ckOf c < 256 := by cases c <;> simp [ckOf]
  simp only [BitVec.toNat_ofNat] at h'
  omega

theorem ck_ne {ws : List (BitVec 64)} {ob : BitVec 64} {o lim k : Nat} {c : CInfoH} (hob : ob.toNat = o)
    (hb : 8 * o < 2 ^ 64) (hcr : CRecOK ws lim o c)
    (h : (BitVec.setWidth 8 (ws.getD ((ob * 8#64).toNat / 8) 0#64) == BitVec.ofNat 8 k) = false)
    (hk : k < 256) : ckOf c ≠ k := by
  rw [kind8 hob hb hcr] at h
  intro he
  rw [he] at h
  simp at h

end Crec

/-- The high half of a word, zero-extended, as the field it reads. -/
theorem hi32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Store.fld]
  omega

/-- The reservation of a callee below the 40-byte frame. -/
theorem need_sub40 {lo r : BitVec 64} {nu d : Nat} (h : lo.toNat + nu ≤ r.toNat) (hnu : 40 + d + 8 ≤ nu)
    (h40 : 40 ≤ r.toNat) : lo.toNat + d + 8 ≤ (r - 40#64).toNat := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The low half of a word, zero-extended, as the field it reads. -/
theorem lo32_fld (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = Store.fld w 0 32 := by
  simp only [BitVec.toNat_setWidth, Store.fld]
  omega

/-- Two u64 words that stand for two counts are equal exactly when the counts are
(small-context arithmetic: the region's own context defeats `omega`). -/
theorem len_ne {w v : BitVec 64} {a b : Nat} (hw : w = BitVec.ofNat 64 a) (hv : v.toNat = b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (w == v) = false) : a ≠ b := by
  intro e
  have hwv : w = v := by
    apply BitVec.eq_of_toNat_eq
    rw [hw, hv, BitVec.toNat_ofNat, e]
    omega
  rw [hwv] at h
  simp at h

theorem len_eq {w v : BitVec 64} {a b : Nat} (hw : w = BitVec.ofNat 64 a) (hv : v.toNat = b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (w == v) = true) : a = b := by
  have h1 := congrArg BitVec.toNat (eq_of_beq h)
  rw [hw, hv, BitVec.toNat_ofNat] at h1
  omega

theorem lps_lt {p n lim L b : Nat} (h1 : p + listWords n ≤ lim) (h2 : lim ≤ L)
    (h3 : b + 8 * L ≤ 2 ^ 64) : n < 2 ^ 64 := by
  simp only [listWords] at h1; omega

theorem lt64_of_lt33 {n : Nat} (h : n < 2 ^ 33) : n < 2 ^ 64 := by omega

/-- A counted list at word `p` below `lim ≤ L` starts inside `L`. -/
theorem lt_of_listAt {p n lim L : Nat} (h1 : p + listWords n ≤ lim) (h2 : lim ≤ L) : p < L := by
  have h3 : 1 ≤ listWords n := by simp only [listWords]; omega
  omega

theorem fld_lt32 (w : BitVec 64) (lo : Nat) : Store.fld w lo 32 < 2 ^ 32 :=
  Nat.mod_lt _ (by omega)

theorem zext32 {v : BitVec 64} {n : Nat} (hv : v.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = n := by
  simp only [BitVec.toNat_setWidth]; omega

/-- The word index of a load at byte 12 of a scaled index: word `c + 1`, byte 4. -/
theorem idx12 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : 8 * c + 12 < 2 ^ 64) :
    (r * 8#64 + 12#64).toNat / 8 = c + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sub40_8 (r : BitVec 64) (h : 48 ≤ r.toNat) : r - 40#64 - 8#64 = r - BitVec.ofNat 64 48 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

theorem sub40_al (r : BitVec 64) (h : 40 ≤ r.toNat) (hal : r.toNat % 16 = 8) :
    (r - 40#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

theorem sub40_nat (r : BitVec 64) (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := r.isLt; omega

/-! ## The cut table -/

variable [XHost] (W : KView)

end ConLecheX86.Prove.F7.UnfoldDef
