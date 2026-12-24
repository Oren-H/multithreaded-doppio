import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.MovedArm
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafStep
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.FlushCone.Cap16.BignatModel
import ConLecheX86.Prove.Nat.View
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.LendContract
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Roots.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoBignat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoLeafArms
open ConLecheX86.F2.Flush.Promote
open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.F2.Prove.Cap16.GoLeafArms

/-! ## Part 1a. The model: a natural literal re-interned is a promotion -/

/-! ## Part 1b. The arena: where a big literal keeps its limbs -/

/-- A node of tag 9 is a natural literal. -/
theorem natLit_of_tag {v : Node} (h : tagOf v = 9) : ∃ n, v = .e (.natLit n) := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf]

/-- `w &&& 2048 ≠ 0` is header bit 11. -/
theorem bit11_of_and {w : BitVec 64} (h : w.toNat &&& 2048 ≠ 0) : ConLecheX86.Prove.Store.fld w 11 1 = 1 := by
  rw [show (2048 : Nat) = 2 ^ 11 by rfl, ConLecheX86.Prove.Nat.View.and_two_pow] at h
  have hb : w.toNat.testBit 11 = true := by
    cases hc : w.toNat.testBit 11 with
    | true => rfl
    | false => simp [hc] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_one]
  exact hb

/-- The value of the limb list the chunk key holds. -/
theorem limbVal_limbs (v : Nat) : limbVal (limbList (limbs v) v) = v := by
  have e : ∀ ws : List (BitVec 64), limbVal ws = ConLecheX86.natOfWords ws := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
        show w.toNat + 2 ^ 64 * limbVal ws = w.toNat + 2 ^ 64 * ConLecheX86.natOfWords ws
        rw [ih]
  rw [e]; exact ConLecheX86.Prove.Nat.View.natOfWords_limbs v

/-- **The units of a big literal in the arena**: word 1 (units `h + 2`, `h + 3`) is `h + 6`, the
chunk word at unit `h + 8` is the limb count, the `limbs n` words from unit `h + 10` are the limbs, and they lie
inside the arena. -/
theorem big_words {st : Store} {us : List (BitVec 32)} {h n : Nat} (hwf : st.WF2)
    (hlen : us.length = st.cap)
    (hpay : PayloadOK2 st us) (hn : st.node? h = some (.e (.natLit n))) (hbig : 2 ^ 64 ≤ n) :
    u64At us (h + 2) = BitVec.ofNat 64 (h + 6) ∧
    u64At us (h + 8) = BitVec.ofNat 64 (limbs n) ∧
    h + 10 + 2 * limbs n ≤ us.length ∧ us.length ≤ 2 ^ 32 ∧
    (∀ j, j < limbs n → u64At us (h + 10 + 2 * j) = (limbList (limbs n) n).getD j 0#64) := by
  obtain ⟨hl1, -⟩ := hpay.bigLink2 _ _ hn hbig
  have hkey : ChunkKeyAt2 us h (.e (.natLit n)) :=
    hpay.key2 _ _ hn (by simp only [genVar, decide_eq_true_eq]; exact hbig)
  have htop := hwf.toWF.top_le
  have hcap := hwf.toWF.cap_le
  have hwb : (Node.e (.natLit n)).units = 10 + 2 * limbs n := by
    show (if (Node.e (.natLit n)).small then 3 else 2 * (if n < 2 ^ 64 then 3 else 5 + limbs n)) = _
    simp only [Node.small, Bool.false_eq_true, ↓reduceIte, show ¬ n < 2 ^ 64 by lia]
    lia
  have hspan : h + (10 + 2 * limbs n) ≤ st.top := by
    have h2 := (ConLecheX86.F2.Prove.Cap16.GoLeafArms.span_of_node2 hwf hn).2
    rw [hwb] at h2
    exact h2
  have hlenT : us.length = st.cap := hlen
  refine ⟨hl1, ?_, by lia, by lia, ?_⟩
  · have h0 := hkey 0 (by simp only [genKeyWords, List.length_cons]; lia)
    have e : h + 2 * (genOff (.e (.natLit n)) + 1 + 0) = h + 8 := by simp only [genOff]
    rw [e] at h0
    simpa only [genKeyWords, List.getD_cons_zero] using h0
  · intro j hj
    have h1 := hkey (j + 1)
      (by simp only [genKeyWords, List.length_cons, ConLecheX86.Prove.Nat.View.limbList_length]; lia)
    have e : h + 2 * (genOff (.e (.natLit n)) + 1 + (j + 1)) = h + 10 + 2 * j := by simp only [genOff]; lia
    rw [e] at h1
    simpa only [genKeyWords, List.getD_cons_succ] using h1

theorem big_words_cur {src st : Store} {us old cur : List (BitVec 32)} {lim sb h n : Nat} (hs : ScratchOK src us old) (hma : Moved.Marks src st lim sb old cur)
    (hl : us.length = lim) (hh : lim ≤ h) (hn : src.node? h = some (.e (.natLit n))) (hw : Moved.Whole lim old cur h (.e (.natLit n))) (hbig : 2 ^ 64 ≤ n) :
    u64At (us ++ cur) (h + 2) = BitVec.ofNat 64 (h + 6) ∧
    u64At (us ++ cur) (h + 8) = BitVec.ofNat 64 (limbs n) ∧
    h + 10 + 2 * limbs n ≤ (us ++ cur).length ∧ (us ++ cur).length ≤ 2 ^ 32 ∧
    (∀ j, j < limbs n → u64At (us ++ cur) (h + 10 + 2 * j) = (limbList (limbs n) n).getD j 0#64) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := big_words hs.1 hs.2.1.len hs.2.2 hn hbig
  have hlen : (us ++ cur).length = (us ++ old).length := (Moved.joined_len hs hma).trans hs.2.1.len.symm
  have hwb : (Node.e (.natLit n)).units = 10 + 2 * limbs n := by
    show (if (Node.e (.natLit n)).small then 3 else 2 * (if n < 2 ^ 64 then 3 else 5 + limbs n)) = _
    simp only [Node.small, Bool.false_eq_true, ↓reduceIte, show ¬ n < 2 ^ 64 by lia]
    lia
  refine ⟨?_, ?_, by rw [hlen]; exact h3, by rw [hlen]; exact h4, fun j hj => ?_⟩
  · rw [hw.u64 hl hh (by lia) (by rw [hwb]; lia)]; exact h1
  · rw [hw.u64 hl hh (by lia) (by rw [hwb]; lia)]; exact h2
  · rw [hw.u64 hl hh (by lia) (by rw [hwb]; lia)]; exact h5 j hj

/-! ## Part 1c. The literal-resolution word carries through an intern -/

theorem litResOK_of_mkNatLit {st st' : Store} {n : Nat} {h : Handle} {lr : BitVec 64}
    (hi : st.mkNatLitC2 n = some (h, st')) (hl : LitResOK st lr) : LitResOK st' lr :=
  ConLecheX86.F2.Prove.Cap16.GoLeafArms.litRes_internC2 (v := .e (.natLit n)) hi hl

variable [XHost]

/-- The literal at the call's handle (`0` when the node is not a natural literal; the cut says it is). -/
def nOf {V : Tables2} (x : GoArgs V) (t : MachineData) : Nat :=
  match x.src.node? t.regs.rdi.toBitVec.toNat with
  | some (.e (.natLit n)) => n
  | _ => 0

/-- The limb count. -/
def kOf {V : Tables2} (x : GoArgs V) (t : MachineData) : Nat := limbs (nOf x t)

/-- The limbs. -/
def lsOf {V : Tables2} (x : GoArgs V) (t : MachineData) : List (BitVec 64) := limbList (kOf x t) (nOf x t)

def frameSz (k : Nat) : Nat := (8 * k + 15) / 16 * 16

/-- The frame's base: `rsp` after `pushq %rbx` and `subq %r9, %rsp`. -/
def frameAt (t : MachineData) (k : Nat) : BitVec 64 :=
  t.regs.rsp.toBitVec - BitVec.ofNat 64 (8 + frameSz k)

/-- The registers at `copyW j`. -/
def preW (V : Tables2) (n : Nat) (x : GoArgs V) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  x.src.node? t.regs.rdi.toBitVec.toNat = some (.e (.natLit (nOf x t))) ∧
  Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat (.e (.natLit (nOf x t))) ∧ 2 ^ 64 ≤ nOf x t ∧ j ≤ kOf x t ∧
  s.regs.rsp.toBitVec = frameAt t (kOf x t) ∧ s.regs.rbx.toBitVec = t.regs.rdi.toBitVec ∧
  s.regs.rdx.toBitVec = BitVec.ofNat 64 (kOf x t) ∧
  s.regs.r9.toBitVec = BitVec.ofNat 64 (frameSz (kOf x t)) ∧
  s.regs.rsi.toBitVec =
    t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - j))) ∧
  s.regs.rdi.toBitVec = frameAt t (kOf x t) + BitVec.ofNat 64 (8 * (kOf x t - j)) ∧
  s.regs.r10.toBitVec = BitVec.ofNat 64 j ∧
  s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V n).args x t ∧ (goBelow V n).acc x t ∧
  RdOK t.regs.rsp.toBitVec 8 ∧ x.lim.toNat + 8 + frameSz (kOf x t) ≤ t.regs.rsp.toBitVec.toNat

/-- The memory at `copyW j`, for the frame's words `bw`. -/
def memWP (V : Tables2) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (bw : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi (frameAt t (kOf x t)) ∗
      (frameAt t (kOf x t) ↦₆₄* bw)) ∗ R)

/-- The memory at `copyW j`: some frame words whose first `k - j` are the first `k - j` limbs. -/
def memW (V : Tables2) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (_s : MachineData) (m : DataMem) : Prop :=
  ∃ bw : List (BitVec 64), bw.length = frameSz (kOf x t) / 8 ∧
    bw.take (kOf x t - j) = (lsOf x t).take (kOf x t - j) ∧ SepProp.Satisfies (memWP V x R ra t bw) m

/-- Opening the frame words of `memW`. -/
theorem open_memW {V : Tables2} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {j : Nat} (hM : ∀ m, M m → memW V x R ra t j s m)
    (h : ∀ bw : List (BitVec 64), bw.length = frameSz (kOf x t) / 8 →
      bw.take (kOf x t - j) = (lsOf x t).take (kOf x t - j) →
      wpS p Q E s (SepProp.Satisfies (memWP V x R ra t bw))) :
    wpS p Q E s M :=
  fun m hm => let ⟨bw, h1, h2, h3⟩ := hM m hm; h bw h1 h2 m h3

/-- A 64-bit load at unit `j` of the unit list (units `j`, `j + 1`), at an address written as the rule computes it,
handed to the stepper as an assumption. -/
theorem rd_u64_then {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {us : List (BitVec 32)}
    (hP : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F)
    (j : Nat) (hj : j + 1 < us.length) {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (4 * j))
    (h : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (u64At us j) →
      wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := by
  apply h
  subst haddr
  exact MemRd.of_words32_pairU hP hj

omit [XHost] in
theorem take_set_succ {α : Type} {l : List α} {c : Nat} (hc : c < l.length) (v : α) :
    (l.set c v).take (c + 1) = l.take c ++ [v] := by
  rw [List.take_succ, List.take_set_of_le (Nat.le_refl c)]
  simp [List.getElem?_set_self, hc]

omit [XHost] in
theorem take_succ_getD {α : Type} {l : List α} {c : Nat} (hc : c < l.length) (d : α) :
    l.take (c + 1) = l.take c ++ [l.getD c d] := by
  rw [List.take_succ]
  simp [List.getElem?_eq_getElem hc, List.getD_eq_getElem?_getD]

omit [XHost] in
theorem frameSz_ge (k : Nat) : 8 * k ≤ frameSz k ∧ frameSz k ≤ 8 * k + 15 ∧ frameSz k % 16 = 0 := by
  unfold frameSz; lia

omit [XHost] in
theorem frameAt_toNat {t : MachineData} {k : Nat} (h : 8 + frameSz k ≤ t.regs.rsp.toBitVec.toNat) :
    (frameAt t k).toNat = t.regs.rsp.toBitVec.toNat - (8 + frameSz k) := by
  have := frameSz_ge k
  unfold frameAt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := t.regs.rsp.toBitVec.isLt
  rw [Nat.mod_eq_of_lt (a := 8 + frameSz k) (by lia)]
  lia

omit [XHost] in
theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k = (∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)) := by
  induction k generalizing a with
  | zero =>
    ext hp
    constructor
    · intro hh
      refine ⟨[], ?_⟩
      dsimp only
      rw [pure_sepConj]
      exact ⟨rfl, hh⟩
    · rintro ⟨ws, hws⟩
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      rw [List.length_eq_zero_iff] at hl
      subst hl
      exact hw
  | succ k ih =>
    rw [cells_succ]
    ext hp
    constructor
    · rintro ⟨v, h1, h2, hd, rfl, hv, hc⟩
      rw [ih] at hc
      obtain ⟨ws, hws⟩ := hc
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      refine ⟨v :: ws, ?_⟩
      dsimp only
      rw [pure_sepConj]
      exact ⟨by simp [hl], h1, h2, hd, rfl, hv, hw⟩
    · rintro ⟨ws, hws⟩
      dsimp only at hws
      rw [pure_sepConj] at hws
      obtain ⟨hl, hw⟩ := hws
      cases ws with
      | nil => simp at hl
      | cons v ws =>
        obtain ⟨h1, h2, hd, rfl, hv, hw2⟩ := hw
        refine ⟨v, h1, h2, hd, rfl, hv, ?_⟩
        rw [ih]
        refine ⟨ws, ?_⟩
        dsimp only
        rw [pure_sepConj]
        exact ⟨by simpa using hl, hw2⟩

omit [XHost] in
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) = (∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws)) := by
  rw [memRegion_cells a k h]
  exact cells_words a k

omit [XHost] in
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [pointsToWords64_eq_pointsToBytes, ← unpackL_length]
  exact pointsToBytes_memRegion a (unpackL ws)

omit [XHost] in
/-- The return cell of a call at the top of the area. -/
theorem area_split {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_below (n := 8) h, e]

omit [XHost] in
/-- **The frame carved at the top of the area**: `k` words at `f = r - 8 k`, the area below `f` left. -/
theorem carve_frame {lo r f : BitVec 64} {k : Nat} (hk : lo.toNat + 8 * k ≤ r.toNat)
    (hf : f = r - BitVec.ofNat 64 (8 * k)) :
    memRegion lo (r.toNat - lo.toNat) =
      (∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (f ↦₆₄* ws)) ∗ memRegion lo (f.toNat - lo.toNat) := by
  have hr := r.isLt
  have ef : f.toNat = r.toNat - 8 * k := by
    rw [hf, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [memRegion_split_below hk, ← hf, region_words f k (by lia), ef]

omit [XHost] in
/-- **The frame given back**: the area below the return cell, the return cell, the limbs' words and the pad
are the area up to the frame's top again. -/
theorem frame_join {lo r : BitVec 64} {a b : Nat} (h8 : lo.toNat + 8 ≤ r.toNat) (hr : r.toNat + a + b ≤ 2 ^ 64) :
    memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 ∗ memRegion r a ∗
      memRegion (r + BitVec.ofNat 64 a) b = memRegion lo (r.toNat + a + b - lo.toNat) := by
  have hrl := r.isLt
  rw [← memRegion_split r a b (by lia)]
  have e1 : lo + BitVec.ofNat 64 (r.toNat - lo.toNat) = r := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hs := memRegion_split lo (r.toNat - lo.toNat) (a + b) (by lia)
  rw [e1] at hs
  rw [show r.toNat + a + b - lo.toNat = r.toNat - lo.toNat + (a + b) by lia, hs, area_split h8,
    ← sepConj_assoc, sepConj_comm (memRegion lo ((r - 8#64).toNat - lo.toNat)) (memRegion (r - 8#64) 8)]

omit [XHost] in
/-- The caller's frame out of a callee's frame at an end. -/
theorem drop_to {F R X : SepProp} {m : DataMem} (h : F ⊢ R ∗ X) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R := by
  have h1 : m ⊨ anyHeap ∗ (R ∗ X) := Satisfies.mono (sepConj_mono_right h) hm
  have h2 : m ⊨ anyHeap ∗ (X ∗ R) := by rw [sepConj_comm R X] at h1; exact h1
  rw [← sepConj_assoc] at h2
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h2

omit [XHost] in
/-- The frame `R` out of the whole memory at a give-up. -/
theorem bend_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

omit [XHost] in
/-- `sat_open3L` with one cell in front (the return cell of the call). -/
theorem sat_open3L1 {α β γ : Type} {A O F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ ((O ∗ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ ((O ∗ C a b c) ∗ F) := by
  rw [sepConj_assoc O] at hm
  obtain ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm
  refine ⟨a, b, c, hφ, ?_⟩
  rw [← sepConj_assoc O (C a b c) F] at hm'
  exact hm'

theorem wpS_open3L1 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A O F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ ((O ∗ C a b c) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3L1 hm; h a b c hφ m hm'

theorem wpS_weaken {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (hP : P ⊢ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => h m (Satisfies.mono hP hm)

omit [XHost] in
/-- An existential with a pure part, opened at the top of a memory. -/
theorem sat_open1 {α : Type} {φ : α → Prop} {P : α → SepProp} {m : DataMem}
    (hm : m ⊨ ∃∗ a, ⌜φ a⌝ ∗ P a) : ∃ a, φ a ∧ m ⊨ P a := by
  obtain ⟨h, hh, hk⟩ := hm
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

omit [XHost] in
/-- **The arm's memory at its head, with the frame cut out** as some `frameSz k / 8` words at the frame's base
(the words' contents are whatever the stack held). -/
theorem enter_frame {V : Tables2} {x : GoArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    (hfit : x.lo.toNat + 8 + frameSz (kOf x t) ≤ t.regs.rsp.toBitVec.toNat) :
    BodyMem x R ra t x.img x.vi ⊢
      ∃∗ bw : List (BitVec 64), ⌜bw.length = frameSz (kOf x t) / 8⌝ ∗ memWP V x R ra t bw := by
  have hfs := frameSz_ge (kOf x t)
  have hr := t.regs.rsp.toBitVec.isLt
  have e8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hc := carve_frame (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (f := frameAt t (kOf x t))
    (k := frameSz (kOf x t) / 8) (by lia) (by
      unfold frameAt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia)
  simp only [BodyMem, memWP, ConLecheX86.F2.Prove.Cap16.GoArgs.cells]
  rw [hc]
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun bw => ?_
  refine entails_trans ?_ (sepExists_intro bw)
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine pure_elim fun hl => ?_
  refine entails_trans ?_ (pure_intro hl)
  xent

omit [XHost] in
/-- The mask `-16` clears the low four bits. -/
theorem and_m16 (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

omit [XHost] in
theorem frame_bv {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 64 k <<< 3 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (frameSz k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_m16]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  unfold frameSz
  lia

/-! ## Part 2d. `st_mk_bignat` with the frame's limbs lent read-only -/

/-- What the caller passes to `st_mk_bignat` besides the lent limbs. -/
def mkQ (V : Tables2) (lr : BitVec 64) (y : MkArgs2 V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗
    LitCell t.regs.r14.toBitVec lr

/-- What the caller keeps of `st_mk_bignat`'s post: the post without the lent limbs. -/
def mkQ' (V : Tables2) (lr : BitVec 64) (ls : List (BitVec 64)) (y : MkArgs2 V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜y.st.mkNatLitC2 (limbVal ls) = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧
      V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
      (∀ w ∈ [2], Fresh02 y.img img' s.regs.rax.toBitVec.toNat w) ∧
      (Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LitCell t.regs.r14.toBitVec lr)

theorem done4CK {V : Tables2} {x : GoArgs V} {st1 st2 : Store} {img1 img2 : StoreImg2} {v' : Node} {h' : Handle}
    (hi : st1.internC2 v' = some (h', st2)) (hwf1 : st1.WF) (hok1 : StoreImgOK2 st1 img1)
    (hgr : Grow2 img1 img2)
    (hfresh : ((∃ e, v' = .e e ∧ (Node.e e).small = false) ∨ (∃ l, v' = .l l) ∨ (∃ v, v' = .n v)) →
      Fresh02 img1 img2 h' 2)
    (hsok1 : ScratchOK x.src img1.us x.old) (hsag1 : SrcAgree x.src st1 x.sb) (hlim1 : img1.limit ≤ x.sb)
    (hdecl1 : st1.decl = x.st.decl) (hnw1 : GoLeafArms.NwZero x.st st1 img1)
    (hcz1 : CacheZero2 st1 img1.us x.st.top)
    (hfr3 : (∃ n us, v' = .e (.const n us)) → Fresh02 img1 img2 h' 3)
    (hpz1 : ConLecheX86.Model.Store.PadsOK2 st1 img1.us)
    (hpk : ConLecheX86.Model.Store.PadsOK2 st1 img1.us → ConLecheX86.Model.Store.PadsOK2 st2 img2.us)
    {sus1 : List (BitVec 32)} {h0 : Nat} (hma1 : Moved.Marks x.src st1 x.img.limit x.sb x.old sus1) (hke1 : Moved.KeepFrom x.img.limit h0 x.sus sus1) :
    ScratchOK x.src img2.us x.old ∧ SrcAgree x.src st2 x.sb ∧ st2.decl = x.st.decl ∧
      GoLeafArms.NwZero x.st st2 img2 ∧
      CacheZero2 st2 img2.us x.st.top ∧ ConLecheX86.Model.Store.PadsOK2 st2 img2.us ∧
      Moved.Marks x.src st2 x.img.limit x.sb x.old sus1 ∧ Moved.KeepFrom x.img.limit (h0 + 2) x.sus sus1 := by
  have hX : ConLecheX86.Model.Store.Ext st1 st2 := by
    rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
    · exact ConLecheX86.Model.Store.Ext.refl _
    · exact ConLecheX86.Model.Store.hitSt_ext st1 v'
    · exact ConLecheX86.Link.addNode2_ext hwf1 v'
  exact ⟨ConLecheX86.F2.Prove.Cap16.Scratch.scratch_carry hsok1 hok1 hsag1 hlim1 hgr,
    ConLecheX86.Prove.Cap16.Scratch.srcAgree_ext hsag1 hX,
    (ConLecheX86.F2.Prove.Cap16.GoLeafArms.decl_internC2 hi).trans hdecl1,
    nwZero_internC2 hi hwf1 hok1 hgr (fun v hv => hfresh (Or.inr (Or.inr ⟨v, hv⟩))) hnw1,
    cz_internC2 hi hwf1 hok1 hgr hfresh hfr3 hcz1, hpk hpz1, hma1.internC2 hwf1 hi, hke1.mono (Nat.le_add_right _ _)⟩

omit [XHost] in
theorem w32_noro (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem w32_noroH (a : BitVec 64) (vs : List (BitVec 32)) : SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem post_drop_ro {φ : Prop} {A B C D : SepProp} : ⌜φ⌝ ∗ (A ∗ B ∗ (C ∗ D)) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ C)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  have e : (A ∗ B ∗ C) ∗ D = A ∗ B ∗ (C ∗ D) := by rw [sepConj_assoc, sepConj_assoc]
  rw [← e]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-- **`st_mk_bignat` over the limbs lent read-only from an owned word list** (`X86WP.Heap.meets_lend`): the
caller has the words back, unchanged, at the return. -/
theorem bignat_lend {V : Tables2} {lr : BitVec 64} {ls : List (BitVec 64)} {e : Int64}
    (h : (ConLecheX86.F2.Prove.Store.mkBigNatVC V lr ls).Meets 0 e) :
    (lendC (ConLecheX86.F2.Prove.Store.mkBigNatVC V lr ls) (fun _ t => t.regs.rdi.toBitVec ↦₆₄* ls) (mkQ V lr) (mkQ' V lr ls)).Meets 0 e :=
  meets_lend h _ (fun _ t => t.regs.rdi.toBitVec ↦₆₄ᵣ* ls) _ _
    (fun _ _ => Lends.pointsToWords64 _ _)
    (fun _ _ => by
      simp only [ConLecheX86.F2.Prove.Store.mkBigNatVC, mkVC2, mkQ]
      rw [sepConj_comm, sepConj_assoc, sepConj_assoc]
      exact entails_refl _)
    (fun _ _ _ => by
      simp only [ConLecheX86.F2.Prove.Store.mkBigNatVC, mkVC2, mkQ']
      exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => post_drop_ro)
    (fun _ _ _ => by
      simp only [mkQ']
      refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
        SepProp.NoRO.sepConj (SepProp.NoRO.pure _) ?_
      simp only [StoreCells2, HotCells, LitCell]
      repeat (first
        | exact SepProp.NoRO.pointsTo64 _ _
        | exact SepProp.NoRO.pointsTo32 _ _
        | exact SepProp.NoRO.pointsToWords64 _ _
        | exact w32_noro _ _
        | exact w32_noroH _ _
        | exact V.noro _ _
        | exact SepProp.NoRO.memRegion _ _
        | exact SepProp.NoRO.emp
        | apply SepProp.NoRO.sepConj))

set_option maxHeartbeats 4000000 in
theorem r_copy {k0 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.GoTable.code k0) (V : Tables2)
    (hmk : Makers V) (n nw : Nat) (L : ConLecheX86.F2.Prove.Cap16.GoTable.LoopCuts V)
    (hLW : ∀ x R ra t j s, L.preW x R ra t j s = preW V n x t j s)
    (hLM : ∀ x R ra t j s m, L.memW x R ra t j s m = memW V x R ra t j s m)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (post : MachineState → Prop) (j : Nat) :
    (ConLecheX86.F2.Prove.Cap16.GoTable.cuts V n nw L x R ra t).Region post (.copyW (j + 1)) := by
  xenter hk
  rw [hLW] at hpre
  have hpre0 := hpre
  obtain ⟨hnode, hwh, hbig, hjk, hsp, hbx, hdx, hr9, hsi, hdi, hr10, hbp, h12, h13, h14, h15, hdf, hkept, hal,
    hargs, hacc, hrR, hroom⟩ := hpre
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlit, hsok, hsag, hlimsb, hdi32, hsbh, htop, hsome, hfit, hpads, hma0⟩, -⟩ := hargs
  obtain ⟨hsa, hva, hSA, hsca⟩ := hacc
  obtain ⟨hl1, hk4, hspan, hws32, hlimbs⟩ :=
    big_words_cur hsok hma0 (len_limit hok) (Nat.le_trans hlimsb hsbh) hnode hwh hbig
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hB : RdOK t.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := joinAcc hok hsa hsca
  have hK : kOf x t = limbs (nOf x t) := rfl
  have hL : lsOf x t = limbList (kOf x t) (nOf x t) := rfl
  have hLlen : (lsOf x t).length = kOf x t := by
    rw [hL]; exact ConLecheX86.Prove.Nat.View.limbList_length _ _
  have hfs := frameSz_ge (kOf x t)
  have hfa := frameAt_toNat (t := t) (k := kOf x t) (by lia)
  have hrsp64 := t.regs.rsp.toBitVec.isLt
  have hSA' := hSA
  obtain ⟨hlo, hrw, hwrA⟩ := hSA'
  obtain ⟨hslack, -⟩ := hfit
  refine open_memW (fun m hm => by rw [hLM] at hm; exact hm) fun bw hbl htk => ?_
  have hc : kOf x t - (j + 1) < kOf x t := by lia
  have hsiE : s.regs.rsi.toBitVec = s.regs.r15.toBitVec +
      BitVec.ofNat 64 (4 * (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - (j + 1)))) := by
    rw [hsi, h15]
  have hrdA : RdOK s.regs.rsi.toBitVec 8 := by
    refine RdOK.within hB ?_
    rw [hsi, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    lia
  have hdiN : s.regs.rdi.toBitVec.toNat = (frameAt t (kOf x t)).toNat + 8 * (kOf x t - (j + 1)) := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hwrB : WrOK s.regs.rdi.toBitVec 8 := by
    refine hwrA.within ?_
    rw [BitVec.toNat_sub]
    lia
  have hfrN : (frameAt t (kOf x t)).toNat + 8 * bw.length ≤ 2 ^ 64 := by
    rw [hbl]; lia
  simp only [memWP]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [ConLecheX86.F2.Prove.Cap16.GoLeafArms.StoreRest, GoEntry.StoreRest]
  rw [← h14, ← h15]
  refine rd_u64_then (a := s.regs.r15.toBitVec) (us := x.img.us ++ x.sus) (by xent)
    (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - (j + 1))) (by lia) hsiE fun hrd => ?_
  have hidx : (s.regs.rdi.toBitVec - frameAt t (kOf x t)).toNat / 8 = kOf x t - (j + 1) := by
    rw [hdi, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    lia
  have hv : u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - (j + 1))) =
      (lsOf x t).getD (kOf x t - (j + 1)) 0#64 := hlimbs _ (by lia)
  have hsi' : s.regs.rsi.toBitVec + 8#64 =
      t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - j))) := by
    rw [hsi, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hdi' : s.regs.rdi.toBitVec + 8#64 = frameAt t (kOf x t) + BitVec.ofNat 64 (8 * (kOf x t - j)) := by
    rw [hdi, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  have hr10' : s.regs.r10.toBitVec - 1#64 = BitVec.ofNat 64 j := by
    rw [hr10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  xrunH hk
  all_goals first
    | (rename_i hz; exfalso; rw [hr10] at hz; have h0 := congrArg BitVec.toNat hz;
       simp only [BitVec.toNat_ofNat] at h0; lia)
    | skip
  xcut (GoCut.copyW j)
  · show L.preW x R ra t j _
    rw [hLW]
    exact ⟨hnode, hwh, hbig, by lia, hsp, hbx, hdx, hr9, hsi', hdi', hr10', hbp, h12, h13, h14, h15, hdf, hkept,
      hal, hargs0, hacc0, hrR, hroom⟩
  · show L.memW x R ra t j _ m
    rw [hLM]
    rw [hidx] at hm
    refine ⟨bw.set (kOf x t - (j + 1))
        (u64At (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - (j + 1)))),
      by rw [List.length_set]; exact hbl, ?_, ?_⟩
    · rw [show kOf x t - j = kOf x t - (j + 1) + 1 by lia,
        take_set_succ (l := bw) (c := kOf x t - (j + 1)) (by lia),
        take_succ_getD (l := lsOf x t) (c := kOf x t - (j + 1)) (by lia) 0#64, htk, hv]
    · simp only [memWP]
      rw [cells_join x _ _ _ _ _ hll]
      simp only [ConLecheX86.F2.Prove.Cap16.GoLeafArms.StoreRest, GoEntry.StoreRest]
      rw [← h14, ← h15]
      xsep hm
  · show j + 1 < j + 1 + 1
    lia

set_option maxHeartbeats 8000000 in
theorem r_copy0 {k0 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.GoTable.code k0) (V : Tables2) (hmk : Makers V) (n nw : Nat)
    (L : ConLecheX86.F2.Prove.Cap16.GoTable.LoopCuts V)
    (hLW : ∀ x R ra t j s, L.preW x R ra t j s = preW V n x t j s)
    (hLM : ∀ x R ra t j s m, L.memW x R ra t j s m = memW V x R ra t j s m)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.Cap16.GoTable.cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) (.copyW 0) := by
  xenter hk
  rw [hLW] at hpre
  obtain ⟨hnode, hwh, hbig, -, hsp, hbx, hdx, hr9, hsi, hdi, hr10, hbp, h12, h13, h14, h15, hdf, hkept, hal,
    hargs, hacc, hrR, hroom⟩ := hpre
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlit, hsok, hsag, hlimsb, hdi32, hsbh, htop, hsome, hfit, hpads, hma0⟩, hltn⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsca⟩ := id hacc
  obtain ⟨hl1, hk4, hspan, hws32, hlimbs⟩ :=
    big_words_cur hsok hma0 (len_limit hok) (Nat.le_trans hlimsb hsbh) hnode hwh hbig
  have hK : kOf x t = limbs (nOf x t) := rfl
  have hLlen : (lsOf x t).length = kOf x t := ConLecheX86.Prove.Nat.View.limbList_length _ _
  have hfs := frameSz_ge (kOf x t)
  have hfa := frameAt_toNat (t := t) (k := kOf x t) (by lia)
  have hrsp64 := t.regs.rsp.toBitVec.isLt
  obtain ⟨hlo, hrw, hwrA⟩ := id hSA
  obtain ⟨hslack, -⟩ := id hfit
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - (8 + frameSz (kOf x t)) := by
    rw [hsp, hfa]
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrspO : s.regs.rsp.toBitVec + s.regs.r9.toBitVec = t.regs.rsp.toBitVec - 8#64 := by
    rw [hsp, hr9]
    unfold frameAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine open_memW (fun m hm => by rw [hLM] at hm; exact hm) fun bw hbl htk => ?_
  rw [Nat.sub_zero] at htk
  rw [List.take_of_length_le (l := lsOf x t) (by lia)] at htk
  have hbw : bw = lsOf x t ++ bw.drop (kOf x t) := by rw [← htk, List.take_append_drop]
  have hpadl : (bw.drop (kOf x t)).length = frameSz (kOf x t) / 8 - kOf x t := by
    rw [List.length_drop, hbl]
  have ht8 : (t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat = s.regs.rsp.toBitVec.toNat +
      8 * (lsOf x t).length + 8 * (bw.drop (kOf x t)).length - x.lo.toNat := by
    rw [hpadl, hLlen, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hfr : s.regs.rsp.toBitVec.toNat + 8 * (lsOf x t).length + 8 * (bw.drop (kOf x t)).length ≤ 2 ^ 64 := by
    rw [hpadl, hLlen]; lia
  simp only [memWP, ConLecheX86.F2.Prove.Cap16.GoArgs.cells]
  rw [← hsp, area_split h8, hbw, WordList.words_append, ← h14, ← h15]
  xrunH hk
  all_goals first
    | (rename_i hc; exfalso; rw [hr10] at hc; simp at hc; done)
    | skip
  xcallHe (bignat_lend (hmk.bignat x.lr (lsOf x t))) with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => decide
  case hmem =>
    simp only [lendC, mkQ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    refine ⟨hok, hvok, hlit, ?_⟩
    show s.regs.rdx.toBitVec.toNat = (lsOf x t).length
    rw [hdx, hLlen, BitVec.toNat_ofNat]
    lia
  case hacc =>
    refine ⟨?_, ?_, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [h15, h14]; exact hsa
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [h14]; exact hva
    · show RdOK s.regs.rsp.toBitVec (8 * (lsOf x t).length)
      rw [hLlen]
      refine RdOK.within_wr hwrA ?_
      rw [BitVec.toNat_sub]
      lia
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 (16 + frameSz (kOf x t)) by
      rw [hsp]; unfold frameAt
      apply BitVec.eq_of_toNat_eq
      first
        | (simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
        | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact (hSA.below (n := 16 + frameSz (kOf x t)) (by lia)).guard
      (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hga, -, h14', h15', hdf', hk'⟩ := hends
    have hg : ConLecheX86.Prove.Exit.GiveUpAt t a' s' :=
      ⟨by rw [hga]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩
    exact Runs.done (Or.inl (Or.inr ⟨hg, drop_to (by xent) hm'⟩))
  case hret =>
    intro s' _
    simp only [lendC, mkQ', callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    refine wpS_open3L1 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, hfw, hpk1⟩ := hφ
    change x.st.mkNatLitC2 (limbVal (lsOf x t)) = some (s'.regs.rax.toBitVec.toNat, st1) at hmk1
    have hval : limbVal (lsOf x t) = nOf x t := limbVal_limbs _
    rw [hval] at hmk1
    change V.acc s.regs.r14.toBitVec vi1 at hva1
    rw [h14] at hva1
    have hP : Promoted x.src x.st st1 x.sb t.regs.rdi.toBitVec.toNat s'.regs.rax.toBitVec.toNat :=
      promoted_bigNat hwf hsok.1.toWF hnode hsbh hmk1
    have hlr1 : LitResOK st1 x.lr := litResOK_of_mkNatLit hmk1 hlit
    have hrax : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := promoted_lt32 hP
    refine wpS_weaken (P' := (memRegion s.regs.rsp.toBitVec (8 * (lsOf x t).length) ∗
        memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (8 * (lsOf x t).length))
          (8 * (bw.drop (kOf x t)).length)) ∗ ?G)
      (entails_trans ?ent (sepConj_mono_left (sepConj_mono (words_region s.regs.rsp.toBitVec (lsOf x t))
        (words_region (s.regs.rsp.toBitVec + BitVec.ofNat 64 (8 * (lsOf x t).length)) (bw.drop (kOf x t))))))
      ?cont
    case ent => xent
    case cont =>
      xrunH hk
      xcut GoCut.ret
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal, hargs, hacc, hrR, by lia⟩, ?_⟩
        all_goals first
          | exact hrspO | assumption | rfl | exact hkept
          | (xnormt; first | exact hrspO | assumption | rfl | exact hkept)
          | (rw [BitVec.add_comm]; exact hrspO)
          | (have := hspN; have := hr9; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | lia
          | skip
      · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (goDone_intro ⟨hP, hok1, hvok1, hva1, hgr1, hlr1,
            done4CK (v' := .e (.natLit (nOf x t))) hmk1 hwf.toWF hok hgr1
              (fun _ => hfw 2 (List.mem_singleton.mpr rfl))
              hsok hsag hlimsb rfl (nwZero_refl x.st x.img) (cacheZero_refl x.st x.img.us)
              (fun hk => by obtain ⟨_, _, hv⟩ := hk; cases hv) hpads hpk1 hma0 (Moved.KeepFrom.refl _ _ _)⟩)))) ?_
        simp only [ConLecheX86.F2.Prove.Cap16.GoArgs.cells]
        rw [ht8, ← frame_join h8 hfr, ← h14, ← h15]
        xsep hm
      all_goals first | decide | lia | (simp only [GoCut.meas]; lia)

set_option maxHeartbeats 8000000 in
theorem r_arm {k0 : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.GoTable.code k0) (V : Tables2) (hmk : Makers V) (n nw : Nat)
    (hnw : 2 ^ 32 ≤ nw) (L : ConLecheX86.F2.Prove.Cap16.GoTable.LoopCuts V)
    (hLW : ∀ x R ra t j s, L.preW x R ra t j s = preW V n x t j s)
    (hLM : ∀ x R ra t j s m, L.memW x R ra t j s m = memW V x R ra t j s m)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.Cap16.GoTable.cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) (.arm 12) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hlim⟩, hbx, harm⟩ := hpre
  have harm' : ∃ nd, x.src.node? t.regs.rdi.toBitVec.toNat = some nd ∧ tagOf nd = 9 ∧ Moved.Whole x.img.limit x.old x.sus t.regs.rdi.toBitVec.toNat nd ∧
      ((x.img.us ++ x.sus).getD t.regs.rdi.toBitVec.toNat 0).toNat &&& 2048 ≠ 0 := harm
  obtain ⟨nd, hnd, htag, hwh, hb11⟩ := harm'
  obtain ⟨N, rfl⟩ := natLit_of_tag htag
  obtain ⟨⟨hok, hvok, hwf, hsb32, hlit, hsok, hsag, hlimsb, hdi32, hsbh, htop, hsome, hfit, hpads, hma0⟩, hltn⟩ :=
    id hargs
  obtain ⟨hsa, hva, hSA, hsca⟩ := id hacc
  have hpay : PayloadOK2 x.src (x.img.us ++ x.old) := hsok.2.2
  have hhd : (x.img.us ++ x.sus).getD t.regs.rdi.toBitVec.toNat 0 = (x.img.us ++ x.old).getD t.regs.rdi.toBitVec.toNat 0 :=
    hwh.join (len_limit hok) (Nat.le_trans hlimsb hsbh) _ (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) (Moved.three_le_units _)))
  have hb11' : (hdrAt (x.img.us ++ x.old) t.regs.rdi.toBitVec.toNat).toNat &&& 2048 ≠ 0 := by
    have e : (hdrAt (x.img.us ++ x.old) t.regs.rdi.toBitVec.toNat).toNat =
        ((x.img.us ++ x.old).getD t.regs.rdi.toBitVec.toNat 0).toNat := by
      simp only [hdrAt, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := ((x.img.us ++ x.old).getD t.regs.rdi.toBitVec.toNat 0).isLt; lia)
    rw [e, ← hhd]; exact hb11
  have hbig : 2 ^ 64 ≤ N := by rw [← hpay.natBit2 _ _ hnd]; exact bit11_of_and hb11'
  have hN : nOf x t = N := by simp only [nOf, hnd]
  obtain ⟨hl1, hk4, hspan, hws32, hlimbs⟩ := big_words_cur hsok hma0 (len_limit hok) (Nat.le_trans hlimsb hsbh) hnd hwh hbig
  have hll : x.img.us.length = x.img.limit := len_limit hok
  have hK : kOf x t = limbs N := by rw [← hN]; rfl
  have hbx32 : s.regs.rbx.toBitVec.toNat < 2 ^ 32 := by rw [hbx]; exact hdi32
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hB : RdOK s.regs.r15.toBitVec (4 * (x.img.us ++ x.sus).length) := by
    rw [h15]; exact joinAcc hok hsa hsca
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hh32 : t.regs.rdi.toBitVec.toNat + 6 < 2 ^ 32 := by lia
  have hK32 : kOf x t < 2 ^ 32 := by lia
  have hw2 : s.regs.rbx.toBitVec.toNat + 2 < (x.img.us ++ x.sus).length := by rw [hbx]; lia
  have hrc32 : (x.img.us ++ x.sus).getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 =
      BitVec.ofNat 32 (t.regs.rdi.toBitVec.toNat + 6) := by
    apply BitVec.eq_of_toNat_eq
    have hlo := u64At_low (x.img.us ++ x.sus) (t.regs.rdi.toBitVec.toNat + 2)
    rw [hl1, BitVec.toNat_ofNat] at hlo
    rw [hbx, BitVec.toNat_ofNat]
    have e : ((x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0#32) =
        (x.img.us ++ x.sus).getD (t.regs.rdi.toBitVec.toNat + 2) 0 := rfl
    rw [e, ← hlo]
    lia
  have hsw : BitVec.setWidth 64 (BitVec.ofNat 32 (t.regs.rdi.toBitVec.toNat + 6)) =
      BitVec.ofNat 64 (t.regs.rdi.toBitVec.toNat + 6) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  have hh6 : (BitVec.ofNat 64 (t.regs.rdi.toBitVec.toNat + 6)).toNat = t.regs.rdi.toBitVec.toNat + 6 := by
    rw [BitVec.toNat_ofNat]; lia
  have hw8 : t.regs.rdi.toBitVec.toNat + 6 + 2 + 1 < (x.img.us ++ x.sus).length := by lia
  have hk8' : u64At (x.img.us ++ x.sus) ((BitVec.ofNat 64 (t.regs.rdi.toBitVec.toNat + 6)).toNat + 2) =
      BitVec.ofNat 64 (kOf x t) := by
    rw [hh6, hK, show t.regs.rdi.toBitVec.toNat + 6 + 2 = t.regs.rdi.toBitVec.toNat + 8 by lia]
    exact hk4
  simp only [BodyMem]
  rw [cells_join x _ _ _ _ _ hll]
  simp only [ConLecheX86.F2.Prove.Cap16.GoLeafArms.StoreRest, GoEntry.StoreRest]
  rw [← h14, ← h15]
  xrunH hk
  simp only [hrc32, hsw]
  xrunH hk
  simp only [hk8', frame_bv hK32, ConLecheX86.Prove.F7.LimitCell]
  xrunH hk
  all_goals first
    | (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩,
        bend_any hm (by xent)⟩)
    | skip
  rename_i hjb hja
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hjb hja
  have hslack := hfit.1
  have hcs : ConLecheX86.Prove.F7.cStackSlack = 331776 := rfl
  have hfs := frameSz_ge (kOf x t)
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hja
  have hfitN : x.lim.toNat + 8 + frameSz (kOf x t) ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hspA : s.regs.rsp.toBitVec - BitVec.ofNat 64 (frameSz (kOf x t)) = frameAt t (kOf x t) := by
    rw [hsp]; unfold frameAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have hdiA : s.regs.rsp.toBitVec - BitVec.ofNat 64 (frameSz (kOf x t)) =
      frameAt t (kOf x t) + BitVec.ofNat 64 (8 * (kOf x t - kOf x t)) := by
    rw [hspA, Nat.sub_self, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  have hsiA : s.regs.r15.toBitVec + BitVec.ofNat 64 (t.regs.rdi.toBitVec.toNat + 6) * 4#64 + 16#64 =
      t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (t.regs.rdi.toBitVec.toNat + 10 + 2 * (kOf x t - kOf x t))) := by
    rw [h15, Nat.sub_self, Nat.mul_zero, Nat.add_zero, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  xcut (GoCut.copyW (kOf x t))
  · show L.preW x R ra t (kOf x t) _
    rw [hLW]
    exact ⟨by rw [hN]; exact hnd, by rw [hN]; exact hwh, by rw [hN]; exact hbig, Nat.le_refl _, hspA, hbx, rfl, rfl, hsiA, hdiA, rfl,
      hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hfitN⟩
  · show L.memW x R ra t (kOf x t) _ m
    rw [hLM]
    have hm0 : m ⊨ BodyMem x R ra t x.img x.vi := by
      simp only [BodyMem]
      rw [cells_join x _ _ _ _ _ hll]
      simp only [ConLecheX86.F2.Prove.Cap16.GoLeafArms.StoreRest, GoEntry.StoreRest, ConLecheX86.Prove.F7.LimitCell]
      rw [← h14, ← h15]
      xsep hm
    obtain ⟨bw, hbl, hbw⟩ := sat_open1 (Satisfies.mono (enter_frame (by lia)) hm0)
    exact ⟨bw, hbl, by simp, hbw⟩
  · show kOf x t + 1 < nw + 2
    lia

end ConLecheX86.F2.Prove.Cap16.GoBignat
