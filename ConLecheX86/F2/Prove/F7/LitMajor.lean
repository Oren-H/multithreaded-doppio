import ConLecheX86.F2.Prove.F7.ArenaFree
import ConLecheX86.F2.Prove.F7.LitMajorModel
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.M3a.Iota
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)
open ConLeche (natZeroName natSuccName)
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## `st_mk_bignat` in the knot form -/

/-- `st_mk_bignat(rdi buf, rsi k)`: the `k` limbs at `buf` (the caller's, read only). -/
structure BNA where
  buf : BitVec 64
  ls : List (BitVec 64)

def BNA.regs (_ : RState) (x : BNA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.buf ∧ t.regs.rsi.toBitVec.toNat = x.ls.length

section BigNat
variable [XHost] (V : KView)

/-- `st_mk_bignat`'s signature: the buffer is the caller's, read only, handed over and back. -/
def bigNatSig (nd : Nat) : KSig BNA Handle where
  regs := BNA.regs
  res := resH
  xcells x := x.buf ↦₆₄* x.ls
  «xacc» x := RdOK x.buf (8 * x.ls.length)
  need := nd

def mkBigNatK (nd : Nat) : Contract (KArgs V BNA) :=
  rmC V (bigNatSig nd) (fun x _ _ => ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal x.ls)) fuelTop

end BigNat

end ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.LitMajor
open ConLecheX86.F2.Prove.F7.LitMajorModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## The model's runs -/

open ConLecheX86.Prove.F7.ProjLit (view_run)

theorem mkNatLitHMk_small {j : Nat} (hj : j < 2 ^ 64) :
    ConLecheX86.Model.M3c.mkNatLitHMkF2 j = mkNatLitHF2 j := by
  have hf : (fun st : ConLecheX86.Model.Store => st.internEC2 (.natLit j)) =
      (fun st : ConLecheX86.Model.Store => st.internE2 (.natLit j)) :=
    funext fun st => ConLecheX86.Model.Store.mkNatLitC2_small (st := st) hj
  unfold ConLecheX86.Model.M3c.mkNatLitHMkF2 mkNatLitHF2 ConLecheX86.Model.mkEMkF2 ConLecheX86.Model.mkEF2
  first | rw [hf] | simp only [hf]

/-- `mkNatLitHMk_small` on a run: `st_mk_natlit`'s answer (find first) at a 64-bit value is the pad-first run's. -/
theorem mkNatLitHMk_ok {j : Nat} (hj : j < 2 ^ 64) {σ σ' : RState} {l : Handle}
    (h : mkNatLitHF2 j σ = .ok (l, σ')) : ConLecheX86.Model.M3c.mkNatLitHMkF2 j σ = .ok (l, σ') := by
  rw [mkNatLitHMk_small hj]; exact h

/-! ## Facts of the store -/

theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact ConLecheX86.Prove.Store.tagXu ht hlt

/-! ## Limbs -/

theorem limbList_val : ∀ (k v : Nat), limbVal (limbList k v) = v % 2 ^ (64 * k)
  | 0, v => by simp [limbList, limbVal, Nat.mod_one]
  | k + 1, v => by
    simp only [limbList, limbVal, limbList_val k, BitVec.toNat_ofNat]
    rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add, Nat.mod_mul]

theorem limbList_length : ∀ (k v : Nat), (limbList k v).length = k
  | 0, _ => rfl
  | k + 1, v => by simp only [limbList, List.length_cons, limbList_length k]

theorem limbVal_append : ∀ (xs ys : List (BitVec 64)),
    limbVal (xs ++ ys) = limbVal xs + 2 ^ (64 * xs.length) * limbVal ys
  | [], ys => by simp [limbVal]
  | x :: xs, ys => by
    simp only [List.cons_append, limbVal, limbVal_append xs ys, List.length_cons]
    rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by omega, Nat.pow_add, Nat.mul_add, Nat.add_assoc,
      Nat.mul_assoc]

theorem limbVal_lt : ∀ (xs : List (BitVec 64)), limbVal xs < 2 ^ (64 * xs.length)
  | [] => by simp [limbVal]
  | x :: xs => by
    have h1 := limbVal_lt xs
    have h2 := x.isLt
    simp only [limbVal, List.length_cons]
    rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by omega, Nat.pow_add]
    have : 2 ^ 64 * limbVal xs + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    omega

/-- A big literal has at least two limbs, and its limbs hold it. -/
theorem limbs_big {v : Nat} (h : 2 ^ 64 ≤ v) : 2 ≤ limbs v ∧ v < 2 ^ (64 * limbs v) := by
  have hv : v ≠ 0 := by omega
  have hl : 64 ≤ v.log2 := (Nat.le_log2 hv).2 h
  unfold limbs
  simp only [hv, ↓reduceIte]
  refine ⟨by omega, ?_⟩
  have := (Nat.log2_lt hv).1 (show v.log2 < 64 * (v.log2 / 64 + 1) by omega)
  exact this

/-- The limb list of a big literal is its value. -/
theorem limbList_big {v : Nat} (h : 2 ^ 64 ≤ v) : limbVal (limbList (limbs v) v) = v := by
  rw [limbList_val, Nat.mod_eq_of_lt (limbs_big h).2]

/-! ## The borrow loop -/

/-- One step of the borrow chain: `y = x - b` (mod `2^64`), the borrow out `x < b`. -/
theorem borrow_step (x : BitVec 64) (b : Nat) (hb : b ≤ 1) :
    b + (x - BitVec.ofNat 64 b).toNat = x.toNat + (if x.toNat < b then 1 else 0) * 2 ^ 64 := by
  have hx := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> omega

theorem take_succ_getD {L : List (BitVec 64)} {i : Nat} (hi : i < L.length) :
    L.take (i + 1) = L.take i ++ [L.getD i 0#64] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- The loop invariant after one more word. -/
theorem inv_step {L done : List (BitVec 64)} {i b : Nat} (hi : i < L.length) (hd : done.length = i) (hb : b ≤ 1)
    (hinv : limbVal done + 1 = limbVal (L.take i) + b * 2 ^ (64 * i)) :
    limbVal (done ++ [L.getD i 0#64 - BitVec.ofNat 64 b]) + 1 =
      limbVal (L.take (i + 1)) + (if (L.getD i 0#64).toNat < b then 1 else 0) * 2 ^ (64 * (i + 1)) := by
  rw [take_succ_getD hi, limbVal_append, limbVal_append, hd, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hs := borrow_step (L.getD i 0#64) b hb
  simp only [limbVal, Nat.mul_zero, Nat.add_zero]
  rw [show 64 * (i + 1) = 64 * i + 64 by omega, Nat.pow_add]
  have e1 : limbVal done + 2 ^ (64 * i) * (L.getD i 0#64 - BitVec.ofNat 64 b).toNat + 1 =
      (limbVal done + 1) + 2 ^ (64 * i) * (L.getD i 0#64 - BitVec.ofNat 64 b).toNat := by omega
  rw [e1, hinv]
  have e2 : 2 ^ (64 * i) * (b + (L.getD i 0#64 - BitVec.ofNat 64 b).toNat) =
      2 ^ (64 * i) * ((L.getD i 0#64).toNat + (if (L.getD i 0#64).toNat < b then 1 else 0) * 2 ^ 64) := by
    rw [hs]
  rw [Nat.mul_add, Nat.mul_add] at e2
  have e3 : 2 ^ (64 * i) * ((if (L.getD i 0#64).toNat < b then 1 else 0) * 2 ^ 64) =
      (if (L.getD i 0#64).toNat < b then 1 else 0) * (2 ^ (64 * i) * 2 ^ 64) := by
    rw [Nat.mul_left_comm]
  rw [e3] at e2
  have e4 : b * 2 ^ (64 * i) = 2 ^ (64 * i) * b := Nat.mul_comm _ _
  omega

/-- A zero top word adds nothing. -/
theorem limbVal_dropTop {ws : List (BitVec 64)} {k : Nat} (hk : ws.length = k + 1) (h0 : ws.getD k 0#64 = 0#64) :
    limbVal (ws.take k) = limbVal ws := by
  have hlt : k < ws.length := by omega
  conv => rhs; rw [← List.take_append_drop k ws]
  rw [limbVal_append, List.drop_eq_getElem_cons hlt]
  have : ws[k] = 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at h0; exact h0
  rw [this, List.drop_eq_nil_of_le (by omega)]
  simp [limbVal]

/-- One word: its value. -/
theorem limbVal_take1 {ws : List (BitVec 64)} (h : 1 ≤ ws.length) : limbVal (ws.take 1) = (ws.getD 0 0#64).toNat := by
  cases ws with
  | nil => simp at h
  | cons w ws => simp [limbVal]

/-! ## The view's H slots of `Nat.zero` and `Nat.succ` -/

def NatSlotRuns (V : KView) : Prop :=
  ∀ fe st img hs, StoreImgOK2 st img → V.hOK fe st hs → hs.length = 4096 ∧
    (∀ σ : RState, σ.store = st → Red.const0F2 natZeroName σ = .ok ((hs.getD 70 0#32).toNat, σ) ∧
      Red.const0F2 natSuccName σ = .ok ((hs.getD 71 0#32).toNat, σ)) ∧
    LiveE st (hs.getD 70 0#32).toNat ∧ LiveE st (hs.getD 71 0#32).toNat

/-! ## The literal's words -/

theorem big_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (hp : PayloadOK2 st img.us)
    {h v : Nat} (hv : st.viewE? h = some (.natLit v)) (hbig : 2 ^ 64 ≤ v) :
    u64At img.us (h + 2) = BitVec.ofNat 64 (h + 6) ∧ u64At img.us (h + 8) = BitVec.ofNat 64 (limbs v) ∧
    (∀ j, j < limbs v → u64At img.us (h + 10 + 2 * j) = (limbList (limbs v) v).getD j 0#64) ∧
    h + 10 + 2 * limbs v ≤ img.us.length := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨h1, -⟩ := hp.bigLink2 h v hn hbig
  have hgv : genVar (.e (.natLit v)) = true := by simp only [genVar, decide_eq_true_eq]; omega
  have hk := hp.key2 h _ hn hgv
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := hk 0 (by simp [genKeyWords])
    simpa [genOff, genKeyWords] using this
  · intro j hj
    have := hk (j + 1) (by simp only [genKeyWords, List.length_cons, gen_limbList_length]; omega)
    simp only [genOff, genKeyWords] at this
    rw [show h + 2 * (3 + 1 + (j + 1)) = h + 10 + 2 * j by omega] at this
    rw [this]
    simp [List.getD_eq_getElem?_getD]
  · have hn' := hn
    simp only [Store.node?, Option.map_eq_some_iff] at hn'
    obtain ⟨ent, he, hnode⟩ := hn'
    have hs := hok.wf2.span h ent he
    have hs2 : h + ent.node.units ≤ st.top := hs.2
    have hsp := gen_chunk_span hgv
    rw [← hnode] at hsp
    rw [hnode, ConLecheX86.Prove.Store.units_big rfl] at hs2
    rw [hnode] at hsp
    simp only [genOff, genKeyWords, List.length_cons, gen_limbList_length] at hsp
    have := hok.wf2.top_le
    have := hok.wf2.cap_le
    rw [hok.arena.len]
    omega

/-- A big literal's node lies below the top. -/
theorem big_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h v : Nat} (hv : st.viewE? h = some (.natLit v)) (hbig : 2 ^ 64 ≤ v) :
    h + 10 + 2 * limbs v ≤ st.top := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hgv : genVar (.e (.natLit v)) = true := by simp only [genVar, decide_eq_true_eq]; omega
  have hn' := hn
  simp only [Store.node?, Option.map_eq_some_iff] at hn'
  obtain ⟨ent, he, hnode⟩ := hn'
  have hs := hok.wf2.span h ent he
  have hs2 : h + ent.node.units ≤ st.top := hs.2
  have hsp := gen_chunk_span hgv
  rw [← hnode] at hsp
  rw [hnode, ConLecheX86.Prove.Store.units_big rfl] at hs2
  rw [hnode] at hsp
  simp only [genOff, genKeyWords, List.length_cons, gen_limbList_length] at hsp
  omega

theorem small_word1 {st : Store} {us : List (BitVec 32)} (hp : PayloadOK2 st us) {h v : Nat}
    (hv : st.viewE? h = some (.natLit v)) (hs : v < 2 ^ 64) : u64At us (h + 2) = BitVec.ofNat 64 v :=
  (hp.fixW2 h _ (ConLecheX86.Link.node?_of_viewE hv) (by simp only [genFixed, decide_eq_true_eq]; exact hs)).1

/-- `testl $2048` on the low half of a header word tests the F_BIGNAT bit (bit 11). -/
theorem bit11 (w : BitVec 64) : (BitVec.setWidth 32 w &&& 2048#32 = 0#32) ↔ fld w 11 1 = 0 := by
  unfold ConLecheX86.Prove.Store.fld
  have hb : (w.toNat % 2 ^ 32).testBit 11 = decide (w.toNat / 2 ^ 11 % 2 = 1) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]; simp
  have key : (BitVec.setWidth 32 w &&& 2048#32).toNat = w.toNat % 2 ^ 32 &&& 2 ^ 11 := by
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rw [key] at h2
    have h3 := congrArg (fun z => z.testBit 11) h2
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, BitVec.toNat_ofNat] at h3
    rw [hb] at h3
    simp at h3
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [key]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
    by_cases hi : 11 = i
    · subst hi; rw [hb]; simp; omega
    · simp [hi]

theorem bit11_ne (w : BitVec 64) (h : (BitVec.setWidth 32 w &&& 2048#32 == 0#32) = false) : fld w 11 1 = 1 := by
  have : ¬ (BitVec.setWidth 32 w &&& 2048#32 = 0#32) := by simpa using h
  rw [bit11] at this
  unfold ConLecheX86.Prove.Store.fld at this ⊢
  omega

/-- `andq $-16`: the multiple of 16 at or below. -/
theorem mask16 (a : BitVec 64) : (a &&& 18446744073709551600#64).toNat = 16 * (a.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hM : (18446744073709551600#64).toNat = 18446744073709551600 := rfl
  rw [hM]
  have h1 : (a.toNat &&& 18446744073709551600) % 2 ^ 4 = 0 := by
    rw [Nat.and_mod_two_pow]; simp
  have h2 : (a.toNat &&& 18446744073709551600) / 2 ^ 4 = a.toNat / 16 := by
    rw [Nat.and_div_two_pow, show (18446744073709551600 : Nat) / 2 ^ 4 = 2 ^ 60 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    have := a.isLt; omega
  omega

/-- An exit to a cut whose ghost is found in the memory. -/
theorem exit_cut_ex [XHost] {ι β : Type} {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (j : β → ι) {l : String}
    (hl : ∀ b, C.lab (j b) = l) {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → ∃ b, C.pre (j b) { s with dmem := m } ∧ C.mem (j b) { s with dmem := m } m ∧
      C.meas (j b) { s with dmem := m } < n) :
    ExitS (fun a s' => Runs a s' (C.Tgt post n)) (Kraken.Labels.label! l) s M := by
  intro m hm
  obtain ⟨b, hb⟩ := h m hm
  exact exit_cut (j b) (hl b) (M := fun m' => m' = m) (fun m' hm' => hm' ▸ hb) m rfl

theorem sat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ a, P a) : ∃ a, m ⊨ P a := by
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := h
  exact ⟨a, hh, ha, hk⟩

/-! ## Word buffers on the stack -/

theorem cells_words : ∀ (k : Nat) (a : BitVec 64),
    cells a k ⊢ ∃∗ ws : {ws : List (BitVec 64) // ws.length = k}, (a ↦₆₄* ws.1)
  | 0, a => fun _ h0 => ⟨⟨[], rfl⟩, h0⟩
  | k + 1, a => by
    rw [cells_succ]
    refine Entails.sepExists_elim (fun v => ?_)
    refine Entails.trans (sepConj_mono_right (cells_words k (a + 8#64))) ?_
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim (fun ws => ?_)
    refine Entails.sepExists_right ⟨v :: ws.1, by simp [ws.2]⟩ ?_
    rw [pointsToWords64_cons]
    exact Entails.refl _

theorem words_cells : ∀ (ws : List (BitVec 64)) (a : BitVec 64), (a ↦₆₄* ws) ⊢ cells a ws.length
  | [], a => by rw [pointsToWords64_nil]; exact Entails.refl _
  | w :: ws, a => by
    rw [pointsToWords64_cons, List.length_cons, cells_succ]
    exact Entails.sepExists_right w (sepConj_mono_right (words_cells ws (a + 8#64)))

theorem words_region (ws : List (BitVec 64)) (a : BitVec 64) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  rw [memRegion_cells a _ h]; exact words_cells ws a

/-- The frame of the limb loop: `c` bytes below `r`, the first `8k` of them as words. -/
theorem split_buf {lo r : BitVec 64} {k c : Nat} (hc : 8 * k ≤ c) (hlo : lo.toNat + c ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ⊢ ∃∗ buf : {b : List (BitVec 64) // b.length = k},
      memRegion lo ((r - BitVec.ofNat 64 c).toNat - lo.toNat) ∗ ((r - BitVec.ofNat 64 c) ↦₆₄* buf.1) ∗
        memRegion (r - BitVec.ofNat 64 c + BitVec.ofNat 64 (8 * k)) (c - 8 * k) := by
  have hr := r.isLt
  have e : (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := c) hlo, e]
  have hsp := memRegion_split (r - BitVec.ofNat 64 c) (8 * k) (c - 8 * k) (by omega)
  rw [show 8 * k + (c - 8 * k) = c by omega] at hsp
  rw [hsp, memRegion_cells _ k (by omega)]
  refine Entails.trans (sepConj_mono_left (sepConj_mono_left (cells_words k _))) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  refine Entails.sepExists_elim (fun b => Entails.sepExists_right b ?_)
  exact Entails.of_eq (by ac_rfl)

/-- The frame of the limb loop given back to the stack area. -/
theorem merge_buf {lo r : BitVec 64} {k c : Nat} (buf : List (BitVec 64)) (hk : buf.length = k) (hc : 8 * k ≤ c)
    (hr : r.toNat + c < 2 ^ 64) (hlo : lo.toNat ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) ∗ (r ↦₆₄* buf) ∗ memRegion (r + BitVec.ofNat 64 (8 * k)) (c - 8 * k) ⊢
      memRegion lo ((r + BitVec.ofNat 64 c).toNat - lo.toNat) := by
  have e : (r + BitVec.ofNat 64 c).toNat = r.toNat + c := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (r := r + BitVec.ofNat 64 c) (n := c) (by omega), e, BitVec.add_sub_cancel,
    show r.toNat + c - c = r.toNat by omega]
  have hsp := memRegion_split r (8 * k) (c - 8 * k) (by omega)
  rw [show 8 * k + (c - 8 * k) = c by omega] at hsp
  rw [hsp]
  have hw := words_region buf r (by omega)
  rw [hk] at hw
  refine Entails.trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
  exact Entails.of_eq (by ac_rfl)

macro "xabsorb2 " h:ident : tactic =>
  `(tactic| (have hA := any_frame $h; repeat (first | with_reducible exact hA | replace hA := any_absorb hA)))

/-! ## Buffer cells at a register index -/

theorem take_set_succ {L : List (BitVec 64)} {i : Nat} (w : BitVec 64) (hi : i < L.length) :
    (L.set i w).take (i + 1) = L.take i ++ [w] := by
  rw [take_succ_getD (by rw [List.length_set]; exact hi), List.take_set_of_le (Nat.le_refl i),
    List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  rfl

theorem words_set_split (a j : BitVec 64) (ws : List (BitVec 64)) (hj : j.toNat < ws.length) (w : BitVec 64) :
    (a ↦₆₄* ws.set j.toNat w) =
      (a ↦₆₄* ws.take j.toNat) ∗ ((a + j * 8#64) ↦₆₄ w) ∗ ((a + j * 8#64 + 8#64) ↦₆₄* ws.drop (j.toNat + 1)) := by
  rw [ConLecheX86.WordArrays.words_splitB a j (ws.set j.toNat w) (by rw [List.length_set]; exact hj),
    List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _),
    List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
  rfl

theorem inv_step' {L done : List (BitVec 64)} {i : Nat} {b : BitVec 64} (hi : i < L.length) (hd : done.length = i)
    (hb : b.toNat ≤ 1) (hinv : limbVal done + 1 = limbVal (L.take i) + b.toNat * 2 ^ (64 * i)) :
    limbVal (done ++ [L.getD i 0#64 - b]) + 1 =
      limbVal (L.take (i + 1)) + (if (L.getD i 0#64).toNat < b.toNat then 1 else 0) * 2 ^ (64 * (i + 1)) := by
  have h := inv_step hi hd hb hinv
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

theorem addr_top (a j : BitVec 64) (hj : 1 ≤ j.toNat) :
    a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 = a + j * 8#64 - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem addr_top_succ (a j : BitVec 64) (hj : 1 ≤ j.toNat) :
    a + BitVec.ofNat 64 (j.toNat - 1) * 8#64 + 8#64 = a + j * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem words_split_top (a j : BitVec 64) (ws : List (BitVec 64)) (hj : 1 ≤ j.toNat) (hjl : j.toNat ≤ ws.length) :
    (a ↦₆₄* ws) =
      (a ↦₆₄* ws.take (j.toNat - 1)) ∗ ((a + j * 8#64 - 8#64) ↦₆₄ ws.getD (j.toNat - 1) 0#64) ∗
        ((a + j * 8#64) ↦₆₄* ws.drop j.toNat) := by
  have h := ConLecheX86.WordArrays.words_split a ws (j.toNat - 1) (by omega)
  rw [addr_top_succ a j hj, addr_top a j hj, Nat.sub_add_cancel hj] at h
  exact h

theorem mono_mid {A B C D P : SepProp} {m : Mem 64} (h : P ⊢ C) (hm : m ⊨ A ∗ B ∗ P ∗ D) : m ⊨ A ∗ B ∗ C ∗ D :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))) hm

/-! ## The region -/

structure SG (V : KView) where
  σ : RState
  x : KImg V
  φ : Nat
  l : Handle

/-- The ghost of the big predecessor: the state and image after `lit_ok`, the literal's value, where its limbs go (`pl`: in the arena, at the place of the next big number's
limbs; else a buffer on the stack), the words that stand there. -/
structure LG (V : KView) where
  σ : RState
  x : KImg V
  φ : Nat
  v : Nat
  pl : Bool
  buf : List (BitVec 64)

inductive Cut (V : KView) where
  | entry
  | big (g : LG V)
  | borrow (g : LG V) (i : Nat)
  | four (g : LG V) (i : Nat)
  | rest (g : LG V) (i : Nat)
  | done (g : LG V)
  | kept (g : SG V) (v : Nat)
  | succ (g : SG V)

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What the nat arm keeps of the entry. -/
def EF (n : Nat) (x : KArgs V HD) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.φ ≤ n ∧ x.φ ≤ fuelTop ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ KAcc V x.S x.B x.x ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.a.i < 2 ^ 32

/-- The flags, the kept state and the registers the nat arm does not save. -/
def FR (t s : MachineData) : Prop :=
  s.df = false ∧ Kept t s ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

def SuccPre (n : Nat) (x : KArgs V HD) (t : MachineData) (g : SG V) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ FR t s ∧ EF V n x t ∧
    s.regs.rax.toBitVec.toNat = g.l ∧ LiveE g.σ.store g.l ∧ KRep V x.fe g.x g.σ ∧ KGeom V x.x g.x ∧
    x.σ.store.Ext g.σ.store ∧ g.φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.x.img ∧
    ∀ r σ', mkAppHF2 (x.x.hs.getD 71 0#32).toNat g.l g.σ = .ok (r, σ') →
      litToCtorIfNatHF2 x.fe x.e x.a.i x.σ = .ok (r, σ')

def KeptPre (n : Nat) (x : KArgs V HD) (t : MachineData) (g : SG V) (v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ FR t s ∧ EF V n x t ∧
    s.regs.rax.toBitVec.toNat = g.l ∧ LiveE g.σ.store g.l ∧ KRep V x.fe g.x g.σ ∧ KGeom V x.x g.x ∧
    x.σ.store.Ext g.σ.store ∧ g.φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.x.img ∧
    s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.r12.toBitVec.toNat = x.a.i + 6 ∧ x.σ.store.viewE? x.a.i = some (.natLit v) ∧ 2 ^ 64 ≤ v ∧
    ∀ r σ', mkAppHF2 (x.x.hs.getD 71 0#32).toNat g.l g.σ = .ok (r, σ') →
      (¬ LitMajorModel.KeepsLong v σ' → litToCtorIfNatHF2 x.fe x.e x.a.i x.σ = .ok (r, σ')) ∧
      ∀ (L : Lim2) (σ'' : RState), LitMajorModel.KeepsLong v σ' → putUMF2 L x.fe x.e .whnf r x.a.i σ' = .ok ((), σ'') → litToCtorIfNatHF2 x.fe x.e x.a.i x.σ = .ok (r, σ'')

/-- What every cut of the big predecessor knows: the literal, `lit_ok`'s yes, the state behind it, the literal's limbs in the arena. -/
def LC (n : Nat) (x : KArgs V HD) (t : MachineData) (g : LG V) (s : MachineData) : Prop :=
  FR t s ∧ EF V n x t ∧ x.σ.store.viewE? x.a.i = some (.natLit g.v) ∧ 2 ^ 64 ≤ g.v ∧ Red.natLitHF2 x.fe x.σ = .ok (true, g.σ) ∧
    KRep V x.fe g.x g.σ ∧ KGeom V x.x g.x ∧ x.σ.store.Ext g.σ.store ∧ g.φ ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store g.σ.store x.x.img g.x.img ∧
    @LE.le Nat _ (x.a.i + 10 + 2 * limbs g.v) g.σ.store.top ∧
    (∀ j, j < limbs g.v → u64At g.x.img.us (x.a.i + 10 + 2 * j) = (limbList (limbs g.v) g.v).getD j 0#64)

/-- Where the limbs go: `d` = `rsi`, `sp` the stack pointer, `bp` the frame. -/
def Dst (x : KArgs V HD) (g : LG V) (d sp bp : BitVec 64) : Prop :=
  match g.pl with
  | false => d = sp ∧ sp.toNat + 16 * ((8 * limbs g.v + 15) / 16) = bp.toNat ∧ x.lim.toNat ≤ sp.toNat
  | true => d = x.B + BitVec.ofNat 64 (limb0 g.x.img) * 4#64 ∧ limb0 g.x.img + 2 * limbs g.v ≤ g.x.img.us.length ∧ sp = bp

/-- The registers of the loops. -/
def LR (n : Nat) (x : KArgs V HD) (t : MachineData) (g : LG V) (s : MachineData) : Prop :=
  (s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.r12.toBitVec.toNat = x.a.i + 6) ∧ LC V n x t g s ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 (limbs g.v) ∧
    Dst V x g s.regs.rsi.toBitVec s.regs.rsp.toBitVec s.regs.rbp.toBitVec ∧ g.buf.length = limbs g.v

/-- The first `i` words are those of the literal minus one, `b` the borrow left. -/
def Inv {V : KView} (g : LG V) (i b : Nat) : Prop :=
  limbVal (g.buf.take i) + 1 = limbVal ((limbList (limbs g.v) g.v).take i) + b * 2 ^ (64 * i)

/-- The frame's words. -/
def FrW (t : MachineData) (ra : Int64) (b : BitVec 64) (R : SepProp) : SepProp :=
  (b ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 24#64) ↦₆₄ ra.toBitVec) ∗ R

/-- The memory with the frame at `b` and no buffer. -/
def FM (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (x' : KImg V) (φ : Nat) (b : BitVec 64) : SepProp :=
  KCells V x.S x.B x' ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
    memRegion x.lo (b.toNat - x.lo.toNat) ∗ FrW t ra b R

/-- The memory of the loops: the words in the arena, or in a buffer between the stack pointer and the frame. -/
def LMem (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) (sp bp : BitVec 64) : SepProp :=
  match g.pl with
  | false => KCells V x.S x.B g.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 g.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
      memRegion x.lo (sp.toNat - x.lo.toNat) ∗ (sp ↦₆₄* g.buf) ∗
      memRegion (sp + BitVec.ofNat 64 (8 * limbs g.v)) (16 * ((8 * limbs g.v + 15) / 16) - 8 * limbs g.v) ∗ FrW t ra bp R
  | true => FM V x R ra t (g.x.putAt g.buf) g.φ bp

def cuts (n : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "lit_major_to_ctor"
    | .big _ => "lit_major_to_ctor__big"
    | .borrow .. => "lit_major_to_ctor__borrow"
    | .four .. => "lit_major_to_ctor__four"
    | .rest .. => "lit_major_to_ctor__rest"
    | .done _ => "lit_major_to_ctor__limbs_done"
    | .kept .. => "lit_major_to_ctor__succ_kept"
    | .succ _ => "lit_major_to_ctor__succ"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ConLecheX86.F2.Prove.F7.litMajorC V K n).args x s ∧ (ConLecheX86.F2.Prove.F7.litMajorC V K n).acc x s
    | .big g => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx.toBitVec.toNat = x.a.i ∧ LC V n x t g s
    | .borrow g i => fun s => LR V n x t g s ∧ s.regs.rdi.toBitVec = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) ∧ s.regs.rcx.toBitVec.toNat = i ∧ i < limbs g.v ∧ Inv g i 1
    | .four g i => fun s => LR V n x t g s ∧ s.regs.rdi.toBitVec = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) ∧ s.regs.rcx.toBitVec.toNat = i ∧
        s.regs.r8.toBitVec.toNat = i + 4 ∧ i + 4 ≤ limbs g.v ∧ Inv g i 0
    | .rest g i => fun s => LR V n x t g s ∧ s.regs.rdi.toBitVec = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) ∧ s.regs.rcx.toBitVec.toNat = i ∧ i ≤ limbs g.v ∧ Inv g i 0
    | .done g => fun s => LR V n x t g s ∧ limbVal g.buf = g.v - 1
    | .kept g v => KeptPre V n x t g v
    | .succ g => SuccPre V n x t g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .big g => fun s => SepProp.Satisfies (FM V x R ra t g.x g.φ s.regs.rsp.toBitVec)
    | .borrow g _ | .four g _ | .rest g _ | .done g => fun s => SepProp.Satisfies (LMem V x R ra t g s.regs.rsp.toBitVec s.regs.rbp.toBitVec)
    | .kept g _ | .succ g => fun s => SepProp.Satisfies (KCells V x.S x.B g.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
        ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 g.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .big _ => fun _ => 2 ^ 64 + 1
    | .borrow g i | .four g i | .rest g i => fun _ => 2 * (limbs g.v - i) + 2
    | .done _ => fun _ => 1
    | .kept .. | .succ _ => fun _ => 0

/-- The return without a frame. -/
theorem ret0 {n : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : litToCtorIfNatHF2 x.fe x.e x.a.i x.σ = .ok (v, σ') ∧ resH v σ' st.noMem ∧
      KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗
        (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗ (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) :
    (ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp]
  have hm' := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

/-- **The return through the frame** of three pushed words (given back to the stack area). -/
theorem ret3 {n : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 w2 w3 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : litToCtorIfNatHF2 x.fe x.e x.a.i x.σ = .ok (v, σ') ∧ resH v σ' st.noMem ∧
      KRep V x.fe x' σ' ∧ KGeom V x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w1) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w3) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept hres ?_
  rw [← hsp, frame3 h24]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
