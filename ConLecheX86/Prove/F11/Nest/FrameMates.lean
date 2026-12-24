import ConLecheX86.Prove.F11.Nest.Contracts
import ConLecheX86.Prove.F11.Nest.FrameMatesFacts
import ConLecheX86.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.Env.Halves
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Nest.Proof.FrameMates

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt CRecOK ListAt KindAt u32At listWords envFindC)

/-! ## The model -/

/-- The recorded block of `C` at the store `st`. -/
def blkOf (fe : EnvV) (st : Store) (C : Handle) : List Handle :=
  match fe.findV st C with
  | some (.indInfo _ caps) => caps.all
  | _ => []

/-- One step of the model's `go`. -/
def step (C : Handle) (out : List Handle) (n : Handle) : List Handle :=
  if n == C || out.contains n then out else out ++ [n]

theorem go_eq (C : Handle) : ∀ (l out : List Handle), nestFrameMates.go C l out = l.foldl (step C) out
  | [], _ => rfl
  | n :: ns, out => by
    simp only [nestFrameMates.go, List.foldl_cons, step]
    split <;> exact go_eq C ns _

theorem fm_model (I : IndCtx RState) (hI : ∀ s, I.store s = s.store) (fe : EnvV) (C : Handle) (σ : RState) :
    @nestFrameMates RState I fe C σ = .ok (nestFrameMates.go C (blkOf fe σ.store C) [], σ) := by
  simp only [nestFrameMates, nestBlockOf, EnvV.find?, getStore, blkOf, hI, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.pure, Except.bind]
  cases EnvV.findV σ.store fe C with
  | none => rfl
  | some c => cases c <;> rfl

/-- `go` on a prefix one longer: one step more. -/
theorem go_take_succ (C : Handle) (blk : List Handle) (i : Nat) (hi : i < blk.length) :
    nestFrameMates.go C (blk.take (i + 1)) [] = step C (nestFrameMates.go C (blk.take i) []) blk[i] := by
  rw [go_eq, go_eq, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

section Link
variable [XHost]

structure ELink (V : KView) where
  img : V.Env → EnvImg
  cells : ∀ S B (e : V.Env), V.envCells S B e = EnvCells S (img e)
  ok : ∀ fe st im (e : V.Env), V.envOK fe st im e → EnvRep st fe im (img e)
  acc : ∀ S B (e : V.Env), V.envAcc S B e → EnvAcc (img e)

end Link

section Call
variable [XHost] (T : TierI) (L : ELink T.V)

end Call

/-- The kind byte 4 is an inductive's. -/
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

/-- The kind byte. -/
theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

/-- A kind byte other than 4: not an inductive's record. -/
theorem kind_ne4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : (BitVec.setWidth 8 (ws.getD o 0#64) == 4#8) = false) : ∀ cv caps, c ≠ .indInfo cv caps := by
  rintro cv caps rfl
  have h4 := hc.2.2.2.2.1
  have e : BitVec.setWidth 8 (ws.getD o 0#64) = 4#8 := BitVec.eq_of_toNat_eq (by rw [tag_byte]; exact h4)
  rw [e] at hk
  exact absurd hk (by decide)

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl, hs _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e1 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5]
  simp only [sepConj_assoc]

/-! ## The block's names as u32 cells of the environment's words -/

open ConLecheX86.Prove.Env.Halves (halves length_halves words_halves)

theorem halves_getD (ws : List (BitVec 64)) (k : Nat) :
    ((halves ws).getD k 0#32).toNat = ConLecheX86.Prove.Store.fld (ws.getD (k / 2) 0#64) (32 * (k % 2)) 32 := by
  induction ws generalizing k with
  | nil => simp [halves, ConLecheX86.Prove.Store.fld]
  | cons w ws ih =>
    rcases k with _ | _ | k
    · simp [halves, ConLecheX86.Prove.Store.fld, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · simp [halves, ConLecheX86.Prove.Store.fld, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · have e : (k + 2) / 2 = k / 2 + 1 := by lia
      rw [e, show (k + 2) % 2 = k % 2 by lia]
      simp only [halves, List.getD_cons_succ]
      exact ih k

/-- The u32 number `m` of the list at word `p` is cell `2 p + m` of the halves. -/
theorem u32At_halves (ws : List (BitVec 64)) (p m : Nat) :
    ConLecheX86.Prove.Env.u32At ws p m = ((halves ws).getD (2 * p + m) 0#32).toNat := by
  rw [halves_getD]
  unfold ConLecheX86.Prove.Env.u32At
  rw [show (2 * p + m) / 2 = p + m / 2 by lia, show (2 * p + m) % 2 = m % 2 by lia]
  rfl

/-- **The window**: the `n` u32 cells from cell `q` of a word list, the cells before and after it beside. -/
theorem window (base : BitVec 64) (ws : List (BitVec 64)) (q n : Nat) (hq : q ≤ (halves ws).length) :
    (base ↦₆₄* ws) = X86WP.Heap.pointsToWords32 (base + BitVec.ofNat 64 (4 * q)) (((halves ws).drop q).take n) ∗
      (X86WP.Heap.pointsToWords32 base ((halves ws).take q) ∗
        X86WP.Heap.pointsToWords32 (base + BitVec.ofNat 64 (4 * q) + BitVec.ofNat 64 (4 * (((halves ws).drop q).take n).length))
          (((halves ws).drop q).drop n)) := by
  rw [words_halves]
  conv => lhs; rw [← List.take_append_drop q (halves ws), ← List.take_append_drop n ((halves ws).drop q)]
  rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.WordList.words32_append, List.length_take_of_le hq,
    sepConj_left_comm]

section Helpers
variable [XHost]

/-- A pure fact of the memory assertion, taken out. -/
theorem wpS_sat_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

end Helpers

theorem callEntry_r14' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem callEntry_rdi' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- The room after an allocation of `n` bytes (`n ≤ lim - top`, a multiple of 8). -/
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

theorem lt_sq (N : Nat) : (N + 2) * (N + 2) < (N + 2) * (N + 3) :=
  Nat.mul_lt_mul_of_pos_left (by lia) (by lia)

theorem lt_sq2 (N : Nat) : (N + 2) * (N - 0) + 1 < (N + 2) * (N + 2) := by
  rw [Nat.sub_zero, Nat.mul_add (N + 2) N 2]
  generalize (N + 2) * N = P
  lia

/-- `4 n` rounded up to 8 stays inside an 8-aligned room that holds `4 n` bytes. -/
theorem round8_le {n top lim : Nat} (h : 4 * n ≤ lim - top) (ht : top % 8 = 0) (hl : lim % 8 = 0) :
    round8 (4 * n) ≤ lim - top := by
  unfold round8; lia

theorem sw_eq_iff (x : BitVec 32) {C : Nat} (hC : C < 2 ^ 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 C ↔ x.toNat = C := by
  have hx := x.isLt
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
      at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    exact h

theorem blk_get {l : List (BitVec 32)} {b : List Nat} (h : l.map BitVec.toNat = b) (i : Nat)
    (hi : i < b.length) (hi' : i < l.length) : b[i] = l[i].toNat := by
  subst h; simp

theorem meas_seen0 {N i o : Nat} (h : i < N) (ho : o ≤ i) :
    (N + 2) * (N - i - 1) + (o - 0) + 2 < (N + 2) * (N - i) + 1 := by
  obtain ⟨D, hD⟩ : ∃ D, N - i = D + 1 := ⟨N - i - 1, by lia⟩
  rw [show N - i - 1 = D by lia, hD, Nat.mul_add]
  generalize (N + 2) * D = P
  lia

theorem meas_next {N i : Nat} (h : i < N) : (N + 2) * (N - (i + 1)) + 1 < (N + 2) * (N - i) + 1 := by
  have e : N - i = (N - (i + 1)) + 1 := by lia
  rw [e, Nat.mul_add]
  generalize (N + 2) * (N - (i + 1)) = P
  lia

theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]

theorem getD_map32 {o : List Handle} {q : Nat} (hq : q < o.length) :
    (o.map (BitVec.ofNat 32)).getD q 0#32 = BitVec.ofNat 32 o[q] := by
  first
    | (rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hq]; rfl)
    | simp [hq]

theorem mate_ne {x : BitVec 32} {o : List Handle} {q : Nat} (hq : q < o.length)
    (h : (x == (o.map (BitVec.ofNat 32)).getD q 0#32) = false) : o[q] ≠ x.toNat := by
  intro he
  rw [getD_map32 hq, he, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  simp at h

theorem mate_eq {x : BitVec 32} {o : List Handle} {q : Nat} (hq : q < o.length) (ho : ∀ h ∈ o, h < 2 ^ 32)
    (h : x = (o.map (BitVec.ofNat 32)).getD q 0#32) : o.contains x.toNat = true := by
  rw [getD_map32 hq] at h
  have hl := ho _ (List.getElem_mem hq)
  have e : x.toNat = o[q] := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [e]; simpa using List.getElem_mem hq

theorem not_contains {o : List Handle} {n : Handle}
    (h : ∀ q (hq : q < o.length), q < o.length → o[q] ≠ n) : o.contains n = false := by
  cases hc : o.contains n
  · rfl
  · exfalso
    have hm : n ∈ o := by simpa using hc
    obtain ⟨q, hq, he⟩ := List.getElem_of_mem hm
    exact h q hq hq he

theorem meas_seen_succ {P o j : Nat} (h : j < o) : P + (o - (j + 1)) + 2 < P + (o - j) + 2 := by lia

theorem meas_back {N i o j : Nat} :
    (N + 2) * (N - (i + 1)) + 1 < (N + 2) * (N - i - 1) + (o - j) + 2 := by
  rw [show N - (i + 1) = N - i - 1 by lia]
  generalize (N + 2) * (N - i - 1) = P
  lia

theorem frame5s {lo r : BitVec 64} (h : lo.toNat + 40 ≤ (r + 40#64).toNat) :
    memRegion lo ((r + 40#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  rw [frame5 h]
  have e1 : r + 40#64 - 40#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 40#64 - 32#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 40#64 - 24#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 40#64 - 16#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 40#64 - 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]

/-! ## The cuts -/

section Cuts
variable [XHost] (T : TierI)

open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup

structure GA where
  φ : Nat
  cells : List (BitVec 32)
  Oth : SepProp

structure GL where
  φ : Nat
  cells : List (BitVec 32)
  Oth : SepProp
  i : Nat
  out : List Handle

inductive Cut | entry | alloc (g : GA) | loop (g : GL) | seen (g : GL) (j : Nat)

end Cuts

end ConLecheX86.Prove.F11.Nest.Proof.FrameMates
