-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Ctn

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

/-! ## Words and fields -/

theorem fld_lt (w : BitVec 64) (lo n : Nat) : fld w lo n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

/-! ## The model monad: a successful bind -/

theorem am_bind_inv {σ α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {v : β}
    (h : (x >>= f) s = .ok (v, s')) : ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok (v, s') := by
  revert h
  show (do let p ← x s; f p.1 p.2 : Except _ _) = _ → _
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_pure_inv {σ α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem am_fail_inv {σ α : Type} {e : CheckError} {s s' : σ} {a : α}
    (h : (@fail σ α e) s = Except.ok (a, s')) : False := nomatch h

variable (T : TierI)

/-- An entry the filter maps a name to is a constructor's (its record found by the view). -/
theorem entry_inv {C : Handle} {cv : CValH} {nPc nF I : Nat} {σ σ' : RState} {b : CValH × Nat × Nat}
    (h : @nestCtorEntry RState T.I C (.ctorInfo cv nPc nF I) σ = .ok (some b, σ')) : b = (cv, nPc, nF) := by
  simp only [nestCtorEntry] at h
  obtain ⟨r, s1, -, h⟩ := am_bind_inv h
  cases r with
  | none => exact absurd (am_pure_inv h).1 (by simp)
  | some q =>
    obtain ⟨hd, s2, -, h⟩ := am_bind_inv h
    obtain ⟨tg, s3, -, h⟩ := am_bind_inv h
    split at h
    · obtain ⟨vc, s4, -, h⟩ := am_bind_inv h
      cases vc with
      | none =>
        exact (am_fail_inv h).elim
      | some p =>
        obtain ⟨n', us⟩ := p
        dsimp only at h
        split at h
        · exact (Option.some.inj (am_pure_inv h).1).symm ▸ rfl
        · exact absurd (am_pure_inv h).1 (by simp)
    · exact absurd (am_pure_inv h).1 (by simp)

/-- The filter answers `some b` only for a constructor found by the view. -/
theorem ctorF_some {fe : EnvV} {C n : Handle} {σ σ' : RState} {b : CValH × Nat × Nat}
    (h : CModel.ctorF T fe C n σ = .ok (some b, σ')) :
    ∃ I, fe.findV σ.store n = some (.ctorInfo b.1 b.2.1 b.2.2 I) := by
  unfold CModel.ctorF at h
  rw [RM.bind_ok (CModel.find_eq T fe n σ)] at h
  cases hf : fe.findV σ.store n with
  | none => rw [hf] at h; exact absurd (am_pure_inv h).1 (by simp)
  | some ciF2 =>
    rw [hf] at h
    cases ciF2 with
    | ctorInfo cv nPc nF I => exact ⟨I, by rw [entry_inv T h]⟩
    | _ => simp only [nestCtorEntry] at h; exact absurd (am_pure_inv h).1 (by simp)

/-- Every entry of the filter's answer is of the accumulator or a found constructor's. -/
theorem loop_mem {fe : EnvV} {C : Handle} : ∀ (l : List Handle) (acc : List (CValH × Nat × Nat))
    (σ σ' : RState) (r : List (CValH × Nat × Nat)),
    List.filterMapM.loop (CModel.ctorF T fe C) l acc σ = .ok (r, σ') →
    ∀ e ∈ r, e ∈ acc ∨ ∃ (st : Store) (n I : Nat), fe.findV st n = some (.ctorInfo e.1 e.2.1 e.2.2 I)
  | [], acc, σ, σ', r, h, e, he => by
    rw [CModel.loop_nil] at h
    cases h
    exact Or.inl (List.mem_reverse.mp he)
  | n :: l, acc, σ, σ', r, h, e, he => by
    rw [List.filterMapM.loop] at h
    obtain ⟨o, s1, h1, h2⟩ := am_bind_inv h
    cases o with
    | none => exact loop_mem l acc s1 σ' r h2 e he
    | some b =>
      rcases loop_mem l (b :: acc) s1 σ' r h2 e he with h3 | h3
      · rcases List.mem_cons.mp h3 with rfl | h4
        · obtain ⟨I, hI⟩ := ctorF_some T h1; exact Or.inr ⟨_, _, I, hI⟩
        · exact Or.inl h4
      · exact Or.inr h3

/-! ## The environment's records -/

theorem findV_crec {st0 st : Store} {fe : EnvV} {img : StoreImg2} {e : Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st0 fe img e)
    {n : Handle} {c : CInfoH} (h : fe.findV st n = some c) : ∃ ws lim o, Env.CRecOK ws lim o c := by
  unfold EnvV.findV at h
  split at h
  · rename_i c' hc
    cases h
    have hm := List.mem_of_find?_eq_some hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
    exact ⟨_, _, _, hr.ovl j _ hj⟩
  · unfold EnvT.findH at h
    split at h
    · rename_i k hk
      have hlt : k < fe.base.consts.size := by
        rcases Nat.lt_or_ge k fe.base.consts.size with h1 | h1
        · exact h1
        · rw [Array.getElem?_eq_none h1] at h; cases h
      have hol : k < e.off.length := by rw [hr.off_len]; exact hlt
      exact ⟨_, _, _, hr.crec k c _ h (List.getElem?_eq_getElem hol)⟩
    · cases h

theorem crec_ctor_np {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {np nf ind : Nat}
    (h : Env.CRecOK ws lim o (.ctorInfo cv np nf ind)) : np < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, hnp, -⟩ := h
  rw [← hnp]; exact fld_lt _ _ _

theorem crec_ind_np {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {caps : IndCapsH}
    (h : Env.CRecOK ws lim o (.indInfo cv caps)) : caps.nparams < 2 ^ 32 := by
  obtain ⟨-, -, -, -, -, -, -, -, hnp, -⟩ := h
  rw [← hnp]; exact fld_lt _ _ _

/-- The parameter count of every entry the filter answers is a 32-bit number. -/
theorem ents_np {fe : EnvV} {C : Handle} {st0 : Store} {img : StoreImg2} {e : Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st0 fe img e) {l : List Handle} {σ σ' : RState} {r : List (CValH × Nat × Nat)}
    (h : List.filterMapM.loop (CModel.ctorF T fe C) l [] σ = .ok (r, σ')) : ∀ c ∈ r, c.2.1 < 2 ^ 32 := by
  intro c hc
  rcases loop_mem T l [] σ σ' r h c hc with h1 | ⟨st, n, I, h1⟩
  · cases h1
  · obtain ⟨ws, lim, o, h2⟩ := findV_crec hr h1
    exact crec_ctor_np h2

theorem nPcOf_lt {d : Ind} {ents : List (CValH × Nat × Nat)} (h0 : d.caps.nparams < 2 ^ 32)
    (h : ∀ c ∈ ents, c.2.1 < 2 ^ 32) : nPcOf d ents < 2 ^ 32 := by
  cases ents with
  | nil => exact h0
  | cons c _ => exact h c List.mem_cons_self

/-! ## Memory forms -/

theorem frame9s {lo r : BitVec 64} (h : lo.toNat ≤ r.toNat) (hr : r.toNat + 72 < 2 ^ 64) :
    memRegion lo ((r + 72#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
      (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ (memRegion (r + 56#64) 8 ∗
      (memRegion (r + 64#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))))) := by
  have e72 : (r + 72#64).toNat = r.toNat + 72 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e72, show r.toNat + 72 - lo.toNat = (r.toNat - lo.toNat) + 72 by lia,
    memRegion_split lo _ 72 (by lia)]
  have elo : lo + BitVec.ofNat 64 (r.toNat - lo.toNat) = r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [elo, sepConj_comm]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + 8#64) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show memRegion r 72 = memRegion r (8 + 64) from rfl, hs r 64 (by decide),
    show memRegion (r + 8#64) 64 = memRegion (r + 8#64) (8 + 56) from rfl, hs _ 56 (by decide),
    show memRegion (r + 8#64 + 8#64) 56 = memRegion (r + 8#64 + 8#64) (8 + 48) from rfl, hs _ 48 (by decide),
    show memRegion (r + 8#64 + 8#64 + 8#64) 48 = memRegion (r + 8#64 + 8#64 + 8#64) (8 + 40) from rfl,
    hs _ 40 (by decide)]
  rw [show memRegion (r + 8#64 + 8#64 + 8#64 + 8#64) 40 = memRegion (r + 8#64 + 8#64 + 8#64 + 8#64) (8 + 32)
      from rfl, hs _ 32 (by decide),
    show memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 32 =
      memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (8 + 24) from rfl, hs _ 24 (by decide),
    show memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 24 =
      memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (8 + 16) from rfl, hs _ 16 (by decide),
    show memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 16 =
      memRegion (r + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (8 + 8) from rfl, hs _ 8 (by decide)]
  have e2 : r + 8#64 + 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 16#64 + 8#64 = r + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r + 24#64 + 8#64 = r + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r + 32#64 + 8#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r + 40#64 + 8#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r + 48#64 + 8#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 56#64 + 8#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-- An owned word list is owned bytes. -/
theorem words64_memRegion : ∀ (a : BitVec 64) (ws : List (BitVec 64)), ws.length < 2 ^ 61 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, w :: ws, hl => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 _ (by simp only [List.length_cons] at hl; lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _)
      (words64_memRegion _ ws (by simp only [List.length_cons] at hl; lia))

/-- **The CTS at the return**: the count word `m`, the entries' `3 m` words, the rest of the room's words as bytes. -/
theorem cts_out {E : Env.EnvImg} {rt top : BitVec 64} {ents : List (CValH × Nat × Nat)} {cw : List (BitVec 64)}
    {n : Nat} (hcw : cw.length = 3 * n) (hm : ents.length ≤ n) (htop : top.toNat = rt.toNat + 8 + 24 * n)
    (hcs : CsRep (ents.map fun c => (c.1, c.2.2)) (cw.take (3 * ents.length)))
    (hlps : ∀ j (hj : j < ents.length), LpsEnv E (cw.getD (3 * j + 2) 0#64) (ents[j]).1.lps) :
    (rt ↦₆₄* (BitVec.ofNat 64 ents.length :: cw)) ⊢
      CtsOut (LpsEnv E) rt top rt (ents.map fun c => (c.1, c.2.2)) := by
  have htl := top.isLt
  have hk : (cw.take (3 * ents.length)).length = 3 * ents.length := by
    rw [List.length_take]; lia
  unfold CtsOut
  refine Entails.sepExists_right (cw.take (3 * ents.length)) ?_
  refine entails_trans ?_ (pure_intro ⟨hcs, ?_, Nat.le_refl _, ?_⟩)
  · rw [Nat.sub_self, memRegion_zero, emp_sepConj, List.length_map]
    have esplit : (BitVec.ofNat 64 ents.length :: cw) =
        (BitVec.ofNat 64 ents.length :: cw.take (3 * ents.length)) ++ cw.drop (3 * ents.length) := by
      rw [List.cons_append, List.take_append_drop]
    rw [esplit, X86WP.Heap.WordList.words_append]
    refine sepConj_mono (entails_refl _) ?_
    have hdl : (cw.drop (3 * ents.length)).length = 3 * n - 3 * ents.length := by rw [List.length_drop]; lia
    have ea : rt + BitVec.ofNat 64 (8 * (BitVec.ofNat 64 ents.length :: List.take (3 * ents.length) cw).length) =
        rt + BitVec.ofNat 64 (8 + 8 * (List.take (3 * ents.length) cw).length) := by
      rw [List.length_cons, hk]; congr 2; lia
    rw [ea]
    have hsz : top.toNat - (rt.toNat + 8 + 8 * (List.take (3 * ents.length) cw).length) =
        8 * (cw.drop (3 * ents.length)).length := by rw [hk, hdl]; lia
    rw [hsz]
    exact words64_memRegion _ _ (by rw [hdl]; lia)
  · intro j hj
    rw [List.length_map] at hj
    rw [List.getElem_map]
    have e : (cw.take (3 * ents.length)).getD (3 * j + 2) 0#64 = cw.getD (3 * j + 2) 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by lia)]
    rw [e]
    exact hlps j hj
  · rw [hk]; lia

/-! ## The step path: the constructor list as 32-bit cells, the found record -/

/-- Each word as its two 32-bit halves, low half first. -/
def halves : List (BitVec 64) → List (BitVec 32)
  | [] => []
  | w :: ws => w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: halves ws

theorem length_halves (ws : List (BitVec 64)) : (halves ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [halves, List.length_cons, ih]; lia

theorem words_halves (a : BitVec 64) (ws : List (BitVec 64)) : (a ↦₆₄* ws) = X86WP.Heap.pointsToWords32 a (halves ws) := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [pointsToWords64_cons, halves.eq_2, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, pointsTo64_halves, ih,
      sepConj_assoc]
    congr 3
    rw [BitVec.add_assoc]; rfl

/-- Cell `j` of the halves: half `j % 2` of word `j / 2`. -/
theorem halves_getD : ∀ (ws : List (BitVec 64)) (j : Nat), j < 2 * ws.length →
    (halves ws).getD j 0#32 = (ws.getD (j / 2) 0#64).extractLsb' (32 * (j % 2)) 32
  | [], j, h => absurd h (by simp)
  | w :: ws, 0, _ => by simp [halves]
  | w :: ws, 1, _ => by simp [halves]
  | w :: ws, j + 2, h => by
    simp only [halves, List.getD_cons_succ]
    rw [halves_getD ws j (by simp only [List.length_cons] at h; lia),
      show (j + 2) / 2 = j / 2 + 1 by lia, show (j + 2) % 2 = j % 2 by lia, List.getD_cons_succ]

/-- An area's words with a run of `q` words at word `p` viewed as 32-bit cells. -/
theorem list_split (a : BitVec 64) (ws : List (BitVec 64)) (p q : Nat) (h : p + q ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take p) ∗ (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (8 * p)) (halves ((ws.drop p).take q)) ∗
      ((a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (8 * q)) ↦₆₄* (ws.drop p).drop q)) := by
  conv => lhs; rw [← List.take_append_drop p ws, ← List.take_append_drop q (ws.drop p)]
  rw [WordList.words_append, WordList.words_append, ← words_halves, List.length_take, List.length_take,
    List.length_drop, Nat.min_eq_left (by lia : p ≤ ws.length), Nat.min_eq_left (by lia : q ≤ ws.length - p)]

theorem cell_u32 {ws : List (BitVec 64)} {p q j : Nat} (hj : j / 2 < q) (hpq : p + q ≤ ws.length) :
    ((halves ((ws.drop p).take q)).getD j 0#32).toNat = Env.u32At ws p j := by
  have hl : ((ws.drop p).take q).length = q := by rw [List.length_take, List.length_drop]; lia
  rw [halves_getD _ _ (by rw [hl]; lia), BitVec.extractLsb'_toNat, Env.u32At, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  congr 3
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
    List.getElem?_drop]
  rfl

open Env in
theorem env_split {S : BitVec 64} (e : EnvImg) (pre : Bool) :
    ∃ Oth : SepProp, EnvCells S e = (aB e pre ↦₆₄* aW e pre) ∗ Oth := by
  cases pre
  · exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), by simp only [EnvCells, aB, aW]; ac_rfl⟩
  · exact ⟨((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), by simp only [EnvCells, aB, aW]; ac_rfl⟩

theorem area_lim {st : Store} {V : EnvV} {img : StoreImg2} {e : Env.EnvImg}
    (hR : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (pre : Bool) : aL e pre ≤ (aW e pre).length := by
  cases pre
  · exact hR.rt_le
  · exact hR.et_le

open Env in
theorem kind5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : ConLecheX86.Prove.Store.fld (ws.getD o 0) 0 8 = 5) : ∃ cv np nf ind, c = .ctorInfo cv np nf ind := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | ctorInfo cv np nf ind => exact ⟨cv, np, nf, ind, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | indInfo _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

open Env in
/-- A kind byte other than 5 is not a constructor's. -/
theorem kind_ne5 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : ConLecheX86.Prove.Store.fld (ws.getD o 0) 0 8 ≠ 5) : ∀ cv a b c', c ≠ .ctorInfo cv a b c' := by
  rintro cv a b c' rfl
  exact hk hc.2.2.2.2.1

theorem lo_val {w : BitVec 64} {v : Nat} (h : ConLecheX86.Prove.Store.fld w 0 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
  simp only [BitVec.toNat_setWidth]; lia

theorem hi_val {w : BitVec 64} {k v : Nat} (hk : k = 32) (h : ConLecheX86.Prove.Store.fld w 32 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> k))).toNat = v := by
  subst hk
  simp only [ConLecheX86.Prove.Store.fld] at h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = ConLecheX86.Prove.Store.fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

/-- A give-up's memory: the frame `R` beside anything. -/
theorem end_any' {m : Mem 64} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-! ## The entry write: the CS words of entry `m` -/

theorem putW_lo32 (x : BitVec 64) (u v : BitVec 32) :
    BitVec.setWidth 32 (X86WP.Heap.putW (X86WP.Heap.putW x 0 .W32 u) 4 .W32 v) = u := by
  apply BitVec.eq_of_toNat_eq
  have hu := u.isLt; have hv := v.isLt; have hx := x.isLt
  simp only [X86WP.Heap.putW, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bytes] at *
  lia

theorem putW_hi32 (x : BitVec 64) (u v : BitVec 32) :
    BitVec.setWidth 32 (X86WP.Heap.putW (X86WP.Heap.putW x 0 .W32 u) 4 .W32 v >>> 32) = v := by
  apply BitVec.eq_of_toNat_eq
  have hu := u.isLt; have hv := v.isLt; have hx := x.isLt
  simp only [X86WP.Heap.putW, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Width.bytes] at *
  lia

/-- The CS words after one entry is written at entry `m`. -/
def cwNext (cw : List (BitVec 64)) (m : Nat) (W1 W2 W3 : BitVec 64) : List (BitVec 64) :=
  ((cw.set (3 * m) W1).set (3 * m + 1) W2).set (3 * m + 2) W3

theorem cts_cons (w0 : BitVec 64) (cw : List (BitVec 64)) (m : Nat) (W1 W2 W3 : BitVec 64) :
    (((w0 :: cw).set (3 * m + 1) W1).set (3 * m + 2) W2).set (3 * m + 3) W3 = w0 :: cwNext cw m W1 W2 W3 :=
  rfl

theorem getD_set_cons2 (w0 : BitVec 64) (cw : List (BitVec 64)) (m : Nat) (W1 : BitVec 64) :
    ((w0 :: cw).set (3 * m + 1) W1).getD (3 * m + 2) 0#64 = cw.getD (3 * m + 1) 0#64 := by
  show (w0 :: cw.set (3 * m) W1).getD (3 * m + 1 + 1) 0#64 = _
  rw [List.getD_cons_succ]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp

theorem getD_cons1 (w0 : BitVec 64) (cw : List (BitVec 64)) (m : Nat) :
    (w0 :: cw).getD (3 * m + 1) 0#64 = cw.getD (3 * m) 0#64 := rfl

theorem length_cwNext (cw : List (BitVec 64)) (m : Nat) (W1 W2 W3 : BitVec 64) :
    (cwNext cw m W1 W2 W3).length = cw.length := by
  simp [cwNext]

theorem getD_cwNext_lt {cw : List (BitVec 64)} {m j : Nat} {W1 W2 W3 : BitVec 64} (hj : j < 3 * m) :
    (cwNext cw m W1 W2 W3).getD j 0#64 = cw.getD j 0#64 := by
  simp only [cwNext, List.getD_eq_getElem?_getD, List.getElem?_set]
  have h1 : (3 * m + 2 = j) = False := by simp; lia
  have h2 : (3 * m + 1 = j) = False := by simp; lia
  have h3 : (3 * m = j) = False := by simp; lia
  simp [h1, h2, h3]

theorem getD_cwNext_at {cw : List (BitVec 64)} {m : Nat} {W1 W2 W3 : BitVec 64} (hl : 3 * m + 2 < cw.length) :
    (cwNext cw m W1 W2 W3).getD (3 * m) 0#64 = W1 ∧ (cwNext cw m W1 W2 W3).getD (3 * m + 1) 0#64 = W2 ∧
      (cwNext cw m W1 W2 W3).getD (3 * m + 2) 0#64 = W3 := by
  simp only [cwNext, List.getD_eq_getElem?_getD, List.getElem?_set]
  refine ⟨?_, ?_, ?_⟩
  · simp [show 3 * m < cw.length by lia]
  · simp [show 3 * m + 1 < cw.length by lia]
  · simp [show 3 * m + 2 < cw.length by lia]

theorem getD_take' {l : List (BitVec 64)} {j k : Nat} (hj : j < k) : (l.take k).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [hj]

theorem ents_step {a : IArgs T NC} {ents : List (CValH × Nat × Nat)} {cw : List (BitVec 64)} {n : Nat}
    (hn : cw.length = 3 * n) (hmn : ents.length < n) (he : EntsOK T a ents cw) {cv : CValH} {np nf : Nat}
    (hnm : @LT.lt Nat instLTNat cv.name (2 ^ 32)) (hty : @LT.lt Nat instLTNat cv.type (2 ^ 32))
    (hnf : nf < 2 ^ 32) {W3 : BitVec 64}
    (hl : LpsEnv a.a.E W3 cv.lps) (hlive : LiveE a.σ.store cv.type) (x1 x2 : BitVec 64) :
    EntsOK T a (ents ++ [(cv, np, nf)])
      (cwNext cw ents.length
        (X86WP.Heap.putW (X86WP.Heap.putW x1 0 .W32 (BitVec.ofNat 32 cv.name)) 4 .W32 (BitVec.ofNat 32 cv.type))
        (X86WP.Heap.putW (X86WP.Heap.putW x2 0 .W32 (BitVec.ofNat 32 nf)) 4 .W32 0#32) W3) := by
  obtain ⟨⟨hlen, hcs⟩, hlps, hlv⟩ := he
  have hlc := length_cwNext cw ents.length
    (X86WP.Heap.putW (X86WP.Heap.putW x1 0 .W32 (BitVec.ofNat 32 cv.name)) 4 .W32 (BitVec.ofNat 32 cv.type))
    (X86WP.Heap.putW (X86WP.Heap.putW x2 0 .W32 (BitVec.ofNat 32 nf)) 4 .W32 0#32) W3
  obtain ⟨g0, g1, g2⟩ := getD_cwNext_at (cw := cw) (m := ents.length)
    (W1 := X86WP.Heap.putW (X86WP.Heap.putW x1 0 .W32 (BitVec.ofNat 32 cv.name)) 4 .W32 (BitVec.ofNat 32 cv.type))
    (W2 := X86WP.Heap.putW (X86WP.Heap.putW x2 0 .W32 (BitVec.ofNat 32 nf)) 4 .W32 0#32) (W3 := W3) (by lia)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [List.length_take, List.length_map, List.length_append, List.length_singleton, hlc]
    lia
  · intro j hj
    simp only [List.length_map, List.length_append, List.length_singleton] at hj
    simp only [List.length_append, List.length_singleton]
    simp only [csName, csType, lo32, hi32]
    rw [getD_take' (by lia), getD_take' (by lia)]
    by_cases hjm : j < ents.length
    · rw [getD_cwNext_lt (by lia), getD_cwNext_lt (by lia)]
      have := hcs j (by simpa using hjm)
      simp only [csName, csType, lo32, hi32] at this
      rw [getD_take' (by lia), getD_take' (by lia)] at this
      simp only [List.getElem_map, List.getElem_append_left (by simpa using hjm)] at this ⊢
      exact this
    · have hje : j = ents.length := by lia
      subst hje
      rw [g0, g1, putW_lo32, putW_hi32, putW_lo32]
      simp only [List.getElem_map, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton, BitVec.toNat_ofNat]
      lia
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjm : j < ents.length
    · rw [getD_cwNext_lt (by lia), List.getElem_append_left hjm]
      exact hlps j hjm
    · have hje : j = ents.length := by lia
      subst hje
      rw [g2, List.getElem_append_right (Nat.le_refl _)]
      simpa using hl
  ·
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hlv c h
    · rw [List.mem_singleton.mp h]; exact hlive

end ConLecheX86.F2.Prove.F11.Nest.Ctn
