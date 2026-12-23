import ConLecheX86.Prove.Kept.ResWalkDefs
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.Fresh

/-! ## The node of a decoded handle -/

theorem viewE_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome = true) :
    ∃ v, st.viewE? h = some v := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? h with
  | none => simp [hv] at hd
  | some v => exact ⟨v, rfl⟩

theorem nodes_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases he : st.nodes[h]? with
  | none => simp [he] at hv
  | some ent =>
    rw [he] at hv
    simp only [Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    cases hn : ent.node <;> simp_all

/-! ## The arms of `crGo` at a node not visited -/

section Arms
variable {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {h : Handle} {vis : HSet}

theorem crGo_vis (hv : vis.contains h = true) : crGo st V lN lS {} h vis = some (true, vis) := by
  rw [crGo]; simp [hv]

theorem crGo_bvar {i : Nat} (hn : vis.contains h = false) (hv : st.viewE? h = some (.bvar i)) :
    crGo st V lN lS {} h vis = some (true, vis.insert h) := by
  rw [crGo]; simp [hn, hv]

theorem crGo_sort {u : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some (.sort u)) :
    crGo st V lN lS {} h vis = some (true, vis.insert h) := by
  rw [crGo]; simp [hn, hv]

theorem crGo_nat {w : Nat} (hn : vis.contains h = false) (hv : st.viewE? h = some (.natLit w)) :
    crGo st V lN lS {} h vis = if lN then some (true, vis.insert h) else some (false, vis) := by
  rw [crGo]; simp [hn, hv]

theorem crGo_str {w : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some (.strLit w)) :
    crGo st V lN lS {} h vis = if litFlagAt lS w then some (true, vis.insert h) else some (false, vis) := by
  rw [crGo]; simp [hn, hv]

theorem crGo_const {c : Handle} {us : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some (.const c us)) :
    crGo st V lN lS {} h vis =
      if (V.findV st c).isSome then some (true, vis.insert h) else some (false, vis) := by
  rw [crGo]; simp [hn, hv]

theorem crGo_fvar {i : Nat} {ty : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some (.fvar i ty))
    (hty : ty < h) :
    crGo st V lN lS {} h vis = seqW (crGo st V lN lS {} ty vis) fun vis => some (true, vis.insert h) := by
  rw [crGo]; simp [hn, hv, hty]

theorem crGo_proj {sn : Handle} {i : Nat} {e : Handle} (hn : vis.contains h = false)
    (hv : st.viewE? h = some (.proj sn i e)) (he : e < h) :
    crGo st V lN lS {} h vis =
      if (V.findV st sn).isSome then seqW (crGo st V lN lS {} e vis) fun vis => some (true, vis.insert h)
      else some (false, vis) := by
  rw [crGo]; simp [hn, hv, he]

/-- The binary nodes (`app`, `lam`, `forallE`): the same arm. -/
def Bin (v : NodeE) (f a : Handle) : Prop := v = .app f a ∨ v = .lam f a ∨ v = .forallE f a

theorem crGo_bin {v : NodeE} {f a : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some v)
    (hb : Bin v f a) (hf : f < h) (ha : a < h) :
    crGo st V lN lS {} h vis =
      seqW (crGo st V lN lS {} f vis) fun vis =>
        seqW (crGo st V lN lS {} a vis) fun vis => some (true, vis.insert h) := by
  rcases hb with rfl | rfl | rfl <;> (rw [crGo]; simp [hn, hv, hf, ha])

theorem crGo_let {ty w b : Handle} (hn : vis.contains h = false) (hv : st.viewE? h = some (.letE ty w b))
    (hty : ty < h) (hw : w < h) (hb : b < h) :
    crGo st V lN lS {} h vis =
      seqW (crGo st V lN lS {} ty vis) fun vis =>
        seqW (crGo st V lN lS {} w vis) fun vis =>
          seqW (crGo st V lN lS {} b vis) fun vis => some (true, vis.insert h) := by
  rw [crGo]; simp [hn, hv, hty, hw, hb]

end Arms

theorem seqW_true {σ : Type} {s : σ} {k : σ → Option (Bool × σ)} : seqW (some (true, s)) k = k s := rfl
theorem seqW_false {σ : Type} {s : σ} {k : σ → Option (Bool × σ)} : seqW (some (false, s)) k = some (false, s) :=
  rfl

end ConLecheX86.Prove.Kept.Fresh

namespace ConLecheX86.Prove.Kept.Fresh
open X86WP X86WP.Heap SepProp

/-- The stack area below a return cell `r` with 16 bytes of room: the `pushq` slot, the call's return slot and the
area left to a callee. -/
theorem area_split16 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 16) h]
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs := memRegion_split (r - BitVec.ofNat 64 16) 8 8 (by omega)
  rw [show (8 : Nat) + 8 = 16 by rfl] at hs
  have e8 : r - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hs, e8, e16, show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, sepConj_comm (memRegion (r - 16#64) 8),
    sepConj_assoc]

end ConLecheX86.Prove.Kept.Fresh

/-! ## The header word: tag, F_NRES, the mark -/

namespace ConLecheX86.Prove.Kept.Fresh
open X86WP X86WP.Heap SepProp

theorem tagOf_lt (v : Node) : tagOf v < 256 := by
  cases v with
  | e v => cases v <;> simp [tagOf]
  | l v => cases v <;> simp [tagOf]
  | n v => cases v <;> simp [tagOf]
  | _ => simp [tagOf]

theorem tag_eq {w : BitVec 64} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK w v hd r) :
    BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 (tagOf v) := by
  have ht := h.tag
  unfold fld at ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [Nat.pow_zero, Nat.div_one] at ht
  have : w.toNat % 2 ^ 8 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this, ht]
  exact (Nat.mod_eq_of_lt (by have := tagOf_lt v; omega)).symm

theorem bit10_set {w : BitVec 64} :
    (BitVec.setWidth 32 w &&& 1024#32 = 0#32) ↔ w.toNat.testBit 10 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 10) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at this
    have h1024 : (1024#32).getLsbD 10 = true := by decide
    rw [h1024, Bool.and_true] at this
    simpa [BitVec.getLsbD] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases hi10 : i = 10
    · subst hi10; simp [BitVec.getLsbD, h]
    · have : (1024#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (1024 : Nat) = 2 ^ 10 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm hi10]
      rw [this, Bool.and_false]

/-- The F_NRES test at a header: the bit is clear iff the node is in the R set. -/
theorem nres_clear {w : BitVec 64} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK w v hd r) :
    (BitVec.setWidth 32 w &&& 1024#32 = 0#32) ↔ r = true := by
  rw [bit10_set]
  have hn := h.nres
  rw [fld1_iff] at hn
  cases r <;> cases hb : w.toNat.testBit 10 <;> simp_all

/-- Clearing bit 10 keeps every other field of the header. -/
theorem fld_mark {w : BitVec 64} {lo n : Nat} (h : lo + n ≤ 10 ∨ 11 ≤ lo) :
    fld (w &&& ~~~1024#64) lo n = fld w lo n := by
  unfold fld
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and]
    have hne : i + lo ≠ 10 := by omega
    rw [BitVec.toNat_and, Nat.testBit_and]
    have : (~~~1024#64).toNat.testBit (i + lo) = true ∨ 64 ≤ i + lo := by
      by_cases h64 : i + lo < 64
      · left
        rw [← BitVec.getLsbD, BitVec.getLsbD_not]
        simp only [h64, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
        rw [show (1024 : Nat) = 2 ^ 10 by rfl, Nat.testBit_two_pow]; simp; omega
      · right; omega
    rcases this with h1 | h1
    · rw [h1, Bool.and_true]
    · have := w.isLt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h1)), Bool.false_and]
  · simp [hi]

theorem fld_mark_nres (w : BitVec 64) : fld (w &&& ~~~1024#64) 10 1 = 0 := by
  have : fld (w &&& ~~~1024#64) 10 1 = 1 ↔ (w &&& ~~~1024#64).toNat.testBit 10 = true := by
    rw [fld1_iff]
  have hb : (w &&& ~~~1024#64).toNat.testBit 10 = false := by
    rw [← BitVec.getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_not]; simp
  have hlt : fld (w &&& ~~~1024#64) 10 1 < 2 := by unfold fld; omega
  have h1 : ¬ fld (w &&& ~~~1024#64) 10 1 = 1 := by rw [fld1_iff, hb]; simp
  omega

theorem hdr_mark {w : BitVec 64} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK w v hd r) :
    HdrOK (w &&& ~~~1024#64) v hd true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fld_mark (by omega)]; exact h.tag
  · rw [fld_mark (by omega)]; exact h.fv
  · rw [fld_mark (by omega)]; exact h.lp
  · rw [fld_mark_nres]; simp
  · rw [fld_mark (by omega)]; exact h.lbr

/-! ## The words after a mark -/

/-! ## The children of a decoded node -/

theorem findV_res {st : Store} {r : HSet} {V : EnvV} {n : Handle} :
    V.findV { st with res := r } n = V.findV st n := rfl

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [opt2]

theorem opt3_isSome {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β} {c : Option γ}
    (h : (opt3 f a b c).isSome = true) : a.isSome = true ∧ b.isSome = true ∧ c.isSome = true := by
  cases a <;> cases b <;> cases c <;> simp_all [opt3]

theorem below_isSome {α : Type} {h c : Handle} {o : Option α} (hb : (below h c o).isSome = true) :
    c < h ∧ o.isSome = true := by
  unfold below at hb; split at hb <;> simp_all

theorem map_isSome' {α β : Type} {f : α → β} {o : Option α} (h : (o.map f).isSome = true) : o.isSome = true := by
  cases o <;> simp_all

theorem dec_bin {st : Store} {h : Handle} {v : NodeE} {f a : Handle} (hv : st.viewE? h = some v)
    (hb : Bin v f a) (hd : (st.decodeE h).isSome = true) :
    f < h ∧ a < h ∧ (st.decodeE f).isSome = true ∧ (st.decodeE a).isSome = true := by
  rw [Store.decodeE, hv] at hd
  rcases hb with rfl | rfl | rfl <;>
  · simp only at hd
    split at hd
    · split at hd
      · rename_i h1 h2; exact ⟨h1, h2, opt2_isSome hd⟩
      · simp at hd
    · simp at hd

theorem dec_let {st : Store} {h ty w b : Handle} (hv : st.viewE? h = some (.letE ty w b))
    (hd : (st.decodeE h).isSome = true) :
    ty < h ∧ w < h ∧ b < h ∧ (st.decodeE ty).isSome = true ∧ (st.decodeE w).isSome = true ∧
      (st.decodeE b).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · split at hd
      · rename_i h1 h2 h3; exact ⟨h1, h2, h3, opt3_isSome hd⟩
      · simp at hd
    · simp at hd
  · simp at hd

theorem dec_fvar {st : Store} {h : Handle} {i : Nat} {ty : Handle} (hv : st.viewE? h = some (.fvar i ty))
    (hd : (st.decodeE h).isSome = true) : ty < h ∧ (st.decodeE ty).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  split at hd
  · rename_i h1; exact ⟨h1, map_isSome' hd⟩
  · simp at hd

theorem dec_const {st : Store} {h c us : Handle} (hv : st.viewE? h = some (.const c us))
    (hd : (st.decodeE h).isSome = true) : c < h ∧ (st.decodeN c).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  exact below_isSome (opt2_isSome hd).1

theorem dec_proj {st : Store} {h sn : Handle} {i : Nat} {e : Handle} (hv : st.viewE? h = some (.proj sn i e))
    (hd : (st.decodeE h).isSome = true) :
    e < h ∧ sn < h ∧ (st.decodeN sn).isSome = true ∧ (st.decodeE e).isSome = true := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  split at hd
  · rename_i h1
    have := opt2_isSome hd
    exact ⟨h1, (below_isSome this.1).1, (below_isSome this.1).2, this.2⟩
  · simp at hd

/-- A name node of a decoded name handle, of 3 or more words. -/
theorem name_node {st : Store} {n : Handle} (hd : (st.decodeN n).isSome = true) :
    ∃ ent, st.nodes[n]? = some ent ∧ 3 ≤ ent.node.words := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? n with
  | none => rw [hv] at hd; simp at hd
  | some v =>
    unfold Store.viewN? Store.node? at hv
    cases he : st.nodes[n]? with
    | none => rw [he] at hv; simp at hv
    | some ent =>
      rw [he] at hv
      refine ⟨ent, rfl, ?_⟩
      simp only [Option.map_some] at hv
      cases hn : ent.node with
      | n v' => cases v' <;> simp [Node.words]
      | _ => rw [hn] at hv; simp at hv

/-- The tag compare of the dispatch: the node's tag is the constant. -/
theorem tag_of {w : BitVec 64} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK w v hd r) {k : Nat} (hk32 : k < 2 ^ 32)
    (hk : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 k) : tagOf v = k := by
  rw [tag_eq h] at hk
  have := congrArg BitVec.toNat hk
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by have := tagOf_lt v; omega), Nat.mod_eq_of_lt hk32] at this
  exact this

/-! ## Words the walk keeps -/

/-! ## The halves of a packed word -/

/-! ## The tests of the literal word and of a name word -/

theorem lit_bit0 {w : BitVec 64} : (BitVec.setWidth 32 w &&& 1#32 = 0#32) ↔ w.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; simpa using h
    · have : (1#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm h0]
      rw [this, Bool.and_false]

theorem lit_bit1 {w : BitVec 64} : (BitVec.setWidth 32 w &&& 2#32 = 0#32) ↔ w.getLsbD 1 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 1) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h0 : i = 1
    · subst h0; simpa using h
    · have : (2#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (2 : Nat) = 2 ^ 1 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm h0]
      rw [this, Bool.and_false]

end ConLecheX86.Prove.Kept.Fresh
