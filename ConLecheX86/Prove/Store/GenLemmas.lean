import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Store.HotLemmas
import ConLecheX86.M1.Link

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable {st : Store}

/-! ## The walk -/

theorem GenImg.walk_lt (t : GenImg) (x d : Nat) : t.walk x d < t.n := by
  unfold GenImg.walk GenImg.n
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem GenImg.walk_succ (t : GenImg) (x d : Nat) : t.walk x (d + 1) = (t.walk x d + 1) % t.n := by
  unfold GenImg.walk
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem GenImg.home_lt (t : GenImg) (v : Node) (h1 : 1 ≤ t.lg) (h2 : t.lg ≤ 56) : t.home v < t.n := by
  unfold GenImg.home GenImg.n
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have e : t.lg + (64 - t.lg) = 64 := by omega
  rw [e]
  exact BitVec.isLt _

theorem GenImg.put_n (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).n = t.n := rfl
theorem GenImg.put_walk (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).walk = t.walk := rfl
theorem GenImg.put_home (t : GenImg) (i : Nat) (w : BitVec 64) : (t.put i w).home = t.home := rfl

theorem GenImg.put_slot_self (t : GenImg) {i : Nat} {w : BitVec 64} (hi : i < t.slots.length) :
    (t.put i w).slot i = w := by
  unfold GenImg.slot GenImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

theorem GenImg.put_slot_ne (t : GenImg) {i j : Nat} {w : BitVec 64} (hij : j ≠ i) :
    (t.put i w).slot j = t.slot j := by
  unfold GenImg.slot GenImg.put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hij)]

/-! ## Slot words -/

theorem hash32_lt (v : Node) : hash32 v < 2 ^ 32 := by
  unfold hash32
  have := Nat.mod_lt ((genH64 v).toNat / 2 ^ 32) (show 0 < 2 ^ 31 by decide)
  split <;> omega

/-- The class bit of a slot word: bit 31 of `hash32` is set iff the node is a chunk. -/
theorem hash32_class (v : Node) : (hash32 v / 2 ^ 31 = 1) = (genVar v = true) := by
  unfold hash32
  have := Nat.mod_lt ((genH64 v).toNat / 2 ^ 32) (show 0 < 2 ^ 31 by decide)
  cases hv : genVar v
  · simp only [Bool.false_eq_true, ite_false, eq_iff_iff, iff_false]
    omega
  · simp only [ite_true, eq_iff_iff, iff_true]
    omega

theorem slotWord_toNat {v : Node} {h : Nat} (hh : h < 2 ^ 32) :
    (slotWord v h).toNat = hash32 v + h * 2 ^ 32 := by
  have := hash32_lt v
  unfold slotWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem slotWord_low {v : Node} {h : Nat} (hh : h < 2 ^ 32) : (slotWord v h).toNat % 2 ^ 32 = hash32 v := by
  have := hash32_lt v
  rw [slotWord_toNat hh]
  omega

theorem slotWord_hdl {v : Node} {h : Nat} (hh : h < 2 ^ 32) : (slotWord v h).toNat / 2 ^ 32 = h := by
  have := hash32_lt v
  rw [slotWord_toNat hh]
  omega

theorem slotWord_ne_zero {v : Node} {h : Nat} (h1 : 1 ≤ h) (hh : h < 2 ^ 32) : slotWord v h ≠ 0#64 := by
  intro h0
  have e := congrArg BitVec.toNat h0
  rw [slotWord_toNat hh] at e
  simp only [BitVec.toNat_ofNat] at e
  omega

/-! ## Fixed nodes: the key words decide the node -/

/-- Two fixed T_GEN nodes with the same tag, word 1 and (when key) word 3 are equal, when their numeric fields
and children are in range (true of live nodes and of the nodes the makers hand over). -/
def FixBounds (v : Node) : Prop :=
  match v with
  | .e (.fvar i ty) => i < 2 ^ 32 ∧ ty < 2 ^ 32
  | .e (.sort u) => u < 2 ^ 32
  | .e (.const n us) => n < 2 ^ 32 ∧ us < 2 ^ 32
  | .e (.letE t w b) => t < 2 ^ 32 ∧ w < 2 ^ 32 ∧ b < 2 ^ 32
  | .e (.natLit n) => n < 2 ^ 64
  | .e (.strLit w) => w < 2 ^ 33
  | .e (.proj sn i e) => sn < 2 ^ 32 ∧ i < 2 ^ 64 ∧ e < 2 ^ 32
  | .l (.succ u) => u < 2 ^ 32
  | .l (.max u w) | .l (.imax u w) => u < 2 ^ 32 ∧ w < 2 ^ 32
  | .l (.param n) => n < 2 ^ 32
  | .n (.str p s) => p < 2 ^ 32 ∧ s < 2 ^ 32
  | .n (.num p k) => p < 2 ^ 32 ∧ k < 2 ^ 64
  | _ => True

/-- (helper) The fixed node with tag `t`, word 1 `w1` and word 3 `w3`: the inverse of the key words on the
fixed nodes in range (`fixDec_eq`). -/
def fixDec (t : Nat) (w1 w3 : BitVec 64) : Node :=
  if t = 2 then .e (.fvar (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32))
  else if t = 3 then .e (.sort (w1.toNat % 2 ^ 32))
  else if t = 4 then .e (.const (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32))
  else if t = 8 then .e (.letE (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32) (w3.toNat % 2 ^ 32))
  else if t = 9 then .e (.natLit w1.toNat)
  else if t = 10 then .e (.strLit w1.toNat)
  else if t = 11 then .e (.proj (w1.toNat % 2 ^ 32) w3.toNat (w1.toNat / 2 ^ 32))
  else if t = 17 then .l (.succ (w1.toNat % 2 ^ 32))
  else if t = 18 then .l (.max (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32))
  else if t = 19 then .l (.imax (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32))
  else if t = 20 then .l (.param (w1.toNat % 2 ^ 32))
  else if t = 24 then .n .anonymous
  else if t = 25 then .n (.str (w1.toNat % 2 ^ 32) (w1.toNat / 2 ^ 32))
  else if t = 26 then .n (.num (w1.toNat % 2 ^ 32) w3.toNat)
  else .l .zero

theorem fixDec_eq {v : Node} (hf : genFixed v = true) (hb : FixBounds v) (w3 : BitVec 64)
    (h3 : genKey3 v = true → w3 = genW3 v) : fixDec (tagOf v) (genW1 v) w3 = v := by
  rcases v with ((_|⟨i, ty⟩|u|⟨n, us⟩|_|_|_|⟨a, b, c⟩|n|s|⟨sn, i, e⟩)|(_|u|⟨u, w⟩|⟨u, w⟩|n)|us|
      (_|⟨p, s⟩|⟨p, k⟩)|x) <;>
    simp only [genFixed, Bool.false_eq_true, decide_eq_true_eq] at hf <;>
    simp only [FixBounds] at hb <;>
    simp only [genKey3, genW3, Bool.false_eq_true, false_implies, true_implies] at h3 <;>
    simp [tagOf, genW1, fixDec, pack, h3] <;> (try simp only [Handle] at *) <;> omega

/-- (helper, before `fix_inj`) The tag says whether word 3 is key. -/
theorem gen_key3_of_tag {v v' : Node} (hf : genFixed v' = true) (htag : tagOf v' = tagOf v)
    (hk : genKey3 v = true) : genKey3 v' = true := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp only [genKey3, Bool.false_eq_true] at hk <;>
    rcases v' with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp_all [tagOf, genFixed, genKey3]

theorem fix_inj {v v' : Node} (hf : genFixed v = true) (hf' : genFixed v' = true) (hb : FixBounds v)
    (hb' : FixBounds v') (htag : tagOf v' = tagOf v) (h1 : genW1 v' = genW1 v)
    (h3 : genKey3 v = true → genW3 v' = genW3 v) : v' = v := by
  have h3' : genKey3 v' = true → genW3 v = genW3 v' := fun hk' =>
    (h3 (gen_key3_of_tag hf htag.symm hk')).symm
  calc v' = fixDec (tagOf v') (genW1 v') (genW3 v) := (fixDec_eq hf' hb' _ h3').symm
    _ = fixDec (tagOf v) (genW1 v) (genW3 v) := by rw [htag, h1]
    _ = v := fixDec_eq hf hb _ (fun _ => rfl)

/-- (helper) A fixed node that fits and whose children are below `2^32` is in range. -/
theorem fixBounds_of {v : Node} (hf : genFixed v = true) (hfit : v.fits = true)
    (hk : ∀ c ∈ v.kids, c < 2 ^ 32) : FixBounds v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
    simp_all [FixBounds, genFixed, Node.fits, Node.kids]
  rename_i w
  unfold litKid at hk
  split at hk <;> simp only [byteMark, Handle] at * <;> omega

theorem fixBounds_of_live (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hf : genFixed v = true) : FixBounds v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hb := handle_bounds hwf hv
  have hk := ConLecheX86.Link.decodes_kids_lt hv (hwf.decodes h ent hent)
  apply fixBounds_of hf (hwf.fits h ent hent)
  intro c hc
  have := hk c hc
  simp only [Handle] at *
  omega

/-- A FIXED node whose children decode and that fits is in range. (Hypothesis `hf` added, as for
`fixBounds_of_live`.) -/
theorem fixBounds_of_kids (hwf : st.WF) {v : Node} (hk : st.KidsOK v) (hfit : v.fits = true)
    (hf : genFixed v = true) : FixBounds v := by
  apply fixBounds_of hf hfit
  intro c hc
  have hs := ConLecheX86.Link.kidsOK_present hk c hc
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hs
  have h1 := hwf.span c ent hent
  have h2 := Node.words_pos ent.node
  have h3 := hwf.top_le
  have h4 := hwf.cap_le
  simp only [Handle] at *
  omega

theorem genKey3_words {v : Node} (hk : genKey3 v = true) : v.words = 4 :=
  gen_key3_words hk

theorem genFixed_words {v : Node} (hf : genFixed v = true) : v.words = 3 ∨ v.words = 4 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [genFixed, Node.words]

theorem genKey3_of_tag {v v' : Node} (hf : genFixed v' = true) (htag : tagOf v' = tagOf v)
    (hk : genKey3 v = true) : genKey3 v' = true :=
  gen_key3_of_tag hf htag hk

/-! ## The probe of a fixed node: hit, next, miss -/

/-- The arena words after the miss path of `st_gen_fix` at `c` (header, word 1, cache word 0, word 3). -/
def fixWs (ws : List (BitVec 64)) (c : Nat) (v : Node) (w : BitVec 64) : List (BitVec 64) :=
  let l := ((ws.set c w).set (c + 1) (genW1 v)).set (c + 2) 0#64
  if v.words = 4 then l.set (c + 3) (genW3 v) else l

/-- The arena image after the miss path. -/
def fixImg (img : StoreImg) (v : Node) (w : BitVec 64) : StoreImg :=
  { img with ws := fixWs img.ws img.top v w, top := img.top + v.words }

/-- (helper) `(w ||| x·2^32).toNat` when `w` fits in 32 bits. -/
theorem toNat_or_high {w : BitVec 64} (hlt : w.toNat < 2 ^ 32) {x : Nat} (hx : x < 2 ^ 32) :
    (w ||| BitVec.ofNat 64 (x * 2 ^ 32)).toNat = w.toNat + x * 2 ^ 32 := by
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e := Nat.shiftLeft_add_eq_or_of_lt hlt x
  rw [Nat.shiftLeft_eq] at e
  rw [Nat.or_comm, ← e]
  omega

/-- (helper) A field in the low 32 bits is not changed by setting the high half. -/
theorem fld_or_high {w : BitVec 64} (hlt : w.toNat < 2 ^ 32) {x : Nat} (hx : x < 2 ^ 32) (lo n : Nat)
    (hlo : lo + n ≤ 32) : fld (w ||| BitVec.ofNat 64 (x * 2 ^ 32)) lo n = fld w lo n := by
  unfold fld
  rw [toNat_or_high hlt hx]
  have e1 : x * 2 ^ 32 = 2 ^ lo * (x * 2 ^ (32 - lo)) := by
    rw [Nat.mul_comm (2 ^ lo), Nat.mul_assoc, ← Nat.pow_add, show 32 - lo + lo = 32 by omega]
  have e2 : x * 2 ^ (32 - lo) = 2 ^ n * (x * 2 ^ (32 - lo - n)) := by
    rw [Nat.mul_comm (2 ^ n), Nat.mul_assoc, ← Nat.pow_add, show 32 - lo - n + n = 32 - lo by omega]
  rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos lo), e2, Nat.add_mul_mod_self_left]

theorem HdrOK.or_high {w : BitVec 64} {v : Node} {hd : Hdr} {res : Bool} (hlt : w.toNat < 2 ^ 32)
    (h : HdrOK w v hd res) (x : Nat) (hx : x < 2 ^ 32) :
    HdrOK (w ||| BitVec.ofNat 64 (x * 2 ^ 32)) v hd res := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fld_or_high hlt hx 0 8 (by omega)]; exact h1
  · rw [fld_or_high hlt hx 8 1 (by omega)]; exact h2
  · rw [fld_or_high hlt hx 9 1 (by omega)]; exact h3
  · rw [fld_or_high hlt hx 10 1 (by omega)]; exact h4
  · rw [fld_or_high hlt hx 16 16 (by omega)]; exact h5

theorem NatBitOK.or_high {w : BitVec 64} {v : Node} (hlt : w.toNat < 2 ^ 32) (h : NatBitOK w v) (x : Nat)
    (hx : x < 2 ^ 32) : NatBitOK (w ||| BitVec.ofNat 64 (x * 2 ^ 32)) v := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp only [NatBitOK] at h ⊢
  rw [fld_or_high hlt hx 11 1 (by omega)]
  exact h

/-- (helper) A fixed node is no key of the hot tables. -/
theorem keys_none_of_fixed {v : Node} (hf : genFixed v = true) :
    keyApp v = none ∧ keyLam v = none ∧ keyPi v = none := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genFixed, keyApp, keyLam, keyPi]

end ConLecheX86.Prove.Store
