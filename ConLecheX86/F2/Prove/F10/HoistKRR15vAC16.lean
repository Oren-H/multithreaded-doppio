import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistPUC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

theorem x15v_gsK (fw : List (BitVec 64)) (v : BitVec 64) {i j : Nat} (h : i ≠ j) :
    (fw.set i v).getD j 0 = fw.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem x15v_gs_selfK (fw : List (BitVec 64)) (v : BitVec 64) {i : Nat} (h : i < fw.length) :
    (fw.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

theorem x15v_st32K (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_hi32K {wd : BitVec 64} {gen : Nat} (hg : gen < 2 ^ 32)
    (h : wd >>> 32 = BitVec.ofNat 64 gen) : hi32 wd = gen := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h2
  unfold hi32
  omega

theorem x15v_hi32_neK {wd : BitVec 64} {gen : Nat} (hg : gen < 2 ^ 32)
    (h : (wd >>> 32 == BitVec.ofNat 64 gen) = false) : hi32 wd ≠ gen := by
  intro he
  have : wd >>> 32 = BitVec.ofNat 64 gen := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    unfold hi32 at he
    omega
  simp [this] at h

theorem x15v_lo32K {wd : BitVec 64} {e : Nat} (he : e < 2 ^ 32)
    (h : BitVec.setWidth 32 wd = BitVec.setWidth 32 (BitVec.ofNat 64 e)) : lo32 wd = e := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  unfold lo32
  omega

theorem x15v_lo32_neK {wd : BitVec 64} {e : Nat} (he : e < 2 ^ 32)
    (h : (BitVec.setWidth 32 wd == BitVec.setWidth 32 (BitVec.ofNat 64 e)) = false) :
    lo32 wd ≠ e := by
  intro hq
  have : BitVec.setWidth 32 wd = BitVec.setWidth 32 (BitVec.ofNat 64 e) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold lo32 at hq
    omega
  simp [this] at h

theorem x15v_vEnc_toNatK {gen e : Nat} (hg : gen < 2 ^ 32) (he : e < 2 ^ 32) :
    (vEnc gen e).toNat = e + gen * 2 ^ 32 := by
  unfold vEnc
  rw [BitVec.toNat_ofNat]
  have h : gen * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `movq %r9, %rsi; shlq $32, %rsi; orq %rdx, %rsi`. -/
theorem x15v_or_shiftK {y z : BitVec 64} {gen e : Nat} (hg : gen < 2 ^ 32) (he : e < 2 ^ 32)
    (hy : y.toNat = gen) (hz : z.toNat = e) : y <<< 32 ||| z = vEnc gen e := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hy, hz, x15v_vEnc_toNatK hg he, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show gen * 2 ^ 32 < 2 ^ 64 from by
      have h : gen * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
      omega),
    Nat.mul_comm gen (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt he]
  omega

/-- `addq $1, %rax; andq 88(%rsp), %rax`: the next probe slot. -/
theorem x15v_maskK (p v : Nat) (hp : p + 1 < 2 ^ 64) (hv : 2 ^ v ≤ 2 ^ 64) :
    BitVec.ofNat 64 p + 1#64 &&& BitVec.ofNat 64 (2 ^ v - 1) =
      BitVec.ofNat 64 ((p + 1) % 2 ^ v) := by
  have h1 : (BitVec.ofNat 64 p + 1#64).toNat = p + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 (2 ^ v - 1)).toNat = 2 ^ v - 1 := by
    rw [BitVec.toNat_ofNat]; omega
  have h3 : (p + 1) % 2 ^ v < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos v)) hv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, h1, h2, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `movq 56(%rsp), %rcx; shrq %cl, %rax`: the shift count of IX's home slot. -/
theorem x15v_shamtK {lg : Nat} (h1 : 10 ≤ lg) (h2 : lg ≤ 31) :
    (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - lg))).toNat &&& 63 = 64 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- IX's home slot of `n` (the probe at `0`). -/
theorem x15v_homeK (n lg : Nat) (h1 : 10 ≤ lg) (h2 : lg ≤ 31) :
    (11400714819323198485#64 * BitVec.ofNat 64 n) >>> (64 - lg) =
      BitVec.ofNat 64 (probeAt lg n 0) := by
  rw [probeAt_zero lg n (by omega)]
  have hlt : homeOf lg n < 2 ^ lg := homeOf_lt lg n (by omega)
  have hp : (2 : Nat) ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) h2
  have hh : homeOf lg n = (11400714819323198485#64 * BitVec.ofNat 64 n).toNat / 2 ^ (64 - lg) := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, ← hh]
  omega

theorem x15v_tagEUK (wd : BitVec 32) (c : Nat) (hc : c < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 wd) = BitVec.ofNat 32 c) : wd.toNat % 256 = c := by
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  omega

theorem x15v_beq_falseK {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro he
  have hq : a = b := BitVec.eq_of_toNat_eq he
  simp [hq] at h

theorem x15v_ult_falseK {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h
  omega

theorem x15v_add1K (c : Nat) (h : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_add2K (c : Nat) (h : c + 2 < 2 ^ 64) :
    BitVec.ofNat 64 c + 2#64 = BitVec.ofNat 64 (c + 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (2#64 : BitVec 64).toNat = 2 := rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_add3K (c : Nat) (h : c + 3 < 2 ^ 64) :
    BitVec.ofNat 64 c + 3#64 = BitVec.ofNat 64 (c + 3) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_sub1'K (c : Nat) (h1 : 1 ≤ c) (h : c < 2 ^ 64) :
    BitVec.ofNat 64 c - 1#64 = BitVec.ofNat 64 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_sub2'K (c : Nat) (h1 : 2 ≤ c) (h : c < 2 ^ 64) :
    BitVec.ofNat 64 c - 2#64 = BitVec.ofNat 64 (c - 2) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (2#64 : BitVec 64).toNat = 2 := rfl
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_sub3'K (c : Nat) (h1 : 3 ≤ c) (h : c < 2 ^ 64) :
    BitVec.ofNat 64 c - 3#64 = BitVec.ofNat 64 (c - 3) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (3#64 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ### Addresses on the walk stack -/

theorem x15v_toNat4K (b : BitVec 64) (q : Nat) (h : 4 ≤ q) (hq : q < 2 ^ 64) :
    (b + BitVec.ofNat 64 q - 4#64 - b).toNat = q - 4 := by
  have e : ∀ (P C : BitVec 64), b + P - C - b = P - C := by intro P C; bv_omega
  have hx : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [e, BitVec.toNat_sub, hx, BitVec.toNat_ofNat]
  omega

theorem x15v_toNat8K (b : BitVec 64) (q : Nat) (h : 8 ≤ q) (hq : q < 2 ^ 64) :
    (b + BitVec.ofNat 64 q - 8#64 - b).toNat = q - 8 := by
  have e : ∀ (P C : BitVec 64), b + P - C - b = P - C := by intro P C; bv_omega
  have hx : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [e, BitVec.toNat_sub, hx, BitVec.toNat_ofNat]
  omega

theorem x15v_toNat12K (b : BitVec 64) (q : Nat) (h : 12 ≤ q) (hq : q < 2 ^ 64) :
    (b + BitVec.ofNat 64 q - 12#64 - b).toNat = q - 12 := by
  have e : ∀ (P C : BitVec 64), b + P - C - b = P - C := by intro P C; bv_omega
  have hx : (12#64 : BitVec 64).toNat = 12 := rfl
  rw [e, BitVec.toNat_sub, hx, BitVec.toNat_ofNat]
  omega

/-! ### The node views -/

theorem x15v_v_appK {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v with
  | app f a => exact ⟨f, a, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_lamK {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v with
  | lam ty b => exact ⟨ty, b, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_piK {v : NodeE} (h : tagOf (.e v) = 7) : ∃ ty b, v = .forallE ty b := by
  cases v with
  | forallE ty b => exact ⟨ty, b, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_letK {v : NodeE} (h : tagOf (.e v) = 8) : ∃ ty vv b, v = .letE ty vv b := by
  cases v with
  | letE ty vv b => exact ⟨ty, vv, b, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_constK {v : NodeE} (h : tagOf (.e v) = 4) : ∃ n us, v = .const n us := by
  cases v with
  | const n us => exact ⟨n, us, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_projK {v : NodeE} (h : tagOf (.e v) = 11) : ∃ sn i xx, v = .proj sn i xx := by
  cases v with
  | proj sn i xx => exact ⟨sn, i, xx, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_v_fvarK {v : NodeE} (h : tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v with
  | fvar i ty => exact ⟨i, ty, rfl⟩
  | _ => simp [tagOf] at h

theorem x15v_entryK {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v) :
    ∃ ent, st.nodes[e]? = some ent ∧ ent.node = .e v := by
  simp only [Store.viewE?, Store.node?] at hv
  cases h : st.nodes[e]? with
  | none => simp [h] at hv
  | some ent =>
    rw [h] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    simp only [Option.map_some]
    generalize ent.node = nd
    cases nd <;> simp

/-- An fvar's index fits in 32 bits (`Node.fits`). -/
theorem x15v_fvar_ltK {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {e : Handle} {i : Nat}
    {ty : Handle} (hv : st.viewE? e = some (.fvar i ty)) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, hnode⟩ := x15v_entryK hv
  have h := hok.wf.fits e ent hent
  rw [hnode] at h
  simpa [Node.fits] using h

/-- A constant's name and level list are smaller than the node (`below`). -/
theorem x15v_dec_constK {st : Store} {e n us : Handle} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.const n us)) : n < e ∧ us < e := by
  rw [Store.decodeE, hv] at hd
  simp only at hd
  by_cases h1 : n < e
  · by_cases h2 : us < e
    · exact ⟨h1, h2⟩
    · exfalso
      have hz : below e us (st.decodeLs us) = none := by simp [below, h2]
      rw [hz] at hd
      cases hx : below e n (st.decodeN n) <;> rw [hx] at hd <;> simp [opt2] at hd
  · exfalso
    have hz : below e n (st.decodeN n) = none := by simp [below, h1]
    rw [hz] at hd
    simp [opt2] at hd

/-- A projection's structure name is smaller than the node (`below`). -/
theorem x15v_dec_proj_snK {st : Store} {e sn xx : Handle} {i : Nat} (hd : (st.decodeE e).isSome)
    (hv : st.viewE? e = some (.proj sn i xx)) : sn < e := by
  rw [Store.decodeE, hv] at hd
  simp only [below] at hd
  by_cases h1 : xx < e
  · by_cases h2 : sn < e
    · exact h2
    · simp [h1, h2, opt2] at hd
  · simp [h1] at hd

/-! ### The walk's one step, as an equation on `walkF` -/

theorem x15v_wseenK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e : Handle}
    (L : List Handle) (hs : seen.contains e = true) :
    walkF st (seen, acc) (e :: L) = walkF st (seen, acc) L := by
  rw [walkF_cons, usedGoH_seen st hs]

theorem x15v_wleafK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e : Handle}
    {v : NodeE} (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some v)
    (hk : tagOf (.e v) ≠ 4 ∧ tagOf (.e v) ≠ 5 ∧ tagOf (.e v) ≠ 6 ∧ tagOf (.e v) ≠ 7 ∧
      tagOf (.e v) ≠ 8 ∧ tagOf (.e v) ≠ 11 ∧ tagOf (.e v) ≠ 2) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) L := by
  rw [walkF_cons, usedGoH_leaf st hs hv hk]

theorem x15v_wappK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e f a : Handle}
    (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some (.app f a))
    (hf : f < e) (ha : a < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) (f :: a :: L) := by
  rw [walkF_cons, usedGoH_app st hs hv hf ha, ← walkF_append]
  rfl

theorem x15v_wlamK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e ty b : Handle}
    (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some (.lam ty b))
    (hty : ty < e) (hb : b < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) (ty :: b :: L) := by
  rw [walkF_cons, usedGoH_lam st hs hv hty hb, ← walkF_append]
  rfl

theorem x15v_wpiK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e ty b : Handle}
    (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some (.forallE ty b))
    (hty : ty < e) (hb : b < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) (ty :: b :: L) := by
  rw [walkF_cons, usedGoH_pi st hs hv hty hb, ← walkF_append]
  rfl

theorem x15v_wletK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e ty vv b : Handle}
    (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some (.letE ty vv b))
    (hty : ty < e) (hvv : vv < e) (hb : b < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) (ty :: vv :: b :: L) := by
  rw [walkF_cons, usedGoH_let st hs hv hty hvv hb, ← walkF_append]
  rfl

theorem x15v_wfvarK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e : Handle}
    {i : Nat} {ty : Handle} (L : List Handle) (hs : seen.contains e = false)
    (hv : st.viewE? e = some (.fvar i ty)) (hty : ty < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc) (ty :: L) := by
  rw [walkF_cons, usedGoH_fvar st hs hv hty, ← walkF_append]
  rfl

theorem x15v_wconstK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle) {e n us : Handle}
    (L : List Handle) (hs : seen.contains e = false) (hv : st.viewE? e = some (.const n us)) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc.push n) L := by
  rw [walkF_cons, usedGoH_const st hs hv]

theorem x15v_wprojK (st : Store) (seen : Std.HashSet Handle) (acc : Array Handle)
    {e sn xx : Handle} {i : Nat} (L : List Handle) (hs : seen.contains e = false)
    (hv : st.viewE? e = some (.proj sn i xx)) (hx : xx < e) :
    walkF st (seen, acc) (e :: L) = walkF st (seen.insert e, acc.push sn) (xx :: L) := by
  rw [walkF_cons, usedGoH_proj st hs hv hx, ← walkF_append]
  rfl

theorem x15v_gs1K (fw : List (BitVec 64)) (a : BitVec 64) {j : Nat} (h23 : j ≠ 23) :
    (fw.set 23 a).getD j 0 = fw.getD j 0 := x15v_gsK _ _ (Ne.symm h23)

theorem x15v_gs3K (fw : List (BitVec 64)) (a b c : BitVec 64) {j : Nat} (h17 : j ≠ 17)
    (h22 : j ≠ 22) (h23 : j ≠ 23) :
    (((fw.set 23 a).set 17 b).set 22 c).getD j 0 = fw.getD j 0 := by
  rw [x15v_gsK _ _ (Ne.symm h22), x15v_gsK _ _ (Ne.symm h17), x15v_gsK _ _ (Ne.symm h23)]

/-! ### The same, with the default of a frame-word read (`0#64`, not `0`) -/

theorem x15v_gsBK (fw : List (BitVec 64)) (v : BitVec 64) {i j : Nat} (h : i ≠ j) :
    (fw.set i v).getD j 0#64 = fw.getD j 0#64 := x15v_gsK fw v h

theorem x15v_gsB1K (fw : List (BitVec 64)) (a : BitVec 64) {j : Nat} (h23 : j ≠ 23) :
    (fw.set 23 a).getD j 0#64 = fw.getD j 0#64 := x15v_gsK _ _ (Ne.symm h23)

/-- The walk stack's top after a push of `c` cells. -/
theorem x15v_r13s4K (a : BitVec 64) (p : Nat) (h1 : 1 ≤ p) (hp : 4 * p < 2 ^ 64) :
    a + BitVec.ofNat 64 (4 * p) - 4#64 = a + BitVec.ofNat 64 (4 * (p - 1)) := by
  have e : ∀ (P C : BitVec 64), a + P - C = a + (P - C) := by intro P C; bv_omega
  have hx : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_r13s8K (a : BitVec 64) (p : Nat) (h1 : 2 ≤ p) (hp : 4 * p < 2 ^ 64) :
    a + BitVec.ofNat 64 (4 * p) - 8#64 = a + BitVec.ofNat 64 (4 * (p - 2)) := by
  have e : ∀ (P C : BitVec 64), a + P - C = a + (P - C) := by intro P C; bv_omega
  have hx : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_r13s12K (a : BitVec 64) (p : Nat) (h1 : 3 ≤ p) (hp : 4 * p < 2 ^ 64) :
    a + BitVec.ofNat 64 (4 * p) - 12#64 = a + BitVec.ofNat 64 (4 * (p - 3)) := by
  have e : ∀ (P C : BitVec 64), a + P - C = a + (P - C) := by intro P C; bv_omega
  have hx : (12#64 : BitVec 64).toNat = 12 := rfl
  rw [e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem x15v_div4K (n : Nat) : 4 * n / 4 = n := by omega

theorem x15v_none_lenK : (none : Option Handle).toList.length = 0 := rfl

theorem x15v_some_lenK (a : Handle) : (some a).toList.length = 1 := rfl

/-- The image with new frame words, VIS and walk stack. -/
abbrev x15v_wfK (im : FImg) (fw : List (BitVec 64)) (vs : List (BitVec 64)) (sk : List (BitVec 32)) :
    FImg := ⟨fw, im.ixs, im.ts, im.os, vs, sk, im.cs⟩

variable [XHost]

theorem x15v_weq_headK {x : HArgs hoistV} {k : Nat} {seen : Std.HashSet Handle} {acc : Array Handle}
    {e : Handle} {L : List Handle} (h : WalkEq x k seen acc (e :: L)) :
    (x.st.decodeE e).isSome ∧ ∀ hh ∈ L, (x.st.decodeE hh).isSome :=
  ⟨h.2 e (List.mem_cons_self ..), fun hh hm => h.2 hh (List.mem_cons_of_mem _ hm)⟩

theorem x15v_weq_mkK {x : HArgs hoistV} {k : Nat} {seen seen' : Std.HashSet Handle}
    {acc acc' : Array Handle} {e : Handle} {L L' : List Handle} (h : WalkEq x k seen acc (e :: L))
    (heq : walkF x.st (seen, acc) (e :: L) = walkF x.st (seen', acc') L')
    (hdec : ∀ hh ∈ L', (x.st.decodeE hh).isSome) : WalkEq x k seen' acc' L' :=
  ⟨h.1.trans (congrArg Prod.snd heq), hdec⟩

theorem x15v_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (hl : fw'.length = fw.length)
    (hj : ∀ j, j ≠ 17 → j ≠ 21 → j ≠ 22 → j ≠ 23 → fw'.getD j 0 = fw.getD j 0) : FixC x g fw' := by
  unfold FixC FixA FixL at h ⊢
  simp (disch := omega) only [hj, hl]
  exact h

theorem x15v_h2TK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : H2T x g im)
    (hix : im'.ixs = im.ixs)
    (hj : ∀ j, j ≠ 17 → j ≠ 21 → j ≠ 22 → j ≠ 23 → im'.fw.getD j 0 = im.fw.getD j 0) :
    H2T x g im' := by
  unfold H2T IXAt FPAt OpsAt at h ⊢
  simp (disch := omega) only [hj, hix]
  exact h

theorem x15v_lenCK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : LenC x g im)
    (hix : im'.ixs = im.ixs) (hts : im'.ts = im.ts) (hos : im'.os = im.os)
    (hvl : im'.vs.length = im.vs.length) (hsl : im'.sk.length = im.sk.length)
    (hcs : im'.cs = im.cs) : LenC x g im' := by
  obtain ⟨a, b, c, dd, e, f⟩ := h
  exact ⟨by rw [hix]; exact a, by rw [hts]; exact b, by rw [hos]; exact c, by rw [hvl]; exact dd,
    by rw [hsl]; exact e, by rw [hcs]; exact f⟩

theorem x15v_R0_leK (x : HArgs hoistV) (g : Geo) : R0Of x g ≤ 2 ^ 32 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  unfold R0Of r10Of; omega

/-- The walk cut after VIS's insert of one handle and the walk stack's new top. -/
theorem x15v_wk_mkK {x : HArgs hoistV} {g : Geo} {im im' : FImg} {og : OpG} {w : WalkG}
    {sn : Std.HashSet Handle} {ws' : List Nat} {vc : Nat} {s s' : MachineData}
    (hwk : WkAt x g im og w s)
    (hts : im'.ts = im.ts) (hcs : im'.cs = im.cs)
    (hfw : ∀ j, j ≠ 17 → j ≠ 21 → j ≠ 22 → j ≠ 23 → im'.fw.getD j 0 = im.fw.getD j 0)
    (hstk : StkOK (R0Of x g) im'.sk (dsCur x og w) ws')
    (h21 : im'.fw.getD 21 0 = BitVec.ofNat 64 (dsCur x og w).length)
    (h22 : im'.fw.getD 22 0 = BitVec.ofNat 64 ws'.length)
    (h17 : im'.fw.getD 17 0 =
      BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - ws'.length))
    (hr12 : s'.regs.r12.toBitVec = s.regs.r12.toBitVec)
    (hr13 : s'.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - ws'.length)))
    (hvis : VISOK g.vlg im'.vs (genOf x.o.m (og.tg.insert w.k (opI x og.o))) sn vc)
    (h23 : im'.fw.getD 23 0 = BitVec.ofNat 64 vc) (hvc : vc ≤ 2 ^ (g.vlg - 1))
    (hbx : s'.regs.rbx.toBitVec = s.regs.rbx.toBitVec)
    (hbp : s'.regs.rbp.toBitVec = s.regs.rbp.toBitVec) :
    WkAt x g im' og { w with seen := sn, ws := ws', vcnt := vc } s' := by
  obtain ⟨hop, hgi, htg, hkM, hik, htgk, hds0, hdg, -, -, -, -, h12, -, -, -, -, hrs, hobx, hobp,
    hocs⟩ := hwk
  refine ⟨?_, hgi, ?_, hkM, hik, htgk, hds0, hdg, hstk, h21, h22, h17, ?_, hr13, hvis, h23, hvc, ?_,
    ?_, ?_, hcs.trans hocs⟩
  · unfold OpAt at hop ⊢
    simp (disch := omega) only [hfw]
    exact hop
  · unfold TgAt at htg ⊢
    simp (disch := omega) only [hfw, hts]
    exact htg
  · rw [hr12]; exact h12
  · unfold RootSt at hrs ⊢
    simp (disch := omega) only [hfw]
    exact hrs
  · rw [hbx]; exact hobx
  · rw [hbp]; exact hobp

/-- The facts of an insert: `e` was not seen, and VIS after the store. -/
theorem x15v_insK {g : Geo} {im : FImg} {w : WalkG} {e d gen : Nat}
    (hvis : VISOK g.vlg im.vs gen w.seen w.vcnt) (he32 : e < 2 ^ 32)
    (hprev : ∀ d' < d, hi32 (im.vs.getD (probeAt g.vlg e d') 0) = gen ∧
      lo32 (im.vs.getD (probeAt g.vlg e d') 0) ≠ e)
    (hne : hi32 (im.vs.getD (probeAt g.vlg e d) 0) ≠ gen) :
    w.seen.contains e = false ∧
      VISOK g.vlg (im.vs.set (probeAt g.vlg e d) (vEnc gen e)) gen (w.seen.insert e)
        (w.vcnt + 1) :=
  ⟨vis_absent hvis he32 hprev hne,
    vis_insert hvis he32 (vis_absent hvis he32 hprev hne) (fun d' hd' => (hprev d' hd').1) hne⟩

/-! ## The region of `vprobe` -/

set_option hygiene false in
macro "x15v_killK" : tactic => `(tactic| first
  | (xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm))
  | (exfalso; have h' : im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 = s.regs.r9.toBitVec := by assumption
     rw [hA8, hr9] at h'; exact hSne h')
  | (exfalso; have h' : (im.vs.getD (BitVec.toNat (s.regs.rax.toBitVec * 8#64) / 8) 0#64 >>> 32 == s.regs.r9.toBitVec) = false := by assumption
     rw [hA8, hr9, hSeq] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 5#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL5 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 5#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 4#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL4 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 4#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 6#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL6 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 6#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 7#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL7 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 7#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 8#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL8 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 8#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 11#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL11 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 11#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done)
  | (exfalso; have h' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) = 2#32 := by assumption
     rw [hrdxN] at h'; first | (rw [hT] at h'; exact absurd h' (by decide)) | exact hL2 h')
  | (exfalso; have h' : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rdx.toBitVec) 0#32)) == 2#32) = false := by assumption
     rw [hrdxN, hT] at h'; simp at h'; done))

/-- `omega`, and if it fails, again after unfolding `Handle` (an `abbrev` of `Nat` that `omega`
does not see through: facts about `Handle` values are otherwise dropped). -/
macro "x15v_omK" : tactic => `(tactic| first | omega | ((try delta Handle at *); omega))

end ConLecheX86.F2.Prove.F10.HoistC16
