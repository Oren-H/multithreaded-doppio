import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenReads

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

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
private theorem r1_flat_namesK {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {d : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 d) (ht : declTag d ≠ 6) : namesH d = [w1.toNat % 2 ^ 32] := by
  cases d with
  | axiomDecl cv => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | defnDecl cv v hh => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | thmDecl cv v => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | opaqueDecl cv v => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | quotDecl k cv => obtain ⟨-, ⟨hn, -⟩, -⟩ := h; simp [namesH, hn]
  | indDecl b nP => exact absurd rfl ht

omit [XHost] in
private theorem r1_ind_blockK {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {d : DeclH}
    (h : DeclAt ws top w0 w1 w2 w3 d) (ht : declTag d = 6) :
    ∃ blk nP, d = .indDecl blk nP ∧ BlockAt ws top w3.toNat blk := by
  cases d with
  | indDecl b nP => exact ⟨b, nP, rfl, h.2.2.1⟩
  | _ => simp [declTag] at ht

omit [XHost] in
private theorem r1_tag_neK (w : BitVec 64) (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == 6#32) = false) :
    w.toNat % 256 ≠ 6 := by
  intro he
  have : BitVec.setWidth 32 (BitVec.setWidth 8 w) = 6#32 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  simp [this] at h

omit [XHost] in
private theorem r1_tag_eqK (w : BitVec 64) (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = 6#32) :
    w.toNat % 256 = 6 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

private theorem r1_addr8K (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c - a).toNat = 8 * n + c := by
  have e : a + BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c := by
    bv_omega
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
private theorem r1_flagK (us : List (BitVec 32)) (n : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (n + 5) 0#32)) &&& 31#32) =
      BitVec.ofNat 32 (nflag us n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, nflag, Nat.reducePow, Nat.reduceMod]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHost] in
/-- The same, in the form with the shift by `8 * 0` a unit read at byte offset 0 may leave. -/
private theorem r1_flag0K (us : List (BitVec 32)) (n : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (n + 5) 0#32 >>> (8 * 0))) &&& 31#32) =
      BitVec.ofNat 32 (nflag us n) := by
  rw [Nat.mul_zero, BitVec.ushiftRight_zero]; exact r1_flagK us n

private theorem r1_addr4K (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a).toNat = 4 * n + c := by
  have e : a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c := by
    bv_omega
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
private theorem r1_getD_set_neK {α : Type} (l : List α) {i j : Nat} (v d : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
private theorem r1_getD_set_eqK {α : Type} (l : List α) {i : Nat} (v d : α) (h : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

private theorem r1_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (hl : fw'.length = fw.length)
    (hag : ∀ j, (j ≤ 16 ∧ j ≠ 8) ∨ j = 32 ∨ j = 78 → fw'.getD j 0 = fw.getD j 0) : FixC x g fw' := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9⟩, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨⟨hl.trans h0, (hag 0 (by omega)).trans h1, (hag 1 (by omega)).trans h2, (hag 2 (by omega)).trans h3,
    (hag 3 (by omega)).trans h4, (hag 4 (by omega)).trans h5, (hag 32 (by omega)).trans h6⟩,
    ⟨(hag 6 (by omega)).trans h7, (hag 7 (by omega)).trans h8, (hag 9 (by omega)).trans h9⟩,
    (hag 5 (by omega)).trans h10, (hag 10 (by omega)).trans h11, (hag 11 (by omega)).trans h12,
    (hag 12 (by omega)).trans h13, (hag 13 (by omega)).trans h14, (hag 14 (by omega)).trans h15,
    (hag 15 (by omega)).trans h16, (hag 16 (by omega)).trans h17, (hag 78 (by omega)).trans h18⟩

private theorem r1_z1K {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : Z1 x g im) (hts : im'.ts = im.ts)
    (hvs : im'.vs = im.vs) (hcs : im'.cs = im.cs)
    (hag : ∀ j, j = 17 ∨ (19 ≤ j ∧ j ≤ 22) → im'.fw.getD j 0 = im.fw.getD j 0) : Z1 x g im' := by
  obtain ⟨a, b, c, d, e, f, g', h'⟩ := h
  exact ⟨hts.trans a, hvs.trans b, hcs.trans c, (hag 17 (by omega)).trans d, (hag 19 (by omega)).trans e,
    (hag 20 (by omega)).trans f, (hag 21 (by omega)).trans g', (hag 22 (by omega)).trans h'⟩

private theorem r1_ixatK {x : HArgs hoistV} {g : Geo} {im im' : FImg} {p : Nat} {nm : List Handle}
    (h : IXAt x g im p nm) (hixs : im'.ixs = im.ixs) (h8 : im'.fw.getD 8 0 = im.fw.getD 8 0) :
    IXAt x g im' p nm := by
  obtain ⟨cnt, a, b, c, d⟩ := h
  exact ⟨cnt, h8.trans a, b, hixs ▸ c, d⟩

private theorem r1_fp_agreeK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p : Nat} {nm : List Handle}
    (h : FPAt x fw p nm) (hag : ∀ j < 15, fw'.getD (33 + j) 0 = fw.getD (33 + j) 0) : FPAt x fw' p nm :=
  fun j hj => (hag j hj).trans (h j hj)

private theorem r1_ops_agreeK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {q : Nat} (h : OpsAt x fw q)
    (h18 : fw'.getD 18 0 = fw.getD 18 0)
    (hag : ∀ j < 15, fw'.getD (48 + j) 0 = fw.getD (48 + j) 0 ∧ fw'.getD (63 + j) 0 = fw.getD (63 + j) 0) :
    OpsAt x fw' q := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨a, h18.trans b, fun j hj => ⟨(hag j (by omega)).1.trans (c j hj).1, (hag j (by omega)).2.trans (c j hj).2⟩⟩

private theorem r1_ops_noneK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} (h : OpsAt x fw p)
    (hn : isNatOpH x.st (xsOf x)[p]! = none) : OpsAt x fw (p + 1) := by
  have e : opsF x.st (xsOf x) (p + 1) = opsF x.st (xsOf x) p := by rw [opsF_succ, hn]; simp
  unfold OpsAt; rw [e]; exact h

private theorem r1_ops_defK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p g0 : Nat} (h : OpsAt x fw p)
    (hd : isNatOpH x.st (xsOf x)[p]! = some (opName g0)) (hg0 : g0 < 15)
    (hL : (opsF x.st (xsOf x) p).length < 15)
    (h18 : fw'.getD 18 0 = BitVec.ofNat 64 ((opsF x.st (xsOf x) p).length + 1))
    (h48 : fw'.getD (48 + (opsF x.st (xsOf x) p).length) 0 = BitVec.ofNat 64 p)
    (h63 : fw'.getD (63 + (opsF x.st (xsOf x) p).length) 0 = BitVec.ofNat 64 g0)
    (hag : ∀ j < (opsF x.st (xsOf x) p).length,
      fw'.getD (48 + j) 0 = fw.getD (48 + j) 0 ∧ fw'.getD (63 + j) 0 = fw.getD (63 + j) 0) :
    OpsAt x fw' (p + 1) := by
  obtain ⟨_, _, c⟩ := h
  have e : opsF x.st (xsOf x) (p + 1) = opsF x.st (xsOf x) p ++ [p] := by rw [opsF_succ, hd]; simp
  have hk : opkF x.st (xsOf x) p = g0 := opkF_of hd hg0
  unfold OpsAt
  rw [e, List.length_append, List.length_singleton]
  refine ⟨by omega, h18, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j (opsF x.st (xsOf x) p).length with hj' | hj'
  · have ej : (opsF x.st (xsOf x) p ++ [p]).getD j 0 = (opsF x.st (xsOf x) p).getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj', ← List.getD_eq_getElem?_getD]
    rw [ej]
    exact ⟨(hag j hj').1.trans (c j hj').1, (hag j hj').2.trans (c j hj').2⟩
  · have hjL : j = (opsF x.st (xsOf x) p).length := by omega
    subst hjL
    have ej : (opsF x.st (xsOf x) p ++ [p]).getD (opsF x.st (xsOf x) p).length 0 = p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [ej, hk]
    exact ⟨h48, h63⟩

private theorem r1_fp_keyK {x : HArgs hoistV} {p : Nat} {nm : List Handle} {n : Handle} {j : Nat} (hj : j < 15)
    (hof : OpFlag x.img.us x.st n) (hF : nflag x.img.us n ≠ 8 + j) :
    fpF x.st (xsOf x) p (nm ++ [n]) j = fpF x.st (xsOf x) p nm j := by
  unfold fpF
  cases hf : findN? x.st (opName j) with
  | none => rfl
  | some m =>
    have hmn : m ≠ n := by
      intro e; subst e; exact hF ((hof.2 j hj).2 hf)
    simp only [Option.bind_some, ixF_snoc]
    cases ixF (xsOf x) p nm m <;> simp [hmn]

private theorem r1_fp_noneK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p : Nat} {nm : List Handle} {n : Handle}
    (h : FPAt x fw p nm) (hof : OpFlag x.img.us x.st n) (hF : ∀ g < 15, nflag x.img.us n ≠ 8 + g)
    (hag : ∀ j < 15, fw'.getD (33 + j) 0 = fw.getD (33 + j) 0) : FPAt x fw' p (nm ++ [n]) := by
  intro j hj
  rw [hag j hj, h j hj, r1_fp_keyK hj hof (hF j hj)]

private theorem r1_fp_valK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} {nm : List Handle} {n : Handle}
    {g0 : Nat} (h : FPAt x fw p nm) (hof : OpFlag x.img.us x.st n) (hg0 : g0 < 15)
    (hF : nflag x.img.us n = 8 + g0) :
    fw.getD (33 + g0) 0 = BitVec.ofNat 64 (enc (ixF (xsOf x) p nm n)) := by
  rw [h g0 hg0]; unfold fpF; rw [(hof.2 g0 hg0).1 hF]; rfl

private theorem r1_fp_flagK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p : Nat} {nm : List Handle}
    {n : Handle} {g0 : Nat} (h : FPAt x fw p nm) (hof : OpFlag x.img.us x.st n) (hg0 : g0 < 15)
    (hF : nflag x.img.us n = 8 + g0)
    (hag : ∀ j < 15, j ≠ g0 → fw'.getD (33 + j) 0 = fw.getD (33 + j) 0)
    (hv : fw'.getD (33 + g0) 0 = BitVec.ofNat 64 (enc (ixF (xsOf x) p (nm ++ [n]) n))) :
    FPAt x fw' p (nm ++ [n]) := by
  intro j hj
  by_cases hjg : j = g0
  · subst hjg; rw [hv]; unfold fpF; rw [(hof.2 j hj).1 hF]; rfl
  · rw [hag j hj hjg, h j hj, r1_fp_keyK hj hof (by omega)]

omit [XHost] in
private theorem r1_ix_snoc_someK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle} {q : Nat}
    (h : ixF xs p nm n = some q) : ixF xs p (nm ++ [n]) n = some q := by
  rw [ixF_snoc, h]

omit [XHost] in
private theorem r1_ix_snoc_noneK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle}
    (h : ixF xs p nm n = none) : ixF xs p (nm ++ [n]) n = some p := by
  rw [ixF_snoc, h]; simp

omit [XHost] in
private theorem r1_enc_neK {v : Option Nat} (hv : ∀ q, v = some q → q < 2 ^ 32)
    (h : ¬ BitVec.ofNat 64 (enc v) = 0#64) : ∃ q, v = some q := by
  cases v with
  | none => exact absurd rfl h
  | some q => exact ⟨q, rfl⟩

omit [XHost] in
private theorem r1_enc_zeroK {v : Option Nat} (hv : ∀ q, v = some q → q < 2 ^ 32)
    (h : BitVec.ofNat 64 (enc v) = 0#64) : v = none := by
  cases v with
  | none => rfl
  | some q =>
    have hq := hv q rfl
    have := congrArg BitVec.toNat h
    simp only [enc, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

omit [XHost] in
private theorem r1_decNK {st : Store} {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    (hdec : (st.decD (.defnDecl cv v hh)).isSome) : (st.decodeN cv.name).isSome := by
  cases h1 : st.decodeN cv.name with
  | none => simp [Store.decD, Store.decCV, h1] at hdec
  | some _ => rfl

omit [XHost] in
private theorem r1_isNat_defK {st : Store} (hwf : st.WF) {ws : List (BitVec 32)} {d : DeclH} {n : Handle}
    (hdec : (st.decD d).isSome) (hn : namesH d = [n]) (hof : OpFlag ws st n) (ht : declTag d = 2)
    {g0 : Nat} (hg0 : g0 < 15) (hF : nflag ws n = 8 + g0) : isNatOpH st d = some (opName g0) := by
  cases d with
  | defnDecl cv v hh =>
    simp only [namesH, List.cons.injEq, and_true] at hn
    subst hn
    exact isNatOpH_def_flag hwf hof (r1_decNK hdec) hg0 hF
  | _ => simp [declTag] at ht

omit [XHost] in
private theorem r1_isNat_noneK {st : Store} (hwf : st.WF) {ws : List (BitVec 32)} {d : DeclH} {n : Handle}
    (hdec : (st.decD d).isSome) (hn : namesH d = [n]) (hof : OpFlag ws st n)
    (h : declTag d ≠ 2 ∨ ∀ g < 15, nflag ws n ≠ 8 + g) : isNatOpH st d = none := by
  cases d with
  | defnDecl cv v hh =>
    rcases h with h | h
    · simp [declTag] at h
    simp only [namesH, List.cons.injEq, and_true] at hn
    subst hn
    exact isNatOpH_def_noflag hwf hof (r1_decNK hdec) h
  | _ => rfl

omit [XHost] in
private theorem r1_kind_eqK (w : BitVec 64) (h : BitVec.setWidth 8 w = 2#8) : w.toNat % 256 = 2 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at this
  simpa using this

omit [XHost] in
private theorem r1_kind_neK (w : BitVec 64) (h : (BitVec.setWidth 8 w == 2#8) = false) : ¬ w.toNat % 256 = 2 := by
  intro h3
  have e : BitVec.setWidth 8 w = 2#8 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; simpa using h3
  rw [e] at h; simp at h

omit [XHost] in
private theorem r1_jaK (F : Nat) (hF : F < 32) (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = false) :
    8 ≤ F ∧ F ≤ 22 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  omega

omit [XHost] in
private theorem r1_ja_tK (F : Nat) (hF : F < 32) (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = true) :
    ∀ g < 15, F ≠ 8 + g := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  omega

omit [XHost] in
private theorem r1_raxK (F : Nat) (h1 : 8 ≤ F) (h6 : F ≤ 22) :
    BitVec.setWidth 64 (BitVec.ofNat 32 F - 8#32) = BitVec.ofNat 64 (F - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

omit [XHost] in
private theorem r1_hdrK (h : BitVec 64) (a b c : Nat) (hh : h.toNat = a + 2 ^ 16 * b + 2 ^ 32 * c) (ha : a < 2 ^ 16)
    (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 32))) +
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 16))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 h)))).toNat = a + b + c := by
  have t1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 32)))).toNat = c := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) / 2 ^ 32 = c := by omega
    rw [e, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (h >>> 16)))).toNat = b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) / 2 ^ 16 % 2 ^ 16 = b := by omega
    rw [e, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t3 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 h))).toNat = a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hh]
    have e : (a + 2 ^ 16 * b + 2 ^ 32 * c) % 2 ^ 16 = a := by omega
    rw [e, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_add, t1, t2, t3]
  omega

omit [XHost] in
private theorem r1_map_cellsK (l : List (BitVec 32)) : (l.map (·.toNat)).map (BitVec.ofNat 32) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro v _
  simp

private theorem r1_olOf_memK (x : HArgs hoistV)
    (hcells : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) : ∀ c ∈ olOf x, c < x.all.size := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 hv
  rw [List.length_take] at hj
  have hj' : j < x.o.m := by omega
  have := hcells j hj'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  rw [← hjv, List.getElem_take]
  exact this

private theorem r1_olOf_lenK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length) : (olOf x).length = x.o.m := by
  simp [olOf, List.length_take]; omega

private theorem r1_olOf_getDK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length) {p : Nat} (hp : p < x.o.m) :
    (olOf x).getD p 0 = (x.o.cells.getD p 0#32).toNat := by
  simp only [olOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos hp]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem r1_xs_sizeK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) : (xsOf x).size = x.o.m := by
  rw [xsOf, ofOrder_size _ _ (r1_olOf_memK x hcells), r1_olOf_lenK x hmc]

theorem r1_xs_getK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) {p : Nat} (hp : p < x.o.m) :
    (xsOf x)[p]! = x.all[(x.o.cells.getD p 0#32).toNat]! := by
  rw [xsOf, ofOrder_get _ _ (r1_olOf_memK x hcells) p (by rw [r1_olOf_lenK x hmc]; exact hp), r1_olOf_getDK x hmc hp]

omit [XHost] in
private theorem r1_hashK (lg n : Nat) (h1 : 10 ≤ lg) (h2 : lg ≤ 31) :
    (11400714819323198485#64 * BitVec.ofNat 64 n) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - lg))).toNat &&& 63) =
      BitVec.ofNat 64 (probeAt lg n 0) := by
  have e : (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - lg))).toNat &&& 63 = 64 - lg := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [e, probeAt_zero lg n (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  unfold homeOf HC
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt _))).symm

omit [XHost] in
private theorem r1_set3K {α : Type} (fw : List α) {L : Nat} (a b c d : α) (hl : fw.length = 79) (hL : L < 15)
    (j : Nat) :
    (((fw.set (48 + L) a).set (63 + L) b).set 18 c).getD j d =
      if j = 18 then c else if j = 63 + L then b else if j = 48 + L then a else fw.getD j d := by
  by_cases h1 : j = 18
  · subst h1; rw [if_pos rfl]; exact r1_getD_set_eqK _ _ _ (by simp only [List.length_set]; omega)
  · rw [if_neg h1, r1_getD_set_neK _ _ _ (Ne.symm h1)]
    by_cases h2 : j = 63 + L
    · subst h2; rw [if_pos rfl]; exact r1_getD_set_eqK _ _ _ (by simp only [List.length_set]; omega)
    · rw [if_neg h2, r1_getD_set_neK _ _ _ (Ne.symm h2)]
      by_cases h3 : j = 48 + L
      · subst h3; rw [if_pos rfl]; exact r1_getD_set_eqK _ _ _ (by omega)
      · rw [if_neg h3, r1_getD_set_neK _ _ _ (Ne.symm h3)]

omit [XHost] in
private theorem r1_set3_loK {α : Type} (fw : List α) {L j : Nat} (a b c d : α) (hj : j < 48) (hj18 : j ≠ 18) :
    (((fw.set (48 + L) a).set (63 + L) b).set 18 c).getD j d = fw.getD j d := by
  rw [r1_getD_set_neK _ (i := 18) (j := j) _ _ (Ne.symm hj18),
    r1_getD_set_neK _ (i := 63 + L) (j := j) _ _ (by omega),
    r1_getD_set_neK _ (i := 48 + L) (j := j) _ _ (by omega)]

omit [XHost] in
private theorem r1_offK (a b c : BitVec 64) : a + b + c - a = b + c := by
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]

omit [XHost] in
private theorem r1_p1K {xs : Array DeclH} {r : BitVec 64} {n : Handle} (hq : ixF xs r.toNat [] n = none) :
    r + 1#64 = BitVec.ofNat 64 (enc (ixF xs r.toNat ([] ++ [n]) n)) := by
  rw [r1_ix_snoc_noneK hq]
  apply BitVec.eq_of_toNat_eq
  simp only [enc, BitVec.toNat_add, BitVec.toNat_ofNat]
  all_goals omega

set_option maxHeartbeats 8000000 in
theorem r_h1RecK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.h1Rec g im) := by
  xenter hk
  obtain ⟨⟨hcom, hfixC, hgeo, hlen⟩, hz1, hp, h12, hix, hfp, hops⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
    hm6, hmn, hn28, ht30⟩ := id hcom
  obtain ⟨⟨hfl, hf0, hf1, hf2, hf3, hf4, hf32⟩, ⟨hf6, hf7, hf9⟩, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16,
    hf78⟩ := id hfixC
  replace hf0 : im.fw.getD 0 0#64 = BitVec.ofNat 64 x.o.m := hf0
  replace hf1 : im.fw.getD 1 0#64 = x.o.ob := hf1
  replace hf2 : im.fw.getD 2 0#64 = x.d.db := hf2
  replace hf3 : im.fw.getD 3 0#64 = x.d.bb := hf3
  replace hf4 : im.fw.getD 4 0#64 = BitVec.ofNat 64 x.d.top := hf4
  replace hf32 : im.fw.getD 32 0#64 = BitVec.ofNat 64 x.d.n := hf32
  replace hf7 : im.fw.getD 7 0#64 = BitVec.ofNat 64 (64 - g.lg) := hf7
  replace hf16 : im.fw.getD 16 0#64 = aS x g := hf16
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hOw : WrOK x.o.ob (4 * im.cs.length) := by rw [hlen.2.2.2.2.2]; exact hoa
  have hnc := hds.nle
  have hc58 := hds.cap58
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hdl := hds.dlen
  have hbl := hds.blen
  have hcs : im.cs = x.o.cells := hz1.2.2.1
  have hlg31 : 2 ^ g.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hgeo.1.2.1
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
  rw [← hf1] at hOw ⊢
  rw [← hf2] at hDw ⊢
  rw [← hf3] at hKw ⊢
  have hcsl : im.cs.length = x.o.cells.length := hlen.2.2.2.2.2
  have E0 := fun (_ : Unit) => (⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11, hf12,
      hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, hnc, hc58, htb, hb32, hdl, hbl, hcs, hcap, hlg31,
      hcsl⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hp h12 hsp h14 h15 hdf hm6 hmn hn28 ht30 hf6 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf78 hf0 hf1 hf2 hf3 hf4
    hf32 hf7 hf16 hnc hc58 htb hb32 hdl hbl hcs hcap hlg31 hcsl
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
  xrun hk
  all_goals subst hF0
  all_goals refine match E0 () with
    | ⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11, hf12,
              hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, hnc, hc58, htb, hb32, hdl, hbl, hcs,
              hcap, hlg31, hcsl⟩ => ?_
  · rename_i hne
    have hpM : s.regs.rbx.toBitVec.toNat < x.o.m := by
      rw [hf0] at hne
      have h1 : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 x.o.m := by simpa using hne
      have h2 : s.regs.rbx.toBitVec.toNat ≠ x.o.m := by
        intro h; apply h1; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hp28 : s.regs.rbx.toBitVec.toNat < 2 ^ 28 := by omega
    have hrb4 : (s.regs.rbx.toBitVec * 4#64).toNat / 4 = s.regs.rbx.toBitVec.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have E1 := fun (_ : Unit) => (⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11,
        hf12, hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, hnc, hc58, htb, hb32, hdl, hbl, hcs,
        hcap, hlg31, hne, hrb4⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hp h12 hsp h14 h15 hdf hm6 hmn hn28 ht30 hf6 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf78 hf0 hf1 hf2 hf3 hf4
      hf32 hf7 hf16 hnc hc58 htb hb32 hdl hbl hcs hcap hlg31 hne hrb4
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame
      (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (ConLecheX86.Prove.Store.pointsToWords32 (im.fw.getD 1 0#64) im.cs))
      (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E1 () with
      | ⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11, hf12,
                hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, hnc, hc58, htb, hb32, hdl, hbl,
                hcs, hcap, hlg31, hne, hrb4⟩ => ?_
    · xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
    rename_i hult _ _
    rw [hrb4] at hult ⊢
    obtain ⟨c, hc⟩ : ∃ c, (im.cs.getD s.regs.rbx.toBitVec.toNat 0#32).toNat = c := ⟨_, rfl⟩
    have hcA : c < x.all.size := by rw [← hc, hcs]; exact hcells _ hpM
    have hsz := hds.size
    have hcN : c < x.d.n := by omega
    have hshl : BitVec.setWidth 64 (im.cs.getD s.regs.rbx.toBitVec.toNat 0#32) <<< 5 = BitVec.ofNat 64 (32 * c) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_setWidth, hc]
      have : c < 2 ^ 32 := by rw [← hc]; exact BitVec.isLt _
      congr 1; omega
    rw [hshl]
    have hrec := hds.recs c hcA
    have hxs : (xsOf x)[s.regs.rbx.toBitVec.toNat]! = x.all[c] := by
      rw [r1_xs_getK x hmc hcells hpM, ← hcs, hc, getElem!_pos x.all c hcA]
    have htag := hrec.tag
    have hmemA : x.all[c] ∈ x.all.toList := Array.getElem_mem_toList hcA
    have hdecA := hneeds.dec _ hmemA
    have i0 : (BitVec.ofNat 64 (32 * c)).toNat / 8 = 4 * c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have i1 : (im.fw.getD 2 0#64 + BitVec.ofNat 64 (32 * c) + 8#64 - im.fw.getD 2 0#64).toNat / 8 = 4 * c + 1 := by
      have e : im.fw.getD 2 0#64 + BitVec.ofNat 64 (32 * c) + 8#64 - im.fw.getD 2 0#64 =
          BitVec.ofNat 64 (32 * c + 8) := by
        rw [BitVec.ofNat_add]; exact r1_offK _ _ _
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have i3 : (im.fw.getD 2 0#64 + BitVec.ofNat 64 (32 * c) + 24#64 - im.fw.getD 2 0#64).toNat / 8 = 4 * c + 3 := by
      have e : im.fw.getD 2 0#64 + BitVec.ofNat 64 (32 * c) + 24#64 - im.fw.getD 2 0#64 =
          BitVec.ofNat 64 (32 * c + 24) := by
        rw [BitVec.ofNat_add]; exact r1_offK _ _ _
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have i1' : (BitVec.ofNat 64 (32 * c) + 8#64).toNat / 8 = 4 * c + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * c) (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    have i3' : (BitVec.ofNat 64 (32 * c) + 24#64).toNat / 8 = 4 * c + 3 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * c) (by omega)]
      simp only [BitVec.toNat_ofNat]; omega
    have E2 := fun (_ : Unit) => (⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11,
        hf12, hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, htb, hb32, hbl, hcs, hcap, hlg31, hcsl,
        hne, hpM, hp28, hrb4, hult, hc, hsz, hshl, hxs, htag, i0, i1, i3, i1', i3'⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hp h12 hsp h14 h15 hdf hm6 hmn hn28 ht30 hf6 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf78 hf0 hf1 hf2 hf3 hf4
      hf32 hf7 hf16 htb hb32 hbl hcs hcap hlg31 hcsl hne hpM hp28 hrb4 hult hc hsz hshl hxs htag i0 i1 i3 i1' i3'
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_frame
      (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (im.fw.getD 2 0#64 ↦₆₄* x.d.dw))
      (by xent) (fun F0 hF0 => ?_)
    xrun hk
    all_goals subst hF0
    all_goals refine match E2 () with
      | ⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11, hf12,
                hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, htb, hb32, hbl, hcs, hcap, hlg31,
                hcsl, hne, hpM, hp28, hrb4, hult, hc, hsz, hshl, hxs, htag, i0, i1, i3, i1', i3'⟩ => ?_
    ·
      rename_i hT
      rw [i0] at hT
      simp only [i0, i1, i1']
      have hT' : declTag x.all[c] ≠ 6 := by rw [← htag]; exact r1_tag_neK _ hT
      have hnames := r1_flat_namesK hrec hT'
      have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * c + 1) 0#64)) =
          BitVec.ofNat 64 ((x.d.dw.getD (4 * c + 1) 0#64).toNat % 2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        try omega
      rw [hrdx]
      have hof := hneeds.flags _ hmemA _ (by rw [hnames]; exact List.mem_singleton_self _)
      have hnm32 : (x.d.dw.getD (4 * c + 1) 0#64).toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
      replace hnames : namesH x.all[c] = [(x.d.dw.getD (4 * c + 1) 0#64).toNat % 4294967296] := hnames
      replace hof : OpFlag x.img.us x.st ((x.d.dw.getD (4 * c + 1) 0#64).toNat % 4294967296) := hof
      generalize (x.d.dw.getD (4 * c + 1) 0#64).toNat % 4294967296 = n at hnm32 hnames hof ⊢
      have i2 := r1_addr4K s.regs.r15.toBitVec n 20 hnm32 (by decide)
      have i2' : (BitVec.ofNat 64 n * 4#64 + 20#64).toNat = 4 * n + 20 := by
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hnmT : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
      have hn6 : n + 6 ≤ x.img.us.length := hof.1
      have hF32 : nflag x.img.us n < 32 := Nat.mod_lt _ (by decide)
      have j1 : (4 * n + 20) / 4 = n + 5 := by omega
      have j2 : (4 * n + 20) % 4 = 0 := by omega
      obtain ⟨hL15, hf18, hops'⟩ := id hops
      have hL18 : (im.fw.getD 18 0#64).toNat = (opsF x.st (xsOf x) s.regs.rbx.toBitVec.toNat).length := by
        have : im.fw.getD 18 0#64 = _ := hf18
        rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hbnd : ∀ q, ixF (xsOf x) s.regs.rbx.toBitVec.toNat [] n = some q → q < 2 ^ 32 :=
        fun q h => by have := (ixF_le h).1; omega
      have hpos : 0 < 2 ^ g.lg := Nat.two_pow_pos _
      have hl79 : im.fw.length = 79 := hfl
      have E3 := fun (_ : Unit) => (⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11,
          hf12, hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, htb, hb32, hbl, hcs, hlg31, hcsl, hne,
          hpM, hp28, hrb4, hult, hc, hsz, hshl, hxs, htag, i0, i1, i3, i1', i3', hT, hT', hrdx, hnames, i2, i2', hF32,
          j1, j2, hf18, hpos, hl79⟩ :
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hp h12 hsp h14 h15 hdf hm6 hmn hn28 ht30 hf6 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf78 hf0 hf1 hf2 hf3
        hf4 hf32 hf7 hf16 htb hb32 hbl hcs hlg31 hcsl hne hpM hp28 hrb4 hult hc hsz hshl hxs htag i0 i1 i3 i1' i3' hT
        hT' hrdx hnames i2 i2' hF32 j1 j2 hf18 hpos hl79
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_frame
        (A := (s.regs.rsp.toBitVec ↦₆₄* _) ∗ (im.fw.getD 2 0#64 ↦₆₄* x.d.dw) ∗
          (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us))
        (by xent) (fun F0 hF0 => ?_)
      xrun hk stops ["pr_hoist__n1_fp"]
      all_goals subst hF0
      all_goals refine match E3 () with
        | ⟨hp, h12, hsp, h14, h15, hdf, hm6, hmn, hn28, ht30, hf6, hf9, hf5, hf10, hf11,
                  hf12, hf13, hf14, hf15, hf78, hf0, hf1, hf2, hf3, hf4, hf32, hf7, hf16, htb, hb32, hbl, hcs, hlg31,
                  hcsl, hne, hpM, hp28, hrb4, hult, hc, hsz, hshl, hxs, htag, i0, i1, i3, i1', i3', hT, hT', hrdx,
                  hnames, i2, i2', hF32, j1, j2, hf18, hpos, hl79⟩ => ?_
      all_goals try (xend; exact hoist_endK (Or.inl rfl) h14 h15 hdf hkept (by hgive_mem hm); done)
      rotate_right 1
      ·
        rename_i hja _ _ _ _ _ _ _
        simp only [i2, i2', hnmT, j1, j2, Nat.reduceMul, Nat.reduceDiv, r1_flag0K, r1_flagK] at hja
        have hnf := r1_ja_tK _ hF32 hja
        have hnone : isNatOpH x.st (xsOf x)[s.regs.rbx.toBitVec.toNat]! = none := by
          rw [hxs]; exact r1_isNat_noneK hok.wf hdecA hnames hof (Or.inr hnf)
        rw [hf7, r1_hashK g.lg n hgeo.1.1 hgeo.1.2.1]
        xcut (.n1Probe g im n 0)
        · exact ⟨⟨hcom, hfixC, hgeo, hlen⟩, hz1, hpM, h12, by rw [hxs]; exact hnames, hnm32, hix,
            r1_fp_noneK hfp hof hnf (fun _ _ => rfl), r1_ops_noneK hops hnone, rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
        · rw [hf1, hf2, hf3] at hm
          simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
          xnormt
          xsep hm
        · omega
      ·
        rename_i hja hk2
        rw [i0] at hk2
        have hT2 : declTag x.all[c] ≠ 2 := by rw [← htag]; exact r1_kind_neK _ hk2
        simp only [i2, i2', hnmT, j1, j2, Nat.reduceMul, Nat.reduceDiv, r1_flag0K, r1_flagK] at hja ⊢
        obtain ⟨hF8, hF22⟩ := r1_jaK _ hF32 hja
        obtain ⟨g0, hg0⟩ : ∃ g0, nflag x.img.us n = 8 + g0 := ⟨nflag x.img.us n - 8, by omega⟩
        have hg15 : g0 < 15 := by omega
        have hg8 : nflag x.img.us n - 8 = g0 := by omega
        have hnone : isNatOpH x.st (xsOf x)[s.regs.rbx.toBitVec.toNat]! = none := by
          rw [hxs]; exact r1_isNat_noneK hok.wf hdecA hnames hof (Or.inl hT2)
        have hv1 := r1_fp_valK hfp hof hg15 hg0
        have hv0 : im.fw.getD (33 + g0) 0#64 = _ := hv1
        have i4 := r1_addr8K s.regs.rsp.toBitVec g0 264 (by omega) (by decide)
        have i4' : (BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat = 8 * g0 + 264 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have j3 : (8 * g0 + 264) / 8 = 33 + g0 := by omega
        have j4 : (8 * g0 + 264) % 8 = 0 := by omega
        simp only [r1_raxK _ hF8 hF22, hg8]
        xnorm
        refine ConLecheX86.F2.Store.Given.exit_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
        xrunH hk
        all_goals subst hF0
        ·
          have hz : (im.fw.getD ((BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat / 8) 0#64 == 0#64) = false := by assumption
          simp only [i4, i4', j3] at hz
          have hz' : im.fw.getD (33 + g0) 0#64 ≠ 0#64 := by simpa using hz
          rw [hv0] at hz'
          obtain ⟨q, hq⟩ := r1_enc_neK hbnd hz'
          rw [hf7, r1_hashK g.lg n hgeo.1.1 hgeo.1.2.1]
          xcut (.n1Probe g im n 0)
          · exact ⟨⟨hcom, hfixC, hgeo, hlen⟩, hz1, hpM, h12, by rw [hxs]; exact hnames, hnm32, hix,
              r1_fp_flagK hfp hof hg15 hg0 (fun _ _ _ => rfl) (by rw [hv1, r1_ix_snoc_someK hq, hq]),
              r1_ops_noneK hops hnone, rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
          · rw [hf1, hf2, hf3] at hm
            simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
            xnormt
            xsep hm
          · omega
        ·
          have hz : im.fw.getD ((BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat / 8) 0#64 = 0#64 := by assumption
          simp only [i4, i4', j3] at hz ⊢
          rw [hv0] at hz
          have hq := r1_enc_zeroK hbnd hz
          try rw [r1_getD_set_neK _ (i := 33 + g0) (j := 7) _ _ (by omega)]
          rw [hf7, r1_hashK g.lg n hgeo.1.1 hgeo.1.2.1]
          have hag : ∀ j, j ≠ 33 + g0 →
              (im.fw.set (33 + g0) (s.regs.rbx.toBitVec + 1#64)).getD j 0 = im.fw.getD j 0 :=
            fun j hj => r1_getD_set_neK _ _ _ (Ne.symm hj)
          xcut (.n1Probe g ⟨im.fw.set (33 + g0) (s.regs.rbx.toBitVec + 1#64), im.ixs, im.ts, im.os, im.vs,
            im.sk, im.cs⟩ n 0)
          · exact ⟨⟨hcom, r1_fixCK hfixC (by simp) (fun j hj => hag j (by omega)), hgeo, hlen⟩,
              r1_z1K hz1 rfl rfl rfl (fun j hj => hag j (by omega)), hpM, h12, by rw [hxs]; exact hnames, hnm32,
              r1_ixatK hix rfl (hag 8 (by omega)),
              r1_fp_flagK hfp hof hg15 hg0 (fun j _ _ => hag _ (by omega))
                ((r1_getD_set_eqK _ _ _ (by omega)).trans (r1_p1K hq)),
              r1_ops_agreeK (r1_ops_noneK hops hnone) (hag 18 (by omega))
                (fun j _ => ⟨hag _ (by omega), hag _ (by omega)⟩), rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
          · rw [hf1, hf2, hf3] at hm
            simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
            xnormt
            xsep hm
          · omega
      ·
        rename_i hja hk2 h15'
        rw [i0] at hk2
        have hT2 : declTag x.all[c] = 2 := by rw [← htag]; exact r1_kind_eqK _ hk2
        simp only [i2, i2', hnmT, j1, j2, Nat.reduceMul, Nat.reduceDiv, r1_flag0K, r1_flagK] at hja ⊢
        obtain ⟨hF8, hF22⟩ := r1_jaK _ hF32 hja
        obtain ⟨g0, hg0⟩ : ∃ g0, nflag x.img.us n = 8 + g0 := ⟨nflag x.img.us n - 8, by omega⟩
        have hg15 : g0 < 15 := by omega
        have hg8 : nflag x.img.us n - 8 = g0 := by omega
        have hd : isNatOpH x.st (xsOf x)[s.regs.rbx.toBitVec.toNat]! = some (opName g0) := by
          rw [hxs]; exact r1_isNat_defK hok.wf hdecA hnames hof hT2 hg15 hg0
        have hv1 := r1_fp_valK hfp hof hg15 hg0
        have hv0 : im.fw.getD (33 + g0) 0#64 = _ := hv1
        obtain ⟨L, hLd⟩ : ∃ L, (opsF x.st (xsOf x) s.regs.rbx.toBitVec.toNat).length = L := ⟨_, rfl⟩
        have hf18' : im.fw.getD 18 0#64 = BitVec.ofNat 64 L := by rw [← hLd]; exact hf18
        have hL : L < 15 := by
          have h1 : im.fw.getD 18 0#64 ≠ 15#64 := by simpa using h15'
          have h2 : L ≠ 15 := fun h => h1 (by subst h; exact hf18')
          omega
        have i4 := r1_addr8K s.regs.rsp.toBitVec g0 264 (by omega) (by decide)
        have i4' : (BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat = 8 * g0 + 264 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have i5 := r1_addr8K s.regs.rsp.toBitVec L 384 (by omega) (by decide)
        have i5' : (BitVec.ofNat 64 L * 8#64 + 384#64).toNat = 8 * L + 384 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have i6 := r1_addr8K s.regs.rsp.toBitVec L 504 (by omega) (by decide)
        have i6' : (BitVec.ofNat 64 L * 8#64 + 504#64).toNat = 8 * L + 504 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        have j3 : (8 * g0 + 264) / 8 = 33 + g0 := by omega
        have j4 : (8 * g0 + 264) % 8 = 0 := by omega
        have j5 : (8 * L + 384) / 8 = 48 + L := by omega
        have j6 : (8 * L + 504) / 8 = 63 + L := by omega
        simp only [r1_raxK _ hF8 hF22, hg8, hf18', i5, i6, i5', i6', j5, j6]
        have hagC : ∀ j, j ≠ 18 → j ≠ 48 + L → j ≠ 63 + L →
            (((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
              (BitVec.ofNat 64 L + 1#64)).getD j 0 = im.fw.getD j 0 :=
          fun j h1 h2 h3 => by rw [r1_set3K _ _ _ _ _ hfl hL, if_neg h1, if_neg h3, if_neg h2]
        have hopsC : OpsAt x (((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
            (BitVec.ofNat 64 L + 1#64)) (s.regs.rbx.toBitVec.toNat + 1) := by
          refine r1_ops_defK hops hd hg15 (by omega) ?_ ?_ ?_ ?_
          · rw [hLd, r1_set3K _ _ _ _ _ hfl hL, if_pos rfl]
            exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          · rw [hLd, r1_set3K _ _ _ _ _ hfl hL, if_neg (show 48 + L ≠ 18 by omega),
              if_neg (show 48 + L ≠ 63 + L by omega), if_pos rfl]
            exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
          · rw [hLd, r1_set3K _ _ _ _ _ hfl hL, if_neg (show 63 + L ≠ 18 by omega), if_pos rfl]
          · intro j hj
            exact ⟨hagC _ (by omega) (by omega) (by omega), hagC _ (by omega) (by omega) (by omega)⟩
        xnorm
        refine ConLecheX86.F2.Store.Given.exit_frame (A := (s.regs.rsp.toBitVec ↦₆₄* _)) (by xent) (fun F0 hF0 => ?_)
        xrunH hk
        all_goals subst hF0
        ·
          have hz : ((((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
              (BitVec.ofNat 64 L + 1#64)).getD ((BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat / 8) 0#64 == 0#64) = false := by assumption
          simp only [i4, i4', j3] at hz
          rw [r1_set3_loK _ _ _ _ _ (show 33 + g0 < 48 by omega) (show 33 + g0 ≠ 18 by omega)] at hz
          have hz' : im.fw.getD (33 + g0) 0#64 ≠ 0#64 := by simpa using hz
          rw [hv0] at hz'
          obtain ⟨q, hq⟩ := r1_enc_neK hbnd hz'
          rw [r1_set3_loK _ _ _ _ _ (show 7 < 48 by omega) (show 7 ≠ 18 by omega), hf7,
            r1_hashK g.lg n hgeo.1.1 hgeo.1.2.1]
          xcut (.n1Probe g ⟨((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
              (BitVec.ofNat 64 L + 1#64), im.ixs, im.ts, im.os, im.vs, im.sk, im.cs⟩ n 0)
          · exact ⟨⟨hcom, r1_fixCK hfixC (by simp) (fun j hj => hagC j (by omega) (by omega) (by omega)), hgeo,
                hlen⟩,
              r1_z1K hz1 rfl rfl rfl (fun j hj => hagC j (by omega) (by omega) (by omega)), hpM, h12,
              by rw [hxs]; exact hnames, hnm32, r1_ixatK hix rfl (hagC 8 (by omega) (by omega) (by omega)),
              r1_fp_flagK hfp hof hg15 hg0 (fun j _ _ => hagC _ (by omega) (by omega) (by omega))
                (by rw [hagC (33 + g0) (by omega) (by omega) (by omega), hv1, r1_ix_snoc_someK hq, hq]),
              hopsC, rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
          · rw [hf1, hf2, hf3] at hm
            simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
            xnormt
            xsep hm
          · omega
        ·
          have hz : (((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
              (BitVec.ofNat 64 L + 1#64)).getD ((BitVec.ofNat 64 g0 * 8#64 + 264#64).toNat / 8) 0#64 = 0#64 := by assumption
          simp only [i4, i4', j3] at hz ⊢
          rw [r1_set3_loK _ _ _ _ _ (show 33 + g0 < 48 by omega) (show 33 + g0 ≠ 18 by omega), hv0] at hz
          have hq := r1_enc_zeroK hbnd hz
          try rw [r1_getD_set_neK _ (i := 33 + g0) (j := 7) _ _ (by omega)]
          rw [r1_set3_loK _ _ _ _ _ (show 7 < 48 by omega) (show 7 ≠ 18 by omega), hf7,
            r1_hashK g.lg n hgeo.1.1 hgeo.1.2.1]
          have hag : ∀ j, j ≠ 33 + g0 → j ≠ 18 → j ≠ 48 + L → j ≠ 63 + L →
              ((((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
                (BitVec.ofNat 64 L + 1#64)).set (33 + g0) (s.regs.rbx.toBitVec + 1#64)).getD j 0 = im.fw.getD j 0 :=
            fun j h0 h1 h2 h3 => (r1_getD_set_neK _ _ _ (Ne.symm h0)).trans (hagC j h1 h2 h3)
          xcut (.n1Probe g ⟨(((im.fw.set (48 + L) s.regs.rbx.toBitVec).set (63 + L) (BitVec.ofNat 64 g0)).set 18
              (BitVec.ofNat 64 L + 1#64)).set (33 + g0) (s.regs.rbx.toBitVec + 1#64), im.ixs, im.ts, im.os, im.vs,
              im.sk, im.cs⟩ n 0)
          · exact ⟨⟨hcom, r1_fixCK hfixC (by simp)
                (fun j hj => hag j (by omega) (by omega) (by omega) (by omega)), hgeo, hlen⟩,
              r1_z1K hz1 rfl rfl rfl (fun j hj => hag j (by omega) (by omega) (by omega) (by omega)), hpM, h12,
              by rw [hxs]; exact hnames, hnm32, r1_ixatK hix rfl (hag 8 (by omega) (by omega) (by omega) (by omega)),
              r1_fp_flagK hfp hof hg15 hg0 (fun j _ _ => hag _ (by omega) (by omega) (by omega) (by omega))
                ((r1_getD_set_eqK _ _ _ (by simp only [List.length_set]; omega)).trans (r1_p1K hq)),
              r1_ops_agreeK hopsC (r1_getD_set_neK _ _ _ (by omega))
                (fun j _ => ⟨r1_getD_set_neK _ _ _ (by omega), r1_getD_set_neK _ _ _ (by omega)⟩), rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
          · rw [hf1, hf2, hf3] at hm
            simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
            xnormt
            xsep hm
          · omega
    ·
      xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
    ·
      rename_i hT hjae
      rw [i0] at hT
      have hT6 : declTag x.all[c] = 6 := by rw [← htag]; exact r1_tag_eqK _ hT
      obtain ⟨blk, nP, hd0, hblk⟩ := r1_ind_blockK hrec hT6
      simp only [i3, i3'] at hjae ⊢
      generalize x.d.dw.getD (4 * c + 3) 0#64 = w3 at hjae hblk ⊢
      rw [hf4] at hjae
      have ho : w3.toNat < x.d.top := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hjae; omega
      obtain ⟨nT, nC, nR, hT16, hC16, hR16, hblen, hhd, hkind, hwords, hmems⟩ := hblk
      have ho8 : (w3 * 8#64).toNat / 8 = w3.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      xrunH hk
      simp only [ho8]
      have hdi := r1_hdrK _ nT nC nR hhd hT16 hC16 hR16
      have hnone : isNatOpH x.st (xsOf x)[s.regs.rbx.toBitVec.toNat]! = none := by rw [hxs, hd0]; rfl
      xcut (.h1Mem g im blk [])
      · refine ⟨⟨hcom, hfixC, hgeo, hlen⟩, hz1, hpM, h12, ⟨nP, hxs.trans hd0⟩, by simp, Nat.zero_le _,
          by omega, ?_, ⟨w3.toNat + 1, ?_, by omega, ?_, ?_⟩, hix, hfp, r1_ops_noneK hops hnone⟩
        · rw [hdi]; simp only [List.length_nil]; omega
        · show im.fw.getD 3 0#64 + w3 * 8#64 + 8#64 = x.d.bb + BitVec.ofNat 64 (8 * (w3.toNat + 1))
          have e : w3 * 8#64 + 8#64 = BitVec.ofNat 64 (8 * (w3.toNat + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
            omega
          rw [hf3, BitVec.add_assoc, e]
        · show (im.fw.getD 4 0#64 - w3 - 1#64).toNat = x.d.top - (w3.toNat + 1)
          rw [hf4]
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · simpa using hmems
      · rw [hf1, hf2, hf3] at hm
        simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
        xnormt
        xsep hm
      · simp only [List.length_nil]; omega
  ·
    rename_i heq h0
    have hpM : s.regs.rbx.toBitVec.toNat = x.o.m := by
      rw [heq, hf0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hL15, hf18, -⟩ := id hops
    rw [hpM] at hL15 hf18
    have hL0 : (opsF x.st (xsOf x) x.o.m).length = 0 := by
      have e : im.fw.getD 18 0#64 = _ := hf18
      rw [e] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this
    have hT0 : hoistTargetsH x.st (xsOf x) = ∅ := by
      rw [hoistTargetsH_eq, restOps_end]
      rw [r1_xs_sizeK x hmc hcells]; omega
    xcut (.ret g im (olOf x))
    · refine ⟨⟨hcom, hfixC, hgeo, hlen⟩, r1_olOf_lenK x hmc, r1_olOf_memK x hcells, ?_, ?_⟩
      · show xsOf x = hoistH x.st (xsOf x)
        unfold hoistH; simp only [hT0, Std.HashMap.isEmpty_empty, ite_true]
      · rw [hcs, olOf, r1_map_cellsK]; exact (List.take_append_drop _ _).symm
    · rw [hf1, hf2, hf3] at hm
      simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · omega
  ·
    rename_i heq h0
    have hpM : s.regs.rbx.toBitVec.toNat = x.o.m := by
      rw [heq, hf0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hpM] at hix hfp hops
    have hl30 : 30 < im.fw.length := by omega
    xcut (.h2Op g ⟨im.fw.set 30 0#64, im.ixs, im.ts, im.os, im.vs, im.sk, im.cs⟩ ⟨0, 0, ∅⟩)
    · have hag : ∀ j, j ≠ 30 → (im.fw.set 30 0#64).getD j 0 = im.fw.getD j 0 :=
        fun j hj => r1_getD_set_neK _ _ _ (Ne.symm hj)
      refine ⟨⟨hcom, r1_fixCK hfixC (by simp) (fun j hj => hag j (by omega)), hgeo, hlen⟩,
        ⟨r1_ixatK hix rfl (hag 8 (by omega)), r1_fp_agreeK hfp (fun j hj => hag _ (by omega)),
          r1_ops_agreeK hops (hag 18 (by omega)) (fun j hj => ⟨hag _ (by omega), hag _ (by omega)⟩)⟩,
        Nat.zero_le _, r1_getD_set_eqK _ _ _ hl30, ?_, ?_, ?_, hcs, hf16, hoistTargetsH_eq _ _⟩
      · obtain ⟨z1ts, -, -, -, z19, z20, -, -⟩ := hz1
        refine ⟨fun q hq => ?_, fun q t h => by simp at h, ⟨0, ?_, fun o' => by simp⟩, ?_⟩
        · show im.ts.getD q 0 = _
          rw [z1ts]; simp [enc, List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split <;> rfl
        · show (im.fw.set 30 0#64).getD 20 0 = _
          rw [hag 20 (by omega), z20]; rfl
        · show (im.fw.set 30 0#64).getD 19 0 = _
          rw [hag 19 (by omega), z19, genOf_empty]; rfl
      · show VISPre g.vlg im.vs (genOf x.o.m ∅)
        rw [genOf_empty, hz1.2.1]; exact vis_zero _
      · obtain ⟨-, -, -, z17, -, -, z21, z22⟩ := hz1
        exact ⟨(hag 17 (by omega)).trans z17, (hag 21 (by omega)).trans z21, (hag 22 (by omega)).trans z22⟩
    · rw [hf1, hf2, hf3] at hm
      simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F10.HoistC16
