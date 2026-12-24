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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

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
private theorem r1b_addrK (rbp bb : BitVec 64) (p c : Nat) (h : rbp = bb + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p + c < 2 ^ 64) :
    (rbp + BitVec.ofNat 64 c - bb).toNat = 8 * p + c := by
  rw [h]
  have e : bb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 c - bb = BitVec.ofNat 64 (8 * p + c) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (8 * p) = D; generalize BitVec.ofNat 64 c = C; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
private theorem r1b_addr0K (rbp bb : BitVec 64) (p : Nat) (h : rbp = bb + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p < 2 ^ 64) :
    (rbp - bb).toNat = 8 * p := by
  rw [h]
  have e : bb + BitVec.ofNat 64 (8 * p) - bb = BitVec.ofNat 64 (8 * p) := by
    generalize BitVec.ofNat 64 (8 * p) = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
private theorem r1b_flagBitsK (f) : ConLecheX86.Prove.F1.Decl.flagBits f % 256 = 0 := by
  cases f with
  | none => rfl
  | some f =>
    show (256 + 512 * f.isImpredicative.toNat + 1024 * f.isK.toNat + 2048 * f.hasProjections.toNat +
      4096 * f.hasEta.toNat + 8192 * f.hasLargeElim.toNat) % 256 = 0
    lia

omit [XHost] in
private theorem r1b_mem_nameK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    (ws.getD (p + 1) 0#64).toNat % 2 ^ 32 = m.cv.name := by
  cases m with
  | indInfo cv caps => exact h.2.2.1.1
  | ctorInfo cv nP nF T => exact h.2.1.1
  | recInfo cv major pre isK rules => exact h.2.1.1
  | _ => exact (h : False).elim

omit [XHost] in
private theorem r1b_mem_wordsK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    ciWords m = if (ws.getD p 0#64).toNat % 256 = 3 then 4 + 2 * ((ws.getD (p + 2) 0#64).toNat / 2 ^ 32)
      else 4 := by
  cases m with
  | indInfo cv caps =>
    have h0 := h.1; have hf := r1b_flagBitsK caps.flags
    rw [if_neg (by lia)]; rfl
  | ctorInfo cv nP nF T =>
    have h0 := h.1
    rw [if_neg (by lia)]; rfl
  | recInfo cv major pre isK rules =>
    have h0 := h.1; have h2 := h.2.2.1
    rw [if_pos (by lia), h2]; rfl
  | _ => exact (h : False).elim

omit [XHost] in
private theorem r1b_ixF_succK (xs : Array DeclH) (p : Nat) (nm : List Handle)
    (h : namesH xs[p]! = nm) : ixF xs (p + 1) [] = ixF xs p nm := by
  funext n; rw [ixF_succ, h]

private theorem r1b_ixAt_succK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
    (h : IXAt x g im p nm) (hn : namesH (xsOf x)[p]! = nm) : IXAt x g im (p + 1) [] := by
  rw [IXAt, r1b_ixF_succK _ _ _ hn]; exact h

private theorem r1b_fpAt_succK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} {nm : List Handle}
    (h : FPAt x fw p nm) (hn : namesH (xsOf x)[p]! = nm) : FPAt x fw (p + 1) [] := by
  intro j hj; rw [h j hj, fpF, fpF, r1b_ixF_succK _ _ _ hn]

omit [XHost] in
private theorem r1b_off8K (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c).toNat = 8 * n + c := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
private theorem r1b_addr8K (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c - a).toNat = 8 * n + c := by
  have e : a + BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 8#64 + BitVec.ofNat 64 c := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
private theorem r1b_flagK (us : List (BitVec 32)) (n : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (n + 5) 0#32)) &&& 31#32) =
      BitVec.ofNat 32 (nflag us n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, nflag, Nat.reducePow, Nat.reduceMod]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

omit [XHost] in
/-- The same, in the form with the shift by `8 * 0` a unit read at byte offset 0 may leave. -/
private theorem r1b_flag0K (us : List (BitVec 32)) (n : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD (n + 5) 0#32 >>> (8 * 0))) &&& 31#32) =
      BitVec.ofNat 32 (nflag us n) := by
  rw [Nat.mul_zero, BitVec.ushiftRight_zero]; exact r1b_flagK us n

private theorem r1b_addr4K (a : BitVec 64) (n c : Nat) (hn : n < 2 ^ 32) (hc : c < 2 ^ 16) :
    (a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a).toNat = 4 * n + c := by
  have e : a + BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c - a = BitVec.ofNat 64 n * 4#64 + BitVec.ofNat 64 c := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
private theorem r1b_nm_nextK (blk : List CInfoH) (nm : List Handle)
    (hnm : nm = (blk.take nm.length).map (·.cv.name)) (hlt : nm.length < blk.length) :
    nm ++ [blk[nm.length].cv.name] =
      (blk.take (nm ++ [blk[nm.length].cv.name]).length).map (·.cv.name) := by
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt, List.map_append, ← hnm]
  rfl

private theorem r1b_xs_memK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j < x.o.m, (x.o.cells.getD j 0#32).toNat < x.all.size) {p : Nat} (hp : p < x.o.m) :
    (xsOf x)[p]! ∈ x.all.toList := by
  have hlen : (olOf x).length = x.o.m := by
    simp only [olOf, List.length_map, List.length_take]; lia
  have hgd : ∀ j < x.o.m, (olOf x).getD j 0 = (x.o.cells.getD j 0#32).toNat := by
    intro j hj
    simp only [olOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, if_pos hj]
    cases x.o.cells[j]? <;> rfl
  have hol : ∀ c ∈ olOf x, c < x.all.size := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < x.o.m := by rw [← hlen]; exact hj
    have := hgd j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    rw [this]; exact hcells j hj'
  rw [xsOf, ofOrder_get x.all (olOf x) hol p (by rw [hlen]; exact hp), hgd p hp,
    getElem!_pos x.all _ (hcells p hp)]
  exact Array.getElem_mem_toList _

omit [XHost] in
private theorem r1b_jaK (F : Nat) (hF : F < 32) (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = false) :
    8 ≤ F ∧ F ≤ 22 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  lia

omit [XHost] in
private theorem r1b_ja_tK (F : Nat) (hF : F < 32) (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = true) :
    ¬(8 ≤ F ∧ F ≤ 22) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  lia

omit [XHost] in
private theorem r1b_rax8K (F : Nat) (h8 : 8 ≤ F) (h22 : F ≤ 22) :
    BitVec.setWidth 64 (BitVec.ofNat 32 F - 8#32) = BitVec.ofNat 64 (F - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  lia

omit [XHost] in
private theorem r1b_getD_set_neK {l : List (BitVec 64)} {i j : Nat} {a : BitVec 64} (hij : i ≠ j) :
    (l.set i a).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

omit [XHost] in
private theorem r1b_getD_set_selfK {l : List (BitVec 64)} {i : Nat} {a : BitVec 64} (hi : i < l.length) :
    (l.set i a).getD i 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

omit [XHost] in
private theorem r1b_incK (r : BitVec 64) (h : r.toNat + 1 < 2 ^ 64) : r + 1#64 = BitVec.ofNat 64 (r.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  try lia

/-- The frame's fixed words are kept by a change of other words. -/
private theorem r1b_fixC_ofK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (hl : fw'.length = fw.length)
    (he : ∀ i, (i ≤ 7 ∨ (9 ≤ i ∧ i ≤ 16) ∨ i = 32 ∨ i = 78) → fw'.getD i 0 = fw.getD i 0) : FixC x g fw' := by
  obtain ⟨⟨h00, h0, h1, h2, h3, h4, h32⟩, ⟨h6, h7, h9⟩, h5, h10, h11, h12, h13, h14, h15, h16, h78⟩ := h
  refine ⟨⟨by rw [hl]; exact h00, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by lia)]; assumption)

private theorem r1b_z1_ofK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : Z1 x g im)
    (hts : im'.ts = im.ts) (hvs : im'.vs = im.vs) (hcs : im'.cs = im.cs)
    (he : ∀ i, (i = 17 ∨ (19 ≤ i ∧ i ≤ 22)) → im'.fw.getD i 0 = im.fw.getD i 0) : Z1 x g im' := by
  obtain ⟨h1, h2, h3, h17, h19, h20, h21, h22⟩ := h
  refine ⟨by rw [hts]; exact h1, by rw [hvs]; exact h2, by rw [hcs]; exact h3, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by lia)]; assumption)

private theorem r1b_lenC_ofK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : LenC x g im)
    (hix : im'.ixs.length = im.ixs.length) (hts : im'.ts = im.ts) (hos : im'.os = im.os) (hvs : im'.vs = im.vs)
    (hsk : im'.sk = im.sk) (hcs : im'.cs = im.cs) : LenC x g im' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [hix]; exact h1, by rw [hts]; exact h2, by rw [hos]; exact h3, by rw [hvs]; exact h4,
    by rw [hsk]; exact h5, by rw [hcs]; exact h6⟩

private theorem r1b_ixAt_fwK {x : HArgs hoistV} {g : Geo} {im im' : FImg} {p : Nat} {nm : List Handle}
    (h : IXAt x g im p nm) (h8 : im'.fw.getD 8 0 = im.fw.getD 8 0) (hix : im'.ixs = im.ixs) :
    IXAt x g im' p nm := by
  obtain ⟨cnt, hc, hle, hok, hnz⟩ := h
  exact ⟨cnt, by rw [h8]; exact hc, hle, by rw [hix]; exact hok, hnz⟩

private theorem r1b_opsAt_fwK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {q : Nat} (h : OpsAt x fw q)
    (he : ∀ i, (i = 18 ∨ 48 ≤ i) → fw'.getD i 0 = fw.getD i 0) : OpsAt x fw' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [he _ (by lia)]; exact h2, fun j hj => ?_⟩
  rw [he _ (by lia), he _ (by lia)]; exact h3 j hj

omit [XHost] in
private theorem r1b_ixF_snoc_keepK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n m : Handle}
    (h : m ≠ n ∨ (ixF xs p nm n).isSome) : ixF xs p (nm ++ [n]) m = ixF xs p nm m := by
  rw [ixF_snoc]
  cases hm : ixF xs p nm m with
  | some q => rfl
  | none =>
    dsimp only
    by_cases hmn : m = n
    · subst hmn
      rcases h with h | h
      · exact absurd rfl h
      · rw [hm] at h; simp at h
    · rw [if_neg hmn]

omit [XHost] in
private theorem r1b_ixF_snoc_newK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle}
    (h : ixF xs p nm n = none) : ixF xs p (nm ++ [n]) n = some p := by
  rw [ixF_snoc, h]; simp

omit [XHost] in
private theorem r1b_fpF_snoc_keepK {st : Store} {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle}
    {j : Nat} (hk : (ixF xs p nm n).isSome ∨ findN? st (opName j) ≠ some n) :
    fpF st xs p (nm ++ [n]) j = fpF st xs p nm j := by
  unfold fpF
  cases hf : findN? st (opName j) with
  | none => rfl
  | some m =>
    show ixF xs p (nm ++ [n]) m = ixF xs p nm m
    apply r1b_ixF_snoc_keepK
    by_cases hmn : m = n
    · rcases hk with hk | hk
      · right; subst hmn; exact hk
      · exact absurd (by rw [hf, hmn]) hk
    · left; exact hmn

private theorem r1b_fpAt_snoc_keepK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} {nm : List Handle}
    {n : Handle} (h : FPAt x fw p nm)
    (hk : ∀ j < 15, (ixF (xsOf x) p nm n).isSome ∨ findN? x.st (opName j) ≠ some n) :
    FPAt x fw p (nm ++ [n]) := by
  intro j hj; rw [h j hj, r1b_fpF_snoc_keepK (hk j hj)]

private theorem r1b_fpAt_snoc_setK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} {nm : List Handle}
    {n : Handle} {g : Nat} (h : FPAt x fw p nm) (hl : fw.length = 79) (hg : g < 15)
    (hfg : findN? x.st (opName g) = some n) (hnone : ixF (xsOf x) p nm n = none)
    (huniq : ∀ j < 15, j ≠ g → findN? x.st (opName j) ≠ some n) {v : BitVec 64}
    (hv : v = BitVec.ofNat 64 (p + 1)) :
    FPAt x (fw.set (33 + g) v) p (nm ++ [n]) := by
  subst hv
  intro j hj
  by_cases hjg : j = g
  · subst hjg
    rw [r1b_getD_set_selfK (by lia)]
    unfold fpF
    rw [hfg]
    show BitVec.ofNat 64 (p + 1) = BitVec.ofNat 64 (enc (ixF (xsOf x) p (nm ++ [n]) n))
    rw [r1b_ixF_snoc_newK hnone]; rfl
  · rw [r1b_getD_set_neK (by lia), h j hj, r1b_fpF_snoc_keepK (Or.inr (huniq j hj hjg))]

omit [XHost] in
/-- The FP cell of op `g` stands for `ixF` at its name. -/
private theorem r1b_fp_cellK {st : Store} {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle} {g : Nat}
    (hfg : findN? st (opName g) = some n) : fpF st xs p nm g = ixF xs p nm n := by
  unfold fpF; rw [hfg]; rfl

omit [XHost] in
private theorem r1b_homeK (lg n : Nat) (hlg : lg ≤ 64) :
    (11400714819323198485#64 * BitVec.ofNat 64 n) >>> (64 - lg) = BitVec.ofNat 64 (probeAt lg n 0) := by
  have hh := homeOf_lt lg n hlg
  have hpow : 2 ^ lg ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hlg
  rw [probeAt_zero lg n hlg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  rfl

omit [XHost] in
private theorem r1b_enc_zeroK {v : Option Nat} (hv : ∀ q, v = some q → q < 2 ^ 63)
    (h : BitVec.ofNat 64 (enc v) = 0#64) : v = none := by
  cases v with
  | none => rfl
  | some q =>
    exfalso
    have hq := hv q rfl
    have h2 := congrArg BitVec.toNat h
    simp only [enc, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (by lia)] at h2
    lia

omit [XHost] in
private theorem r1b_enc_neK {v : Option Nat} (h : BitVec.ofNat 64 (enc v) ≠ 0#64) : v.isSome := by
  cases v with
  | none => exact absurd rfl h
  | some q => rfl

omit [XHost] in
private theorem r1b_ixF_ltK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle} (hp : p < 2 ^ 63) :
    ∀ q, ixF xs p nm n = some q → q < 2 ^ 63 := fun q h => by have := (ixF_le h).1; lia

omit [XHost] in
private theorem r1b_getD_set_ne'K {l : List (BitVec 64)} {i j : Nat} {a : BitVec 64} (hij : i ≠ j) :
    (l.set i a).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

omit [XHost] in
private theorem r1b_shamtK (lg : Nat) (h1 : 10 ≤ lg) (h2 : lg ≤ 31) :
    (BitVec.extractLsb' 0 8 (BitVec.ofNat 64 (64 - lg))).toNat &&& 63 = 64 - lg := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  lia

set_option maxHeartbeats 4000000 in
theorem r_h1MemK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (blk : List CInfoH) (nm : List Handle) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.h1Mem g im blk nm) := by
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
    hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnm, hnml, hb18, h13, ⟨q, hrbp, hqt, hr8,
    hmems⟩, hix, hfp, hops⟩ := hpre
  have hfixC := hfix
  have hmems0 := hmems
  obtain ⟨⟨hfl, hf0, hf1, hf2, hf3, hf4, hf32⟩, ⟨hf6, hf7, hf9⟩, hf5, hf10, hf11, hf12, hf13, hf14, hf15, hf16,
    hf78⟩ := hfix
  have hfw79 : im.fw.length = 79 := hfl
  have hf7' : im.fw.getD 7 0#64 = BitVec.ofNat 64 (64 - g.lg) := hf7
  have hlg10 : 10 ≤ g.lg := hgeo.1.1
  have hlg31 : g.lg ≤ 31 := hgeo.1.2.1
  have hpow31 : 2 ^ g.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg31
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hnc := hds.nle
  have hc58 := hds.cap58
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hdl := hds.dlen
  have hbl := hds.blen
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
  have a0 := r1b_addr0K _ _ q hrbp (by lia)
  have a8 := r1b_addrK _ _ q 8 hrbp (by lia)
  have a20 := r1b_addrK _ _ q 20 hrbp (by lia)
  have hRb : WrOK s.regs.rbp.toBitVec (8 * x.d.bw.length - 8 * q) := hKw.within (by rw [a0]; lia)
  have E0 := fun (_ : Unit) => (⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18, h13,
      hrbp, hqt⟩, ⟨hr8, hfl, hf0, hf1, hf2, hf3, hf4, hf32, hf6⟩, ⟨hf7, hf9, hf5, hf10, hf11, hf12, hf13, hf14, hf15⟩,
      ⟨hf16, hf78, hf7', hlg10, hlg31, hpow31, hBw, hDw, hKw⟩, ⟨hnc, hc58, htb, hb32, hdl, hbl, a0, a8, a20⟩, ⟨hRb,
      hcap⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _) ∧ (_ ∧ _))
  clear hsp h14 h15 hdf hmc hm6 hmn hn28 ht30 hp h12 hxs hnm hnml hb18 h13 hrbp hqt hr8 hfl hf0 hf1 hf2 hf3 hf4 hf32
    hf6 hf7 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf7' hlg10 hlg31 hpow31 hBw hDw hKw hnc hc58 htb hb32 hdl
    hbl a0 a8 a20 hRb hcap
  xrun hk
  all_goals obtain ⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18, h13, hrbp, hqt⟩,
              ⟨hr8, hfl, hf0, hf1, hf2, hf3, hf4, hf32, hf6⟩, ⟨hf7, hf9, hf5, hf10, hf11, hf12, hf13, hf14, hf15⟩,
              ⟨hf16, hf78, hf7', hlg10, hlg31, hpow31, hBw, hDw, hKw⟩, ⟨hnc, hc58, htb, hb32, hdl, hbl, a0, a8, a20⟩,
              ⟨hRb, hcap⟩⟩ := E0 ()
  · xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  · rename_i hz h4
    have h4' : 4 ≤ s.regs.r8.toBitVec.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at h4; lia
    have hr13 : s.regs.r13.toBitVec ≠ 0#64 := by simpa using hz
    have hz2 : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => hr13 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hlt : nm.length < blk.length := by lia
    rw [List.drop_eq_getElem_cons hlt] at hmems
    obtain ⟨hm0, hmems'⟩ := hmems
    have hW := r1b_mem_wordsK hm0
    have hname := r1b_mem_nameK hm0
    have j8 : (8 * q + 8) / 8 = q + 1 := by lia
    have hxm := r1b_xs_memK x hmc hcells hp
    rw [hxs] at hxm
    obtain ⟨hn3, hfl⟩ := hneeds.flags _ hxm blk[nm.length].cv.name
      (show _ ∈ blk.map (·.cv.name) from List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
    have E1 := fun (_ : Unit) => (⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18,
        h13, hrbp, hf0⟩, ⟨hf1, hf2, hf3, hf4, hf32, hf6, hf7, hf9, hf5⟩, ⟨hf10, hf11, hf12, hf13, hf14, hf15, hf16,
        hf78, hf7'⟩, ⟨hlg10, hlg31, hpow31, hBw, hDw, hKw, hnc, hc58, hdl⟩, ⟨a20, hz, h4, hr13, hz2, hW, hname, j8,
        hn3⟩, ⟨hfl, hcap⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _))
    clear hsp h14 h15 hdf hmc hm6 hmn hn28 ht30 hp h12 hxs hnm hnml hb18 h13 hrbp hf0 hf1 hf2 hf3 hf4 hf32 hf6 hf7 hf9
      hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf7' hlg10 hlg31 hpow31 hBw hDw hKw hnc hc58 hdl a20 hz h4 hr13 hz2
      hW hname j8 hn3 hfl hcap
    xstep 1
    all_goals obtain ⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18, h13, hrbp,
                hf0⟩, ⟨hf1, hf2, hf3, hf4, hf32, hf6, hf7, hf9, hf5⟩, ⟨hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf78,
                hf7'⟩, ⟨hlg10, hlg31, hpow31, hBw, hDw, hKw, hnc, hc58, hdl⟩, ⟨a20, hz, h4, hr13, hz2, hW, hname, j8,
                hn3⟩, ⟨hfl, hcap⟩⟩ := E1 ()
    simp only [a8, j8]
    have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD (q + 1) 0#64)) =
        BitVec.ofNat 64 blk[nm.length].cv.name := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [← hname]
      try lia
    rw [hrdx]
    have hnm32 : blk[nm.length].cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
    have hnmD : (blk.getD nm.length default).cv.name = blk[nm.length].cv.name := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hnm' := r1b_nm_nextK blk nm hnm hlt
    obtain ⟨n, hN⟩ : ∃ n : Nat, blk[nm.length].cv.name = n := ⟨_, rfl⟩
    rw [hN] at hnm' hfl hn3 hname hnm32 hnmD ⊢
    have i2 := r1b_addr4K s.regs.r15.toBitVec n 20 hnm32 (by decide)
    have i2' : (BitVec.ofNat 64 n * 4#64 + 20#64).toNat = 4 * n + 20 := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hnmT : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; lia
    have hF32 : nflag x.img.us n < 32 := Nat.mod_lt _ (by decide)
    have j1 : (4 * n + 20) / 4 = n + 5 := by lia
    have j2 : (4 * n + 20) % 4 = 0 := by lia
    have hn3' : n + 6 ≤ x.img.us.length := hn3
    have hfg' : ∀ j < 15, (nflag x.img.us n = 8 + j ↔ findN? x.st (opName j) = some n) := hfl
    clear hn3 hfl
    have hp32 : s.regs.rbx.toBitVec.toNat + 1 < 2 ^ 32 := by lia
    have E2 := fun (_ : Unit) => (⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18,
        h13, hrbp, hqt⟩, ⟨hr8, hfl, hf0, hf1, hf2, hf3, hf4, hf32, hf6⟩, ⟨hf7, hf9, hf5, hf10, hf11, hf12, hf13, hf14,
        hf15⟩, ⟨hf16, hf78, hf7', hlg10, hlg31, hpow31, hDw, hKw, hnc⟩, ⟨hc58, htb, hb32, hdl, hbl, a0, a8, a20, hRb⟩,
        ⟨hz, h4, h4', hr13, hz2, hW, j8, hrdx, hnmD⟩, ⟨hname, hnm', hN, i2, i2', hF32, j1, j2, hp32⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hsp h14 h15 hdf hmc hm6 hmn hn28 ht30 hp h12 hxs hnm hnml hb18 h13 hrbp hqt hr8 hfl hf0 hf1 hf2 hf3 hf4 hf32
      hf6 hf7 hf9 hf5 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf78 hf7' hlg10 hlg31 hpow31 hDw hKw hnc hc58 htb hb32 hdl
      hbl a0 a8 a20 hRb hz h4 h4' hr13 hz2 hW j8 hrdx hnmD hname hnm' hN i2 i2' hF32 j1 j2 hp32
    xstep 5
    all_goals obtain ⟨⟨hsp, h14, h15, hdf, hmc, hm6, hmn, hn28, ht30⟩, ⟨hp, h12, hxs, hnm, hnml, hb18, h13, hrbp,
                hqt⟩, ⟨hr8, hfl, hf0, hf1, hf2, hf3, hf4, hf32, hf6⟩, ⟨hf7, hf9, hf5, hf10, hf11, hf12, hf13, hf14,
                hf15⟩, ⟨hf16, hf78, hf7', hlg10, hlg31, hpow31, hDw, hKw, hnc⟩, ⟨hc58, htb, hb32, hdl, hbl, a0, a8,
                a20, hRb⟩, ⟨hz, h4, h4', hr13, hz2, hW, j8, hrdx, hnmD⟩, ⟨hname, hnm', hN, i2, i2', hF32, j1, j2,
                hp32⟩⟩ := E2 ()
    rotate_left
    ·
      rename_i hja
      simp only [i2, i2', hnmT, j1, j2, Nat.reduceMul, Nat.reduceDiv, r1b_flag0K, r1b_flagK] at hja ⊢
      obtain ⟨hF8, hF22⟩ := r1b_jaK _ hF32 hja
      rw [r1b_rax8K _ hF8 hF22]
      have hi8 := r1b_addr8K s.regs.rsp.toBitVec (nflag x.img.us n - 8) 264 (by lia) (by decide)
      have hi8' := r1b_off8K (nflag x.img.us n - 8) 264 (by lia) (by decide)
      have j264 : (8 * (nflag x.img.us n - 8) + 264) / 8 = 33 + (nflag x.img.us n - 8) := by lia
      have hfgF : findN? x.st (opName (nflag x.img.us n - 8)) = some n := (hfg' _ (by lia)).1 (by lia)
      have huniq : ∀ j < 15, j ≠ nflag x.img.us n - 8 → findN? x.st (opName j) ≠ some n :=
        fun j hj hne h => hne (by have := (hfg' j hj).2 h; lia)
      have hcell : im.fw.getD (33 + (nflag x.img.us n - 8)) 0 =
          BitVec.ofNat 64 (enc (ixF (xsOf x) s.regs.rbx.toBitVec.toNat nm n)) := by
        rw [hfp _ (by lia), r1b_fp_cellK hfgF]
      xrunH hk
      ·
        rename_i hzz _ _ _ _ _ _ _
        simp only [hi8, hi8', j264] at hzz
        have hz0 : im.fw.getD (33 + (nflag x.img.us n - 8)) 0#64 ≠ 0#64 := by simpa using hzz
        have hsome := r1b_enc_neK (fun h => hz0 (hcell.trans h))
        rw [hf7', r1b_shamtK _ hlg10 hlg31, r1b_homeK _ _ (by lia)]
        xcut (.n2Probe g im blk nm n 0)
        · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
            hm6, hmn, hn28, ht30⟩, hfixC, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnm, hlt, hb18, hnmD.symm,
            hnm32, h13, h4', ⟨q, hrbp, hqt, hr8, hmems0⟩, hix, r1b_fpAt_snoc_keepK hfp (fun j _ => Or.inl hsome), hops,
            rfl, rfl, rfl, Nat.two_pow_pos _, fun e he => absurd he (Nat.not_lt_zero _)⟩
        · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
          xnormt
          xsep hm
        · lia
      ·
        rename_i hzz _ _ _ _ _ _ _
        simp only [hi8, hi8', j264] at hzz ⊢
        have hnone := r1b_enc_zeroK (r1b_ixF_ltK (by lia)) (hcell.symm.trans hzz)
        rw [r1b_getD_set_ne'K (by lia : 33 + (nflag x.img.us n - 8) ≠ 7), hf7', r1b_shamtK _ hlg10 hlg31,
          r1b_homeK _ _ (by lia)]
        xcut (.n2Probe g ⟨im.fw.set (33 + (nflag x.img.us n - 8)) (s.regs.rbx.toBitVec + 1#64), im.ixs, im.ts,
          im.os, im.vs, im.sk, im.cs⟩ blk nm n 0)
        · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
            hm6, hmn, hn28, ht30⟩,
            r1b_fixC_ofK hfixC (by rw [List.length_set]) (fun i hi => r1b_getD_set_neK (by lia)), hgeo,
            r1b_lenC_ofK hlen rfl rfl rfl rfl rfl rfl⟩,
            r1b_z1_ofK hz1 rfl rfl rfl (fun i hi => r1b_getD_set_neK (by lia)),
            hp, h12, ⟨nP, hxs⟩, hnm, hlt, hb18, hnmD.symm, hnm32, h13, h4', ⟨q, hrbp, hqt, hr8, hmems0⟩,
            r1b_ixAt_fwK hix (r1b_getD_set_neK (by lia)) rfl,
            r1b_fpAt_snoc_setK hfp hfw79 (by lia) hfgF hnone huniq (r1b_incK _ (by lia)),
            r1b_opsAt_fwK hops (fun i hi => r1b_getD_set_neK (by lia)), rfl, rfl, rfl, Nat.two_pow_pos _,
            fun e he => absurd he (Nat.not_lt_zero _)⟩
        · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
          xnormt
          xsep hm
        · lia
    ·
      xrunH hk
      rename_i hja _ _ _ _ _ _ _
      simp only [i2, i2', hnmT, j1, j2, Nat.reduceMul, Nat.reduceDiv, r1b_flag0K, r1b_flagK] at hja
      have hout := r1b_ja_tK _ hF32 hja
      rw [hf7', r1b_shamtK _ hlg10 hlg31, r1b_homeK _ _ (by lia)]
      xcut (.n2Probe g im blk nm n 0)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
          hm6, hmn, hn28, ht30⟩, hfixC, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnm, hlt, hb18, hnmD.symm, hnm32,
          h13, h4', ⟨q, hrbp, hqt, hr8, hmems0⟩, hix, ?_, hops, rfl, rfl, rfl, Nat.two_pow_pos _,
          fun e he => absurd he (Nat.not_lt_zero _)⟩
        exact r1b_fpAt_snoc_keepK hfp (fun j hj => Or.inr (fun h => hout (by have := (hfg' j hj).2 h; lia)))
      · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
        xnormt
        xsep hm
      · lia
  · rename_i hz
    have hz2 : s.regs.r13.toBitVec.toNat = 0 := by rw [hz]; rfl
    have hl : nm.length = blk.length := by lia
    have hrb : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hnmb : namesH (xsOf x)[s.regs.rbx.toBitVec.toNat]! = nm := by
      rw [hxs, hnm, hl, List.take_length]; rfl
    xcut (.h1Rec g im)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, ⟨⟨hfl, hf0, hf1, hf2, hf3, hf4, hf32⟩, ⟨hf6, hf7, hf9⟩, hf5, hf10, hf11, hf12, hf13,
        hf14, hf15, hf16, hf78⟩, hgeo, hlen⟩, hz1, ?_, h12, ?_, ?_, ?_⟩
      · rw [hrb]; lia
      · rw [hrb]; exact r1b_ixAt_succK hix hnmb
      · rw [hrb]; exact r1b_fpAt_succK hfp hnmb
      · rw [hrb]; exact hops
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · rw [hrb]; lia

end ConLecheX86.F2.Prove.F10.HoistC16
