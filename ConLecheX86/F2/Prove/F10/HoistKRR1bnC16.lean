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
private theorem r1bn_addrK (rbp bb : BitVec 64) (p c : Nat) (h : rbp = bb + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p + c < 2 ^ 64) :
    (rbp + BitVec.ofNat 64 c - bb).toNat = 8 * p + c := by
  rw [h]
  have e : bb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 c - bb = BitVec.ofNat 64 (8 * p + c) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (8 * p) = D; generalize BitVec.ofNat 64 c = C; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
private theorem r1bn_addr0K (rbp bb : BitVec 64) (p : Nat) (h : rbp = bb + BitVec.ofNat 64 (8 * p))
    (hp : 8 * p < 2 ^ 64) :
    (rbp - bb).toNat = 8 * p := by
  rw [h]
  have e : bb + BitVec.ofNat 64 (8 * p) - bb = BitVec.ofNat 64 (8 * p) := by
    generalize BitVec.ofNat 64 (8 * p) = D; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

omit [XHost] in
private theorem r1bn_flagBitsK (f) : ConLecheX86.Prove.F1.Decl.flagBits f % 256 = 0 := by
  cases f with
  | none => rfl
  | some f =>
    show (256 + 512 * f.isImpredicative.toNat + 1024 * f.isK.toNat + 2048 * f.hasProjections.toNat +
      4096 * f.hasEta.toNat + 8192 * f.hasLargeElim.toNat) % 256 = 0
    omega

omit [XHost] in
private theorem r1bn_mem_wordsK {ws : List (BitVec 64)} {top p : Nat} {m : CInfoH} (h : MemberAt ws top p m) :
    ciWords m = if (ws.getD p 0#64).toNat % 256 = 3 then 4 + 2 * ((ws.getD (p + 2) 0#64).toNat / 2 ^ 32)
      else 4 := by
  cases m with
  | indInfo cv caps =>
    have h0 := h.1; have hf := r1bn_flagBitsK caps.flags
    rw [if_neg (by omega)]; rfl
  | ctorInfo cv nP nF T =>
    have h0 := h.1
    rw [if_neg (by omega)]; rfl
  | recInfo cv major pre isK rules =>
    have h0 := h.1; have h2 := h.2.2.1
    rw [if_pos (by omega), h2]; rfl
  | _ => exact (h : False).elim

omit [XHost] in
private theorem r1bn_nm_nextK (blk : List CInfoH) (nm : List Handle)
    (hnm : nm = (blk.take nm.length).map (·.cv.name)) (hlt : nm.length < blk.length) :
    nm ++ [blk[nm.length].cv.name] =
      (blk.take (nm ++ [blk[nm.length].cv.name]).length).map (·.cv.name) := by
  rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlt, List.map_append, ← hnm]
  rfl

omit [XHost] in
private theorem r1bn_jaK (F : Nat) (hF : F < 32) (h : (14#32).ult (BitVec.ofNat 32 F - 8#32) = false) :
    8 ≤ F ∧ F ≤ 22 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod] at h
  omega

omit [XHost] in
private theorem r1bn_getD_set_neK {l : List (BitVec 64)} {i j : Nat} {a : BitVec 64} (hij : i ≠ j) :
    (l.set i a).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

omit [XHost] in
private theorem r1bn_getD_set_selfK {l : List (BitVec 64)} {i : Nat} {a : BitVec 64} (hi : i < l.length) :
    (l.set i a).getD i 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

omit [XHost] in
private theorem r1bn_ofNat_incK (c : Nat) (h : c + 1 < 2 ^ 64) : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; all_goals omega

/-- The frame's fixed words are kept by a change of other words. -/
private theorem r1bn_fixC_ofK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (hl : fw'.length = fw.length)
    (he : ∀ i, (i ≤ 7 ∨ (9 ≤ i ∧ i ≤ 16) ∨ i = 32 ∨ i = 78) → fw'.getD i 0 = fw.getD i 0) : FixC x g fw' := by
  obtain ⟨⟨h00, h0, h1, h2, h3, h4, h32⟩, ⟨h6, h7, h9⟩, h5, h10, h11, h12, h13, h14, h15, h16, h78⟩ := h
  refine ⟨⟨by rw [hl]; exact h00, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by omega)]; assumption)

private theorem r1bn_z1_ofK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : Z1 x g im)
    (hts : im'.ts = im.ts) (hvs : im'.vs = im.vs) (hcs : im'.cs = im.cs)
    (he : ∀ i, (i = 17 ∨ (19 ≤ i ∧ i ≤ 22)) → im'.fw.getD i 0 = im.fw.getD i 0) : Z1 x g im' := by
  obtain ⟨h1, h2, h3, h17, h19, h20, h21, h22⟩ := h
  refine ⟨by rw [hts]; exact h1, by rw [hvs]; exact h2, by rw [hcs]; exact h3, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by omega)]; assumption)

private theorem r1bn_lenC_ofK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : LenC x g im)
    (hix : im'.ixs.length = im.ixs.length) (hts : im'.ts = im.ts) (hos : im'.os = im.os) (hvs : im'.vs = im.vs)
    (hsk : im'.sk = im.sk) (hcs : im'.cs = im.cs) : LenC x g im' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [hix]; exact h1, by rw [hts]; exact h2, by rw [hos]; exact h3, by rw [hvs]; exact h4,
    by rw [hsk]; exact h5, by rw [hcs]; exact h6⟩

private theorem r1bn_opsAt_fwK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {q : Nat} (h : OpsAt x fw q)
    (he : ∀ i, (i = 18 ∨ 48 ≤ i) → fw'.getD i 0 = fw.getD i 0) : OpsAt x fw' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [he _ (by omega)]; exact h2, fun j hj => ?_⟩
  rw [he _ (by omega), he _ (by omega)]; exact h3 j hj

private theorem r1bn_fpAt_fwK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p : Nat} {nm : List Handle}
    (h : FPAt x fw p nm) (he : ∀ i, 33 ≤ i → i < 48 → fw'.getD i 0 = fw.getD i 0) : FPAt x fw' p nm := by
  intro j hj; rw [he _ (by omega) (by omega)]; exact h j hj

omit [XHost] in
private theorem r1bn_ixF_snoc_keepK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n m : Handle}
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
private theorem r1bn_ixF_snoc_newK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle}
    (h : ixF xs p nm n = none) : ixF xs p (nm ++ [n]) n = some p := by
  rw [ixF_snoc, h]; simp

private theorem r1bn_ixAt_snoc_foundK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
    {n : Handle} (h : IXAt x g im p nm) (hs : (ixF (xsOf x) p nm n).isSome) : IXAt x g im p (nm ++ [n]) := by
  have e : ixF (xsOf x) p (nm ++ [n]) = ixF (xsOf x) p nm := by
    funext m
    apply r1bn_ixF_snoc_keepK
    by_cases hmn : m = n
    · right; first | exact hs | (rw [hmn]; exact hs)
    · left; exact hmn
  obtain ⟨cnt, hc, hle, hok, hnz⟩ := h
  exact ⟨cnt, hc, hle, by rw [e]; exact hok, by rw [e]; exact hnz⟩

private theorem r1bn_ixAt_snoc_insK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
    {n d cnt : Nat} (hix : IXOK g.lg im.ixs (ixF (xsOf x) p nm) cnt) (hnz : IXNoZero (ixF (xsOf x) p nm))
    (hcnt : cnt + 1 ≤ 2 ^ (g.lg - 1)) (hn : n < 2 ^ 32) (hp : p + 1 < 2 ^ 32)
    (hb : ∀ e < d, im.ixs.getD (probeAt g.lg n e) 0 ≠ 0 ∧ lo32 (im.ixs.getD (probeAt g.lg n e) 0) ≠ n)
    (hz : im.ixs.getD (probeAt g.lg n d) 0 = 0) (fw' : List (BitVec 64))
    (hfw8 : fw'.getD 8 0 = BitVec.ofNat 64 (cnt + 1)) :
    IXAt x g ⟨fw', im.ixs.set (probeAt g.lg n d) (ixEnc n p), im.ts, im.os, im.vs, im.sk, im.cs⟩ p
      (nm ++ [n]) := by
  have hnone := ix_absent hix hnz hn hb hz
  have hins := ix_insert hix hnz hn hp hnone (fun e he => (hb e he).1) hz
  have e : ∀ m, (fun y => if y = n then some p else ixF (xsOf x) p nm y) m = ixF (xsOf x) p (nm ++ [n]) m := by
    intro m
    by_cases hmn : m = n
    · subst hmn; simp only [if_pos rfl]; exact (r1bn_ixF_snoc_newK hnone).symm
    · simp only [if_neg hmn]; exact (r1bn_ixF_snoc_keepK (Or.inl hmn)).symm
  exact ⟨cnt + 1, hfw8, hcnt, hins.congr e, (hnz.insert hn hp).congr e⟩

omit [XHost] in
private theorem r1bn_keyK {x y : BitVec 64} {u v : Nat} (hx : x.toNat = u) (hy : y.toNat = v) (hu : u < 2 ^ 32)
    (hv : v < 2 ^ 32) : y <<< 32 ||| x = BitVec.ofNat 64 (u + v * 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hv' : v * 2 ^ 32 < 2 ^ 64 := by
    have : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos 32)
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hx, hy, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt (by omega : u + v * 2 ^ 32 < 2 ^ 64), Nat.mul_comm v (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt hu]
  omega

omit [XHost] in
private theorem r1bn_slotK (r : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) (hr : r.toNat + 1 < 2 ^ 32) :
    (r + 1#64) <<< 32 ||| BitVec.ofNat 64 n = ixEnc n r.toNat := by
  rw [r1bn_keyK (u := n) (v := r.toNat + 1) (by rw [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn hr]
  rfl

omit [XHost] in
private theorem r1bn_probe_nextK (lg n d : Nat) (hlg : lg ≤ 31) :
    (BitVec.ofNat 64 (probeAt lg n d) + 1#64) &&& BitVec.ofNat 64 (2 ^ lg - 1) =
      BitVec.ofNat 64 (probeAt lg n (d + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hP := probeAt_lt lg n d
  have hpow : 2 ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg
  have hP1 := probeAt_lt lg n (d + 1)
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := probeAt lg n d) (by omega),
    Nat.mod_eq_of_lt (a := 2 ^ lg - 1) (by omega), Nat.mod_eq_of_lt (a := 1) (by decide),
    Nat.mod_eq_of_lt (a := probeAt lg n d + 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, probeAt_succ,
    Nat.mod_eq_of_lt (a := (probeAt lg n d + 1) % 2 ^ lg) (by rw [← probeAt_succ]; omega)]

omit [XHost] in
private theorem r1bn_byte_neK (w : BitVec 64) (h : (BitVec.setWidth 8 w == 3#8) = false) : w.toNat % 256 ≠ 3 := by
  intro he
  have : BitVec.setWidth 8 w = 3#8 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  simp [this] at h

omit [XHost] in
private theorem r1bn_byte_eqK (w : BitVec 64) (h : BitVec.setWidth 8 w = 3#8) : w.toNat % 256 = 3 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
private theorem r1bn_rulesK (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 2#64 + 4#64).toNat = 4 + 2 * (w.toNat / 2 ^ 32) := by
  have hw := w.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod] at hw ⊢
  omega

omit [XHost] in
private theorem r1bn_advK (rbp bb A r8 : BitVec 64) (q W top : Nat) (hrbp : rbp = bb + BitVec.ofNat 64 (8 * q))
    (hA : A.toNat = W) (hr8 : r8.toNat = top - q) (hq : q ≤ top) (ht : top ≤ 2 ^ 30) (hle : A.toNat ≤ r8.toNat) :
    rbp + A * 8#64 = bb + BitVec.ofNat 64 (8 * (q + W)) ∧ (r8 - A).toNat = top - (q + W) ∧ q + W ≤ top := by
  have hW : W ≤ top - q := by omega
  have hA' : A = BitVec.ofNat 64 W := by
    apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  subst hA' hrbp
  refine ⟨?_, ?_, by omega⟩
  · rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hr8, Nat.reducePow]; omega

omit [XHost] in
private theorem r1bn_decK (r : BitVec 64) (a b : Nat) (h : r.toNat = a - b) (hb : b < a) (ha : a < 2 ^ 18) :
    (r - 1#64).toNat = a - (b + 1) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h, Nat.reducePow]; omega

omit [XHost] in
private theorem r1bn_lo32_neK (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.setWidth 32 (BitVec.ofNat 64 n)) = false) : lo32 w ≠ n := by
  intro he
  have e : BitVec.setWidth 32 w = BitVec.setWidth 32 (BitVec.ofNat 64 n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    unfold lo32 at he; omega
  rw [e] at h; simp at h

omit [XHost] in
private theorem r1bn_lo32_eqK (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.setWidth 32 (BitVec.ofNat 64 n)) : lo32 w = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  unfold lo32; omega

set_option maxHeartbeats 4000000 in
/-- The region of `n2Probe`: the probe of an IND member's name in IX (next slot, insert, found), then h1_step
(the member's words, the room check) back to `h1Mem` with `nm ++ [n]`. -/
theorem r_n2ProbeK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (blk : List CInfoH) (nm : List Handle) (n d : Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.n2Probe g im blk nm n d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
    hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnm, hnml, hb18, hnD, hn32, h13, h4s,
    ⟨q, hrbp, hqt, hr8, hmems⟩, hix, hfp, hops, hrdx, hrax, hd, hprev⟩ := hpre
  have hfl79 : im.fw.length = 79 := hfix.1.1
  have hf6 : im.fw.getD 6 0#64 = BitVec.ofNat 64 (2 ^ g.lg - 1) := hfix.2.1.1
  have hf9 : im.fw.getD 9 0#64 = BitVec.ofNat 64 (2 ^ (g.lg - 1)) := hfix.2.1.2.2
  have hlg10 : 10 ≤ g.lg := hgeo.1.1
  have hlg31 : g.lg ≤ 31 := hgeo.1.2.1
  have hgx : 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg ≤ hxOf x := hgeo.2.2.2
  have hBw : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hR12 : WrOK s.regs.r12.toBitVec (hxOf x) := by
    rw [h12]; have h1 := hha.1; rw [hneeds.zero, List.length_replicate] at h1; exact h1
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hbl := hds.blen
  have hpow31 : 2 ^ g.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg31
  have hpowh : 2 ^ (g.lg - 1) < 2 ^ g.lg := Nat.pow_lt_pow_right (by decide) (by omega)
  have hPl : probeAt g.lg n d < 2 ^ g.lg := probeAt_lt _ _ _
  have hraxn : s.regs.rax.toBitVec.toNat = probeAt g.lg n d := by
    rw [hrax, BitVec.toNat_ofNat]; omega
  have hq4 : q + 4 ≤ x.d.top := by omega
  simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
  have a0 := r1bn_addr0K _ _ q hrbp (by omega)
  have a20 := r1bn_addrK _ _ q 20 hrbp (by omega)
  have hRb : WrOK s.regs.rbp.toBitVec (8 * x.d.bw.length - 8 * q) := hKw.within (by rw [a0]; omega)
  have hixl : im.ixs.length = 2 ^ g.lg := hlen.1
  have aslot : (s.regs.r12.toBitVec + s.regs.rax.toBitVec * 8#64 - (hiOf x).hb).toNat = 8 * probeAt g.lg n d := by
    rw [h12, hrax]
    have e : (hiOf x).hb + BitVec.ofNat 64 (probeAt g.lg n d) * 8#64 - (hiOf x).hb =
        BitVec.ofNat 64 (probeAt g.lg n d) * 8#64 := by bv_omega
    rw [e]; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have j8 : 8 * probeAt g.lg n d / 8 = probeAt g.lg n d := by omega
  obtain ⟨cnt, hc8, hcle, hixok, hnz⟩ := hix
  have hix : IXAt x g im s.regs.rbx.toBitVec.toNat nm := ⟨cnt, hc8, hcle, hixok, hnz⟩
  replace hc8 : im.fw.getD 8 0#64 = BitVec.ofNat 64 cnt := hc8
  have jq : 8 * q / 8 = q := by omega
  have j20a : (8 * q + 20) / 8 = q + 2 := by omega
  have j20b : 8 * ((8 * q + 20) % 8) = 32 := by omega
  have hrbx1 : s.regs.rbx.toBitVec.toNat + 1 < 2 ^ 32 := by omega
  have hmcopy := hmems
  rw [List.drop_eq_getElem_cons hnml] at hmcopy
  obtain ⟨hm0, hmems'⟩ := hmcopy
  have hW := r1bn_mem_wordsK hm0
  have hnD' : n = blk[nm.length].cv.name := by
    rw [hnD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnml, Option.getD_some]
  have hnmN : nm ++ [n] = (blk.take (nm ++ [n]).length).map (·.cv.name) := by
    rw [hnD']; exact r1bn_nm_nextK blk nm hnm hnml
  have hlenN : (nm ++ [n]).length ≤ blk.length := by
    rw [List.length_append, List.length_singleton]; omega
  have h13N : (s.regs.r13.toBitVec - 1#64).toNat = blk.length - (nm ++ [n]).length := by
    rw [List.length_append, List.length_singleton]; exact r1bn_decK _ _ _ h13 hnml (by omega)
  have hmemN : MembersAt x.d.bw x.d.top (q + ciWords blk[nm.length]) (blk.drop (nm ++ [n]).length) := by
    rw [List.length_append, List.length_singleton]; exact hmems'
  xrun hk
  ·
    rename_i hz hlo _
    rw [aslot, j8] at hz hlo
    rw [hrdx] at hlo
    have hz' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hz
    have hlo' := r1bn_lo32_neK _ n hn32 hlo
    have hall : ∀ e < d + 1, im.ixs.getD (probeAt g.lg n e) 0 ≠ 0 ∧
        lo32 (im.ixs.getD (probeAt g.lg n e) 0) ≠ n := by
      intro e he
      by_cases hed : e < d
      · exact hprev e hed
      · have : e = d := by omega
        subst this; exact ⟨hz', hlo'⟩
    have hd1 : d + 1 < 2 ^ g.lg := by
      have := ix_probe_le hixok (n := n) (d := d + 1) (by omega) (fun e he => (hall e he).1)
      omega
    xcut (.n2Probe g im blk nm n (d + 1))
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnm, hnml, hb18, hnD, hn32, h13, h4s,
        ⟨q, hrbp, hqt, hr8, hmems⟩, hix, hfp, hops, hrdx, ?_, hd1, hall⟩
      rw [hrax, hf6]; exact r1bn_probe_nextK _ _ _ hlg31
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i hz hne _ _ _ hbyte hroom
    rw [aslot, j8] at hz
    rw [hc8, hf9] at hne
    have hcne : cnt ≠ 2 ^ (g.lg - 1) := by intro he; rw [he] at hne; simp at hne
    have hcnt1 : cnt + 1 ≤ 2 ^ (g.lg - 1) := by omega
    rw [a0, jq] at hbyte
    have hW4 : ciWords blk[nm.length] = 4 := by rw [hW, if_neg (r1bn_byte_neK _ hbyte)]
    have e1 : s.regs.rbp.toBitVec + 32#64 = x.d.bb + BitVec.ofNat 64 (8 * (q + ciWords blk[nm.length])) := by
      rw [hW4, hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    have e2 : (s.regs.r8.toBitVec - 4#64).toNat = x.d.top - (q + ciWords blk[nm.length]) := by
      rw [hW4]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hr8, Nat.reducePow]; omega
    have e3 : q + ciWords blk[nm.length] ≤ x.d.top := by omega
    rw [aslot, j8, hc8, r1bn_ofNat_incK cnt (by omega), hrdx, r1bn_slotK _ n hn32 hrbx1]
    xcut (.h1Mem g ⟨im.fw.set 8 (BitVec.ofNat 64 (cnt + 1)),
      im.ixs.set (probeAt g.lg n d) (ixEnc n s.regs.rbx.toBitVec.toNat), im.ts, im.os, im.vs, im.sk, im.cs⟩
      blk (nm ++ [n]))
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, ?_, hgeo, ?_⟩, ?_, hp, h12, ⟨nP, hxs⟩, hnmN, hlenN, hb18, h13N,
        ⟨q + ciWords blk[nm.length], e1, e3, e2, hmemN⟩, ?_, ?_, ?_⟩
      · exact r1bn_fixC_ofK hfix List.length_set (fun i hi => r1bn_getD_set_neK (by omega))
      · exact r1bn_lenC_ofK hlen List.length_set rfl rfl rfl rfl rfl
      · exact r1bn_z1_ofK hz1 rfl rfl rfl (fun i hi => r1bn_getD_set_neK (by omega))
      · exact r1bn_ixAt_snoc_insK hixok hnz hcnt1 hn32 hrbx1 hprev hz _ (r1bn_getD_set_selfK (by omega))
      · exact r1bn_fpAt_fwK hfp (fun i h1 h2 => r1bn_getD_set_neK (by omega))
      · exact r1bn_opsAt_fwK hops (fun i hi => r1bn_getD_set_neK (by omega))
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · simp only [List.length_append, List.length_singleton]; omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i hz hne _ _ _ hbyte hroom
    rw [aslot, j8] at hz
    rw [hc8, hf9] at hne
    have hcne : cnt ≠ 2 ^ (g.lg - 1) := by intro he; rw [he] at hne; simp at hne
    have hcnt1 : cnt + 1 ≤ 2 ^ (g.lg - 1) := by omega
    rw [a0, jq] at hbyte
    rw [a20, j20a, j20b] at hroom ⊢
    have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD (q + 2) 0#64 >>> 32)) * 2#64 + 4#64).toNat =
        ciWords blk[nm.length] := by rw [hW, if_pos (r1bn_byte_eqK _ hbyte)]; exact r1bn_rulesK _
    simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hroom
    obtain ⟨e1, e2, e3⟩ := r1bn_advK _ _ _ _ q _ x.d.top hrbp hA hr8 hqt ht30 hroom
    rw [aslot, j8, hc8, r1bn_ofNat_incK cnt (by omega), hrdx, r1bn_slotK _ n hn32 hrbx1]
    xcut (.h1Mem g ⟨im.fw.set 8 (BitVec.ofNat 64 (cnt + 1)),
      im.ixs.set (probeAt g.lg n d) (ixEnc n s.regs.rbx.toBitVec.toNat), im.ts, im.os, im.vs, im.sk, im.cs⟩
      blk (nm ++ [n]))
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, ?_, hgeo, ?_⟩, ?_, hp, h12, ⟨nP, hxs⟩, hnmN, hlenN, hb18, h13N,
        ⟨q + ciWords blk[nm.length], e1, e3, e2, hmemN⟩, ?_, ?_, ?_⟩
      · exact r1bn_fixC_ofK hfix List.length_set (fun i hi => r1bn_getD_set_neK (by omega))
      · exact r1bn_lenC_ofK hlen List.length_set rfl rfl rfl rfl rfl
      · exact r1bn_z1_ofK hz1 rfl rfl rfl (fun i hi => r1bn_getD_set_neK (by omega))
      · exact r1bn_ixAt_snoc_insK hixok hnz hcnt1 hn32 hrbx1 hprev hz _ (r1bn_getD_set_selfK (by omega))
      · exact r1bn_fpAt_fwK hfp (fun i h1 h2 => r1bn_getD_set_neK (by omega))
      · exact r1bn_opsAt_fwK hops (fun i hi => r1bn_getD_set_neK (by omega))
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · simp only [List.length_append, List.length_singleton]; omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i hz hlo hbyte hroom
    rw [aslot, j8] at hz hlo
    rw [hrdx] at hlo
    have hz' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hz
    have hlo' := r1bn_lo32_eqK _ n hn32 hlo
    have hfd := (ix_found hixok hPl hz').2
    rw [show lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n from hlo'] at hfd
    have hixN : IXAt x g im s.regs.rbx.toBitVec.toNat (nm ++ [n]) :=
      r1bn_ixAt_snoc_foundK hix (by rw [hfd]; rfl)
    rw [a0, jq] at hbyte
    have hW4 : ciWords blk[nm.length] = 4 := by rw [hW, if_neg (r1bn_byte_neK _ hbyte)]
    have e1 : s.regs.rbp.toBitVec + 32#64 = x.d.bb + BitVec.ofNat 64 (8 * (q + ciWords blk[nm.length])) := by
      rw [hW4, hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    have e2 : (s.regs.r8.toBitVec - 4#64).toNat = x.d.top - (q + ciWords blk[nm.length]) := by
      rw [hW4]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hr8, Nat.reducePow]; omega
    have e3 : q + ciWords blk[nm.length] ≤ x.d.top := by omega
    xcut (.h1Mem g im blk (nm ++ [n]))
    · exact ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnmN, hlenN, hb18, h13N,
        ⟨q + ciWords blk[nm.length], e1, e3, e2, hmemN⟩, hixN, hfp, hops⟩
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · simp only [List.length_append, List.length_singleton]; omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i hz hlo hbyte hroom
    rw [aslot, j8] at hz hlo
    rw [hrdx] at hlo
    have hz' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hz
    have hlo' := r1bn_lo32_eqK _ n hn32 hlo
    have hfd := (ix_found hixok hPl hz').2
    rw [show lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n from hlo'] at hfd
    have hixN : IXAt x g im s.regs.rbx.toBitVec.toNat (nm ++ [n]) :=
      r1bn_ixAt_snoc_foundK hix (by rw [hfd]; rfl)
    rw [a0, jq] at hbyte
    rw [a20, j20a, j20b] at hroom ⊢
    have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD (q + 2) 0#64 >>> 32)) * 2#64 + 4#64).toNat =
        ciWords blk[nm.length] := by rw [hW, if_pos (r1bn_byte_eqK _ hbyte)]; exact r1bn_rulesK _
    simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hroom
    obtain ⟨e1, e2, e3⟩ := r1bn_advK _ _ _ _ q _ x.d.top hrbp hA hr8 hqt ht30 hroom
    xcut (.h1Mem g im blk (nm ++ [n]))
    · exact ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, ⟨nP, hxs⟩, hnmN, hlenN, hb18, h13N,
        ⟨q + ciWords blk[nm.length], e1, e3, e2, hmemN⟩, hixN, hfp, hops⟩
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xnormt
      xsep hm
    · simp only [List.length_append, List.length_singleton]; omega

end ConLecheX86.F2.Prove.F10.HoistC16
