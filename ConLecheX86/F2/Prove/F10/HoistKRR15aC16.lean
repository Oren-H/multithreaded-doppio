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
private theorem ixF_succ_x15aK (xs : Array DeclH) (p : Nat) (nm : List Handle)
    (h : namesH xs[p]! = nm) : ixF xs (p + 1) [] = ixF xs p nm := by
  funext n; rw [ixF_succ, h]

private theorem ixAt_succ_x15aK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
    (h : IXAt x g im p nm) (hn : namesH (xsOf x)[p]! = nm) : IXAt x g im (p + 1) [] := by
  rw [IXAt, ixF_succ_x15aK _ _ _ hn]; exact h

private theorem fpAt_succ_x15aK {x : HArgs hoistV} {fw : List (BitVec 64)} {p : Nat} {nm : List Handle}
    (h : FPAt x fw p nm) (hn : namesH (xsOf x)[p]! = nm) : FPAt x fw (p + 1) [] := by
  intro j hj; rw [h j hj, fpF, fpF, ixF_succ_x15aK _ _ _ hn]

omit [XHost] in
private theorem getD_set_ne_x15aK {l : List (BitVec 64)} {i j : Nat} {a : BitVec 64} (hij : i ≠ j) :
    (l.set i a).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

omit [XHost] in
private theorem getD_set_self_x15aK {l : List (BitVec 64)} {i : Nat} {a : BitVec 64} (hi : i < l.length) :
    (l.set i a).getD i 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

omit [XHost] in
private theorem ofNat_inc_x15aK (c : Nat) (h : c + 1 < 2 ^ 64) :
    BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The frame's fixed words are kept by a change of other words. -/
private theorem fixC_of_x15aK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (hl : fw'.length = fw.length)
    (he : ∀ i, (i ≤ 7 ∨ (9 ≤ i ∧ i ≤ 16) ∨ i = 32 ∨ i = 78) → fw'.getD i 0 = fw.getD i 0) : FixC x g fw' := by
  obtain ⟨⟨h00, h0, h1, h2, h3, h4, h32⟩, ⟨h6, h7, h9⟩, h5, h10, h11, h12, h13, h14, h15, h16, h78⟩ := h
  refine ⟨⟨by rw [hl]; exact h00, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by omega)]; assumption)

private theorem z1_of_x15aK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : Z1 x g im)
    (hts : im'.ts = im.ts) (hvs : im'.vs = im.vs) (hcs : im'.cs = im.cs)
    (he : ∀ i, (i = 17 ∨ (19 ≤ i ∧ i ≤ 22)) → im'.fw.getD i 0 = im.fw.getD i 0) : Z1 x g im' := by
  obtain ⟨h1, h2, h3, h17, h19, h20, h21, h22⟩ := h
  refine ⟨by rw [hts]; exact h1, by rw [hvs]; exact h2, by rw [hcs]; exact h3, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [he _ (by omega)]; assumption)

private theorem lenC_of_x15aK {x : HArgs hoistV} {g : Geo} {im im' : FImg} (h : LenC x g im)
    (hix : im'.ixs.length = im.ixs.length) (hts : im'.ts = im.ts) (hos : im'.os = im.os) (hvs : im'.vs = im.vs)
    (hsk : im'.sk = im.sk) (hcs : im'.cs = im.cs) : LenC x g im' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [hix]; exact h1, by rw [hts]; exact h2, by rw [hos]; exact h3, by rw [hvs]; exact h4,
    by rw [hsk]; exact h5, by rw [hcs]; exact h6⟩

private theorem opsAt_fw_x15aK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {q : Nat} (h : OpsAt x fw q)
    (he : ∀ i, (i = 18 ∨ 48 ≤ i) → fw'.getD i 0 = fw.getD i 0) : OpsAt x fw' q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rw [he _ (by omega)]; exact h2, fun j hj => ?_⟩
  rw [he _ (by omega), he _ (by omega)]; exact h3 j hj

private theorem fpAt_fw_x15aK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {p : Nat} {nm : List Handle}
    (h : FPAt x fw p nm) (he : ∀ i, 33 ≤ i → i < 48 → fw'.getD i 0 = fw.getD i 0) : FPAt x fw' p nm := by
  intro j hj; rw [he _ (by omega) (by omega)]; exact h j hj

omit [XHost] in
private theorem ixF_snoc_keep_x15aK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n m : Handle}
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
private theorem ixF_snoc_new_x15aK {xs : Array DeclH} {p : Nat} {nm : List Handle} {n : Handle}
    (h : ixF xs p nm n = none) : ixF xs p (nm ++ [n]) n = some p := by
  rw [ixF_snoc, h]; simp

private theorem ixAt_snoc_found_x15aK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
    {n : Handle} (h : IXAt x g im p nm) (hs : (ixF (xsOf x) p nm n).isSome) : IXAt x g im p (nm ++ [n]) := by
  have e : ixF (xsOf x) p (nm ++ [n]) = ixF (xsOf x) p nm := by
    funext m
    apply ixF_snoc_keep_x15aK
    by_cases hmn : m = n
    · right; exact hs
    · left; exact hmn
  obtain ⟨cnt, hc, hle, hok, hnz⟩ := h
  exact ⟨cnt, hc, hle, by rw [e]; exact hok, by rw [e]; exact hnz⟩

private theorem ixAt_snoc_ins_x15aK {x : HArgs hoistV} {g : Geo} {im : FImg} {p : Nat} {nm : List Handle}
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
    · subst hmn; simp only [if_pos rfl]; exact (ixF_snoc_new_x15aK hnone).symm
    · simp only [if_neg hmn]; exact (ixF_snoc_keep_x15aK (Or.inl hmn)).symm
  exact ⟨cnt + 1, hfw8, hcnt, hins.congr e, (hnz.insert hn hp).congr e⟩

omit [XHost] in
private theorem key_x15aK {x y : BitVec 64} {u v : Nat} (hx : x.toNat = u) (hy : y.toNat = v) (hu : u < 2 ^ 32)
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
private theorem slot_x15aK (r : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) (hr : r.toNat + 1 < 2 ^ 32) :
    (r + 1#64) <<< 32 ||| BitVec.ofNat 64 n = ixEnc n r.toNat := by
  rw [key_x15aK (u := n) (v := r.toNat + 1) (by rw [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn hr]
  rfl

omit [XHost] in
private theorem probe_next_x15aK (lg n d : Nat) (hlg : lg ≤ 31) :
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
private theorem ne0_x15aK {w : BitVec 64} (h : (w == 0#64) = false) : w ≠ 0 := by
  intro he; rw [he] at h; exact absurd h (by decide)

omit [XHost] in
private theorem lo32_eq_x15aK {w r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.setWidth 32 r) : lo32 w = n := by
  subst hr
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  unfold lo32; omega

omit [XHost] in
private theorem lo32_ne_x15aK {w r : BitVec 64} {n : Nat} (hr : r = BitVec.ofNat 64 n) (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.setWidth 32 r) = false) : lo32 w ≠ n := by
  intro he
  have : BitVec.setWidth 32 w = BitVec.setWidth 32 r := by
    subst hr; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; unfold lo32 at he; omega
  rw [this] at h; simp at h

omit [XHost] in
private theorem idx_x15aK {r a hb : BitVec 64} {P : Nat} (hr : r = hb) (ha : a = BitVec.ofNat 64 P)
    (hP : P < 2 ^ 31) : (r + a * 8#64 - hb).toNat / 8 = P := by
  subst hr ha
  have e : r + BitVec.ofNat 64 P * 8#64 - r = BitVec.ofNat 64 P * 8#64 := by bv_omega
  rw [e, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

omit [XHost] in
private theorem pow_pred_x15aK (v : Nat) (h : 1 ≤ v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_n1ProbeK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (n d : Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.n1Probe g im n d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
    hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, hnames, hn32, hix, hfp, hops, hrdx, hrax, hd,
    hprev⟩ := hpre
  have hfl79 : im.fw.length = 79 := hfix.1.1
  have hf6 : im.fw.getD 6 0#64 = BitVec.ofNat 64 (2 ^ g.lg - 1) := hfix.2.1.1
  have hf9 : im.fw.getD 9 0#64 = BitVec.ofNat 64 (2 ^ (g.lg - 1)) := hfix.2.1.2.2
  have hlg10 : 10 ≤ g.lg := hgeo.1.1
  have hlg31 : g.lg ≤ 31 := hgeo.1.2.1
  have hgx : 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg ≤ hxOf x := hgeo.2.2.2
  have hR12 : WrOK s.regs.r12.toBitVec (hxOf x) := by
    rw [h12]; have h1 := hha.1; rw [hneeds.zero, List.length_replicate] at h1; exact h1
  have hpow31 : 2 ^ g.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hlg31
  have hpp : 2 ^ g.lg = 2 * 2 ^ (g.lg - 1) := pow_pred_x15aK _ (by omega)
  have hPl : probeAt g.lg n d < 2 ^ g.lg := probeAt_lt _ _ _
  have hraxn : s.regs.rax.toBitVec.toNat = probeAt g.lg n d := by
    rw [hrax, BitVec.toNat_ofNat]; omega
  have hr12n : s.regs.r12.toBitVec.toNat = (hiOf x).hb.toNat := by rw [h12]
  have hixl : im.ixs.length = 2 ^ g.lg := hlen.1
  have hia : (s.regs.r12.toBitVec + s.regs.rax.toBitVec * 8#64 - (hiOf x).hb).toNat / 8 = probeAt g.lg n d :=
    idx_x15aK h12 hrax (by omega)
  have hp32 : s.regs.rbx.toBitVec.toNat + 1 < 2 ^ 32 := by omega
  have hrb : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
  xrun hk
  ·
    rename_i _ hnz hne _
    rw [hia] at hnz hne
    have hnz' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := ne0_x15aK hnz
    have hne' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) ≠ n := lo32_ne_x15aK hrdx hn32 hne
    have hall : ∀ e < d + 1, im.ixs.getD (probeAt g.lg n e) 0 ≠ 0 ∧
        lo32 (im.ixs.getD (probeAt g.lg n e) 0) ≠ n := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
      · exact hprev e h
      · subst h; exact ⟨hnz', hne'⟩
    have hix' := hix
    obtain ⟨cnt, hc8, hcle, hixok, hnzm⟩ := hix'
    have hle := ix_probe_le hixok (show d + 1 ≤ 2 ^ g.lg by omega) (fun e he => (hall e he).1)
    have hd1 : d + 1 < 2 ^ g.lg := by omega
    xcut (.n1Probe g im n (d + 1))
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, hp, h12, hnames, hn32, hix, hfp, hops, hrdx, ?_, hd1,
        hall⟩
      rw [hrax, hf6]; exact probe_next_x15aK _ _ _ hlg31
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xsep hm
    · omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i _ hz hne8 _ _ _
    rw [hia] at hz
    have hix' := hix
    obtain ⟨cnt, hc8, hcle, hixok, hnzm⟩ := hix'
    have hc8' : im.fw.getD 8 0#64 = BitVec.ofNat 64 cnt := hc8
    rw [hc8', hf9] at hne8
    have hcnt : cnt + 1 ≤ 2 ^ (g.lg - 1) := by
      have : cnt ≠ 2 ^ (g.lg - 1) := by intro h; rw [h] at hne8; simp at hne8
      omega
    have hslot : (s.regs.rbx.toBitVec + 1#64) <<< 32 ||| s.regs.rdx.toBitVec =
        ixEnc n s.regs.rbx.toBitVec.toNat := by
      rw [hrdx]; exact slot_x15aK _ _ hn32 hp32
    have hv8 : im.fw.getD 8 0#64 + 1#64 = BitVec.ofNat 64 (cnt + 1) := by
      rw [hc8']; exact ofNat_inc_x15aK _ (by omega)
    xcut (.h1Rec g ⟨im.fw.set 8 (BitVec.ofNat 64 (cnt + 1)),
      im.ixs.set (probeAt g.lg n d) (ixEnc n s.regs.rbx.toBitVec.toNat), im.ts, im.os, im.vs, im.sk, im.cs⟩)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, ?_, hgeo, ?_⟩, ?_, ?_, h12, ?_, ?_, ?_⟩
      · exact fixC_of_x15aK hfix (by rw [List.length_set]) (fun i hi => getD_set_ne_x15aK (by omega))
      · exact lenC_of_x15aK hlen (List.length_set ..) rfl rfl rfl rfl rfl
      · exact z1_of_x15aK hz1 rfl rfl rfl (fun i hi => getD_set_ne_x15aK (by omega))
      · rw [hrb]; omega
      · rw [hrb]
        exact ixAt_succ_x15aK (ixAt_snoc_ins_x15aK (nm := []) hixok hnzm hcnt hn32 hp32 hprev hz _
          (getD_set_self_x15aK (by omega))) (hnames.trans (List.nil_append _).symm)
      · rw [hrb]
        exact fpAt_fw_x15aK (fpAt_succ_x15aK hfp hnames) (fun i h1 h2 => getD_set_ne_x15aK (by omega))
      · rw [hrb]
        exact opsAt_fw_x15aK hops (fun i hi => getD_set_ne_x15aK (by omega))
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      rw [hia, hslot, hv8] at hm
      xsep hm
    · rw [hrb]; omega
  ·
    rename_i _ hnz heq
    rw [hia] at hnz heq
    have hnz' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := ne0_x15aK hnz
    have hlo : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := lo32_eq_x15aK hrdx hn32 heq
    have hix' := hix
    obtain ⟨cnt, hc8, hcle, hixok, hnzm⟩ := hix'
    have hfound := (ix_found hixok hPl hnz').2
    rw [hlo] at hfound
    have hsome : (ixF (xsOf x) s.regs.rbx.toBitVec.toNat [] n).isSome := Option.isSome_iff_exists.mpr ⟨_, hfound⟩
    xcut (.h1Rec g im)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha⟩,
        hm6, hmn, hn28, ht30⟩, hfix, hgeo, hlen⟩, hz1, ?_, h12, ?_, ?_, ?_⟩
      · rw [hrb]; omega
      · rw [hrb]; exact ixAt_succ_x15aK (ixAt_snoc_found_x15aK hix hsome) (hnames.trans (List.nil_append _).symm)
      · rw [hrb]; exact fpAt_succ_x15aK hfp hnames
      · rw [hrb]; exact hops
    · simp only [fr, bodyC, StoreCells2, DeclCells, OrderCells, areaC]
      xsep hm
    · rw [hrb]; omega

end ConLecheX86.F2.Prove.F10.HoistC16
