import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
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

/-! ## Pure helpers: the frame words -/

private theorem r2e_gsK (fw : List (BitVec 64)) (v : BitVec 64) {i j : Nat} (h : i ≠ j) :
    (fw.set i v).getD j 0 = fw.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private theorem r2e_gs_selfK (fw : List (BitVec 64)) (v : BitVec 64) {i : Nat} (h : i < fw.length) :
    (fw.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

/-- `r2e_gsK` with the default value as the memory rules write it (`0#64`, not `0`). -/
private theorem r2e_gs'K (fw : List (BitVec 64)) (v : BitVec 64) {i j : Nat} (h : i ≠ j) :
    (fw.set i v).getD j 0#64 = fw.getD j 0#64 := r2e_gsK fw v h

private theorem r2e_gs_self'K (fw : List (BitVec 64)) (v : BitVec 64) {i : Nat} (h : i < fw.length) :
    (fw.set i v).getD i 0#64 = v := r2e_gs_selfK fw v h

/-- Two frame-word lists that differ only in the three H2 counters (17 ROOM, 21 DCNT, 22 WCNT). -/
def r2e_agreeK (fw fw' : List (BitVec 64)) : Prop :=
  fw'.length = fw.length ∧ ∀ j, j ≠ 17 → j ≠ 21 → j ≠ 22 → fw'.getD j 0 = fw.getD j 0

private theorem r2e_agree_setK (fw : List (BitVec 64)) (v : BitVec 64) {i : Nat}
    (h : i = 17 ∨ i = 21 ∨ i = 22) : r2e_agreeK fw (fw.set i v) :=
  ⟨List.length_set, fun _ h1 h2 h3 => r2e_gsK fw v (by omega)⟩

private theorem r2e_agree_transK {a b c : List (BitVec 64)} (h1 : r2e_agreeK a b) (h2 : r2e_agreeK b c) :
    r2e_agreeK a c :=
  ⟨h2.1.trans h1.1, fun j p q r => (h2.2 j p q r).trans (h1.2 j p q r)⟩

/-- The image with the frame words and the stack cells replaced. -/
abbrev r2e_imgK (im : FImg) (fw : List (BitVec 64)) (sk : List (BitVec 32)) : FImg :=
  ⟨fw, im.ixs, im.ts, im.os, im.vs, sk, im.cs⟩

private theorem r2e_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (ha : r2e_agreeK fw fw') : FixC x g fw' := by
  obtain ⟨hl, hg⟩ := ha
  unfold FixC FixA FixL at *
  simp (disch := omega) only [hg, hl]
  exact h

private theorem r2e_h2TK {x : HArgs hoistV} {g : Geo} {im : FImg} {fw' : List (BitVec 64)}
    {sk' : List (BitVec 32)} (h : H2T x g im) (ha : r2e_agreeK im.fw fw') :
    H2T x g (r2e_imgK im fw' sk') := by
  obtain ⟨hl, hg⟩ := ha
  unfold H2T IXAt FPAt OpsAt r2e_imgK at *
  simp (disch := omega) only [hg]
  exact h

private theorem r2e_tgAtK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    {fw' : List (BitVec 64)} {sk' : List (BitVec 32)} (h : TgAt x im tg ob)
    (ha : r2e_agreeK im.fw fw') : TgAt x (r2e_imgK im fw' sk') tg ob := by
  obtain ⟨hl, hg⟩ := ha
  unfold TgAt r2e_imgK at *
  simp (disch := omega) only [hg]
  exact h

private theorem r2e_rootStK {x : HArgs hoistV} {fw fw' : List (BitVec 64)} {kk : Nat} {rest : List Handle}
    (h : RootSt x fw kk rest) (ha : r2e_agreeK fw fw') : RootSt x fw' kk rest := by
  obtain ⟨hl, hg⟩ := ha
  unfold RootSt at *
  simp (disch := omega) only [hg]
  exact h

private theorem r2e_opAtK {x : HArgs hoistV} {im : FImg} {og : OpG} {fw' : List (BitVec 64)}
    {sk' : List (BitVec 32)} (h : OpAt x im og) (ha : r2e_agreeK im.fw fw') :
    OpAt x (r2e_imgK im fw' sk') og := by
  obtain ⟨hl, hg⟩ := ha
  unfold OpAt r2e_imgK at *
  simp (disch := omega) only [hg]
  exact h

private theorem r2e_baseK {x : HArgs hoistV} {g : Geo} {im : FImg} {t s : MachineData}
    {fw' : List (BitVec 64)} {sk' : List (BitVec 32)} (h : Base x g im t s)
    (ha : r2e_agreeK im.fw fw') (hsk : sk'.length = im.sk.length) :
    Base x g (r2e_imgK im fw' sk') t s := by
  obtain ⟨hcom, hfix, hgeo, hlen⟩ := h
  refine ⟨hcom, r2e_fixCK hfix ha, hgeo, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hlen
  exact ⟨h1, h2, h3, h4, by rw [hsk]; exact h5, h6⟩

/-! ## Pure helpers: the order, the index -/

private theorem r2e_ol_lenK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length) :
    (olOf x).length = x.o.m := by
  simp only [olOf, List.length_map, List.length_take]; omega

private theorem r2e_ol_ltK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j, j < x.o.m → (x.o.cells.getD j 0#32).toNat < x.all.size) :
    ∀ c ∈ olOf x, c < x.all.size := by
  intro c hc
  simp only [olOf, List.mem_map] at hc
  obtain ⟨wv, hw, rfl⟩ := hc
  obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
  have hjm : j < x.o.m := by simp only [List.length_take] at hj; omega
  have hb := hcells j hjm
  rw [List.getElem_take] at hjw
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [List.length_take] at hj; omega),
    Option.getD_some, hjw] at hb
  exact hb

private theorem r2e_xs_sizeK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j, j < x.o.m → (x.o.cells.getD j 0#32).toNat < x.all.size) : (xsOf x).size = x.o.m := by
  rw [xsOf, ofOrder_size _ _ (r2e_ol_ltK x hmc hcells), r2e_ol_lenK x hmc]

private theorem r2e_idxK (x : HArgs hoistV) (hmc : x.o.m ≤ x.o.cells.length)
    (hcells : ∀ j, j < x.o.m → (x.o.cells.getD j 0#32).toNat < x.all.size) (n : Handle) :
    (idxH (xsOf x))[n]? = ixF (xsOf x) x.o.m [] n := by
  rw [idx_get, r2e_xs_sizeK x hmc hcells]

/-! ## Pure helpers: one more emitted name on the DFS stack -/

private theorem r2e_push_stepK (i kk : Nat) (st : Array Nat) (es : Array (Option Nat)) (o : Option Nat) :
    pushAll i kk st (es.push o) =
      (match o with
        | some mm => if mm > i && mm != kk then (pushAll i kk st es).push mm else pushAll i kk st es
        | none => pushAll i kk st es) := by
  unfold pushAll
  rw [Array.foldl_push]
  cases o <;> rfl

private theorem r2e_dsCur_noneK (x : HArgs hoistV) (og : OpG) (w : WalkG) (ws' rest' : List Handle)
    (vc' : Nat) (n : Handle) (hn : (idxH (xsOf x))[n]? = none) :
    dsCur x og ⟨w.ds0, w.k, w.seen, w.acc.push n, ws', rest', vc'⟩ = dsCur x og w := by
  simp only [dsCur, Array.map_push, r2e_push_stepK, hn]

private theorem r2e_dsCur_skipK (x : HArgs hoistV) (og : OpG) (w : WalkG) (ws' rest' : List Handle)
    (vc' : Nat) (n : Handle) (mm : Nat) (hn : (idxH (xsOf x))[n]? = some mm)
    (hc : (mm > opI x og.o && mm != w.k) = false) :
    dsCur x og ⟨w.ds0, w.k, w.seen, w.acc.push n, ws', rest', vc'⟩ = dsCur x og w := by
  simp only [dsCur, Array.map_push, r2e_push_stepK, hn, hc, Bool.false_eq_true, ite_false]

private theorem r2e_dsCur_addK (x : HArgs hoistV) (og : OpG) (w : WalkG) (ws' rest' : List Handle)
    (vc' : Nat) (n : Handle) (mm : Nat) (hn : (idxH (xsOf x))[n]? = some mm)
    (h1 : opI x og.o < mm) (h2 : mm ≠ w.k) :
    dsCur x og ⟨w.ds0, w.k, w.seen, w.acc.push n, ws', rest', vc'⟩ = dsCur x og w ++ [mm] := by
  have hc : (mm > opI x og.o && mm != w.k) = true := by
    simp only [gt_iff_lt, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    exact ⟨h1, h2⟩
  simp only [dsCur, Array.map_push, r2e_push_stepK, hn, hc, ite_true, Array.toList_push]

/-! ## Pure helpers: bit vectors -/

private theorem r2e_subK (a b : BitVec 64) (c : Nat) (h : a = b + BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    (a - b).toNat = c := by
  subst h
  have e : b + BitVec.ofNat 64 c - b = BitVec.ofNat 64 c := by
    generalize BitVec.ofNat 64 c = D; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem r2e_sub4K (a b : BitVec 64) (c : Nat) (h : a = b + BitVec.ofNat 64 (4 * (c + 1)))
    (hc : 4 * (c + 1) < 2 ^ 64) : (a - 4#64 - b).toNat = 4 * c := by
  subst h
  have e : b + BitVec.ofNat 64 (4 * (c + 1)) - 4#64 - b = BitVec.ofNat 64 (4 * c) := by
    have e1 : BitVec.ofNat 64 (4 * (c + 1)) = BitVec.ofNat 64 (4 * c) + 4#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e1]
    generalize BitVec.ofNat 64 (4 * c) = D
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem r2e_add4K (b : BitVec 64) (c : Nat) (hc : 4 * (c + 1) < 2 ^ 64) :
    b + BitVec.ofNat 64 (4 * c) + 4#64 = b + BitVec.ofNat 64 (4 * (c + 1)) := by
  have e : BitVec.ofNat 64 (4 * c) + 4#64 = BitVec.ofNat 64 (4 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, e]

private theorem r2e_sub4'K (b : BitVec 64) (c : Nat) (hc : 4 * (c + 1) < 2 ^ 64) :
    b + BitVec.ofNat 64 (4 * (c + 1)) - 4#64 = b + BitVec.ofNat 64 (4 * c) := by
  have e1 : BitVec.ofNat 64 (4 * (c + 1)) = BitVec.ofNat 64 (4 * c) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e1]
  generalize BitVec.ofNat 64 (4 * c) = D
  bv_omega

private theorem r2e_ofNat_neK {a : Nat} (h : a < 2 ^ 64) (hz : (BitVec.ofNat 64 a == 0#64) = false) :
    a ≠ 0 := by
  intro ha
  rw [ha] at hz
  simp at hz

private theorem r2e_decK {a : Nat} (h : a < 2 ^ 64) (ha : 1 ≤ a) :
    BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem r2e_incK {a : Nat} (h : a + 1 < 2 ^ 64) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The index of the IX slot the probe reads. -/
private theorem r2e_slot_idxK {a : BitVec 64} {p : Nat} (h : a.toNat = p) (hp : p < 2 ^ 31) :
    (a * 8#64).toNat / 8 = p := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  omega

/-- The machine's position from an occupied IX slot: `hi32 - 1`. -/
private theorem r2e_posK {sl : BitVec 64} (h1 : 1 ≤ hi32 sl) :
    (sl >>> 32 - 1#64).toNat = hi32 sl - 1 := by
  have he : (sl >>> 32).toNat = hi32 sl := by
    simp only [BitVec.toNat_ushiftRight, hi32, Nat.shiftRight_eq_div_pow]
  have hlt : hi32 sl < 2 ^ 32 := by
    have := sl.isLt
    simp only [hi32]
    omega
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, he]
  omega

/-- The low half of a slot read by a 32-bit compare. -/
private theorem r2e_lo32_eqK {sl : BitVec 64} {n : Nat} (hn : n < 2 ^ 32)
    (h : BitVec.setWidth 32 sl = BitVec.setWidth 32 (BitVec.ofNat 64 n)) : lo32 sl = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  simp only [lo32]
  omega

private theorem r2e_lo32_neK {sl : BitVec 64} {n : Nat} (hn : n < 2 ^ 32)
    (h : (BitVec.setWidth 32 sl == BitVec.setWidth 32 (BitVec.ofNat 64 n)) = false) : lo32 sl ≠ n := by
  intro hc
  have he : BitVec.setWidth 32 sl = BitVec.setWidth 32 (BitVec.ofNat 64 n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [lo32] at hc
    omega
  rw [he] at h
  simp at h

private theorem r2e_sw32K {a : BitVec 64} {v : Nat} (h : a.toNat = v) (hv : v < 2 ^ 32) :
    BitVec.setWidth 32 a = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
  try omega

/-- One probe step: `(i + 1) & (2^lg - 1)`. -/
private theorem r2e_probe_succK {lg p : Nat} (hlg : lg ≤ 31) (hp : p < 2 ^ lg) :
    (BitVec.ofNat 64 p + 1#64) &&& BitVec.ofNat 64 (2 ^ lg - 1) = BitVec.ofNat 64 ((p + 1) % 2 ^ lg) := by
  have h1 : (2 : Nat) ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hlg
  have h2 : 0 < (2 : Nat) ^ lg := Nat.two_pow_pos lg
  have e1 : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := r2e_incK (by omega)
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show p + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ lg - 1 < 2 ^ 64 by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show (p + 1) % 2 ^ lg < 2 ^ 64 by have := Nat.mod_lt (p + 1) h2; omega)]

set_option hygiene false in
/-- The memory of a cut of this region: the factors of `hm`. -/
macro "r2e_memK" : tactic => `(tactic| (
  simp only [fr, bodyC, areaC]
  rw [← hr8]
  xnormt
  xsep hm))

set_option hygiene false in
/-- A give-up at `cl_exhausted`. -/
macro "r2e_giveK" : tactic => `(tactic| (
  xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)))

set_option hygiene false in
macro "r2e_wtailK" : tactic => `(tactic| (
  have aW : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat = 4 * (R0Of x g - w.ws.length - 1) := by
    refine r2e_sub4K _ _ _ ?_ (by omega)
    rw [show R0Of x g - w.ws.length - 1 + 1 = R0Of x g - w.ws.length by omega]
    exact hr13
  have aWd : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat / 4 = R0Of x g - w.ws.length - 1 := by
    rw [aW]; omega
  have hWd13 : WrOK (s.regs.r13.toBitVec - 4#64) 4 := by
    refine hSw.within ?_
    rw [aW]; omega
  have e13 : s.regs.r13.toBitVec - 4#64 =
      aS x g + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length - 1)) := by
    have h1 : s.regs.r13.toBitVec =
        aS x g + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length - 1 + 1)) := by
      rw [show R0Of x g - w.ws.length - 1 + 1 = R0Of x g - w.ws.length by omega]
      exact hr13
    rw [h1]
    exact r2e_sub4'K _ _ (by omega)
  have h22s : (im.fw.set 17
        (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 22 0#64 + 1#64 =
      BitVec.ofNat 64 (w.ws.length + 1) := by
    rw [show (im.fw.set 17
          (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 22 0#64 =
        im.fw.getD 22 0#64 from r2e_gsK _ _ (by decide), h22', r2e_incK (by omega)]
  have hag : r2e_agreeK im.fw
      ((im.fw.set 17 (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 22
        (BitVec.ofNat 64 (w.ws.length + 1))) :=
    r2e_agree_transK (r2e_agree_setK _ _ (Or.inl rfl)) (r2e_agree_setK _ _ (Or.inr (Or.inr rfl)))
  try simp only [hslot]
  simp only [h17']
  rw [r2e_decK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) (by omega)]
  xrunH hk
  rw [h22s]
  simp only [aWd, hdiw]
  xcut (.wl g (r2e_imgK im
      ((im.fw.set 17 (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 22
        (BitVec.ofNat 64 (w.ws.length + 1)))
      (im.sk.set (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 hh))) og
    ⟨w.ds0, w.k, w.seen, w.acc.push n, hh :: w.ws, w.rest, w.vcnt⟩)
  · refine ⟨r2e_baseK ⟨hcom, hfix, hgeo, hlen⟩ hag List.length_set, r2e_h2TK hh2t hag,
      ⟨r2e_opAtK hopat hag, hgi1, r2e_tgAtK htg hag, hkm, hik, htgk, hds0, hgoal, ?_, ?_, ?_, ?_, ?_,
        ?_, hvis, ?_, hvcnt, r2e_rootStK hroot hag, hrbx, hrbp, hcs⟩, hwq⟩
    · rw [hdc]; exact stk_pushW hstk hrm hhlt
    · rw [hdc, r2e_gsK _ _ (show (22 : Nat) ≠ 21 by decide),
        r2e_gsK _ _ (show (17 : Nat) ≠ 21 by decide)]
      exact h21
    · exact r2e_gs_selfK _ _ (by rw [List.length_set]; omega)
    · rw [hdc, r2e_gsK _ _ (show (22 : Nat) ≠ 17 by decide),
        r2e_gs_selfK _ _ (show 17 < im.fw.length by omega)]
      congr 1
      all_goals omega
    · rw [hdc]; exact hr12
    · simp only [List.length_cons]
      rw [show R0Of x g - (w.ws.length + 1) = R0Of x g - w.ws.length - 1 from by omega]
      exact e13
    · rw [r2e_gsK _ _ (show (22 : Nat) ≠ 23 by decide),
        r2e_gsK _ _ (show (17 : Nat) ≠ 23 by decide)]
      exact h23
  · r2e_memK
  · rw [hdc]
    simp only [walkM, List.length_cons, Option.toList_some, List.length_singleton]
    omega))

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_eprobeK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e n : Nat) (pend : Option Handle) (d : Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.eprobe g im og w e n pend d) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t, hwk, hseen, hweq, hn32, hrdx, hrax, hr8, hpend, hd, hprev⟩ := hpre
  simp only [fr, bodyC, areaC] at hmem ⊢
  have hcom0 := hcom
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, ⟨hok, hds, hneeds, hmc, hcells⟩, ⟨hsa, hda, hoa, hha, hdepsr⟩,
    hm6, hmn, hn28, ht30⟩ := hcom0
  have hz : x.hi.area = List.replicate (hxOf x) 0 := (show HNeeds x.st x.img x.all x.d x.hi from hneeds).zero
  have hW : WrOK s.regs.r8.toBitVec (hxOf x) := by
    rw [hr8]; have h := hha; rw [hz, List.length_replicate] at h; exact h
  have hlg31 : 2 ^ g.lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hgeo.1.2.1
  have hfl : im.fw.length = 79 := hfix.1.1
  have hixl : im.ixs.length = 2 ^ g.lg := hlen.1
  have hskl : im.sk.length = R0Of x g := hlen.2.2.2.2.1
  have hpl : probeAt g.lg n d < 2 ^ g.lg := probeAt_lt _ _ _
  have hraxN : s.regs.rax.toBitVec.toNat = probeAt g.lg n d := by
    rw [hrax, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, hstk, h21, h22, h17, hr12, hr13, hvis, h23, hvcnt,
    hroot, hrbx, hrbp, hcs⟩ := hwk
  have hroom := hstk.room
  have hR0 : R0Of x g ≤ 2 ^ 32 := by
    unfold R0Of r10Of
    omega
  have hikm : opI x og.o < w.k ∧ w.k < x.o.m := ⟨hik, hkm⟩
  have hrbxN : s.regs.rbx.toBitVec.toNat = opI x og.o := by
    rw [hrbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrbpN : s.regs.rbp.toBitVec.toNat = w.k := by
    rw [hrbp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have aD : (s.regs.r12.toBitVec - aS x g).toNat = 4 * (dsCur x og w).length :=
    r2e_subK _ _ _ hr12 (by omega)
  have hgb : 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg ≤ hxOf x := hgeo.2.2.2
  have hsOffN : (aS x g - s.regs.r8.toBitVec).toNat = sOff x.o.m g :=
    r2e_subK _ _ _ (by rw [hr8]) (by simp only [sOff]; omega)
  have hSw : WrOK (aS x g) (4 * R0Of x g) := by
    refine hW.within ?_
    rw [hsOffN]
    simp only [sOff, R0Of, r10Of]
    omega
  have hslot : ((s.regs.rax.toBitVec * 8#64).toNat / 8) = probeAt g.lg n d :=
    r2e_slot_idxK hraxN (by omega)
  obtain ⟨cnt, hcnt8, hcntle, hIX, hNZ⟩ := hh2t.1
  have hlg10 : 10 ≤ g.lg := hgeo.1.1
  have hlg : g.lg ≤ 31 := hgeo.1.2.1
  have hp1 : 0 < 2 ^ (g.lg - 1) := Nat.two_pow_pos _
  have hhalf : 2 ^ (g.lg - 1) * 2 = 2 ^ g.lg := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hidx : ∀ nn, (idxH (xsOf x))[nn]? = ixF (xsOf x) x.o.m [] nn := r2e_idxK x hmc hcells
  have hmask : im.fw.getD 6 0#64 = BitVec.ofNat 64 (2 ^ g.lg - 1) := hfix.2.1.1
  have h17' : im.fw.getD 17 0#64 =
      BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length) := h17
  have h21' : im.fw.getD 21 0#64 = BitVec.ofNat 64 (dsCur x og w).length := h21
  have h22' : im.fw.getD 22 0#64 = BitVec.ofNat 64 w.ws.length := h22
  rw [← hr8]
  cases pend with
  | none =>
    have hr110 : BitVec.setWidth 32 s.regs.r11.toBitVec = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hwq : WalkEq x w.k w.seen (w.acc.push n) (w.ws ++ w.rest) := hweq
    xrunH hk
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : (BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) ==
          BitVec.setWidth 32 s.regs.rdx.toBitVec) = false := by assumption
      rw [hslot] at hne0 hlo0
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) ≠ n := r2e_lo32_neK hn32 hlo0
      have hprev' : ∀ e' < d + 1, im.ixs.getD (probeAt g.lg n e') 0 ≠ 0 ∧
          lo32 (im.ixs.getD (probeAt g.lg n e') 0) ≠ n := by
        intro e' he'
        rcases Nat.lt_or_ge e' d with h | h
        · exact hprev e' h
        · have he : e' = d := by omega
          subst he
          exact ⟨hne0', hlo0'⟩
      have hdd : d + 1 ≤ cnt := ix_probe_le hIX (by omega) (fun e' he' => (hprev' e' he').1)
      have hd1 : d + 1 < 2 ^ g.lg := by omega
      simp only [hslot]
      simp only [hrax, hmask]
      rw [r2e_probe_succK hlg hpl]
      xcut (.eprobe g im og w e n none (d + 1))
      · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t,
          ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, hstk, h21, h22, h17, hr12, hr13, hvis, h23,
            hvcnt, hroot, hrbx, hrbp, hcs⟩, hseen, hweq, hn32, hrdx, ?_, hr8, hpend, hd1, hprev'⟩
        rw [probeAt_succ]
      · r2e_memK
      · omega
    ·
      have hz0 : im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 = 0#64 := by assumption
      rw [hslot] at hz0
      have hz0' : im.ixs.getD (probeAt g.lg n d) 0 = 0 := hz0
      have hA : ixF (xsOf x) x.o.m [] n = none := ix_absent hIX hNZ hn32 hprev hz0' 
      have hidxn : (idxH (xsOf x))[n]? = none := by rw [hidx n]; exact hA
      have hdc := r2e_dsCur_noneK x og w w.ws w.rest w.vcnt n hidxn
      simp only [hslot]
      xcut (.wl g im og ⟨w.ds0, w.k, w.seen, w.acc.push n, w.ws, w.rest, w.vcnt⟩)
      · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t,
          ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, ?_, ?_, h22, ?_, ?_, hr13, hvis, h23, hvcnt,
            hroot, hrbx, hrbp, hcs⟩, hwq⟩
        · rw [hdc]; exact hstk
        · rw [hdc]; exact h21
        · rw [hdc]; exact h17
        · rw [hdc]; exact hr12
      · r2e_memK
      · rw [hdc]; simp only [walkM, Option.toList_none, List.length_nil]; omega
    ·
      r2e_giveK
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hult : s.regs.rbx.toBitVec.ult
          (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64) = true := by
        assumption
      have hnek : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64 ==
          s.regs.rbp.toBitVec) = false := by assumption
      have hrm0 : (im.fw.getD 17 0#64 == 0#64) = false := by assumption
      rw [hslot] at hne0 hlo0 hult hnek
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hmmlt : mm < x.o.m := (ixF_le hfn).2 rfl
      have hult' : s.regs.rbx.toBitVec.ult (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64) = true := hult
      have hnek' : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 == s.regs.rbp.toBitVec) = false := hnek
      have him : opI x og.o < mm := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult'
        omega
      have hmk : mm ≠ w.k := by
        intro hc
        apply (by simpa using hnek' : im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 ≠
          s.regs.rbp.toBitVec)
        apply BitVec.eq_of_toNat_eq
        omega
      have hrm : (dsCur x og w).length + w.ws.length < R0Of x g := by
        rw [h17'] at hrm0
        have := r2e_ofNat_neK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) hrm0
        omega
      have hdc := r2e_dsCur_addK x og w w.ws w.rest w.vcnt n mm hidxn him hmk
      have hvsw : BitVec.setWidth 32 (im.ixs.getD (probeAt g.lg n d) 0#64 >>> 32 - 1#64) =
          BitVec.ofNat 32 mm := r2e_sw32K hposN (by omega)
      have aDd : (s.regs.r12.toBitVec - aS x g).toNat / 4 = (dsCur x og w).length := by
        rw [aD]; omega
      have hWd : WrOK s.regs.r12.toBitVec 4 := by
        rw [hr12]
        refine hSw.within ?_
        rw [r2e_subK _ _ _ rfl (show 4 * (dsCur x og w).length < 2 ^ 64 by omega)]
        omega
      have hmm32 : mm < 2 ^ 32 := by omega
      have hwsl : (⟨w.ds0, w.k, w.seen, w.acc.push n, w.ws, w.rest, w.vcnt⟩ : WalkG).ws.length =
        w.ws.length := rfl
      have hag : r2e_agreeK im.fw
          ((im.fw.set 17 (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
            (BitVec.ofNat 64 ((dsCur x og w).length + 1))) :=
        r2e_agree_transK (r2e_agree_setK _ _ (Or.inl rfl)) (r2e_agree_setK _ _ (Or.inr (Or.inl rfl)))
      have h21s : (im.fw.set 17
            (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 21 0#64 + 1#64 =
          BitVec.ofNat 64 ((dsCur x og w).length + 1) := by
        rw [show (im.fw.set 17
              (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 21 0#64 =
            im.fw.getD 21 0#64 from r2e_gsK _ _ (by decide), h21', r2e_incK (by omega)]
      simp only [hslot]
      simp only [h17']
      rw [r2e_decK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) (by omega)]
      xrunH hk
      rw [h21s]
      simp only [aDd, hvsw]
      xcut (.wl g (r2e_imgK im
          ((im.fw.set 17 (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
            (BitVec.ofNat 64 ((dsCur x og w).length + 1)))
          (im.sk.set (dsCur x og w).length (BitVec.ofNat 32 mm))) og
        ⟨w.ds0, w.k, w.seen, w.acc.push n, w.ws, w.rest, w.vcnt⟩)
      · refine ⟨r2e_baseK ⟨hcom, hfix, hgeo, hlen⟩ hag List.length_set, r2e_h2TK hh2t hag,
          ⟨r2e_opAtK hopat hag, hgi1, r2e_tgAtK htg hag, hkm, hik, htgk, hds0, hgoal, ?_, ?_, ?_, ?_, ?_,
            hr13, hvis, ?_, hvcnt, r2e_rootStK hroot hag, hrbx, hrbp, hcs⟩, hwq⟩
        · rw [hdc]; exact stk_pushD hstk hrm hmm32
        · rw [hdc, List.length_append, List.length_singleton]
          exact r2e_gs_selfK _ _ (by rw [List.length_set]; omega)
        · rw [r2e_gsK _ _ (show (21 : Nat) ≠ 22 by decide), r2e_gsK _ _ (show (17 : Nat) ≠ 22 by decide)]
          exact h22
        · rw [hdc, List.length_append, List.length_singleton,
            r2e_gsK _ _ (show (21 : Nat) ≠ 17 by decide),
            r2e_gs_selfK _ _ (show 17 < im.fw.length by omega)]
          congr 1
          omega
        · have e : s.regs.r12.toBitVec + 4#64 =
              aS x g + BitVec.ofNat 64 (4 * ((dsCur x og w).length + 1)) := by
            rw [hr12]; exact r2e_add4K _ _ (by omega)
          rw [hdc, List.length_append, List.length_singleton]
          exact e
        · rw [r2e_gsK _ _ (show (21 : Nat) ≠ 23 by decide), r2e_gsK _ _ (show (17 : Nat) ≠ 23 by decide)]
          exact h23
      · r2e_memK
      · rw [hdc]
        simp only [walkM, List.length_append, List.length_singleton, Option.toList_none, List.length_nil]
        omega
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hult : s.regs.rbx.toBitVec.ult
          (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64) = false := by
        assumption
      rw [hslot] at hne0 hlo0 hult
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hult' : s.regs.rbx.toBitVec.ult (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64) = false := hult
      have hle : mm ≤ opI x og.o := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult'
        omega
      have hc : (mm > opI x og.o && mm != w.k) = false := by
        cases hcc : (mm > opI x og.o && mm != w.k) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcc
          omega
      have hdc := r2e_dsCur_skipK x og w w.ws w.rest w.vcnt n mm hidxn hc
      simp only [hslot]
      xcut (.wl g im og ⟨w.ds0, w.k, w.seen, w.acc.push n, w.ws, w.rest, w.vcnt⟩)
      · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t,
          ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, ?_, ?_, h22, ?_, ?_, hr13, hvis, h23, hvcnt,
            hroot, hrbx, hrbp, hcs⟩, hwq⟩
        · rw [hdc]; exact hstk
        · rw [hdc]; exact h21
        · rw [hdc]; exact h17
        · rw [hdc]; exact hr12
      · r2e_memK
      · rw [hdc]; simp only [walkM, Option.toList_none, List.length_nil]; omega
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hnek : im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64 =
          s.regs.rbp.toBitVec := by assumption
      rw [hslot] at hne0 hlo0 hnek
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hnek' : im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 = s.regs.rbp.toBitVec := hnek
      have heqk : mm = w.k := by rw [← hposN, hnek']; exact hrbpN
      have hc : (mm > opI x og.o && mm != w.k) = false := by
        cases hcc : (mm > opI x og.o && mm != w.k) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcc
          omega
      have hdc := r2e_dsCur_skipK x og w w.ws w.rest w.vcnt n mm hidxn hc
      simp only [hslot]
      xcut (.wl g im og ⟨w.ds0, w.k, w.seen, w.acc.push n, w.ws, w.rest, w.vcnt⟩)
      · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t,
          ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, ?_, ?_, h22, ?_, ?_, hr13, hvis, h23, hvcnt,
            hroot, hrbx, hrbp, hcs⟩, hwq⟩
        · rw [hdc]; exact hstk
        · rw [hdc]; exact h21
        · rw [hdc]; exact h17
        · rw [hdc]; exact hr12
      · r2e_memK
      · rw [hdc]; simp only [walkM, Option.toList_none, List.length_nil]; omega
  | some hh =>
    have hr11v : s.regs.r11.toBitVec.toNat % 2 ^ 32 = 1 := hpend.1
    have hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 hh := hpend.2.1
    have hhlt : hh < 2 ^ 32 := hpend.2.2
    have hr111 : (BitVec.setWidth 32 s.regs.r11.toBitVec == 0#32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hc
      have hcc := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hcc
      omega
    have hwq : WalkEq x w.k w.seen (w.acc.push n) ((hh :: w.ws) ++ w.rest) := hweq
    have hdiw : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 hh := by
      rw [hrdi]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hwsl : (⟨w.ds0, w.k, w.seen, w.acc.push n, hh :: w.ws, w.rest, w.vcnt⟩ : WalkG).ws.length =
      w.ws.length + 1 := rfl
    xrunH hk
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : (BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) ==
          BitVec.setWidth 32 s.regs.rdx.toBitVec) = false := by assumption
      rw [hslot] at hne0 hlo0
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) ≠ n := r2e_lo32_neK hn32 hlo0
      have hprev' : ∀ e' < d + 1, im.ixs.getD (probeAt g.lg n e') 0 ≠ 0 ∧
          lo32 (im.ixs.getD (probeAt g.lg n e') 0) ≠ n := by
        intro e' he'
        rcases Nat.lt_or_ge e' d with h | h
        · exact hprev e' h
        · have he : e' = d := by omega
          subst he
          exact ⟨hne0', hlo0'⟩
      have hdd : d + 1 ≤ cnt := ix_probe_le hIX (by omega) (fun e' he' => (hprev' e' he').1)
      have hd1 : d + 1 < 2 ^ g.lg := by omega
      simp only [hslot]
      simp only [hrax, hmask]
      rw [r2e_probe_succK hlg hpl]
      xcut (.eprobe g im og w e n (some hh) (d + 1))
      · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t,
          ⟨hopat, hgi1, htg, hkm, hik, htgk, hds0, hgoal, hstk, h21, h22, h17, hr12, hr13, hvis, h23,
            hvcnt, hroot, hrbx, hrbp, hcs⟩, hseen, hweq, hn32, hrdx, ?_, hr8, hpend, hd1, hprev'⟩
        rw [probeAt_succ]
      · r2e_memK
      · omega
    ·
      r2e_giveK
    ·
      have hz0 : im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 = 0#64 := by assumption
      rw [hslot] at hz0
      have hz0' : im.ixs.getD (probeAt g.lg n d) 0 = 0 := hz0
      have hA : ixF (xsOf x) x.o.m [] n = none := ix_absent hIX hNZ hn32 hprev hz0'
      have hidxn : (idxH (xsOf x))[n]? = none := by rw [hidx n]; exact hA
      have hdc := r2e_dsCur_noneK x og w (hh :: w.ws) w.rest w.vcnt n hidxn
      have hrm0 : (im.fw.getD 17 0#64 == 0#64) = false := by assumption
      have hrm : (dsCur x og w).length + w.ws.length < R0Of x g := by
        rw [h17'] at hrm0
        have := r2e_ofNat_neK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) hrm0
        omega
      r2e_wtailK
    ·
      r2e_giveK
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hult : s.regs.rbx.toBitVec.ult
          (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64) = true := by
        assumption
      have hnek : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64 ==
          s.regs.rbp.toBitVec) = false := by assumption
      have hrm0 : (im.fw.getD 17 0#64 == 0#64) = false := by assumption
      rw [hslot] at hne0 hlo0 hult hnek
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hmmlt : mm < x.o.m := (ixF_le hfn).2 rfl
      have hult' : s.regs.rbx.toBitVec.ult (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64) = true := hult
      have hnek' : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 == s.regs.rbp.toBitVec) = false := hnek
      have him : opI x og.o < mm := by
        simp only [BitVec.ult, decide_eq_true_eq] at hult'
        omega
      have hmk : mm ≠ w.k := by
        intro hc
        apply (by simpa using hnek' : im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 ≠
          s.regs.rbp.toBitVec)
        apply BitVec.eq_of_toNat_eq
        omega
      have hrm : (dsCur x og w).length + w.ws.length < R0Of x g := by
        rw [h17'] at hrm0
        have := r2e_ofNat_neK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) hrm0
        omega
      have hdc := r2e_dsCur_addK x og w (hh :: w.ws) w.rest w.vcnt n mm hidxn him hmk
      have hmm32 : mm < 2 ^ 32 := by omega
      have hvsw : BitVec.setWidth 32 (im.ixs.getD (probeAt g.lg n d) 0#64 >>> 32 - 1#64) =
          BitVec.ofNat 32 mm := r2e_sw32K hposN (by omega)
      have aDd : (s.regs.r12.toBitVec - aS x g).toNat / 4 = (dsCur x og w).length := by
        rw [aD]; omega
      have hWd : WrOK s.regs.r12.toBitVec 4 := by
        rw [hr12]
        refine hSw.within ?_
        rw [r2e_subK _ _ _ rfl (show 4 * (dsCur x og w).length < 2 ^ 64 by omega)]
        omega
      have h21s : (im.fw.set 17
            (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 21 0#64 + 1#64 =
          BitVec.ofNat 64 ((dsCur x og w).length + 1) := by
        rw [show (im.fw.set 17
              (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).getD 21 0#64 =
            im.fw.getD 21 0#64 from r2e_gsK _ _ (by decide), h21', r2e_incK (by omega)]
      have h17b : ((im.fw.set 17
            (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
            (BitVec.ofNat 64 ((dsCur x og w).length + 1))).getD 17 0#64 =
          BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1) := by
        rw [r2e_gs'K _ _ (show (21 : Nat) ≠ 17 by decide)]
        exact r2e_gs_self'K _ _ (by omega)
      simp only [hslot]
      simp only [h17']
      rw [r2e_decK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) (by omega)]
      xrunH hk
      ·
        r2e_giveK
      ·
        have hrm2 : (dsCur x og w).length + 1 + w.ws.length < R0Of x g := by
          have hx : ∀ v : BitVec 64, (((im.fw.set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
                v).getD 17 0#64 == 0#64) = false →
              (dsCur x og w).length + 1 + w.ws.length < R0Of x g := by
            intro v hv
            rw [r2e_gs'K _ _ (show (21 : Nat) ≠ 17 by decide),
              r2e_gs_self'K _ _ (show 17 < im.fw.length by omega)] at hv
            have := r2e_ofNat_neK
              (a := R0Of x g - (dsCur x og w).length - w.ws.length - 1) (by omega) hv
            omega
          exact hx _ (by assumption)
        have aW : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat = 4 * (R0Of x g - w.ws.length - 1) := by
          refine r2e_sub4K _ _ _ ?_ (by omega)
          rw [show R0Of x g - w.ws.length - 1 + 1 = R0Of x g - w.ws.length by omega]
          exact hr13
        have aWd : (s.regs.r13.toBitVec - 4#64 - aS x g).toNat / 4 = R0Of x g - w.ws.length - 1 := by
          rw [aW]; omega
        have hWd13 : WrOK (s.regs.r13.toBitVec - 4#64) 4 := by
          refine hSw.within ?_
          rw [aW]; omega
        have e13 : s.regs.r13.toBitVec - 4#64 =
            aS x g + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length - 1)) := by
          have h1 : s.regs.r13.toBitVec =
              aS x g + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length - 1 + 1)) := by
            rw [show R0Of x g - w.ws.length - 1 + 1 = R0Of x g - w.ws.length by omega]
            exact hr13
          rw [h1]
          exact r2e_sub4'K _ _ (by omega)
        have h22t : (((im.fw.set 17
              (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
              (BitVec.ofNat 64 ((dsCur x og w).length + 1))).set 17
              (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1 - 1))).getD 22 0#64
              + 1#64 = BitVec.ofNat 64 (w.ws.length + 1) := by
          rw [show (((im.fw.set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
                (BitVec.ofNat 64 ((dsCur x og w).length + 1))).set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1 - 1))).getD 22 0#64 =
              im.fw.getD 22 0#64 from
            (r2e_gsK _ _ (by decide)).trans ((r2e_gsK _ _ (by decide)).trans (r2e_gsK _ _ (by decide))),
            h22', r2e_incK (by omega)]
        have hag : r2e_agreeK im.fw
            ((((im.fw.set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
                (BitVec.ofNat 64 ((dsCur x og w).length + 1))).set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1 - 1))).set 22
                (BitVec.ofNat 64 (w.ws.length + 1))) :=
          r2e_agree_transK (r2e_agree_transK (r2e_agree_transK
            (r2e_agree_setK _ _ (Or.inl rfl)) (r2e_agree_setK _ _ (Or.inr (Or.inl rfl))))
            (r2e_agree_setK _ _ (Or.inl rfl))) (r2e_agree_setK _ _ (Or.inr (Or.inr rfl)))
        rw [h21s, h17b]
        rw [r2e_decK (a := R0Of x g - (dsCur x og w).length - w.ws.length - 1) (by omega) (by omega)]
        simp only [aDd, hvsw]
        xrunH hk
        rw [h22t]
        simp only [aWd, hdiw]
        xcut (.wl g (r2e_imgK im
            ((((im.fw.set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
                (BitVec.ofNat 64 ((dsCur x og w).length + 1))).set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1 - 1))).set 22
                (BitVec.ofNat 64 (w.ws.length + 1)))
            ((im.sk.set (dsCur x og w).length (BitVec.ofNat 32 mm)).set
              (R0Of x g - w.ws.length - 1) (BitVec.ofNat 32 hh))) og
          ⟨w.ds0, w.k, w.seen, w.acc.push n, hh :: w.ws, w.rest, w.vcnt⟩)
        · refine ⟨r2e_baseK ⟨hcom, hfix, hgeo, hlen⟩ hag (by rw [List.length_set, List.length_set]),
            r2e_h2TK hh2t hag,
            ⟨r2e_opAtK hopat hag, hgi1, r2e_tgAtK htg hag, hkm, hik, htgk, hds0, hgoal, ?_, ?_, ?_, ?_, ?_,
              ?_, hvis, ?_, hvcnt, r2e_rootStK hroot hag, hrbx, hrbp, hcs⟩, hwq⟩
          · rw [hdc]
            exact stk_pushW (stk_pushD hstk hrm hmm32) (by simpa using hrm2) hhlt
          · rw [hdc, List.length_append, List.length_singleton,
              r2e_gsK _ _ (show (22 : Nat) ≠ 21 by decide),
              r2e_gsK _ _ (show (17 : Nat) ≠ 21 by decide)]
            exact r2e_gs_selfK _ _ (by rw [List.length_set]; omega)
          · exact r2e_gs_selfK _ _ (by rw [List.length_set, List.length_set, List.length_set]; omega)
          · rw [hdc, List.length_append, List.length_singleton,
              r2e_gsK _ _ (show (22 : Nat) ≠ 17 by decide),
              r2e_gs_selfK _ _ (show 17 < ((im.fw.set 17
                (BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length - 1))).set 21
                (BitVec.ofNat 64 ((dsCur x og w).length + 1))).length by
                  rw [List.length_set, List.length_set]; omega)]
            congr 1
            all_goals omega
          · have e : s.regs.r12.toBitVec + 4#64 =
                aS x g + BitVec.ofNat 64 (4 * ((dsCur x og w).length + 1)) := by
              rw [hr12]; exact r2e_add4K _ _ (by omega)
            rw [hdc, List.length_append, List.length_singleton]
            exact e
          · simp only [List.length_cons]
            rw [show R0Of x g - (w.ws.length + 1) = R0Of x g - w.ws.length - 1 from by omega]
            exact e13
          · rw [r2e_gsK _ _ (show (22 : Nat) ≠ 23 by decide),
              r2e_gsK _ _ (show (17 : Nat) ≠ 23 by decide),
              r2e_gsK _ _ (show (21 : Nat) ≠ 23 by decide),
              r2e_gsK _ _ (show (17 : Nat) ≠ 23 by decide)]
            exact h23
        · r2e_memK
        · rw [hdc]
          simp only [walkM, List.length_append, List.length_singleton, List.length_cons,
            Option.toList_some]
          omega
    ·
      r2e_giveK
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hult : s.regs.rbx.toBitVec.ult
          (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64) = false := by
        assumption
      have hrm0 : (im.fw.getD 17 0#64 == 0#64) = false := by assumption
      rw [hslot] at hne0 hlo0 hult
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hult' : s.regs.rbx.toBitVec.ult (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64) = false := hult
      have hle : mm ≤ opI x og.o := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult'
        omega
      have hc : (mm > opI x og.o && mm != w.k) = false := by
        cases hcc : (mm > opI x og.o && mm != w.k) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcc
          omega
      have hdc := r2e_dsCur_skipK x og w (hh :: w.ws) w.rest w.vcnt n mm hidxn hc
      have hrm : (dsCur x og w).length + w.ws.length < R0Of x g := by
        rw [h17'] at hrm0
        have := r2e_ofNat_neK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) hrm0
        omega
      r2e_wtailK
    ·
      r2e_giveK
    ·
      have hne0 : (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 == 0#64) = false := by
        assumption
      have hlo0 : BitVec.setWidth 32 (im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64) =
          BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
      have hnek : im.ixs.getD ((s.regs.rax.toBitVec * 8#64).toNat / 8) 0#64 >>> 32 - 1#64 =
          s.regs.rbp.toBitVec := by assumption
      have hrm0 : (im.fw.getD 17 0#64 == 0#64) = false := by assumption
      rw [hslot] at hne0 hlo0 hnek
      rw [hrdx] at hlo0
      have hne0' : im.ixs.getD (probeAt g.lg n d) 0 ≠ 0 := by simpa using hne0
      obtain ⟨hge1, hfn⟩ := ix_found hIX hpl hne0'
      have hlo0' : lo32 (im.ixs.getD (probeAt g.lg n d) 0) = n := r2e_lo32_eqK hn32 hlo0
      rw [hlo0'] at hfn
      obtain ⟨mm, hmmdef⟩ : ∃ mm, hi32 (im.ixs.getD (probeAt g.lg n d) 0) - 1 = mm := ⟨_, rfl⟩
      rw [hmmdef] at hfn
      have hposN : (im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64).toNat = mm := by
        rw [← hmmdef]; exact r2e_posK hge1
      have hidxn : (idxH (xsOf x))[n]? = some mm := by rw [hidx n]; exact hfn
      have hnek' : im.ixs.getD (probeAt g.lg n d) 0 >>> 32 - 1#64 = s.regs.rbp.toBitVec := hnek
      have heqk : mm = w.k := by rw [← hposN, hnek']; exact hrbpN
      have hc : (mm > opI x og.o && mm != w.k) = false := by
        cases hcc : (mm > opI x og.o && mm != w.k) with
        | false => rfl
        | true =>
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcc
          omega
      have hdc := r2e_dsCur_skipK x og w (hh :: w.ws) w.rest w.vcnt n mm hidxn hc
      have hrm : (dsCur x og w).length + w.ws.length < R0Of x g := by
        rw [h17'] at hrm0
        have := r2e_ofNat_neK (a := R0Of x g - (dsCur x og w).length - w.ws.length) (by omega) hrm0
        omega
      r2e_wtailK

end ConLecheX86.F2.Prove.F10.HoistC16
