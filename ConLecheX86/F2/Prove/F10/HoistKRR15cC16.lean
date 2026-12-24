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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

set_option exponentiation.threshold 1000

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Helpers: the u32-cell addressing -/

omit [XHost] in
/-- The byte offset of cell `r` from the base. -/
private theorem x15c_idx4K (a r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    (a + r * 4#64 - a).toNat = 4 * r.toNat := by
  have e : a + r * 4#64 - a = r * 4#64 := by
    generalize r * 4#64 = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The cell index of a byte offset. -/
private theorem x15c_cell4K (r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    BitVec.toNat (r * 4#64) / 4 = r.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The byte offset of a carved part from the area's base. -/
private theorem x15c_offK (a : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) : (a + BitVec.ofNat 64 o - a).toNat = o := by
  have e : a + BitVec.ofNat 64 o - a = BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

omit [XHost] in
private theorem x15c_r8_cellsK (M : Nat) : 4 * (r8Of M / 4) = r8Of M := by
  unfold r8Of
  lia

omit [XHost] in
private theorem x15c_r8_geK (M : Nat) : M ≤ r8Of M / 4 := by
  unfold r8Of
  lia

omit [XHost] in
/-- One more than a register, as a number. -/
private theorem x15c_succK (r : BitVec 64) (h : r.toNat + 1 < 2 ^ 64) : (r + 1#64).toNat = r.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-! ## Helpers: the 32-bit cell values -/

omit [XHost] in
/-- Two numbers below `2 ^ 32` with the same 32-bit cell are equal. -/
private theorem x15c_ofNat32_injK {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

omit [XHost] in
/-- A T cell `0` is no target. -/
private theorem x15c_enc_noneK {o : Option Nat} : enc o = 0 ↔ o = none := by
  cases o with
  | none => simp [enc]
  | some v => simp [enc]

omit [XHost] in
/-- Every T cell fits in 32 bits. -/
private theorem x15c_enc_ltK {M : Nat} {tg : Std.HashMap Nat Nat}
    (hb : ∀ a tt : Nat, tg[a]? = some tt → tt < a ∧ a < M) (hM : M < 2 ^ 32) (q : Nat) :
    enc tg[q]? < 2 ^ 32 := by
  cases hh : tg[q]? with
  | none => simp [enc]
  | some v =>
    have h1 := hb q v hh
    simp only [enc]
    lia

/-! ## Helpers: the merged prefix -/

omit [XHost] in
/-- Position `p` with no target stands at the end of its block. -/
private theorem x15c_mergeAt_noneK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : tg[p]? = none) :
    mergeAt M tg p = filtL tg p M ++ [p] := by
  rw [mergeAt_eq, hp]; simp

omit [XHost] in
/-- Position `p` with a target stands in its target's block. -/
private theorem x15c_mergeAt_someK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : ¬ tg[p]? = none) :
    mergeAt M tg p = filtL tg p M := by
  rw [mergeAt_eq]; simp [hp]

omit [XHost] in
/-- The merged prefix through position `p`, which has a target. -/
private theorem x15c_preL_succ_someK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : ¬ tg[p]? = none) :
    preL M tg (p + 1) = preL M tg p ++ filtL tg p M := by
  rw [preL_succ, x15c_mergeAt_someK hp]

omit [XHost] in
/-- The merged prefix through position `p`, which has none. -/
private theorem x15c_preL_succ_noneK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : tg[p]? = none) :
    preL M tg (p + 1) = (preL M tg p ++ filtL tg p M) ++ [p] := by
  rw [preL_succ, x15c_mergeAt_noneK hp, List.append_assoc]

omit [XHost] in
/-- One more entry fits: `p` itself is still to come in its own block. -/
private theorem x15c_bound_selfK {M p : Nat} {tg : Std.HashMap Nat Nat}
    (hb : ∀ a t : Nat, tg[a]? = some t → t < a ∧ a < M) (hpM : p < M) (hp : tg[p]? = none) :
    (preL M tg p).length + (filtL tg p M).length < M := by
  have h2 : (preL M tg (p + 1)).length ≤ M := preL_le hb (by lia)
  rw [preL_succ, List.length_append, x15c_mergeAt_noneK hp, List.length_append,
    List.length_singleton] at h2
  lia

/-! ## Helpers: ORDER's image -/

omit [XHost] in
/-- One cell written at the end of the merged part. -/
private theorem x15c_cells_setK (f : Nat → BitVec 32) (L : List Nat) (cs : List (BitVec 32)) (v : BitVec 32)
    (h : L.length < cs.length) :
    ((L.map f) ++ cs.drop L.length).set L.length v = (L.map f) ++ v :: cs.drop (L.length + 1) := by
  have hm : (L.map f).length = L.length := List.length_map f
  rw [List.set_append_right _ _ (Nat.le_of_eq hm), hm, Nat.sub_self,
    List.drop_eq_getElem_cons h]
  rfl

omit [XHost] in
/-- ORDER's image after one position is appended. -/
private theorem x15c_cs_appendK (L : List Nat) (a n : Nat) (cells cs : List (BitVec 32)) (v : BitVec 32)
    (hn : n = L.length) (hlt : L.length < cells.length)
    (hcs : cs = L.map (cells.getD · (0 : BitVec 32)) ++ cells.drop L.length)
    (hv : v = cells.getD a (0 : BitVec 32)) :
    cs.set n v = (L ++ [a]).map (cells.getD · (0 : BitVec 32)) ++ cells.drop (L ++ [a]).length := by
  subst hn hcs hv
  rw [x15c_cells_setK _ _ _ _ hlt, List.map_append, List.length_append, List.length_singleton,
    List.append_assoc]
  rfl

omit [XHost] in
/-- Two lists that agree on their first `M` cells agree at every cell below `M`. -/
private theorem x15c_take_getK {α : Type _} (a b : List α) (d : α) (M j : Nat) (h : a.take M = b.take M)
    (hj : j < M) : a.getD j d = b.getD j d := by
  have e : (a.take M).getD j d = (b.take M).getD j d := by rw [h]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hj] using e

/-! ## Helpers: the op list, the HAS bit, the frame addresses -/

omit [XHost] in
private theorem addr8_x15cK (a r : BitVec 64) (c : Nat) (h : 8 * r.toNat + c < 2 ^ 64) :
    (a + r * 8#64 + BitVec.ofNat 64 c - a).toNat = 8 * r.toNat + c := by
  have e : a + r * 8#64 + BitVec.ofNat 64 c - a = r * 8#64 + BitVec.ofNat 64 c := by
    generalize r * 8#64 = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
private theorem addr8b_x15cK (r : BitVec 64) (c : Nat) (h : 8 * r.toNat + c < 2 ^ 64) :
    (r * 8#64 + BitVec.ofNat 64 c).toNat = 8 * r.toNat + c := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
private theorem cps_x15cK (l : List Nat) (p : Nat) :
    l.countP (fun a => decide (a < p + 1)) =
      l.countP (fun a => decide (a < p)) + l.countP (fun a => decide (a = p)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : a < p
    · have h3 : a ≠ p := by lia
      have h2 : a < p + 1 := by lia
      simp [h1, h2, h3]
      lia
    · by_cases h3 : a = p
      · subst h3
        simp
        lia
      · have h2 : ¬ a < p + 1 := by lia
        simp [h1, h2, h3]

omit [XHost] in
private theorem cpz_x15cK (l : List Nat) (p : Nat) (hp : p ∉ l) :
    l.countP (fun a => decide (a = p)) = 0 := by
  rw [List.countP_eq_zero]
  intro a ha h
  simp only [decide_eq_true_eq] at h
  subst h
  exact hp ha

omit [XHost] in
private theorem cpo_x15cK (l : List Nat) (hs : l.Pairwise (· < ·)) (p : Nat) (hp : p ∈ l) :
    l.countP (fun a => decide (a = p)) = 1 := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    rw [List.countP_cons]
    by_cases h : a = p
    · subst h
      have hz : l.countP (fun b => decide (b = a)) = 0 :=
        cpz_x15cK l a (fun hm => absurd (hs.1 a hm) (Nat.lt_irrefl a))
      simp [hz]
    · have hp' : p ∈ l := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simp [h, ih hs.2 hp']

omit [XHost] in
private theorem cpm_x15cK (l : List Nat) (hs : l.Pairwise (· < ·)) (p : Nat) (hp : p ∈ l) :
    l.countP (fun a => decide (a < p)) < l.length ∧ l.getD (l.countP (fun a => decide (a < p))) 0 = p := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    by_cases h : a = p
    · subst h
      have hz : l.countP (fun b => decide (b < a)) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hlt
        have := hs.1 b hb
        simp only [decide_eq_true_eq] at hlt
        lia
      rw [List.countP_cons, hz]
      simp
    · have hp' : p ∈ l := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h'.symm h
        · exact h'
      have hap : a < p := hs.1 p hp'
      obtain ⟨h1, h2⟩ := ih hs.2 hp'
      rw [List.countP_cons]
      simp only [hap, decide_true, ↓reduceIte, List.length_cons, List.getD_cons_succ]
      exact ⟨by lia, h2⟩

omit [XHost] in
private theorem cpa_x15cK (l : List Nat) (p : Nat) (h : l.countP (fun a => decide (a < p)) = l.length) :
    p ∉ l := by
  intro hp
  have := List.countP_eq_length.1 h p hp
  simp at this

omit [XHost] in
private theorem getD_mem_x15cK (l : List Nat) (c : Nat) (hc : c < l.length) : l.getD c 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact List.getElem_mem hc

omit [XHost] in
private theorem filtL_nil_x15cK {tg : Std.HashMap Nat Nat} {p M : Nat} (h : ∀ q : Nat, tg[q]? ≠ some p) :
    filtL tg p M = [] := by
  unfold filtL
  rw [List.filter_eq_nil_iff]
  intro q _
  simp [h q]

private theorem notgt_x15cK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    (htg : TgAt x im tg ob) {p : Nat} (hp : p ∉ opsL x) : ∀ q : Nat, tg[q]? ≠ some p := by
  intro q hq
  obtain ⟨-, -, o', -, ho', hop⟩ := htg.2.1 q p hq
  apply hp
  rw [← hop]
  exact getD_mem_x15cK _ _ ho'

private theorem nohas_x15cK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    (htg : TgAt x im tg ob) {c p : Nat} (hc : c < (opsL x).length) (hcp : opI x c = p)
    (hbit : ∀ has : Nat, im.fw.getD 20 0 = BitVec.ofNat 64 has → has.testBit c = false) :
    ∀ q : Nat, tg[q]? ≠ some p := by
  intro q hq
  obtain ⟨has, h20, hiff⟩ := htg.2.2.1
  have hq' : tg[q]? = some (opI x c) := by rw [hcp]; exact hq
  have h1 := (hiff c).2 ⟨hc, q, hq'⟩
  rw [hbit has h20] at h1
  exact absurd h1 (by simp)

omit [XHost] in
private theorem sh_x15cK (r : BitVec 64) (h : r.toNat ≤ 15) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 r))).toNat &&& 63 = r.toNat := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  lia

omit [XHost] in
private theorem bit0_x15cK (has c : Nat) (hc : c < 64)
    (h : BitVec.setWidth 32 (BitVec.ofNat 64 has >>> c) &&& 1#32 = 0#32) : has.testBit c = false := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32),
    Nat.shiftRight_eq_div_pow] at h1
  have h2 : (has % 2 ^ 64).testBit c = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [h1]
  rw [Nat.testBit_mod_two_pow] at h2
  simpa [hc] using h2

private theorem retm_x15cK (x : HArgs hoistV) (tg : Std.HashMap Nat Nat) (ord : List Nat)
    (hord : ord = (preL x.o.m tg x.o.m).map (fun q => (x.o.cells.getD q 0#32).toNat))
    (htgeq : tg = hoistTargetsH x.st (xsOf x)) (htgb : ∀ a t : Nat, tg[a]? = some t → t < a ∧ a < x.o.m)
    (hmle : x.o.m ≤ x.o.cells.length)
    (hcb : ∀ j, j < x.o.m → (x.o.cells.getD j 0#32).toNat < x.all.size) :
    ord.length = x.o.m ∧ (∀ c ∈ ord, c < x.all.size) ∧ ofOrder x.all ord = hoistH x.st (xsOf x) ∧
      (preL x.o.m tg x.o.m).map (x.o.cells.getD · 0#32) = ord.map (BitVec.ofNat 32) := by
  have hperm := mergeList_perm x.o.m tg htgb
  have hmemM : ∀ q ∈ preL x.o.m tg x.o.m, q < x.o.m := fun q hq => by
    rw [preL_full] at hq
    exact List.mem_range.1 (hperm.mem_iff.1 hq)
  have hol : ∀ c ∈ olOf x, c < x.all.size := by
    intro c hc
    simp only [olOf, List.mem_map] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    have hjm : j < x.o.m := by simp at hj; lia
    have hjl : j < x.o.cells.length := by lia
    have := hcb j hjm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, List.getElem_take] using this
  have holen : (olOf x).length = x.o.m := by simp [olOf]; lia
  have hxs : (xsOf x).size = x.o.m := by
    show (ofOrder x.all (olOf x)).size = x.o.m
    rw [ofOrder_size _ _ hol, holen]
  have hget : ∀ q ∈ preL x.o.m tg x.o.m, (x.o.cells.getD q 0#32).toNat = (olOf x).getD q 0 := by
    intro q hq
    have hq' := hmemM q hq
    have hql : q < x.o.cells.length := by lia
    simp [olOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hq',
      List.getElem?_eq_getElem hql]
  have hord' : ord = (mergeList x.o.m tg).map ((olOf x).getD · 0) := by
    rw [hord, ← preL_full]
    exact List.map_congr_left hget
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hord, List.length_map, preL_full, hperm.length_eq, List.length_range]
  · intro c hc
    rw [hord] at hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
    exact hcb q (hmemM q hq)
  · have h' : ∀ q t, (hoistTargetsH x.st (xsOf x))[q]? = some t → t < q ∧ q < (xsOf x).size := by
      rw [← htgeq, hxs]; exact htgb
    rw [hoistH_eq x.st (xsOf x) h', ← htgeq, hxs, hord']
    exact ofOrder_map x.all (olOf x) hol (mergeList x.o.m tg)
      (fun q hq => by rw [holen]; exact List.mem_range.1 (hperm.mem_iff.1 hq))
  · rw [hord, List.map_map]
    apply List.map_congr_left
    intro q _
    simp

/-! ## The region -/

set_option maxHeartbeats 8000000 in
theorem r_mPK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.mP g im tg) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, h2t, htg, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi, hrdx, hcs⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hsr, hsw, hargs, hacc, hm6, hmn, hn28, htop⟩ := hcom
  obtain ⟨hok, hds, hneeds, hmle, hcb⟩ := hargs
  obtain ⟨hsa, hda, hoa, hha⟩ := hacc
  obtain ⟨hgl, hv10, hv26, hfit⟩ := hgeo
  obtain ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩ := hlen
  have hh2t := h2t
  obtain ⟨-, -, hops⟩ := hh2t
  have hlg31 : g.lg ≤ 31 := hgl.2.1
  have hts := htg.1
  have htgb : ∀ a tt : Nat, tg[a]? = some tt → tt < a ∧ a < x.o.m :=
    fun a tt h => ⟨(htg.2.1 a tt h).1, (htg.2.1 a tt h).2.1⟩
  have hsorted : (opsL x).Pairwise (· < ·) := opsF_sorted _ _ _
  have hAw : WrOK x.hi.hb (hxOf x) := by
    have h := hha.1
    rw [hneeds.zero, List.length_replicate] at h
    exact h
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hoOff : (aO x g - x.hi.hb).toNat = oOff x.o.m g := by
    refine x15c_offK _ _ ?_
    show 8 * 2 ^ g.lg + r8Of x.o.m < 2 ^ 64
    lia
  have htOff : (aT x g - x.hi.hb).toNat = tOff g := by
    refine x15c_offK _ _ ?_
    show 8 * 2 ^ g.lg < 2 ^ 64
    lia
  have hOldW : WrOK (aO x g) (4 * im.os.length) := by
    refine hAw.within ?_
    rw [hoOff, hosl, x15c_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m + r8Of x.o.m ≤ hxOf x
    lia
  have hTW : WrOK (aT x g) (4 * im.ts.length) := by
    refine hAw.within ?_
    rw [htOff, htsl, x15c_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m ≤ hxOf x
    lia
  rw [← hrsi] at hOw
  rw [← hrdi] at hOldW
  rw [← hr8] at hTW
  have hfwlen : im.fw.length = 79 := hfix.1.1
  have f144 : (s.regs.rsp.toBitVec + 144#64 - s.regs.rsp.toBitVec).toNat = 144 := x15c_offK _ 144 (by lia)
  have f160 : (s.regs.rsp.toBitVec + 160#64 - s.regs.rsp.toBitVec).toNat = 160 := x15c_offK _ 160 (by lia)
  have hclen : (opsL x).countP (fun a => decide (a < s.regs.rbx.toBitVec.toNat)) ≤ (opsL x).length :=
    List.countP_le_length
  have h12le : s.regs.r12.toBitVec.toNat ≤ 15 := by
    rw [hr12]; exact Nat.le_trans hclen hops.1
  have i384 : (s.regs.rsp.toBitVec + s.regs.r12.toBitVec * 8#64 + 384#64 - s.regs.rsp.toBitVec).toNat =
      8 * s.regs.r12.toBitVec.toNat + 384 := addr8_x15cK _ _ 384 (by lia)
  have i384b : (s.regs.r12.toBitVec * 8#64 + 384#64).toNat = 8 * s.regs.r12.toBitVec.toNat + 384 :=
    addr8b_x15cK _ 384 (by lia)
  have hrdxn : s.regs.rdx.toBitVec.toNat = x.o.m := by rw [hrdx, BitVec.toNat_ofNat]; lia
  have hcsm : x.o.m ≤ im.cs.length := by rw [hcsl]; exact hmle
  have hosm : x.o.m ≤ im.os.length := by rw [hosl]; exact x15c_r8_geK x.o.m
  have htsm : x.o.m ≤ im.ts.length := by rw [htsl]; exact x15c_r8_geK x.o.m
  have hbple : s.regs.rbp.toBitVec.toNat ≤ x.o.m := by rw [hbp]; exact preL_le htgb hbx
  have b4 : (s.regs.rsi.toBitVec + s.regs.rbp.toBitVec * 4#64 - s.regs.rsi.toBitVec).toNat
      = 4 * s.regs.rbp.toBitVec.toNat := x15c_idx4K _ _ (by lia)
  have jcb : BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4 = s.regs.rbx.toBitVec.toNat :=
    x15c_cell4K _ (by lia)
  have jcp : BitVec.toNat (s.regs.rbp.toBitVec * 4#64) / 4 = s.regs.rbp.toBitVec.toNat :=
    x15c_cell4K _ (by lia)
  have hrbx1 : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 :=
    x15c_succK _ (by lia)
  have hrbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 :=
    x15c_succK _ (by lia)
  have hr12c : s.regs.r12.toBitVec.toNat ≤ (opsL x).length := by rw [hr12]; exact hclen
  have hopl : (opsL x).length ≤ 15 := hops.1
  have hops18 : im.fw.getD 18 0#64 = BitVec.ofNat 64 (opsL x).length := hops.2.1
  have hopsM : ∀ i ∈ opsL x, i < x.o.m := fun i hi => opsF_lt hi
  simp only [fr, bodyC, OrderCells, areaC]
  rw [← hrsi, ← hrdi, ← hr8]
  have E0 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15, hdf,
      hm6, hmn, hn28⟩, ⟨htop, hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl⟩, ⟨hskl, hcsl, hlg31, hts, hAw, hOw,
      hoOff, htOff, hOldW⟩, ⟨hTW, hclen, hrdxn, hcsm, hosm, htsm, hbple, b4, jcb⟩, ⟨jcp, hrbx1, hrbp1, hr12c, hopl,
      hops18⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hx34 htgeq hos hbx hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hm6 hmn hn28 htop hmle hv10 hv26 hfit hixl
    htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff hOldW hTW hclen hrdxn hcsm hosm htsm hbple b4 jcb jcp hrbx1
    hrbp1 hr12c hopl hops18
  xrun hk stops ["pr_hoist__m_self"]
  all_goals obtain ⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15, hdf, hm6, hmn,
              hn28⟩, ⟨htop, hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl⟩, ⟨hskl, hcsl, hlg31, hts, hAw, hOw, hoOff,
              htOff, hOldW⟩, ⟨hTW, hclen, hrdxn, hcsm, hosm, htsm, hbple, b4, jcb⟩, ⟨jcp, hrbx1, hrbp1, hr12c, hopl,
              hops18⟩⟩ := E0 ()
  ·
    rename_i heq
    have hpM : s.regs.rbx.toBitVec.toNat = x.o.m := by rw [heq]; exact hrdxn
    obtain ⟨hl, hb, hoo, hmap⟩ := retm_x15cK x tg _ rfl htgeq htgb hmle hcb
    have hpl : (preL x.o.m tg x.o.m).length = x.o.m := by
      have h' := hl
      rw [List.length_map] at h'
      exact h'
    xcut (.ret g im ((preL x.o.m tg x.o.m).map (fun q => (x.o.cells.getD q 0#32).toNat)))
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, hl, hb, hoo, ?_⟩
      rw [hcs, hpM, hpl]
      congr 1
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi, ← hr8]
      xnormt
      xsep hm
    · show 0 < _
      lia
  rotate_right
  ·
    rename_i hne hne12 heqo _ _ _ _
    have hlt : s.regs.rbx.toBitVec.toNat < x.o.m := by
      have hne' : s.regs.rbx.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne
      rcases Nat.lt_or_ge s.regs.rbx.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrdxn]; lia)) hne'
    have hcl : s.regs.r12.toBitVec.toNat < (opsL x).length := by
      have hne' : s.regs.r12.toBitVec ≠ im.fw.getD 18 0#64 := by simpa using hne12
      rw [hops18] at hne'
      rcases Nat.lt_or_ge s.regs.r12.toBitVec.toNat (opsL x).length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; lia)) hne'
    have hw : im.fw.getD (48 + s.regs.r12.toBitVec.toNat) 0#64 =
        BitVec.ofNat 64 ((opsL x).getD s.regs.r12.toBitVec.toNat 0) := (hops.2.2 _ hcl).1
    rw [i384b, show (8 * s.regs.r12.toBitVec.toNat + 384) / 8 = 48 + s.regs.r12.toBitVec.toNat by lia,
      hw] at heqo
    have hmemc := getD_mem_x15cK _ _ hcl
    have hcM := hopsM _ hmemc
    have hpc : s.regs.rbx.toBitVec.toNat = (opsL x).getD s.regs.r12.toBitVec.toNat 0 := by
      rw [heqo, BitVec.toNat_ofNat]; lia
    have hpin : s.regs.rbx.toBitVec.toNat ∈ opsL x := by rw [hpc]; exact hmemc
    have hR12 : (s.regs.r12.toBitVec + 1#64).toNat =
        (opsL x).countP (fun a => decide (a < s.regs.rbx.toBitVec.toNat + 1)) := by
      rw [x15c_succK _ (by lia), cps_x15cK, cpo_x15cK _ hsorted _ hpin, hr12]
    have hr9 : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := hrbx1
    xcut (.mQ g im tg)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, hlt, ?_, ?_, ?_, ?_, hR12,
        hr8, hrdi, hrsi, hrdx, ?_⟩
      · show s.regs.rbx.toBitVec.toNat < (s.regs.rbx.toBitVec + 1#64).toNat
        rw [hr9]; lia
      · show (s.regs.rbx.toBitVec + 1#64).toNat ≤ x.o.m
        rw [hr9]; lia
      · show BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64)) =
          BitVec.ofNat 64 (s.regs.rbx.toBitVec.toNat + 1)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr9, BitVec.toNat_ofNat]
        lia
      · show s.regs.rbp.toBitVec.toNat = (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
          filtL tg s.regs.rbx.toBitVec.toNat (s.regs.rbx.toBitVec + 1#64).toNat).length
        rw [hr9, filtL_start, List.append_nil]; exact hbp
      · show im.cs = (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
            filtL tg s.regs.rbx.toBitVec.toNat (s.regs.rbx.toBitVec + 1#64).toNat).map (x.o.cells.getD · 0) ++
          x.o.cells.drop (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
            filtL tg s.regs.rbx.toBitVec.toNat (s.regs.rbx.toBitVec + 1#64).toNat).length
        rw [hr9, filtL_start, List.append_nil]; exact hcs
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi, ← hr8]
      xnormt
      xsep hm
    · show 2 ^ 440 + (x.o.m - s.regs.rbx.toBitVec.toNat) * 2 ^ 40 + (x.o.m + 1 - (s.regs.rbx.toBitVec + 1#64).toNat) <
        2 ^ 440 + (x.o.m + 1 - s.regs.rbx.toBitVec.toNat) * 2 ^ 40
      rw [hr9]
      have e : x.o.m + 1 - s.regs.rbx.toBitVec.toNat = (x.o.m - s.regs.rbx.toBitVec.toNat) + 1 := by lia
      rw [e, Nat.add_mul, Nat.one_mul]
      have : x.o.m + 1 - (s.regs.rbx.toBitVec.toNat + 1) < 2 ^ 40 := by lia
      lia
  ·
    rename_i hne heq12
    have hlt : s.regs.rbx.toBitVec.toNat < x.o.m := by
      have hne' : s.regs.rbx.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne
      rcases Nat.lt_or_ge s.regs.rbx.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrdxn]; lia)) hne'
    have hcl : s.regs.r12.toBitVec.toNat = (opsL x).length := by
      rw [heq12, hops18, BitVec.toNat_ofNat]; lia
    have hpn : s.regs.rbx.toBitVec.toNat ∉ opsL x := cpa_x15cK _ _ (by rw [← hr12]; exact hcl)
    have hnf : filtL tg s.regs.rbx.toBitVec.toNat x.o.m = [] := filtL_nil_x15cK (notgt_x15cK htg hpn)
    have hR12 : s.regs.r12.toBitVec.toNat =
        (opsL x).countP (fun a => decide (a < s.regs.rbx.toBitVec.toNat + 1)) := by
      rw [cps_x15cK, cpz_x15cK _ _ hpn, Nat.add_zero, hr12]
    have eP : im.ts.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = BitVec.ofNat 32 (enc tg[s.regs.rbx.toBitVec.toNat]?) := by
      rw [jcb]; exact hts _ hlt
    have hvP : im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = x.o.cells.getD s.regs.rbx.toBitVec.toNat (0 : BitVec 32) := by
      rw [jcb]; exact x15c_take_getK _ _ _ _ _ hos hlt
    have E1 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15,
        hdf, hm6, hn28, htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw,
        hoOff, htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
        hops18, hne, heq12, hcl, hpn, hnf⟩, ⟨hR12, eP, hvP⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _ ∧ _))
    clear hx34 htgeq hos hbx hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hm6 hn28 htop hmle hv10 hv26 hfit hixl
      htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff f144 f160 hclen h12le i384 i384b hrdxn hbple b4 jcp hrbx1
      hrbp1 hr12c hopl hops18 hne heq12 hcl hpn hnf hR12 eP hvP
    xrun hk
    all_goals obtain ⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15, hdf, hm6, hn28,
                htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw, hoOff,
                htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
                hops18, hne, heq12, hcl, hpn, hnf⟩, ⟨hR12, eP, hvP⟩⟩ := E1 ()
    ·
      rename_i hT0
      have hpn : tg[s.regs.rbx.toBitVec.toNat]? = none :=
        x15c_enc_noneK.mp (x15c_ofNat32_injK (x15c_enc_ltK htgb (by lia) _) (by lia)
          (eP.symm.trans hT0))
      have hbplt : s.regs.rbp.toBitVec.toNat < x.o.m := by
        have := x15c_bound_selfK htgb hlt hpn
        rw [hbp]; lia
      xrun hk
      simp only [jcp]
      xcut (.mP g { im with cs := (im.cs.set s.regs.rbp.toBitVec.toNat
        (im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32)) } tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, ?_⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · show (im.cs.set _ _).length = x.o.cells.length
          rw [List.length_set]; exact hcsl
        · rw [hrbx1]; lia
        · rw [hrbp1, hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil, List.length_append,
            List.length_singleton]
          lia
        · rw [hrbx1]; exact hR12
        · show im.cs.set _ _ = _
          rw [hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil]
          exact x15c_cs_appendK _ _ _ _ _ _ hbp (by rw [← hbp]; lia) hcs hvP
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia
    ·
      rename_i hTn
      have hpn : ¬ tg[s.regs.rbx.toBitVec.toNat]? = none := by
        intro hp
        refine (beq_eq_false_iff_ne.mp hTn) ?_
        refine eP.trans ?_
        rw [hp]; rfl
      xcut (.mP g im tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · rw [hrbx1]; lia
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hbp
        · rw [hrbx1]; exact hR12
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hcs
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia
  ·
    rename_i hne hne12 hneo
    have hlt : s.regs.rbx.toBitVec.toNat < x.o.m := by
      have hne' : s.regs.rbx.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne
      rcases Nat.lt_or_ge s.regs.rbx.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrdxn]; lia)) hne'
    have hcl : s.regs.r12.toBitVec.toNat < (opsL x).length := by
      have hne' : s.regs.r12.toBitVec ≠ im.fw.getD 18 0#64 := by simpa using hne12
      rw [hops18] at hne'
      rcases Nat.lt_or_ge s.regs.r12.toBitVec.toNat (opsL x).length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; lia)) hne'
    have hw : im.fw.getD (48 + s.regs.r12.toBitVec.toNat) 0#64 =
        BitVec.ofNat 64 ((opsL x).getD s.regs.r12.toBitVec.toNat 0) := (hops.2.2 _ hcl).1
    rw [i384b, show (8 * s.regs.r12.toBitVec.toNat + 384) / 8 = 48 + s.regs.r12.toBitVec.toNat by lia,
      hw] at hneo
    have hpn : s.regs.rbx.toBitVec.toNat ∉ opsL x := by
      intro hpin
      obtain ⟨-, h2⟩ := cpm_x15cK _ hsorted _ hpin
      have hne' : s.regs.rbx.toBitVec ≠ BitVec.ofNat 64 ((opsL x).getD s.regs.r12.toBitVec.toNat 0) := by
        simpa using hneo
      apply hne'
      rw [hr12, h2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; lia
    have hnf : filtL tg s.regs.rbx.toBitVec.toNat x.o.m = [] := filtL_nil_x15cK (notgt_x15cK htg hpn)
    have hR12 : s.regs.r12.toBitVec.toNat =
        (opsL x).countP (fun a => decide (a < s.regs.rbx.toBitVec.toNat + 1)) := by
      rw [cps_x15cK, cpz_x15cK _ _ hpn, Nat.add_zero, hr12]
    have eP : im.ts.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = BitVec.ofNat 32 (enc tg[s.regs.rbx.toBitVec.toNat]?) := by
      rw [jcb]; exact hts _ hlt
    have hvP : im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = x.o.cells.getD s.regs.rbx.toBitVec.toNat (0 : BitVec 32) := by
      rw [jcb]; exact x15c_take_getK _ _ _ _ _ hos hlt
    have E3 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15,
        hdf, hm6, hn28, htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw,
        hoOff, htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
        hops18, hne, hne12, hneo, hcl, hw⟩, ⟨hpn, hnf, hR12, eP, hvP⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hx34 htgeq hos hbx hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hm6 hn28 htop hmle hv10 hv26 hfit hixl
      htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff f144 f160 hclen h12le i384 i384b hrdxn hbple b4 jcp hrbx1
      hrbp1 hr12c hopl hops18 hne hne12 hneo hcl hw hpn hnf hR12 eP hvP
    xrun hk
    all_goals obtain ⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15, hdf, hm6, hn28,
                htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw, hoOff,
                htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
                hops18, hne, hne12, hneo, hcl, hw⟩, ⟨hpn, hnf, hR12, eP, hvP⟩⟩ := E3 ()
    ·
      rename_i hT0
      have hpn : tg[s.regs.rbx.toBitVec.toNat]? = none :=
        x15c_enc_noneK.mp (x15c_ofNat32_injK (x15c_enc_ltK htgb (by lia) _) (by lia)
          (eP.symm.trans hT0))
      have hbplt : s.regs.rbp.toBitVec.toNat < x.o.m := by
        have := x15c_bound_selfK htgb hlt hpn
        rw [hbp]; lia
      xrun hk
      simp only [jcp]
      xcut (.mP g { im with cs := (im.cs.set s.regs.rbp.toBitVec.toNat
        (im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32)) } tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, ?_⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · show (im.cs.set _ _).length = x.o.cells.length
          rw [List.length_set]; exact hcsl
        · rw [hrbx1]; lia
        · rw [hrbp1, hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil, List.length_append,
            List.length_singleton]
          lia
        · rw [hrbx1]; exact hR12
        · show im.cs.set _ _ = _
          rw [hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil]
          exact x15c_cs_appendK _ _ _ _ _ _ hbp (by rw [← hbp]; lia) hcs hvP
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia
    ·
      rename_i hTn
      have hpn : ¬ tg[s.regs.rbx.toBitVec.toNat]? = none := by
        intro hp
        refine (beq_eq_false_iff_ne.mp hTn) ?_
        refine eP.trans ?_
        rw [hp]; rfl
      xcut (.mP g im tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · rw [hrbx1]; lia
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hbp
        · rw [hrbx1]; exact hR12
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hcs
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia
  ·
    rename_i hne hne12 heqo _ _ _ hbz
    have hlt : s.regs.rbx.toBitVec.toNat < x.o.m := by
      have hne' : s.regs.rbx.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne
      rcases Nat.lt_or_ge s.regs.rbx.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrdxn]; lia)) hne'
    have hcl : s.regs.r12.toBitVec.toNat < (opsL x).length := by
      have hne' : s.regs.r12.toBitVec ≠ im.fw.getD 18 0#64 := by simpa using hne12
      rw [hops18] at hne'
      rcases Nat.lt_or_ge s.regs.r12.toBitVec.toNat (opsL x).length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; lia)) hne'
    have hw : im.fw.getD (48 + s.regs.r12.toBitVec.toNat) 0#64 =
        BitVec.ofNat 64 ((opsL x).getD s.regs.r12.toBitVec.toNat 0) := (hops.2.2 _ hcl).1
    rw [i384b, show (8 * s.regs.r12.toBitVec.toNat + 384) / 8 = 48 + s.regs.r12.toBitVec.toNat by lia,
      hw] at heqo
    have hmemc := getD_mem_x15cK _ _ hcl
    have hcM := hopsM _ hmemc
    have hpc : s.regs.rbx.toBitVec.toNat = (opsL x).getD s.regs.r12.toBitVec.toNat 0 := by
      rw [heqo, BitVec.toNat_ofNat]; lia
    have hpin : s.regs.rbx.toBitVec.toNat ∈ opsL x := by rw [hpc]; exact hmemc
    rw [sh_x15cK _ h12le] at hbz
    have hnf : filtL tg s.regs.rbx.toBitVec.toNat x.o.m = [] := by
      refine filtL_nil_x15cK (nohas_x15cK htg hcl hpc.symm ?_)
      intro has h20
      have h20' : im.fw.getD 20 0#64 = BitVec.ofNat 64 has := h20
      rw [h20'] at hbz
      exact bit0_x15cK has _ (by lia) hbz
    have hR12 : (s.regs.r12.toBitVec + 1#64).toNat =
        (opsL x).countP (fun a => decide (a < s.regs.rbx.toBitVec.toNat + 1)) := by
      rw [x15c_succK _ (by lia), cps_x15cK, cpo_x15cK _ hsorted _ hpin, hr12]
    have eP : im.ts.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = BitVec.ofNat 32 (enc tg[s.regs.rbx.toBitVec.toNat]?) := by
      rw [jcb]; exact hts _ hlt
    have hvP : im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = x.o.cells.getD s.regs.rbx.toBitVec.toNat (0 : BitVec 32) := by
      rw [jcb]; exact x15c_take_getK _ _ _ _ _ hos hlt
    have E5 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15,
        hdf, hm6, hn28, htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw,
        hoOff, htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
        hops18, hne, hne12, heqo, hbz, hcl⟩, ⟨hw, hmemc, hcM, hpc, hpin, hnf, hR12, eP, hvP⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear hx34 htgeq hos hbx hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hm6 hn28 htop hmle hv10 hv26 hfit hixl
      htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff f144 f160 hclen h12le i384 i384b hrdxn hbple b4 jcp hrbx1
      hrbp1 hr12c hopl hops18 hne hne12 heqo hbz hcl hw hmemc hcM hpc hpin hnf hR12 eP hvP
    xrun hk
    all_goals obtain ⟨⟨hx34, htgeq, hos, hbx, hbp, hr12, hr8, hrdi, hrsi⟩, ⟨hrdx, hcs, hsp, h14, h15, hdf, hm6, hn28,
                htop⟩, ⟨hmle, hv10, hv26, hfit, hixl, htsl, hosl, hvsl, hskl⟩, ⟨hcsl, hlg31, hts, hAw, hOw, hoOff,
                htOff, f144, f160⟩, ⟨hclen, h12le, i384, i384b, hrdxn, hbple, b4, jcp, hrbx1⟩, ⟨hrbp1, hr12c, hopl,
                hops18, hne, hne12, heqo, hbz, hcl⟩, ⟨hw, hmemc, hcM, hpc, hpin, hnf, hR12, eP, hvP⟩⟩ := E5 ()
    ·
      rename_i hT0
      have hpn : tg[s.regs.rbx.toBitVec.toNat]? = none :=
        x15c_enc_noneK.mp (x15c_ofNat32_injK (x15c_enc_ltK htgb (by lia) _) (by lia)
          (eP.symm.trans hT0))
      have hbplt : s.regs.rbp.toBitVec.toNat < x.o.m := by
        have := x15c_bound_selfK htgb hlt hpn
        rw [hbp]; lia
      xrun hk
      simp only [jcp]
      xcut (.mP g { im with cs := (im.cs.set s.regs.rbp.toBitVec.toNat
        (im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32)) } tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, ?_⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · show (im.cs.set _ _).length = x.o.cells.length
          rw [List.length_set]; exact hcsl
        · rw [hrbx1]; lia
        · rw [hrbp1, hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil, List.length_append,
            List.length_singleton]
          lia
        · rw [hrbx1]; exact hR12
        · show im.cs.set _ _ = _
          rw [hrbx1, x15c_preL_succ_noneK hpn, hnf, List.append_nil]
          exact x15c_cs_appendK _ _ _ _ _ _ hbp (by rw [← hbp]; lia) hcs hvP
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia
    ·
      rename_i hTn
      have hpn : ¬ tg[s.regs.rbx.toBitVec.toNat]? = none := by
        intro hp
        refine (beq_eq_false_iff_ne.mp hTn) ?_
        refine eP.trans ?_
        rw [hp]; rfl
      xcut (.mP g im tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩, ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi, hrdx, ?_⟩
        · rw [hrbx1]; lia
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hbp
        · rw [hrbx1]; exact hR12
        · rw [hrbx1, x15c_preL_succ_someK hpn, hnf, List.append_nil]; exact hcs
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hrbx1]; lia

end ConLecheX86.F2.Prove.F10.HoistC16
