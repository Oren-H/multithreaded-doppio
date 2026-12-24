import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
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

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

variable [XHost]

/-! ## Helpers: the u32-cell addressing -/

omit [XHost] in
/-- The byte offset of cell `r` from the base. -/
theorem r3q_idx4K (a r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    (a + r * 4#64 - a).toNat = 4 * r.toNat := by
  have e : a + r * 4#64 - a = r * 4#64 := by
    generalize r * 4#64 = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The cell index of a byte offset. -/
theorem r3q_cell4K (r : BitVec 64) (hr : 4 * r.toNat < 2 ^ 64) :
    BitVec.toNat (r * 4#64) / 4 = r.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The byte offset of a carved part from the area's base. -/
theorem r3q_offK (a : BitVec 64) (o : Nat) (ho : o < 2 ^ 64) : (a + BitVec.ofNat 64 o - a).toNat = o := by
  have e : a + BitVec.ofNat 64 o - a = BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = D
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]

omit [XHost] in
theorem r3q_r8_cellsK (M : Nat) : 4 * (r8Of M / 4) = r8Of M := by
  unfold r8Of
  lia

omit [XHost] in
theorem r3q_r8_geK (M : Nat) : M ≤ r8Of M / 4 := by
  unfold r8Of
  lia

omit [XHost] in
/-- One more than a register, as a number. -/
theorem r3q_succK (r : BitVec 64) (h : r.toNat + 1 < 2 ^ 64) : (r + 1#64).toNat = r.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-! ## Helpers: the 32-bit cell values -/

omit [XHost] in
/-- A 64-bit word's low half. -/
theorem r3q_sw32K (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n ⟨2 ^ 32, by rw [← Nat.pow_add]⟩

omit [XHost] in
/-- Two numbers below `2 ^ 32` with the same 32-bit cell are equal. -/
theorem r3q_ofNat32_injK {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

omit [XHost] in
/-- A T cell `1 + p` is the target `p`. -/
theorem r3q_enc_someK {o : Option Nat} {p : Nat} : enc o = p + 1 ↔ o = some p := by
  cases o with
  | none => simp [enc]
  | some v => simp [enc]

omit [XHost] in
/-- A T cell `0` is no target. -/
theorem r3q_enc_noneK {o : Option Nat} : enc o = 0 ↔ o = none := by
  cases o with
  | none => simp [enc]
  | some v => simp [enc]

omit [XHost] in
/-- Every T cell fits in 32 bits. -/
theorem r3q_enc_ltK {M : Nat} {tg : Std.HashMap Nat Nat}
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
/-- The inner loop's list grows with its bound. -/
theorem r3q_filtL_len_monoK (tg : Std.HashMap Nat Nat) (p : Nat) {a b : Nat} (ha : p + 1 ≤ a)
    (hab : a ≤ b) : (filtL tg p a).length ≤ (filtL tg p b).length := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by lia⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 from rfl, filtL_succ tg (by lia), List.length_append]
    lia

omit [XHost] in
/-- `q` has the target `p`: it is appended. -/
theorem r3q_filtL_qK {tg : Std.HashMap Nat Nat} {p q : Nat} (hpq : p < q) (hq : tg[q]? = some p) :
    filtL tg p (q + 1) = filtL tg p q ++ [q] := by
  rw [filtL_succ tg hpq, hq]; simp

omit [XHost] in
/-- `q` has another target: nothing is appended. -/
theorem r3q_filtL_nqK {tg : Std.HashMap Nat Nat} {p q : Nat} (hpq : p < q) (hq : ¬ tg[q]? = some p) :
    filtL tg p (q + 1) = filtL tg p q := by
  rw [filtL_succ tg hpq]; simp [hq]

omit [XHost] in
/-- The inner loop's list after `q`, with `q` appended. -/
theorem r3q_pre_filt_succK {M : Nat} {tg : Std.HashMap Nat Nat} {p q : Nat} (hpq : p < q)
    (hq : tg[q]? = some p) :
    preL M tg p ++ filtL tg p (q + 1) = (preL M tg p ++ filtL tg p q) ++ [q] := by
  rw [r3q_filtL_qK hpq hq, List.append_assoc]

omit [XHost] in
/-- Position `p` with no target stands at the end of its block. -/
theorem r3q_mergeAt_noneK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : tg[p]? = none) :
    mergeAt M tg p = filtL tg p M ++ [p] := by
  rw [mergeAt_eq, hp]; simp

omit [XHost] in
/-- Position `p` with a target stands in its target's block. -/
theorem r3q_mergeAt_someK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : ¬ tg[p]? = none) :
    mergeAt M tg p = filtL tg p M := by
  rw [mergeAt_eq]; simp [hp]

omit [XHost] in
/-- The merged prefix through position `p`, which has a target. -/
theorem r3q_preL_succ_someK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : ¬ tg[p]? = none) :
    preL M tg (p + 1) = preL M tg p ++ filtL tg p M := by
  rw [preL_succ, r3q_mergeAt_someK hp]

omit [XHost] in
/-- The merged prefix through position `p`, which has none. -/
theorem r3q_preL_succ_noneK {M p : Nat} {tg : Std.HashMap Nat Nat} (hp : tg[p]? = none) :
    preL M tg (p + 1) = (preL M tg p ++ filtL tg p M) ++ [p] := by
  rw [preL_succ, r3q_mergeAt_noneK hp, List.append_assoc]

omit [XHost] in
/-- ORDER's write index is inside the order. -/
theorem r3q_bound_leK {M p q : Nat} {tg : Std.HashMap Nat Nat}
    (hb : ∀ a t : Nat, tg[a]? = some t → t < a ∧ a < M) (hpq : p < q) (hqM : q ≤ M) :
    (preL M tg p).length + (filtL tg p q).length ≤ M := by
  have h1 : (filtL tg p q).length ≤ (filtL tg p M).length :=
    r3q_filtL_len_monoK tg p (by lia) hqM
  have h2 : (preL M tg (p + 1)).length ≤ M := preL_le hb (by lia)
  rw [preL_succ, List.length_append, mergeAt_eq, List.length_append] at h2
  lia

omit [XHost] in
/-- One more entry fits: `q` itself is still to come in `p`'s block. -/
theorem r3q_bound_qK {M p q : Nat} {tg : Std.HashMap Nat Nat}
    (hb : ∀ a t : Nat, tg[a]? = some t → t < a ∧ a < M) (hpq : p < q) (hqM : q < M)
    (hq : tg[q]? = some p) :
    (preL M tg p).length + (filtL tg p q).length < M := by
  have h1 : (filtL tg p (q + 1)).length ≤ (filtL tg p M).length :=
    r3q_filtL_len_monoK tg p (by lia) (by lia)
  rw [r3q_filtL_qK hpq hq, List.length_append, List.length_singleton] at h1
  have h2 : (preL M tg (p + 1)).length ≤ M := preL_le hb (by lia)
  rw [preL_succ, List.length_append, mergeAt_eq, List.length_append] at h2
  lia

omit [XHost] in
/-- One more entry fits: `p` itself is still to come in its own block. -/
theorem r3q_bound_selfK {M p : Nat} {tg : Std.HashMap Nat Nat}
    (hb : ∀ a t : Nat, tg[a]? = some t → t < a ∧ a < M) (hpM : p < M) (hp : tg[p]? = none) :
    (preL M tg p).length + (filtL tg p M).length < M := by
  have h2 : (preL M tg (p + 1)).length ≤ M := preL_le hb (by lia)
  rw [preL_succ, List.length_append, r3q_mergeAt_noneK hp, List.length_append,
    List.length_singleton] at h2
  lia

/-! ## Helpers: ORDER's image -/

omit [XHost] in
/-- One cell written at the end of the merged part. -/
theorem r3q_cells_setK (f : Nat → BitVec 32) (L : List Nat) (cs : List (BitVec 32)) (v : BitVec 32)
    (h : L.length < cs.length) :
    ((L.map f) ++ cs.drop L.length).set L.length v = (L.map f) ++ v :: cs.drop (L.length + 1) := by
  have hm : (L.map f).length = L.length := List.length_map f
  rw [List.set_append_right _ _ (Nat.le_of_eq hm), hm, Nat.sub_self,
    List.drop_eq_getElem_cons h]
  rfl

omit [XHost] in
/-- ORDER's image after one position is appended. -/
theorem r3q_cs_appendK (L : List Nat) (a n : Nat) (cells cs : List (BitVec 32)) (v : BitVec 32)
    (hn : n = L.length) (hlt : L.length < cells.length)
    (hcs : cs = L.map (cells.getD · (0 : BitVec 32)) ++ cells.drop L.length)
    (hv : v = cells.getD a (0 : BitVec 32)) :
    cs.set n v = (L ++ [a]).map (cells.getD · (0 : BitVec 32)) ++ cells.drop (L ++ [a]).length := by
  subst hn hcs hv
  rw [r3q_cells_setK _ _ _ _ hlt, List.map_append, List.length_append, List.length_singleton,
    List.append_assoc]
  rfl

omit [XHost] in
/-- Two lists that agree on their first `M` cells agree at every cell below `M`. -/
theorem r3q_take_getK {α : Type _} (a b : List α) (d : α) (M j : Nat) (h : a.take M = b.take M)
    (hj : j < M) : a.getD j d = b.getD j d := by
  have e : (a.take M).getD j d = (b.take M).getD j d := by rw [h]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hj] using e

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_mQK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.mQ g im tg) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, h2t, htg, htgeq, hos, hbxM, hbxq, hqM, hr10, hbp, hr12, hr8, hrdi,
    hrsi, hrdx, hcs⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hsr, hsw, hargs, hacc, hm6, hmn, hn28, htop⟩ := hcom
  obtain ⟨hok, hds, hneeds, hmle, hcb⟩ := hargs
  obtain ⟨hsa, hda, hoa, hha⟩ := hacc
  obtain ⟨hgl, hv10, hv26, hfit⟩ := hgeo
  obtain ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩ := hlen
  have hlg31 : g.lg ≤ 31 := hgl.2.1
  have hts := htg.1
  have htgb : ∀ a tt : Nat, tg[a]? = some tt → tt < a ∧ a < x.o.m :=
    fun a tt h => ⟨(htg.2.1 a tt h).1, (htg.2.1 a tt h).2.1⟩
  have hAw : WrOK x.hi.hb (hxOf x) := by
    have h := hha.1
    rw [hneeds.zero, List.length_replicate] at h
    exact h
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hoOff : (aO x g - x.hi.hb).toNat = oOff x.o.m g := by
    refine r3q_offK _ _ ?_
    show 8 * 2 ^ g.lg + r8Of x.o.m < 2 ^ 64
    lia
  have htOff : (aT x g - x.hi.hb).toNat = tOff g := by
    refine r3q_offK _ _ ?_
    show 8 * 2 ^ g.lg < 2 ^ 64
    lia
  have hOldW : WrOK (aO x g) (4 * im.os.length) := by
    refine hAw.within ?_
    rw [hoOff, hosl, r3q_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m + r8Of x.o.m ≤ hxOf x
    lia
  have hTW : WrOK (aT x g) (4 * im.ts.length) := by
    refine hAw.within ?_
    rw [htOff, htsl, r3q_r8_cellsK]
    show 8 * 2 ^ g.lg + r8Of x.o.m ≤ hxOf x
    lia
  rw [← hrsi] at hOw
  rw [← hrdi] at hOldW
  rw [← hr8] at hTW
  simp only [fr, bodyC, OrderCells, areaC]
  rw [← hrsi, ← hrdi, ← hr8]
  have hrdxn : s.regs.rdx.toBitVec.toNat = x.o.m := by rw [hrdx, BitVec.toNat_ofNat]; lia
  have hcsm : x.o.m ≤ im.cs.length := by rw [hcsl]; exact hmle
  have hosm : x.o.m ≤ im.os.length := by rw [hosl]; exact r3q_r8_geK x.o.m
  have htsm : x.o.m ≤ im.ts.length := by rw [htsl]; exact r3q_r8_geK x.o.m
  have hbple : s.regs.rbp.toBitVec.toNat ≤ x.o.m := by
    rw [hbp, List.length_append]
    exact r3q_bound_leK htgb hbxq hqM
  have b4 : (s.regs.rsi.toBitVec + s.regs.rbp.toBitVec * 4#64 - s.regs.rsi.toBitVec).toNat
      = 4 * s.regs.rbp.toBitVec.toNat := r3q_idx4K _ _ (by lia)
  have jcb : BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4 = s.regs.rbx.toBitVec.toNat :=
    r3q_cell4K _ (by lia)
  have jcp : BitVec.toNat (s.regs.rbp.toBitVec * 4#64) / 4 = s.regs.rbp.toBitVec.toNat :=
    r3q_cell4K _ (by lia)
  have hrbx1 : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 :=
    r3q_succK _ (by lia)
  have hrbp1 : (s.regs.rbp.toBitVec + 1#64).toNat = s.regs.rbp.toBitVec.toNat + 1 :=
    r3q_succK _ (by lia)
  have eP : im.ts.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
      = BitVec.ofNat 32 (enc tg[s.regs.rbx.toBitVec.toNat]?) := by
    rw [jcb]; exact hts _ hbxM
  have hvP : im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) (0 : BitVec 32)
      = x.o.cells.getD s.regs.rbx.toBitVec.toNat (0 : BitVec 32) := by
    rw [jcb]; exact r3q_take_getK _ _ _ _ _ hos hbxM
  have E0 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbxq, hqM, hr10, hbp, hr12, hr8⟩, ⟨hrdi, hrsi, hrdx, hcs, hsp,
      h14, h15, hdf, hsr⟩, ⟨hsw, hm6, hn28, htop, hmle, hv10, hv26, hfit, hixl⟩, ⟨htsl, hosl, hvsl, hskl, hcsl, hlg31,
      hts, hAw, hOw⟩, ⟨hoOff, htOff, hrdxn, hcsm, hbple, b4, jcp, hrbx1, hrbp1⟩, ⟨eP, hvP⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
  clear hx34 htgeq hos hbxq hqM hr10 hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hsr hsw hm6 hn28 htop hmle hv10
    hv26 hfit hixl htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff hrdxn hcsm hbple b4 jcp hrbx1 hrbp1 eP hvP
  xrun hk
  all_goals obtain ⟨⟨hx34, htgeq, hos, hbxq, hqM, hr10, hbp, hr12, hr8⟩, ⟨hrdi, hrsi, hrdx, hcs, hsp, h14, h15, hdf,
              hsr⟩, ⟨hsw, hm6, hn28, htop, hmle, hv10, hv26, hfit, hixl⟩, ⟨htsl, hosl, hvsl, hskl, hcsl, hlg31, hts,
              hAw, hOw⟩, ⟨hoOff, htOff, hrdxn, hcsm, hbple, b4, jcp, hrbx1, hrbp1⟩, ⟨eP, hvP⟩⟩ := E0 ()
  ·
    rename_i hne0
    have hne : s.regs.r9.toBitVec ≠ s.regs.rdx.toBitVec := by simpa using hne0
    have hqlt : s.regs.r9.toBitVec.toNat < x.o.m := by
      rcases Nat.lt_or_ge s.regs.r9.toBitVec.toNat x.o.m with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by lia)) hne
    have t4 : (s.regs.r8.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.r8.toBitVec).toNat
        = 4 * s.regs.r9.toBitVec.toNat := r3q_idx4K _ _ (by lia)
    have o4 : (s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64 - s.regs.rdi.toBitVec).toNat
        = 4 * s.regs.r9.toBitVec.toNat := r3q_idx4K _ _ (by lia)
    have jcq : BitVec.toNat (s.regs.r9.toBitVec * 4#64) / 4 = s.regs.r9.toBitVec.toNat :=
      r3q_cell4K _ (by lia)
    have hr9s : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r9.toBitVec.toNat + 1 :=
      r3q_succK _ (by lia)
    have hr10sw : BitVec.setWidth 32 s.regs.r10.toBitVec
        = BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1) := by
      rw [hr10]; exact r3q_sw32K _
    have eQ : im.ts.getD (BitVec.toNat (s.regs.r9.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = BitVec.ofNat 32 (enc tg[s.regs.r9.toBitVec.toNat]?) := by
      rw [jcq]; exact hts _ hqlt
    have hvQ : im.os.getD (BitVec.toNat (s.regs.r9.toBitVec * 4#64) / 4) (0 : BitVec 32)
        = x.o.cells.getD s.regs.r9.toBitVec.toNat (0 : BitVec 32) := by
      rw [jcq]; exact r3q_take_getK _ _ _ _ _ hos hqlt
    have E1 := fun (_ : Unit) => (⟨⟨hx34, htgeq, hos, hbxM, hbxq, hqM, hr10, hbp, hr12⟩, ⟨hr8, hrdi, hrsi, hrdx, hcs,
        hsp, h14, h15, hdf⟩, ⟨hsr, hsw, hm6, hn28, htop, hmle, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl,
        hlg31, hts, hAw⟩, ⟨hOw, hoOff, htOff, hrdxn, hcsm, b4, jcb, jcp, hrbx1⟩, ⟨hrbp1, eP, hvP, hne0, hne, hr9s,
        hr10sw, eQ, hvQ⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _))
    clear hx34 htgeq hos hbxM hbxq hqM hr10 hbp hr12 hr8 hrdi hrsi hrdx hcs hsp h14 h15 hdf hsr hsw hm6 hn28 htop hmle
      hv10 hv26 hfit hixl htsl hosl hvsl hskl hcsl hlg31 hts hAw hOw hoOff htOff hrdxn hcsm b4 jcb jcp hrbx1 hrbp1 eP
      hvP hne0 hne hr9s hr10sw eQ hvQ
    xrun hk
    all_goals obtain ⟨⟨hx34, htgeq, hos, hbxM, hbxq, hqM, hr10, hbp, hr12⟩, ⟨hr8, hrdi, hrsi, hrdx, hcs, hsp, h14,
                h15, hdf⟩, ⟨hsr, hsw, hm6, hn28, htop, hmle, hv10, hv26, hfit⟩, ⟨hixl, htsl, hosl, hvsl, hskl, hcsl,
                hlg31, hts, hAw⟩, ⟨hOw, hoOff, htOff, hrdxn, hcsm, b4, jcb, jcp, hrbx1⟩, ⟨hrbp1, eP, hvP, hne0, hne,
                hr9s, hr10sw, eQ, hvQ⟩⟩ := E1 ()
    ·
      rename_i heq
      have hq : tg[s.regs.r9.toBitVec.toNat]? = some s.regs.rbx.toBitVec.toNat := by
        refine r3q_enc_someK.mp (r3q_ofNat32_injK (by lia) (r3q_enc_ltK htgb (by lia) _)
          (hr10sw.symm.trans (heq.trans eQ))).symm
      have hbplt : s.regs.rbp.toBitVec.toNat < x.o.m := by
        rw [hbp, List.length_append]
        exact r3q_bound_qK htgb hbxq hqlt hq
      xrun hk
      simp only [jcp]
      xcut (.mQ g { im with cs := im.cs.set s.regs.rbp.toBitVec.toNat (im.os.getD (BitVec.toNat (s.regs.r9.toBitVec * 4#64) / 4) 0#32) } tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
          ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
          ⟨hixl, htsl, hosl, hvsl, hskl, ?_⟩⟩, h2t, htg, htgeq, hos, hbxM, ?_, ?_, hr10, ?_, hr12,
          hr8, hrdi, hrsi, hrdx, ?_⟩
        · show (im.cs.set _ _).length = x.o.cells.length
          rw [List.length_set]; exact hcsl
        · rw [hr9s]; lia
        · rw [hr9s]; lia
        · rw [hrbp1, hr9s, r3q_pre_filt_succK hbxq hq, List.length_append, List.length_singleton]
          lia
        · show im.cs.set _ _ = _
          rw [hr9s, r3q_pre_filt_succK hbxq hq]
          exact r3q_cs_appendK _ _ _ _ _ _ hbp (by rw [← hbp]; lia) hcs hvQ
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hr9s]; lia
    ·
      rename_i hne2
      have hnq : ¬ tg[s.regs.r9.toBitVec.toNat]? = some s.regs.rbx.toBitVec.toNat := by
        intro hq
        refine (beq_eq_false_iff_ne.mp hne2) ?_
        refine hr10sw.trans (eQ.trans ?_).symm
        rw [hq]; rfl
      xcut (.mQ g im tg)
      · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
          ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
          ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, hbxM, ?_, ?_, hr10, ?_,
          hr12, hr8, hrdi, hrsi, hrdx, ?_⟩
        · rw [hr9s]; lia
        · rw [hr9s]; lia
        · rw [hr9s, r3q_filtL_nqK hbxq hnq]; exact hbp
        · rw [hr9s, r3q_filtL_nqK hbxq hnq]; exact hcs
      · simp only [fr, bodyC, OrderCells, areaC]
        rw [← hrsi, ← hrdi, ← hr8]
        xnormt
        xsep hm
      · rw [hr9s]; lia
  ·
    rename_i heqq hT0
    have hq9 : s.regs.r9.toBitVec.toNat = x.o.m := by rw [heqq]; exact hrdxn
    rw [hq9] at hbp hcs
    have hpn : tg[s.regs.rbx.toBitVec.toNat]? = none :=
      r3q_enc_noneK.mp (r3q_ofNat32_injK (r3q_enc_ltK htgb (by lia) _) (by lia)
        (eP.symm.trans hT0))
    have hbplt : s.regs.rbp.toBitVec.toNat < x.o.m := by
      rw [hbp, List.length_append]
      exact r3q_bound_selfK htgb hbxM hpn
    xrun hk
    simp only [jcp]
    xcut (.mP g { im with cs := im.cs.set s.regs.rbp.toBitVec.toNat (im.os.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32) } tg)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
        ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
        ⟨hixl, htsl, hosl, hvsl, hskl, ?_⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi,
        hrdx, ?_⟩
      · show (im.cs.set _ _).length = x.o.cells.length
        rw [List.length_set]; exact hcsl
      · rw [hrbx1]; lia
      · rw [hrbp1, hrbx1, r3q_preL_succ_noneK hpn, List.length_append, List.length_singleton]
        lia
      · rw [hrbx1]; exact hr12
      · show im.cs.set _ _ = _
        rw [hrbx1, r3q_preL_succ_noneK hpn]
        exact r3q_cs_appendK _ _ _ _ _ _ hbp (by rw [← hbp]; lia) hcs hvP
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi, ← hr8]
      xnormt
      xsep hm
    · rw [hrbx1]; lia
  ·
    rename_i heqq hTn
    have hq9 : s.regs.r9.toBitVec.toNat = x.o.m := by rw [heqq]; exact hrdxn
    rw [hq9] at hbp hcs
    have hpn : ¬ tg[s.regs.rbx.toBitVec.toNat]? = none := by
      intro hp
      refine (beq_eq_false_iff_ne.mp hTn) ?_
      refine eP.trans ?_
      rw [hp]; rfl
    xcut (.mP g im tg)
    · refine ⟨⟨⟨hsp, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hneeds, hmle, hcb⟩,
        ⟨hsa, hda, hoa, hha⟩, hm6, hmn, hn28, htop⟩, hfix, ⟨hgl, hv10, hv26, hfit⟩,
        ⟨hixl, htsl, hosl, hvsl, hskl, hcsl⟩⟩, h2t, htg, htgeq, hos, ?_, ?_, ?_, hr8, hrdi, hrsi,
        hrdx, ?_⟩
      · rw [hrbx1]; lia
      · rw [hrbx1, r3q_preL_succ_someK hpn]; exact hbp
      · rw [hrbx1]; exact hr12
      · rw [hrbx1, r3q_preL_succ_someK hpn]; exact hcs
    · simp only [fr, bodyC, OrderCells, areaC]
      rw [← hrsi, ← hrdi, ← hr8]
      xnormt
      xsep hm
    · rw [hrbx1]; lia

end ConLecheX86.F2.Prove.F10.HoistC16
