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

omit [XHost] in
private theorem r2d_getD_set_neK (l : List (BitVec 64)) {i j : Nat} (v : BitVec 64) {d : BitVec 64} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
private theorem r2d_getD_set_eqK (l : List (BitVec 64)) {i : Nat} (v : BitVec 64) {d : BitVec 64}
    (h : i < l.length) : (l.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

private theorem r2d_R0_leK (x : HArgs hoistV) (g : Geo) : R0Of x g ≤ 2 ^ 32 := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  unfold R0Of r10Of; omega

omit [XHost] in
private theorem r2d_offK (a : BitVec 64) (n : Nat) (h : n < 2 ^ 64) : (a + BitVec.ofNat 64 n - a).toNat = n := by
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
private theorem r2d_addr_subK (a : BitVec 64) (o n : Nat) (h : o + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 o + BitVec.ofNat 64 n - a).toNat = o + n := by
  rw [BitVec.add_assoc, bv_add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Frame words that agree but at ROOM (17) and DCNT (21). -/
private def r2d_AgK (fw fw' : List (BitVec 64)) : Prop :=
  fw'.length = fw.length ∧ ∀ j, j ≠ 17 → j ≠ 21 → fw'.getD j 0 = fw.getD j 0

private theorem r2d_fixCK {x : HArgs hoistV} {g : Geo} {fw fw' : List (BitVec 64)} (h : FixC x g fw)
    (ha : r2d_AgK fw fw') : FixC x g fw' := by
  obtain ⟨hl, hj⟩ := ha
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨l1, l2, l3⟩, f5, f10, f11, f12, f13, f14, f15, f16, f78⟩ := h
  refine ⟨⟨by rw [hl, h0], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hj _ (by omega) (by omega)]; assumption)

private theorem r2d_h2tK {x : HArgs hoistV} {g : Geo} {im : FImg} {fw' : List (BitVec 64)} (h : H2T x g im)
    (ha : r2d_AgK im.fw fw') : H2T x g { im with fw := fw' } := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨⟨cnt, hc, hcl, hix, hnz⟩, hfp, ⟨hol, ho18, hos⟩⟩ := h
  refine ⟨⟨cnt, ?_, hcl, hix, hnz⟩, ?_, ⟨hol, ?_, ?_⟩⟩
  · show fw'.getD 8 0 = _
    rw [hj _ (by omega) (by omega)]; exact hc
  · intro j hj15
    show fw'.getD (33 + j) 0 = _
    rw [hj _ (by omega) (by omega)]; exact hfp j hj15
  · show fw'.getD 18 0 = _
    rw [hj _ (by omega) (by omega)]; exact ho18
  · intro j hjl
    obtain ⟨a, b⟩ := hos j hjl
    have : j < 15 := by omega
    exact ⟨by rw [hj _ (by omega) (by omega)]; exact a, by rw [hj _ (by omega) (by omega)]; exact b⟩

private theorem r2d_opAtK {x : HArgs hoistV} {im : FImg} {og : OpG} {fw' : List (BitVec 64)} (h : OpAt x im og)
    (ha : r2d_AgK im.fw fw') : OpAt x { im with fw := fw' } og := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, ?_, h4⟩
  · show fw'.getD 30 0 = _
    rw [hj _ (by omega) (by omega)]; exact h2
  · show fw'.getD 31 0 = _
    rw [hj _ (by omega) (by omega)]; exact h3

private theorem r2d_tgAtK {x : HArgs hoistV} {im : FImg} {tg : Std.HashMap Nat Nat} {ob : Nat}
    {fw' : List (BitVec 64)} (h : TgAt x im tg ob) (ha : r2d_AgK im.fw fw') : TgAt x { im with fw := fw' } tg ob := by
  obtain ⟨-, hj⟩ := ha
  obtain ⟨h1, h2, ⟨has, hh, hb⟩, h4⟩ := h
  refine ⟨h1, h2, ⟨has, ?_, hb⟩, ?_⟩
  · show fw'.getD 20 0 = _
    rw [hj _ (by omega) (by omega)]; exact hh
  · show fw'.getD 19 0 = _
    rw [hj _ (by omega) (by omega)]; exact h4

/-- A target of op `o' ≤ o` is at most op `o`'s position (the op positions increase). -/
private theorem r2d_opI_monoK {x : HArgs hoistV} {o o' : Nat} (ho : o < (opsL x).length) (h : o' ≤ o) :
    opI x o' ≤ opI x o := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · have hs := opsF_sorted x.st (xsOf x) x.o.m
    have := List.pairwise_iff_getElem.1 hs o' o (Nat.lt_trans h ho) ho h
    simp only [opI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho,
      List.getElem?_eq_getElem (show o' < (opsL x).length by omega), Option.getD_some]
    exact Nat.le_of_lt this
  · subst h; exact Nat.le_refl _

set_option maxHeartbeats 4000000 in
theorem r_dfsK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (og : OpG) (ds : List Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.dfs g im og ds) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t, hop, hgi, htg, hvis, hcs, hrbx, hstk, h21, h22, h17, hr12, hds,
    hgoal⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := id hcom
  have hfl79 : im.fw.length = 79 := hfix.1.1
  have hR0 := r2d_R0_leK x g
  have hsklen : im.sk.length = R0Of x g := hstk.len
  have hroom := hstk.room
  have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hHw : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1; rw [hzero, List.length_replicate] at this; exact this
  have hsum := hgeo.2.2.2
  simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
  rcases List.eq_nil_or_concat ds with hnil | ⟨ds0, kk, hcat⟩
  ·
    subst hnil
    have e21 : im.fw.getD 21 0#64 = 0#64 := by
      have h21' : im.fw.getD 21 0#64 = _ := h21
      rw [h21']; rfl
    xrun hk
    xcut (.h2G g im og)
    · refine ⟨⟨hcom, hfix, hgeo, hlen⟩, hh2t, hop, htg, hvis, ⟨?_, e21, h22⟩, hcs, ?_, hrbx, ?_⟩
      · rw [h17]; rfl
      · rw [hr12]; simp
      · exact hgoal og.tg (DfsR.nil _)
    · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
      xsep hm
    · show _ < _
      unfold dfsB
      omega
  · rw [List.concat_eq_append] at hcat
    subst hcat
    simp only [List.length_append, List.length_singleton] at h21 h17 hr12 hroom
    have n21 : im.fw.getD 21 0#64 ≠ 0#64 := by
      have h21' : im.fw.getD 21 0#64 = _ := h21
      rw [h21']; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
    have e12 : s.regs.r12.toBitVec - 4#64 = aS x g + BitVec.ofNat 64 (4 * ds0.length) := by
      rw [hr12]
      apply BitVec.eq_of_toNat_eq
      have : sOff x.o.m g + 4 * (ds0.length + 1) < 2 ^ 64 := by
        simp only [sOff, R0Of, r10Of] at hsum hroom ⊢; omega
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have a12 : (s.regs.r12.toBitVec - 4#64 - aS x g).toNat = 4 * ds0.length := by
      rw [e12]; exact r2d_offK _ _ (by omega)
    have hR12 : WrOK (s.regs.r12.toBitVec - 4#64) 4 := by
      refine hHw.within ?_
      rw [e12]
      have e : (aS x g + BitVec.ofNat 64 (4 * ds0.length) - (hiOf x).hb).toNat =
          sOff x.o.m g + 4 * ds0.length :=
        r2d_addr_subK _ _ _ (by simp only [sOff, R0Of, r10Of] at hsum hroom ⊢; omega)
      rw [e]
      simp only [sOff, R0Of, r10Of] at hsum hroom ⊢
      omega
    have hkk := hds kk (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨hstk0, hskk0⟩ := stk_popD hstk
    have hskk : im.sk.getD ds0.length 0#32 = _ := hskk0
    have hJ : (s.regs.r12.toBitVec - 4#64 - aS x g).toNat / 4 = ds0.length := by rw [a12]; omega
    have hkk32 : kk < 2 ^ 32 := by omega
    have hT14 : ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 14 0#64 = aT x g := by
      rw [r2d_getD_set_neK _ _ (by omega), r2d_getD_set_neK _ _ (by omega)]; exact hfix.2.2.2.2.2.2.2.1
    have hw64 : BitVec.setWidth 64 (BitVec.ofNat 32 kk) = BitVec.ofNat 64 kk := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hTl : x.o.m ≤ im.ts.length := by rw [hlen.2.1]; unfold r8Of; omega
    have hRT : WrOK (aT x g + BitVec.ofNat 64 kk * 4#64) 4 := by
      refine hHw.within ?_
      have e : aT x g + BitVec.ofNat 64 kk * 4#64 = (hiOf x).hb + BitVec.ofNat 64 (tOff g) +
          BitVec.ofNat 64 (4 * kk) := by
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      rw [e, r2d_addr_subK _ _ _ (by simp only [tOff] at hsum ⊢; unfold r8Of at hsum; omega)]
      simp only [tOff] at hsum ⊢
      unfold r8Of at hsum
      omega
    xrun hk
    rw [hT14, hJ, hskk, hw64]
    have hkM : kk < x.o.m := hkk.2
    have hTv : im.ts.getD (BitVec.toNat (BitVec.ofNat 64 kk * 4#64) / 4) 0#32 =
        BitVec.ofNat 32 (enc og.tg[kk]?) := by
      have e : BitVec.toNat (BitVec.ofNat 64 kk * 4#64) / 4 = kk := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      rw [e]; exact htg.1 kk hkM
    have hag : r2d_AgK im.fw ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)) := by
      refine ⟨by simp only [List.length_set], fun j h1 h2 => ?_⟩
      rw [r2d_getD_set_neK _ _ (Ne.symm h1), r2d_getD_set_neK _ _ (Ne.symm h2)]
    have hfw21 : ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 21 0 =
        BitVec.ofNat 64 ds0.length := by
      have h21' : im.fw.getD 21 0#64 = _ := h21
      rw [r2d_getD_set_neK _ _ (by omega), r2d_getD_set_eqK _ _ (by omega), h21']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hfw17 : ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 17 0 =
        BitVec.ofNat 64 (R0Of x g - ds0.length) := by
      have h17' : im.fw.getD 17 0#64 = _ := h17
      rw [r2d_getD_set_eqK _ _ (by rw [List.length_set]; omega), r2d_getD_set_neK _ _ (by omega), h17']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hfw22 : ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)).getD 22 0 = 0 := by
      rw [hag.2 22 (by omega) (by omega)]; exact h22
    have hds0 : ∀ m ∈ ds0, opI x og.o < m ∧ m < x.o.m := fun m hm => hds m (List.mem_append_left _ hm)
    have harr : (ds0 ++ [kk]).toArray = ds0.toArray.push kk := by simp
    rcases htk : og.tg[kk]? with _ | tk
    ·
      have hT0 : im.ts.getD (BitVec.toNat (BitVec.ofNat 64 kk * 4#64) / 4) 0#32 = 0#32 := by
        rw [hTv, htk]; rfl
      xrun hk
      xcut (.dset g { im with fw := ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
        ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)) } og ds0 kk)
      · exact ⟨⟨hcom, r2d_fixCK hfix hag, hgeo, hlen⟩, r2d_h2tK hh2t hag, r2d_opAtK hop hag, hgi, r2d_tgAtK htg hag,
          hvis, hcs, hrbx, hstk0, hfw21, hfw22, hfw17, e12, hds0, hgoal, hkk.1, hkM, htk, rfl, rfl⟩
      · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
        xsep hm
      · show _ < _
        simp only [List.length_append, List.length_singleton]
        omega
    ·
      obtain ⟨htk1, -, o', ho', ho'l, hopo⟩ := htg.2.1 kk tk htk
      have htki : tk ≤ opI x og.o := by
        rw [← hopo]; exact r2d_opI_monoK hop.1 (by omega)
      have hi28 : opI x og.o < x.o.m := by omega
      have hsub : BitVec.setWidth 64 (BitVec.ofNat 32 (enc (some tk)) - 1#32) = BitVec.ofNat 64 tk := by
        apply BitVec.eq_of_toNat_eq
        simp only [enc, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hnz : BitVec.ofNat 32 (enc (some tk)) ≠ 0#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [enc, BitVec.toNat_ofNat] at this
        omega
      have hTn : im.ts.getD (BitVec.toNat (BitVec.ofNat 64 kk * 4#64) / 4) 0#32 ≠ 0#32 := by
        rw [hTv, htk]; exact hnz
      xrun hk
      · xcut (.dfs g { im with fw := ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).set 17
          ((im.fw.set 21 (im.fw.getD 21 0#64 - 1#64)).getD 17 0#64 + 1#64)) } og ds0)
        · refine ⟨⟨hcom, r2d_fixCK hfix hag, hgeo, hlen⟩, r2d_h2tK hh2t hag, r2d_opAtK hop hag, hgi, r2d_tgAtK htg hag,
            hvis, hcs, hrbx, hstk0, hfw21, hfw22, hfw17, e12, hds0, ?_⟩
          intro r hr
          refine hgoal r ?_
          rw [harr]
          refine DfsR.skip _ _ r tk (by simp) ?_ htki ?_
          · rw [Array.back!_push]; exact htk
          · rw [Array.pop_push]; exact hr
        · simp only [fr, bodyC, areaC, StoreCells2, DeclCells, OrderCells]
          xsep hm
        · show _ < _
          simp only [List.length_append, List.length_singleton]
          omega
      · exfalso
        rename_i hc
        rw [hTv, htk, hsub, hrbx] at hc
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc
        omega

end ConLecheX86.F2.Prove.F10.HoistC16
