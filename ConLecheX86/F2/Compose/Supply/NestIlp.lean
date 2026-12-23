import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockLoops2
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.Compose.Bridge.B14
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.NestIlp

/-! ## The counted list of BLOCK as read-only u32 cells -/

/-- A read-only word run splits at a word index. -/
theorem runRO_split (a : BitVec 64) (L : List (BitVec 64)) (n : Nat) (h : n ≤ L.length) :
    (a ↦₆₄ᵣ* L) = ((a ↦₆₄ᵣ* L.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄ᵣ* L.drop n)) := by
  conv => lhs; rw [← List.take_append_drop n L]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, List.length_take, Nat.min_eq_left h]

/-- A word of a carved run is the word of the whole run at the shifted index. -/
theorem getD_carve (bw : List (BitVec 64)) (l n i : Nat) (hi : i < n) :
    ((bw.drop l).take n).getD i 0#64 = bw.getD (l + i) 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [show ((bw.drop l).take n)[i]? = bw[l + i]? by
    first
      | simp [List.getElem?_take, List.getElem?_drop, hi]
      | simp [List.getElem?_take_of_lt hi, List.getElem?_drop]
      | simp [List.getElem?_take hi, List.getElem?_drop]]

theorem u32At_nat (lw : List (BitVec 64)) (i : Nat) :
    (ConLecheX86.Prove.F11.u32At lw i).toNat
      = (lw.getD (i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 := by
  unfold ConLecheX86.Prove.F11.u32At
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp only [h0, ite_true, ConLecheX86.Prove.F11.lo32, BitVec.toNat_setWidth, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one]
  · simp only [h1, show (1 : Nat) ≠ 0 by decide, ite_false, ConLecheX86.Prove.F11.hi32,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_one]

/-- The list named by `Blk.LpsL` is a counted u32 list in the words carved out of BLOCK at its offset, as soon as
the list lies inside the words handed over. -/
theorem lpsAt_carve {bw : List (BitVec 64)} {top l : Nat} {ks : List Handle}
    (hat : ConLecheX86.Prove.F1.Decl.LpsAt bw top l ks) (ht : top ≤ bw.length) :
    ConLecheX86.Prove.F11.LpsAt ks ((bw.drop l).take ((ks.length + 2) / 2)) := by
  obtain ⟨hle, h0, hj⟩ := hat
  have hlw : l + (ks.length + 2) / 2 ≤ bw.length := by
    have : l + (ks.length + 2) / 2 ≤ top := hle
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [u32At_nat, getD_carve _ _ _ _ (by omega)]
    exact h0
  · intro j hjj
    rw [u32At_nat, getD_carve _ _ _ _ (by omega)]
    exact hj j hjj

/-! ## The frame: everything of BLOCK that is not the list -/

/-- The BLOCK words apart from the list's own: those before it, the leftover high half of its last word, and those after it. -/
def blkRest (bb L : BitVec 64) (bw : List (BitVec 64)) (ks : List Handle) (l : Nat) : SepProp :=
  (bb ↦₆₄ᵣ* bw.take l) ∗
    (ConLecheX86.Compose.Bridge.B14.lpsRest L ks ((bw.drop l).take ((ks.length + 2) / 2)) ∗
      ((L + BitVec.ofNat 64 (8 * ((ks.length + 2) / 2))) ↦₆₄ᵣ*
        (bw.drop l).drop ((ks.length + 2) / 2)))

section Carve

variable [XHost] {bb L : BitVec 64} {bw : List (BitVec 64)} {ks : List Handle} {l : Nat}

/-- The BLOCK run as the words before the list, the list's own words, and the words after. -/
theorem blk_split (hLa : L = bb + BitVec.ofNat 64 (8 * l)) (hl : l ≤ bw.length)
    (hdl : (ks.length + 2) / 2 ≤ (bw.drop l).length) :
    (bb ↦₆₄ᵣ* bw)
      = ((bb ↦₆₄ᵣ* bw.take l) ∗
          ((L ↦₆₄ᵣ* (bw.drop l).take ((ks.length + 2) / 2)) ∗
            ((L + BitVec.ofNat 64 (8 * ((ks.length + 2) / 2))) ↦₆₄ᵣ*
              (bw.drop l).drop ((ks.length + 2) / 2)))) := by
  rw [runRO_split bb bw l hl, hLa,
    runRO_split (bb + BitVec.ofNat 64 (8 * l)) (bw.drop l) ((ks.length + 2) / 2) hdl]

/-- The list's read-only cells come out of the BLOCK run, the rest staying in the frame. -/
theorem blk_take (hLa : L = bb + BitVec.ofNat 64 (8 * l)) (hl : l ≤ bw.length)
    (hdl : (ks.length + 2) / 2 ≤ (bw.drop l).length)
    (hcarve : ConLecheX86.Prove.F11.LpsAt ks ((bw.drop l).take ((ks.length + 2) / 2)))
    (hrd : RdOK L (4 * (ks.length + 1))) :
    (bb ↦₆₄ᵣ* bw) ⊢ ConLecheX86.Prove.F11.LpsRO L ks ∗ blkRest bb L bw ks l := by
  rw [blk_split (ks := ks) hLa hl hdl]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left
    (ConLecheX86.Compose.Bridge.B14.lps_split hcarve hrd))) ?_
  unfold blkRest
  xent

theorem blk_give (hLa : L = bb + BitVec.ofNat 64 (8 * l)) (hl : l ≤ bw.length)
    (hdl : (ks.length + 2) / 2 ≤ (bw.drop l).length)
    (hcarve : ConLecheX86.Prove.F11.LpsAt ks ((bw.drop l).take ((ks.length + 2) / 2))) :
    ConLecheX86.Prove.F11.LpsRO L ks ∗ blkRest bb L bw ks l ⊢ (bb ↦₆₄ᵣ* bw) := by
  rw [blk_split (ks := ks) hLa hl hdl]
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left
    (ConLecheX86.Compose.Bridge.B14.lps_join hcarve)))
  unfold blkRest
  xent

end Carve

theorem instLPFastF2_ok (T : ConLecheX86.F2.Prove.F11.TierI) {σ σ' : RState} {ks : List Handle} {us e : Handle}
    {vs : List Handle} {v : Handle} (hv : σ.store.viewLs? us = some vs)
    (h : (@runStoreW RState T.I _ (instLPWTF2 (fun _ _ => true) · ks vs e)) σ = .ok (v, σ')) :
    (@instLPFastF2 RState T.I coreWalkFuel ks us e) σ = .ok (v, σ') := by
  have hl : (@IndCtx.store RState T.I σ).viewLs? us = some vs := by
    rw [T.store_eq]; exact hv
  rw [@ConLecheX86.F2.Prove.F11.Leaf.FamKeyModel.instLP_eq RState T.I σ us vs hl ks e]
  exact h

/-! ## The bridge -/

variable [XHost]

theorem instLPK_of_instLPXK {T : ConLecheX86.F2.Prove.F11.TierI} {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}
    {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets d entry) :
    (ConLecheX86.Prove.F11.Nest.restrictC (ConLecheX86.F2.Prove.F11.NestN.instLPK T nd)
      (fun a => a.a.b.top ≤ a.a.b.bw.length ∧
        a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64)).Meets d entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, hregs, hrep, hφ1, hφ2, hslack, hneed⟩, htop, hnw⟩ := hargs
  obtain ⟨hrdi, hlps, hrsi, ⟨usL, hvl, hrdx⟩, hrcx, hlive, hdec⟩ := hregs
  obtain ⟨hka, hbacc, harea⟩ := hacc
  obtain ⟨l, hLa, hat⟩ := hlps
  have hle : l + (y.a.ks.length + 2) / 2 ≤ y.a.b.top := hat.1
  have hlw : l + (y.a.ks.length + 2) / 2 ≤ y.a.b.bw.length := by omega
  have hl : l ≤ y.a.b.bw.length := by omega
  have hcarve : ConLecheX86.Prove.F11.LpsAt y.a.ks
      ((y.a.b.bw.drop l).take ((y.a.ks.length + 2) / 2)) := lpsAt_carve hat htop
  have hdl : (y.a.ks.length + 2) / 2 ≤ (y.a.b.bw.drop l).length := by
    rw [List.length_drop]; omega
  have hrd : RdOK y.a.L (4 * (y.a.ks.length + 1)) := by
    have h1 := hbacc.1.sub (8 * l) (4 * (y.a.ks.length + 1)) (by omega)
    rw [← hLa] at h1
    exact h1
  refine ⟨{ y with a := ⟨y.a.ks, y.a.us, usL, y.a.e, .ro y.a.L⟩ },
    blkRest y.a.b.bb y.a.L y.a.b.bw y.a.ks l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
        (y.a.b.bb ↦₆₄ᵣ* y.a.b.bw) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗
          ConLecheX86.Prove.F11.LpsRO y.a.L y.a.ks ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        blkRest y.a.b.bb y.a.L y.a.b.bw y.a.ks l
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (blk_take hLa hl hdl hcarve hrd)))) ?_
    xent
  ·
    refine ⟨⟨h14, h15, ⟨?_, ?_, hvl, ?_, hrcx, hlive⟩, hrep, hφ1, hφ2, hslack, hneed⟩, ?_⟩
    · show t.noMem.regs.rdi.toBitVec = (ConLecheX86.Prove.F11.Leaf.KsLoc.ro y.a.L).addr + 4#64
      exact hrdi
    ·
      rw [← ConLecheX86.F2.Prove.F11.Blk.RbLoops.add_ofNat]
      exact hrsi
    · exact hrdx
    ·
      show y.a.L.toNat + 4 * (y.a.ks.length + 1) ≤ 2 ^ 64
      have h8l : 8 * l < 2 ^ 64 := by omega
      have hsum : y.a.b.bb.toNat + 8 * l < 2 ^ 64 := by omega
      rw [hLa, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8l, Nat.mod_eq_of_lt hsum]
      omega
  ·
    exact ⟨hka, trivial, harea⟩
  ·
    intro s
    simp only [ConLecheX86.Prove.F11.Nest.restrictC, ConLecheX86.F2.Prove.F11.NestN.instLPK,
      ConLecheX86.F2.Prove.F11.Leaf.instLPXK, ConLecheX86.Prove.F11.Leaf.xa, ConLecheX86.F2.Prove.F7.rmC,
      sepExists_sepConj]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    rw [sepConj_assoc]
    refine pure_elim fun hp => entails_trans ?_ (pure_intro
      ⟨instLPFastF2_ok T hvl hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        hp.2.2.2.2.1, hp.2.2.2.2.2⟩)
    show (ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B x' ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ' y.e ∗
        ConLecheX86.Prove.F11.LpsRO y.a.L y.a.ks ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        blkRest y.a.b.bb y.a.L y.a.b.bw y.a.ks l ⊢ _
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (blk_give hLa hl hdl hcarve))))
    xent
  ·
    intro _ _; trivial
  ·
    intro _ _ hend; exact hend

theorem instLPK_of_instLPXK_acc {T : ConLecheX86.F2.Prove.F11.TierI}
    {L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd d : Nat} {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nd).Meets d entry) :
    (ConLecheX86.F2.Prove.F11.NestN.instLPK T nd).Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  exact instLPK_of_instLPXK h x R ra t hcall ⟨hargs, hacc.2.1.2⟩ hacc hstk

end ConLecheX86.F2.Compose.Supply.NestIlp
