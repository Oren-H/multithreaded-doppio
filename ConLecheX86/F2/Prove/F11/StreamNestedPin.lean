import ConLecheX86.F2.Prove.F11.StreamNestedLem
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamNested
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code code_eq_text)

set_option linter.unusedSectionVars false

/-- The spine stays in every extension of the store. -/
theorem pin_spine_ext {st st' : Store} (hx : st.Ext st') {c : Handle} {as : List Handle}
    (h : SpineAt st c as) : SpineAt st' c as := by
  induction h with
  | nil c => exact .nil c
  | snoc hv _ ih => exact .snoc (hx.viewE? hv) ih

/-- A word list around its u32 cell `u`: the other half of the word, the words before and after. -/
def pinOth (a : BitVec 64) (ws : List (BitVec 64)) (u : Nat) : SepProp :=
  (if u % 2 = 0 then ((a + BitVec.ofNat 64 (4 * u) + 4#64) ↦₃₂ hi32 ws (u / 2))
   else ((a + BitVec.ofNat 64 (8 * (u / 2))) ↦₃₂ lo32 ws (u / 2))) ∗
  ((a ↦₆₄* ws.take (u / 2)) ∗ ((a + BitVec.ofNat 64 (8 * (u / 2)) + 8#64) ↦₆₄* ws.drop (u / 2 + 1)))

private theorem pin_lo (v : BitVec 64) : v.extractLsb' 0 32 = BitVec.setWidth 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]

private theorem pin_hi (v : BitVec 64) : v.extractLsb' 32 32 = BitVec.setWidth 32 (v >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

/-- **A word list is its u32 cell `u` and the rest.** -/
theorem pin_fire_split (a : BitVec 64) (ws : List (BitVec 64)) (u : Nat) (hu : u / 2 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 (4 * u)) ↦₃₂ u32At ws u) ∗ pinOth a ws u := by
  rw [WordList.words_cell a ws (u / 2) hu, pointsTo64_halves, pin_lo, pin_hi]
  unfold pinOth u32At
  by_cases hp : u % 2 = 0
  · have e : BitVec.ofNat 64 (4 * u) = BitVec.ofNat 64 (8 * (u / 2)) := by congr 1; omega
    simp only [hp, ite_true, e, lo32, hi32, sepConj_assoc]
  · have e : BitVec.ofNat 64 (4 * u) = BitVec.ofNat 64 (8 * (u / 2)) + 4#64 := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1; omega
    simp only [hp, ite_false, e, lo32, hi32, ← BitVec.add_assoc]
    ac_rfl

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

set_option maxHeartbeats 8000000 in
theorem r_pin {k : Nat} (hk : XInfixAt code k) (nd nm : Nat)
    (hLL : (liftLooseK T nm).Meets 0 (Kraken.Labels.label! "lift_loose")) (hnm : nm + 8 ≤ 1048576)
    (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.pin g) := by
  xenter hk
  obtain ⟨hB, hsp, hroomB, hrbx, hr12, hr13, hrbp, hi, hpsl, hmap, hK1, hspine, hlive3, hext3, hps32, hdom32⟩ :=
    hpre
  obtain ⟨hdf, hkept, h14s, h15s, hEF, hrep, hgeo, hka, hext, hφ, hext_pk, hrt1, hrt2, hroomOK, hfire⟩ := id hB
  obtain ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩ := hfire
  have hfw' : g.fw.length = (qF g.lvls + 1 + g.pins.length + 1) / 2 := hfw
  have hfpins' : ∀ j (hj : j < g.pins.length), (u32At g.fw (qF g.lvls + 1 + j)).toNat = g.pins[j] := hfpins
  have hq2 : qF g.lvls % 2 = 0 := by unfold qF; omega
  have hbsz : 32 + 4 * (g.pins.length + nB a.a) ≤ bsz T g a.a ∧ bsz T g a.a % 16 = 0 := by
    unfold bsz; omega
  have hroomB' : a.lim.toNat + 40 + bsz T g a.a ≤ t.regs.rsp.toBitVec.toNat := hroomB
  have hlim := hEF.hlim
  have hal := hEF.hal
  have hbpN : (bp T g a t).toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
    unfold bp; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt; omega
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by rw [hsp, hbpN]
  have hfire1 : g.fire.toNat + 8 * g.fw.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrt2 g.rt.isLt
  have hu : (qF g.lvls + 1 + g.i) / 2 < g.fw.length := by omega
  have hr12' : g.fire + BitVec.ofNat 64 (4 * (qF g.lvls + 1 + g.i)) = s.regs.r12.toBitVec := hr12.symm
  have hrdP : RdOK s.regs.r12.toBitVec 4 := by
    have hw := hEF.hracc.2.2.2
    rw [← hr12']
    refine RdOK.of_wr (hw.within ?_)
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := hroomOK.le2; have := g.fire.isLt; have := a.rt.isLt
    omega
  unfold cStackSlack at hlim
  have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hEF.harea.below (n := 40 + bsz T g a.a + 8) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (40 + bsz T g a.a + 8) = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [bp, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hK4 : 32 + 4 * g.i + 4 ≤ bsz T g a.a := by omega
  have hpin : (BitVec.setWidth 64 (u32At g.fw (qF g.lvls + 1 + g.i))).toNat = g.pins[g.i] :=
    zx64 (hfpins' g.i hi)
  have hlv : LiveE g.σ.store g.pins[g.i] := (hlive3 _ (List.getElem_mem hi)).ext hext3
  delta MB FrM BufM
  rw [pin_fire_split g.fire g.fw _ hu, hr12', hpsl, ← hr13,
    show bsz T g a.a - (32 + 4 * g.i) = 4 + (bsz T g a.a - (32 + 4 * g.i) - 4) by omega,
    memRegion_split _ 4 _ (by omega), ← hsp]
  xrun hk
  xcallK hLL with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨nB a.a, g.pins[g.i]⟩⟩ : KArgs T.V NE)
    (frame := F)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt liftLooseK
    dsimp only
    xent
  case h14 => rw [h14s]; exact hEF.h14
  case h15 => rw [h15s]; exact hEF.h15
  case hregs => exact ⟨hpin, hrbx, rfl, hlv⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hEF.hφt
  case htop => exact Nat.le_trans hφ hEF.hφt
  case hlo => exact hEF.hlim
  case hneed => show a.lo.toNat + nm + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea1
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_drop hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14s
    · rw [F7.callEntry_r15]; exact h15s
  case hret =>
    intro s' v σ' x' φ' hM hres hrep' hgeo' hext' hφ' hext'_pk
    delta ConLecheX86.F2.Prove.F7.KAt liftLooseK
    dsimp only
    dsimp only at hM hres hrep' hgeo' hext' hφ' hext'_pk
    obtain ⟨hax, hlvv⟩ := hres
    have hv : v < 2 ^ 32 := hlvv.lt32 hrep'.1.wf
    have hw13 : WrOK s.regs.r13.toBitVec 4 := by
      obtain ⟨-, hsw0⟩ := hEF.harea.guard (slack := 40 + bsz T g a.a) (by omega)
      refine WrOK.within hsw0 ?_
      rw [hr13]
      show ((bp T g a t + BitVec.ofNat 64 (32 + 4 * g.i)) - bp T g a t).toNat + 4 ≤ _
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have hrw16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 ∧ WrOK (s.regs.rsp.toBitVec + 16#64) 8 := by
      obtain ⟨hsr0, hsw0⟩ := hEF.harea.guard (slack := 40 + bsz T g a.a) (by omega)
      have e : ((s.regs.rsp.toBitVec + 16#64) - bp T g a t).toNat + 8 ≤ 40 + bsz T g a.a + 8 := by
        rw [hsp, X86WP.bv_add_sub_cancel_left]; simp only [BitVec.toNat_ofNat]; omega
      exact ⟨RdOK.within hsr0 e, WrOK.within hsw0 e⟩
    have hax' : s'.regs.rax.toBitVec.toNat = v := hax
    have hval : BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hax', BitVec.toNat_ofNat]
    have hA1 : s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 (4 * g.i) = s.regs.r13.toBitVec := by
      rw [hr13, hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA2 : s.regs.rsp.toBitVec + BitVec.ofNat 64 (32 + 4 * (g.i + 1)) = s.regs.r13.toBitVec + 4#64 := by
      rw [hr13, hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsz : bsz T g a.a - (32 + 4 * (g.i + 1)) = bsz T g a.a - (32 + 4 * g.i) - 4 := by omega
    have hleft : BitVec.ofNat 64 (g.pins.length - g.i) - 1#64 = BitVec.ofNat 64 (g.pins.length - (g.i + 1)) := by
      apply BitVec.eq_of_toNat_eq
      have : g.pins.length < 2 ^ 32 := by have := (u32At g.fw (qF g.lvls)).isLt; omega
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hr12n : s.regs.r12.toBitVec + 4#64 = g.fire + BitVec.ofNat 64 (4 * (qF g.lvls + 1 + (g.i + 1))) := by
      rw [← hr12', BitVec.add_assoc]; congr 1
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1 <;> omega
    have hM1 : (@List.mapM (AM RState) _ _ _ (@liftF RState T.I (nB a.a)) (g.pins.take (g.i + 1))) g.σ3 =
        .ok (g.ps ++ [v], σ') :=
      @mapM_take_succ RState T.I _ _ (@liftF RState T.I (nB a.a)) g.pins g.i hi _ _ _ _ _ hmap hM
    have hgeo2 : IGeom T a.x x' := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo')
    have hka2 : KAcc T.V a.S a.B x' := hka.of_geom hgeo'
    have hext2 : a.σ.store.Ext σ'.store := hext.trans hext'
    have hext2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)
    have hv2 : ∀ w ∈ g.ps ++ [v], w < 2 ^ 32 := by
      intro w hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · exact hps32 w hw
      · rw [List.mem_singleton] at hw; rw [hw]; exact hv
    have hfa : FireAt (.nested g.lvls g.pins) g.fw := ⟨hf0, hfl, hflv, hfq, hfpins, hfw⟩
    obtain ⟨hr16, hw16⟩ := hrw16
    xrun hk
    ·
      have hnz : (BitVec.ofNat 64 (g.pins.length - g.i) - 1#64 == 0#64) = false := by assumption
      rw [hleft] at hnz
      have hnz' : g.pins.length - (g.i + 1) ≠ 0 := by
        intro h; apply beq_eq_false_iff_ne.1 hnz; rw [h]
      xcut (.pin {g with i := g.i + 1, ps := g.ps ++ [v], σ := σ', x := x', φ := φ'})
      · refine ⟨⟨rfl, hkept, h14s, h15s, hEF, hrep', hgeo2, hka2, hext2, Nat.le_trans hφ' hφ, hext2_pk, hrt1, hrt2, hroomOK,
          hfa⟩, hsp, hroomB, hrbx, hr12n, ?_, hrbp, by dsimp only; omega, ?_, hM1, hK1, hspine, hlive3,
          hext3.trans hext', hv2, hdom32⟩
        · show s.regs.r13.toBitVec + 4#64 = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.i + 1))
          rw [← hsp, ← hA2]
        · show (g.ps ++ [v]).length = g.i + 1
          rw [List.length_append, hpsl]; rfl
      · rw [hval, hleft] at hm
        show m ⊨ MB T a t R ra {g with i := g.i + 1, ps := g.ps ++ [v], σ := σ', x := x', φ := φ'}
          (g.pins.length - (g.i + 1)) (g.ps ++ [v])
        delta MB FrM BufM
        dsimp only
        rw [show bp T {g with i := g.i + 1, ps := g.ps ++ [v], σ := σ', x := x', φ := φ'} a t = s.regs.rsp.toBitVec
            from hsp.symm,
          show bsz T {g with i := g.i + 1, ps := g.ps ++ [v], σ := σ', x := x', φ := φ'} a.a = bsz T g a.a from rfl,
          List.map_append, WordList.words32_append, List.length_map, @List.length_append _ g.ps [v],
          List.length_singleton, hpsl, List.map_cons, List.map_nil, pointsToWords32_cons, pointsToWords32_nil,
          sepConj_emp, hA1, hA2, hsz, pin_fire_split g.fire g.fw _ hu, hr12']
        xsep hm
      · show 8 * 2 ^ 64 + (g.pins.length - (g.i + 1)) < 8 * 2 ^ 64 + (g.pins.length - g.i); omega
    ·
      have hz : BitVec.ofNat 64 (g.pins.length - g.i) - 1#64 = 0#64 := by assumption
      rw [hleft] at hz
      have hlast : g.i + 1 = g.pins.length := by
        have := congrArg BitVec.toNat hz
        have : g.pins.length < 2 ^ 32 := by have := (u32At g.fw (qF g.lvls)).isLt; omega
        simp at *; omega
      have hfull : (g.pins.mapM (@liftF RState T.I (nB a.a)) : AM RState (List Handle)) g.σ3 = .ok (g.ps ++ [v], σ') := by
        have := hM1; rw [hlast, List.take_of_length_le (by simp)] at this; exact this
      have hK2 : K2 T a {g with ps := g.ps ++ [v], σ := σ', x := x', φ := φ', σp := σ'} := by
        intro b σ'' hb
        exact hK1 b σ'' (by rw [@tailG_run RState T.I _ _ _ _ _ _ hfull]; exact hb)
      xcut (.pinsdone {g with ps := g.ps ++ [v], σ := σ', x := x', φ := φ', σp := σ'})
      · refine ⟨⟨rfl, hkept, h14s, h15s, hEF, hrep', hgeo2, hka2, hext2, Nat.le_trans hφ' hφ, hext2_pk, hrt1, hrt2, hroomOK,
          hfa⟩, hsp, hroomB, hrbx, ?_, hrbp, ?_, rfl, hK2, hspine, hext3.trans hext', hv2, hdom32⟩
        · show s.regs.r13.toBitVec + 4#64 = bp T g a t + BitVec.ofNat 64 (32 + 4 * g.pins.length)
          rw [← hsp, ← hA2, hlast]
        · show (g.ps ++ [v]).length = g.pins.length
          rw [List.length_append, hpsl]; exact hlast
      · rw [hval, hleft, ← hlast, Nat.sub_self] at hm
        show m ⊨ MB T a t R ra {g with ps := g.ps ++ [v], σ := σ', x := x', φ := φ', σp := σ'} 0 (g.ps ++ [v])
        delta MB FrM BufM
        dsimp only
        rw [show bp T {g with ps := g.ps ++ [v], σ := σ', x := x', φ := φ', σp := σ'} a t = s.regs.rsp.toBitVec
            from hsp.symm,
          show bsz T {g with ps := g.ps ++ [v], σ := σ', x := x', φ := φ', σp := σ'} a.a = bsz T g a.a from rfl,
          List.map_append, WordList.words32_append, List.length_map, @List.length_append _ g.ps [v],
          List.length_singleton, hpsl, List.map_cons, List.map_nil, pointsToWords32_cons, pointsToWords32_nil,
          sepConj_emp, hA1, hA2, hsz, pin_fire_split g.fire g.fw _ hu, hr12']
        xsep hm
      · show 7 * 2 ^ 64 < 8 * 2 ^ 64 + (g.pins.length - g.i); omega

set_option maxHeartbeats 8000000 in
theorem r_pinsdone {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.pinsdone g) := by
  xenter hk
  obtain ⟨hB, hsp, hroomB, hrbx, hr13, hrbp, hpsl, hσp, hK2, hsp3, hext3, hps32, hdom32⟩ := hpre
  xrun hk
  ·
    have hz : s.regs.rbx.toBitVec = 0#64 := by assumption
    have h0 : nB a.a = 0 := by rw [← hrbx, hz]; rfl
    have hb : ((List.range (nB a.a)).mapM (@bvF RState T.I (nB a.a)) : AM RState (List Handle)) g.σp =
        .ok ([], g.σp) := by rw [h0]; rfl
    have hmd := hK2 _ _ (@bvTailG_run RState T.I _ _ _ _ _ _ hb)
    xcut (.bvdone { g with bs := [] })
    · refine ⟨hB, hsp, hroomB, ?_, hrbp, hpsl, ?_, ?_, pin_spine_ext hext3 hsp3, ?_, hdom32⟩
      · show s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + nB a.a))
        rw [h0, Nat.add_zero]; exact hr13
      · show ([] : List Handle).length = nB a.a
        rw [h0]; rfl
      · rw [← hσp]; exact hmd
      · show ∀ v ∈ g.ps ++ [], v < 2 ^ 32
        rw [List.append_nil]; exact hps32
    · show m ⊨ MB T a t R ra g 0 (g.ps ++ [])
      rw [List.append_nil]; exact hm
  ·
    have hnz : (s.regs.rbx.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < nB a.a := by
      rw [← hrbx]
      rcases Nat.eq_zero_or_pos s.regs.rbx.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) (beq_eq_false_iff_ne.1 hnz)
      · exact h
    xcut (.bv { g with i := 0, bs := [] })
    · refine ⟨hB, hsp, hroomB, ?_, hpos, ?_, hrbp, hpsl, rfl, ?_, hK2, hsp3, hext3, ?_, hdom32⟩
      · show s.regs.rbx.toBitVec.toNat = nB a.a - 0
        rw [Nat.sub_zero]; exact hrbx
      · show s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + 0))
        rw [Nat.add_zero]; exact hr13
      · show ((List.take 0 (List.range (nB a.a))).mapM (@bvF RState T.I (nB a.a)) : AM RState (List Handle)) g.σp =
          .ok ([], g.σ)
        rw [List.take_zero, hσp]; rfl
      · show ∀ v ∈ g.ps ++ [], v < 2 ^ 32
        rw [List.append_nil]; exact hps32
    · show m ⊨ MB T a t R ra g 0 (g.ps ++ [])
      rw [List.append_nil]; exact hm
    · show 6 * 2 ^ 64 + (nB a.a - 0) < 7 * 2 ^ 64
      have := s.regs.rbx.toBitVec.isLt
      omega

end ConLecheX86.F2.Prove.F11.StreamNested
