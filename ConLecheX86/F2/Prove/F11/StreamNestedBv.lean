import ConLecheX86.F2.Prove.F11.StreamNestedLem
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedDefs
import ConLecheX86.F2.Prove.F11.StreamNestedModel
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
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

variable (T : TierI) [XHost] (FR : Store → RO → BitVec 64 → TargetMajor → Nat → Prop)

/-- The count of the u32 values written (`(r13 - (rsp + 32)) >> 2`). -/
private theorem bv_count (b : BitVec 64) (K : Nat) (hK : 4 * K + 32 < 2 ^ 64) :
    (b + BitVec.ofNat 64 (32 + 4 * K) - (b + 32#64)) >>> 2 = BitVec.ofNat 64 K := by
  have e : b + BitVec.ofNat 64 (32 + 4 * K) - (b + 32#64) = BitVec.ofNat 64 (4 * K) := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The spine stays in every extension of the store. -/
private theorem bv_spine_ext {st st' : Store} (hx : st.Ext st') {c : Handle} {as : List Handle}
    (h : SpineAt st c as) : SpineAt st' c as := by
  induction h with
  | nil c => exact .nil c
  | snoc hv _ ih => exact .snoc (hx.viewE? hv) ih

/-- The buffer holds its header and the `4 (nPc + n)` value bytes. -/
private theorem bv_bsz_ge (g : G T) (x : NestedArgs) : 4 * (g.pins.length + nB x) + 32 ≤ bsz T g x := by
  unfold bsz; omega

set_option maxHeartbeats 8000000 in
theorem r_bv {k : Nat} (hk : XInfixAt code k) (nd nb : Nat)
    (hB : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar")) (hnb : nb + 8 ≤ 1048576)
    (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.bv g) := by
  xenter hk
  obtain ⟨hBs, hsp, hrb, hr12, hi, hr13, hrbp, hpsl, hbsl, hmap, hK2, hsp3, hext3, hv32, hdom32⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hef, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hfw, hroom, hfire⟩ := id hBs
  have hlim := hef.hlim
  unfold RoomB at hrb; unfold cStackSlack at hlim
  have hge := bv_bsz_ge T g a.a
  have hbsz16 : bsz T g a.a % 16 = 0 := by unfold bsz; omega
  have htsp := t.regs.rsp.toBitVec.isLt
  have hbp : (bp T g a t).toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
    simp only [bp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hal0 := hef.hal
  have hlen : (g.ps ++ g.bs).length = g.pins.length + g.i := by rw [List.length_append, hpsl, hbsl]
  have hK4 : 32 + 4 * (g.pins.length + g.i) + 4 ≤ bsz T g a.a := by omega
  have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hef.harea.below (n := 40 + bsz T g a.a + 8) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (40 + bsz T g a.a + 8) = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [bp, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  delta MB FrM BufM
  rw [hlen, ← hr13,
    show bsz T g a.a - (32 + 4 * (g.pins.length + g.i)) = 4 + (bsz T g a.a - (32 + 4 * (g.pins.length + g.i)) - 4) by
      omega,
    memRegion_split _ 4 _ (by omega), ← hsp]
  xrunH hk
  have hr12' : (s.regs.r12.toBitVec - 1#64).toNat = nB a.a - 1 - g.i := by
    have := s.regs.r12.toBitVec.isLt
    rw [BitVec.toNat_sub, hr12]; simp only [BitVec.toNat_ofNat]; omega
  xcallK hB with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨nB a.a - 1 - g.i⟩⟩ : KArgs T.V N1)
    (frame := F)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt mkBVarK
    dsimp only
    xent
  case h14 => rw [h14]; exact hef.h14
  case h15 => rw [h15]; exact hef.h15
  case hregs => exact hr12'
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hef.hφt
  case htop => exact Nat.le_trans hφ hef.hφt
  case hlo => exact hef.hlim
  case hneed => show a.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, hbp]; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea1
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp, hbp]; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (any_drop hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s' v σ' x' φ' hM hres hrep' hgeo' hext' hφ' hext'_pk
    delta ConLecheX86.F2.Prove.F7.KAt mkBVarK
    dsimp only
    dsimp only at hM hres hrep' hgeo' hext' hφ' hext'_pk
    obtain ⟨hax, hlv⟩ := hres
    have hv : v < 2 ^ 32 := hlv.lt32 hrep'.1.wf
    have hw13 : WrOK s.regs.r13.toBitVec 4 := by
      obtain ⟨-, hsw0⟩ := hef.harea.guard (slack := 40 + bsz T g a.a) (by omega)
      refine WrOK.within hsw0 ?_
      rw [hr13]
      show ((bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + g.i))) - bp T g a t).toNat + 4 ≤ _
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have hax' : s'.regs.rax.toBitVec.toNat = v := hax
    have hval : BitVec.setWidth 32 s'.regs.rax.toBitVec = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hax', BitVec.toNat_ofNat]
    have hA1 : s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 (4 * (g.pins.length + g.i)) = s.regs.r13.toBitVec := by
      rw [hr13, hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA2 : s.regs.rsp.toBitVec + BitVec.ofNat 64 (32 + 4 * (g.pins.length + g.i + 1)) =
        s.regs.r13.toBitVec + 4#64 := by
      rw [hr13, hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsz : bsz T g a.a - (32 + 4 * (g.pins.length + g.i + 1)) = bsz T g a.a - (32 + 4 * (g.pins.length + g.i)) - 4 := by
      omega
    have hM1 : (@List.mapM (AM RState) _ _ _ (@bvF RState T.I (nB a.a)) ((List.range (nB a.a)).take (g.i + 1)))
        g.σp = .ok (g.bs ++ [v], σ') := by
      refine @mapM_take_succ RState T.I _ _ (@bvF RState T.I (nB a.a)) (List.range (nB a.a)) g.i
        (by rw [List.length_range]; exact hi) _ _ _ _ _ hmap ?_
      show @internBVarEF2 RState T.I (nB a.a - 1 - (List.range (nB a.a))[g.i]'(by rw [List.length_range]; exact hi))
        g.σ = _
      rw [List.getElem_range]; exact hM
    have hgeo2 : IGeom T a.x x' := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo')
    have hka2 : KAcc T.V a.S a.B x' := hka.of_geom hgeo'
    have hext2 : a.σ.store.Ext σ'.store := hext.trans hext'
    have hext2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)
    have hv2 : ∀ w ∈ g.ps ++ (g.bs ++ [v]), w < 2 ^ 32 := by
      intro w hw
      rw [← List.append_assoc, List.mem_append] at hw
      rcases hw with hw | hw
      · exact hv32 w hw
      · rw [List.mem_singleton] at hw; rw [hw]; exact hv
    xrunH hk
    ·
      rename_i hnz
      have hnz' : nB a.a - 1 - g.i ≠ 0 := by
        intro h; apply beq_eq_false_iff_ne.1 hnz; apply BitVec.eq_of_toNat_eq; rw [hr12', h]; rfl
      xcut (.bv {g with i := g.i + 1, bs := g.bs ++ [v], σ := σ', x := x', φ := φ'})
      · refine ⟨⟨rfl, hkept, h14, h15, hef, hrep', hgeo2, hka2, hext2, Nat.le_trans hφ' hφ, hext2_pk, hrt0, hfw, hroom, hfire⟩,
          hsp, hrb, ?_, by dsimp only; omega, ?_, hrbp, hpsl, ?_, hM1, hK2, hsp3, hext3.trans hext', hv2, hdom32⟩
        · show (s.regs.r12.toBitVec - 1#64).toNat = nB a.a - (g.i + 1)
          rw [hr12']; omega
        · show s.regs.r13.toBitVec + 4#64 = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + (g.i + 1)))
          rw [← hsp, ← hA2, Nat.add_assoc]
        · show (g.bs ++ [v]).length = g.i + 1
          rw [List.length_append, hbsl]; rfl
      · rw [hval] at hm
        show m ⊨ MB T a t R ra {g with i := g.i + 1, bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} 0
          (g.ps ++ (g.bs ++ [v]))
        delta MB FrM BufM
        dsimp only
        rw [show bp T {g with i := g.i + 1, bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} a t = s.regs.rsp.toBitVec
            from hsp.symm,
          show bsz T {g with i := g.i + 1, bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} a.a = bsz T g a.a from rfl,
          ← List.append_assoc, List.map_append, WordList.words32_append, List.length_map,
          @List.length_append _ (g.ps ++ g.bs) [v], List.length_singleton, hlen, List.map_cons, List.map_nil,
          pointsToWords32_cons, pointsToWords32_nil, sepConj_emp, hA1, hA2, hsz]
        xsep hm
      · show 6 * 2 ^ 64 + (nB a.a - (g.i + 1)) < 6 * 2 ^ 64 + (nB a.a - g.i); omega
    ·
      have hz : s.regs.r12.toBitVec - 1#64 = 0#64 := by assumption
      have hlast : g.i + 1 = nB a.a := by
        have := congrArg BitVec.toNat hz; rw [hr12'] at this; simp at this; omega
      have hbs : ((List.range (nB a.a)).mapM (@bvF RState T.I (nB a.a)) : AM RState (List Handle)) g.σp =
          .ok (g.bs ++ [v], σ') := by
        have := hM1; rw [hlast, List.take_of_length_le (by simp)] at this; exact this
      have hmd := hK2 _ _ (@bvTailG_run RState T.I _ _ _ _ _ _ hbs)
      xcut (.bvdone {g with bs := g.bs ++ [v], σ := σ', x := x', φ := φ'})
      · refine ⟨⟨rfl, hkept, h14, h15, hef, hrep', hgeo2, hka2, hext2, Nat.le_trans hφ' hφ, hext2_pk, hrt0, hfw, hroom, hfire⟩,
          hsp, hrb, ?_, hrbp, hpsl, ?_, hmd, bv_spine_ext (hext3.trans hext') hsp3, hv2, hdom32⟩
        · show s.regs.r13.toBitVec + 4#64 = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.pins.length + nB a.a))
          rw [← hsp, ← hA2, ← hlast, Nat.add_assoc]
        · show (g.bs ++ [v]).length = nB a.a
          rw [List.length_append, hbsl]; exact hlast
      · rw [hval] at hm
        show m ⊨ MB T a t R ra {g with bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} 0 (g.ps ++ (g.bs ++ [v]))
        delta MB FrM BufM
        dsimp only
        rw [show bp T {g with bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} a t = s.regs.rsp.toBitVec
            from hsp.symm,
          show bsz T {g with bs := g.bs ++ [v], σ := σ', x := x', φ := φ'} a.a = bsz T g a.a from rfl,
          ← List.append_assoc, List.map_append, WordList.words32_append, List.length_map,
          @List.length_append _ (g.ps ++ g.bs) [v], List.length_singleton, hlen, List.map_cons, List.map_nil,
          pointsToWords32_cons, pointsToWords32_nil, sepConj_emp, hA1, hA2, hsz]
        xsep hm
      · show 5 * 2 ^ 64 < 6 * 2 ^ 64 + (nB a.a - g.i); omega

set_option maxHeartbeats 8000000 in
theorem r_bvdone {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T NestedArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FR nd a R ra t).Region ((C T FR nd).Outcome 0 a R ra t) (.bvdone g) := by
  xenter hk
  obtain ⟨hBs, hsp, hrb, hr13, hrbp, hpsl, hbsl, hmd, hspine, hv32, hdom32⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hef, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hfw, hroom, hfire⟩ := id hBs
  have hlim := hef.hlim
  have hbp : (bp T g a t).toNat = t.regs.rsp.toBitVec.toNat - (40 + bsz T g a.a) := by
    have := t.regs.rsp.toBitVec.isLt
    simp only [bp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold RoomB at hrb; unfold cStackSlack at hlim; omega
  obtain ⟨hsr0, hsw0⟩ := hef.harea.guard (slack := 40 + bsz T g a.a) (by unfold RoomB at hrb; unfold cStackSlack at hlim; omega)
  have hsr : RdOK s.regs.rsp.toBitVec (40 + bsz T g a.a + 8) := by rw [hsp]; exact hsr0
  have hsw : WrOK s.regs.rsp.toBitVec (40 + bsz T g a.a + 8) := by rw [hsp]; exact hsw0
  clear hsr0 hsw0
  delta MB FrM BufM
  rw [← hsp]
  have hK4 : 4 * (g.pins.length + nB a.a) + 32 < 2 ^ 64 := by
    have := t.regs.rsp.toBitVec.isLt; have := bv_bsz_ge T g a.a; unfold RoomB at hrb; omega
  have hcnt : (s.regs.r13.toBitVec - (s.regs.rsp.toBitVec + 32#64)) >>> 2 =
      BitVec.ofNat 64 (g.pins.length + nB a.a) := by
    rw [hr13, hsp]; exact bv_count _ _ hK4
  have hlen : (g.ps ++ g.bs).length = g.pins.length + nB a.a := by rw [List.length_append, hpsl, hbsl]
  xrunH hk
  ·
    rename_i hne
    rw [hcnt] at hne
    have hne' : g.pins.length + nB a.a ≠ g.args.length := by
      intro h
      apply beq_eq_false_iff_ne.1 hne
      apply BitVec.eq_of_toNat_eq
      rw [hrbp, ← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbq : (g.args == g.ps ++ g.bs) = false :=
      beq_eq_false_iff_ne.2 (fun h => hne' (by rw [← hlen, h]))
    xcut (.rel {g with b := false})
    · refine ⟨hBs, hsp, hrb, rfl, hpsl, hbsl, ?_⟩
      show mdl T a.a a.σ = .ok (false, g.σ)
      rw [hmd, hbq]
    · delta MB FrM BufM; rw [hsp] at hm; exact hm
  ·
    rename_i heq _ hnz
    rw [hcnt] at heq hnz
    have hKa : g.pins.length + nB a.a = g.args.length := by
      have := congrArg BitVec.toNat heq
      rw [hrbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hpos : 0 < g.args.length := by
      rcases Nat.eq_zero_or_pos g.args.length with h | h
      · exfalso; apply beq_eq_false_iff_ne.1 hnz; rw [hKa, h]
      · exact h
    xcut (.cmp {g with i := 0, cur := g.dom})
    · refine ⟨hBs, hsp, hrb, ?_, hpos, hKa.symm, ?_, ?_, rfl, hpsl, hbsl, ?_, ?_, hmd, hv32⟩
      · show ((s.regs.r13.toBitVec - (s.regs.rsp.toBitVec + 32#64)) >>> 2).toNat = g.args.length - 0
        rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · show s.regs.r13.toBitVec = bp T g a t + BitVec.ofNat 64 (32 + 4 * (g.args.length - 0))
        rw [hr13, Nat.sub_zero, hKa]
      · show (BitVec.ofNat 64 g.dom).toNat = g.dom
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdom32 (by decide))]
      · show SpineAt g.σ.store g.dom (g.args.take (g.args.length - 0))
        rw [Nat.sub_zero, List.take_length]; exact hspine
      · intro j h1 h2; dsimp only at h1 h2; omega
    · delta MB FrM BufM; rw [hsp] at hm; exact hm
    · omega
  ·
    rename_i heq _ hz
    rw [hcnt] at heq hz
    have hKlt : g.pins.length + nB a.a < 2 ^ 64 := by omega
    have hK0 : g.pins.length + nB a.a = 0 := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKlt] at this
      exact this
    have hKa : g.pins.length + nB a.a = g.args.length := by
      have := congrArg BitVec.toNat heq
      rw [hrbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKlt] at this
      exact this
    have ha0 : g.args = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb0 : g.ps ++ g.bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hbq : (g.args == g.ps ++ g.bs) = true := by rw [ha0, hb0]; rfl
    xcut (.rel {g with b := true})
    · refine ⟨hBs, hsp, hrb, rfl, hpsl, hbsl, ?_⟩
      show mdl T a.a a.σ = .ok (true, g.σ)
      rw [hmd, hbq]
    · delta MB FrM BufM; rw [hsp] at hm; exact hm

end ConLecheX86.F2.Prove.F11.StreamNested
