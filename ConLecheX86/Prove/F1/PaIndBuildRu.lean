import ConLecheX86.Prove.F1.PaIndBuildFacts
import ConLecheX86.Prove.F1.PaIndBuildFactsL
import ConLecheX86.Prove.F1.GivenStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (Bnd Look lpCv lpTy lpCt lpRc end_mem wn Rsv namesR exprsR rawR TysAt CtsAt RcsAt TyAt CtAt RcAt ListAt CountsOK
  OptBoolAt flagsMask)

namespace ConLecheX86.Prove.F1.PaIndBuild

open ConLecheX86.Prove.F1.Apply

variable [XHost]

omit [XHost] in
/-- The rule counts of the first recursors grow with their number. -/
theorem ru_rb_mono (x : Args) (a : Nat) : ∀ d, rulesBefore x a ≤ rulesBefore x (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := ru_rb_mono x a d
    by_cases h : a + d < x.rcs.length
    · rw [show a + (d + 1) = a + d + 1 by omega, rulesBefore_succ x h]; omega
    · have e : rulesBefore x (a + (d + 1)) = rulesBefore x (a + d) := by
        simp only [rulesBefore, List.take_of_length_le (show x.rcs.length ≤ a + (d + 1) by omega),
          List.take_of_length_le (show x.rcs.length ≤ a + d by omega)]
      omega

omit [XHost] in
/-- BLOCK at a cut keeps its members under stores outside them and below the lists. -/
theorem ru_blk_agree {x : Args} {ws ws2 : List (BitVec 64)} {tp : Nat} {done : List CInfoH}
    (hb : Blk x ws tp done) (hq : x.d.top + 1 + membersWords done ≤ tp)
    (hA : Agree ws ws2 tp (x.d.top + 1 + membersWords done) (x.d.top + nW x))
    (hlen : ws2.length = ws.length) : Blk x ws2 tp done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  have hn1 : 1 ≤ nW x := by simp only [nW]; omega
  obtain ⟨c, d⟩ := MembersAt.agree h6 h7 (Nat.le_refl _) hq hA (Nat.le_refl _)
  exact ⟨hlen.trans h1, ⟨hlen.trans h2.1, fun j hj => (hA j (by omega) (Or.inl (by omega))).trans (h2.2 j hj)⟩,
    (hA x.d.top (by omega) (Or.inl (by omega))).trans h3, h4, h5, c, d⟩

omit [XHost] in
/-- The first four words of a REC member are kept by stores after them and below the lists. -/
theorem ru_rechd {x : Args} {ws ws' : List (BitVec 64)} {tp q p : Nat} {r : IndRecRec} {cv : CValH}
    (h : RecHd x ws tp p r cv) (hA : Agree ws ws' tp q (x.d.top + nW x)) (hpq : p + 4 ≤ q) (hpt : p + 4 ≤ tp) :
    RecHd x ws' tp p r cv := by
  have e : ∀ i, i < 4 → ws'.getD (p + i) 0#64 = ws.getD (p + i) 0#64 :=
    fun i hi => hA (p + i) (by omega) (Or.inl (by omega))
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  simp only [Nat.add_zero] at e0
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [e0]; exact h0, ?_, by rw [e2]; exact h2, by rw [e3]; exact h3, h4, by rw [e1]; exact h5⟩
  rw [e1, e2]; exact CVAt.agree h1 h5 hA (Nat.le_refl _)

omit [XHost] in
/-- One more rule after the rules of a recursor. -/
theorem ru_rules_snoc {ws : List (BitVec 64)} {ru : RecRuleH} :
    ∀ {p : Nat} {rus : List RecRuleH}, RulesAt ws p rus → RulesAt ws (p + 2 * rus.length) [ru] →
      RulesAt ws p (rus ++ [ru])
  | p, [], _, h => by simpa using h
  | p, r :: rs, h, h' => by
    obtain ⟨a, b, c, d, e⟩ := h
    refine ⟨a, b, c, d, ru_rules_snoc e ?_⟩
    simp only [List.length_cons] at h'
    rwa [show p + 2 * (rs.length + 1) = p + 2 + 2 * rs.length by omega] at h'

set_option maxHeartbeats 8000000 in
theorem r_ru {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (j l q : Nat) (ws : List (BitVec 64)) (tp : Nat) :
    (cuts x R ra t).Region (buildC.Outcome 48 x R ra t) (.ru j l q ws tp) := by
  xenter hk
  obtain ⟨hc, hrl, hj, hl, hbp, hbx, hsi, hdx, hqU, hRu, h12, types, ctors, rs, cv, rus, htys, hcts, hrs, hcv,
    hrus, hmw, hblk, hhd, hrat⟩ := hpre
  obtain ⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc, a1, a2, a3⟩ := hc
  have hacc0 := hacc
  obtain ⟨hDA, hNM, hLR, hOW, hIW, hLW, hUW, -⟩ := hacc
  have hbl := hblk.1
  have hb32 := hin.decls.bcap32
  have hbb := hin.bb64
  have hub := hin.ub64
  have hsucc := rulesBefore_succ x hj
  have hmono := ru_rb_mono x (j + 1) (x.rcs.length - (j + 1))
  rw [show j + 1 + (x.rcs.length - (j + 1)) = x.rcs.length by omega] at hmono
  have hnW := hblk.2.2.2.1
  have htpc := hblk.2.2.2.2.1
  have hP : mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * x.rcs[j].rules.length ≤
      x.d.top + nW x := by
    simp only [mpos, nW]; omega
  have hP0 : x.d.top + 1 + membersWords (types ++ ctors ++ rs) =
      mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) := by
    rw [hmw]; simp only [mpos]; omega
  have hrl' := (mapM_ok_get hrus).1
  simp only [List.length_take] at hrl'
  have hsiL := s.regs.rsi.toBitVec.isLt
  have hbpL := s.regs.rbp.toBitVec.isLt
  simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
  rw [← h14, ← h13, ← hsp]
  by_cases hll : l < x.rcs[j].rules.length
  · have hdxn : s.regs.rdx.toBitVec.toNat = x.ub.toNat + 8 * (q + 4 * l) := by
      rw [hdx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h12n : s.regs.r12.toBitVec.toNat =
        x.d.bb.toNat + 8 * (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l) := by
      rw [h12, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBW : WrOK x.d.bb (8 * ws.length) := by rw [hbl, ← hin.decls.blen]; exact hDA.2.2
    xnorm
    refine Given.wpS_frame (A := (x.d.bb ↦₆₄* ws) ∗ (x.ub ↦₆₄* x.UW)) (by xent) (fun F0 hF0 => ?_)
    have eU : ∀ (c : Nat) (e : BitVec 64), c < 4 → e.toNat = 8 * c →
        (s.regs.rdx.toBitVec + e - x.ub).toNat = 8 * (q + 4 * l + c) :=
      fun c e hc he => Given.off_at hdxn he (by omega) hub
    have aU : ∀ (c : Nat) (e : BitVec 64), c < 4 → e.toNat = 8 * c → RdOK (s.regs.rdx.toBitVec + e) 8 :=
      fun c e hc he => Given.acc_at e hUW (eU c e hc he) (by omega)
    have c1 := aU 1 8#64 (by decide) rfl
    have c2 := aU 2 16#64 (by decide) rfl
    have c3 := aU 3 24#64 (by decide) rfl
    xstep 3
    rotate_left 1
    · refine Given.wpS_rd (Given.rd_at (a := x.ub) (r := s.regs.rdx.toBitVec) (ws := x.UW) 16#64 (by xent) (eU 2 16#64 (by decide) rfl)
        (by omega)) (fun _ => ?_)
      xstep 2
      refine Given.wpS_rd (Given.rd_at (a := x.ub) (r := s.regs.rdx.toBitVec) (ws := x.UW) 8#64 (by xent) (eU 1 8#64 (by decide) rfl)
        (by omega)) (fun _ => ?_)
      xstep 2
      refine Given.wpS_rd (Given.rd_at (a := x.ub) (r := s.regs.rdx.toBitVec) (ws := x.UW) 24#64 (by xent) (eU 3 24#64 (by decide) rfl)
        (by omega)) (fun _ => ?_)
      xrun hk
      subst hF0
      have e0 : (s.regs.r12.toBitVec - x.d.bb).toNat / 8 =
          mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l := by
        simp only [BitVec.toNat_sub]; omega
      have e1 : (s.regs.r12.toBitVec + 8#64 - x.d.bb).toNat / 8 =
          mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l + 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have u1 : (s.regs.rdx.toBitVec + 8#64 - x.ub).toNat / 8 = q + 4 * l + 1 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have u2 : (s.regs.rdx.toBitVec + 16#64 - x.ub).toNat / 8 = q + 4 * l + 2 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have u3 : (s.regs.rdx.toBitVec + 24#64 - x.ub).toNat / 8 = q + 4 * l + 3 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨hct, hnf, hrh⟩ := hRu l hll
      have hct' : x.p.names[x.rcs[j].rules[l].ctor]? = some (wn x.UW (q + 4 * l + 1)) := hct
      have hrh' : x.p.exprs[x.rcs[j].rules[l].rhs]? = some (wn x.UW (q + 4 * l + 3)) := hrh
      have hru : ruInfo x.p x.rcs[j].rules[l] =
          .ok (RecRuleH.mk (wn x.UW (q + 4 * l + 1)) x.rcs[j].rules[l].nfields .plain (wn x.UW (q + 4 * l + 3))) := by
        simp only [ruInfo, lk, hct', hrh']; rfl
      have hmapM := mapM_take_succ hll hrus hru
      have hc32 : wn x.UW (q + 4 * l + 1) < 2 ^ 32 := hin.names32 _ _ hct'
      have hnf32 : x.rcs[j].rules[l].nfields < 2 ^ 32 :=
        ((hin.counts.2.2 _ (List.getElem_mem hj)).2.2.2.2) _ (List.getElem_mem hll)
      have hv0 := w1_toNat (a := x.UW.getD (q + 4 * l + 2) 0#64) (w := x.UW.getD (q + 4 * l + 1) 0#64)
        (tp := x.rcs[j].rules[l].nfields) hnf hnf32 hc32
      have hPl : mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l + 1 < ws.length := by
        omega
      obtain ⟨g0, g1, glen, gkeep⟩ := sets2 ws (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l)
        (x.UW.getD (q + 4 * l + 2) 0#64 <<< 32 ||| x.UW.getD (q + 4 * l + 1) 0#64)
        (x.UW.getD (q + 4 * l + 3) 0#64) hPl
      have hAg : Agree ws ((ws.set (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l)
          (x.UW.getD (q + 4 * l + 2) 0#64 <<< 32 ||| x.UW.getD (q + 4 * l + 1) 0#64)).set
          (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l + 1)
          (x.UW.getD (q + 4 * l + 3) 0#64)) tp
          (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l) (x.d.top + nW x) :=
        fun i _ hc => gkeep i (hc.imp_right (fun h => by omega))
      xcut (.ru j (l + 1) q ((ws.set (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l)
          (x.UW.getD (q + 4 * l + 2) 0#64 <<< 32 ||| x.UW.getD (q + 4 * l + 1) 0#64)).set
          (mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l + 1)
          (x.UW.getD (q + 4 * l + 3) 0#64)) tp)
      · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, hj, by omega, hbp, hbx,
          ?_, ?_, hqU, hRu, ?_, types, ctors, rs, cv, _, htys, hcts, hrs, hcv, hmapM, hmw, ?_, ?_, ?_⟩
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        · rw [hdx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [h12]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · exact ru_blk_agree hblk (by omega) (fun i hi hc => hAg i hi (hc.imp_left (fun h => by omega))) glen
        · exact ru_rechd hhd hAg (by omega) (by omega)
        · apply ru_rules_snoc
          · exact RulesAt.agree hrat (fun i h1 h2 => gkeep i (Or.inl (by omega)))
          · rw [show mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * rus.length =
                mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l by omega]
            refine ⟨?_, hc32, ?_, rfl, trivial⟩
            · rw [g0, hv0]
            · rw [g1]
      · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
        rw [← h14, ← h13, ← hsp]
        rw [e0, e1, u1, u2, u3] at hm
        xsep hm
      · simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]; omega
    · exfalso
      have hb : s.regs.rsi.toBitVec = 0#64 := by assumption
      rw [hb] at hsi; simp at hsi; omega
  · have hle : l = x.rcs[j].rules.length := by omega
    xstep 3
    rotate_left 1
    focus skip
    rotate_left 1
    focus xrun hk
    rotate_left 1
    · exfalso
      have hb : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
      have h0 : s.regs.rsi.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      simp [h0] at hb
    · have hrlen : rus.length = x.rcs[j].rules.length := by omega
      have hmapR : x.rcs[j].rules.mapM (ruInfo x.p) = .ok rus := by
        rwa [hle, List.take_of_length_le (Nat.le_refl _)] at hrus
      have hrc : rcInfo x.p x.w x.rcs[j] = .ok (CInfoH.recInfo cv
          (x.rcs[j].numParams + x.rcs[j].numMotives + x.rcs[j].numMinors + x.rcs[j].numIndices)
          (x.rcs[j].numParams + x.rcs[j].numMotives + x.rcs[j].numMinors) x.rcs[j].k rus) := by
        simp only [rcInfo, hmapR, hcv]; rfl
      have hmem : MemberAt ws tp (x.d.top + 1 + membersWords (types ++ ctors ++ rs)) (CInfoH.recInfo cv
          (x.rcs[j].numParams + x.rcs[j].numMotives + x.rcs[j].numMinors + x.rcs[j].numIndices)
          (x.rcs[j].numParams + x.rcs[j].numMotives + x.rcs[j].numMinors) x.rcs[j].k rus) := by
        rw [hP0]
        obtain ⟨g0, g1, g2, g3, g4, _⟩ := hhd
        exact ⟨g0, g1, by rw [g2, hrlen], g3, g4, hrat⟩
      have hlo : x.d.top + nW x ≤
          (ws.getD (x.d.top + 1 + membersWords (types ++ ctors ++ rs) + 1) 0#64).toNat / 2 ^ 32 := by
        rw [hP0]; exact hhd.2.2.2.2.2
      have hblk' := Blk.step hblk (by omega) (Agree.refl _ _ _ _) rfl (Nat.le_refl _) htpc hmem hlo
      rw [List.append_assoc] at hblk'
      have hpos : mpos x (x.tys.length + x.cts.length + j) (rulesBefore x j) + 4 + 2 * l =
          mpos x (x.tys.length + x.cts.length + (j + 1)) (rulesBefore x (j + 1)) := by
        rw [hsucc]; simp only [mpos]; omega
      xcut (.rc (j + 1) ws tp)
      · refine ⟨⟨hsp, h13, h14, h15, hdf, hkept, hal, hstk, hin, hacc0, a1, a2, a3⟩, hrl, by omega, ?_, ?_, ?_,
          types, ctors, _, htys, hcts, mapM_take_succ hj hrs hrc, ?_, hblk'⟩
        · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        · rw [hbx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [h12, hpos]
        · rw [← List.append_assoc, membersWords_append, hmw, hsucc]
          simp only [membersWords, ciWords, hrlen]; omega
      · simp only [LMem, Fr, Slot, IdCells, DeclCells, Bufs, dImg]
        rw [← h14, ← h13, ← hsp]
        xsep hm
      · simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]; omega

end ConLecheX86.Prove.F1.PaIndBuild
