import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.CapsR1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-! ## Helpers of the two copy loops -/

section R1

variable [XHost] (T : TierI)

theorem r_allp_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.allp g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hrax, hgrt, hwsl, hw0, hwj, hjk, hrsi, hrdx,
    hrcx⟩ := hpre
  obtain ⟨-, ⟨-, -, -, hwr⟩, ⟨hRacc, -, -⟩, -⟩ := id hacc
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hk32 : a.a.p.members.length < 2 ^ 32 := by
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; omega
  obtain ⟨e, heIn, hel, hname, -⟩ := hMs g.j hjk
  rw [← hrsi] at heIn
  have hrd := ro_acc hRacc heIn
  have hwr' : WrOK s.regs.rax.toBitVec (8 * g.ws.length) := by
    have h := hwr.sub 0 (8 * g.ws.length) (by have := hroom.le2; omega)
    rw [hrax]; simpa using h
  have hv : (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)).toNat = a.a.p.memberNames.getD g.j 0 := by
    have hmn : a.a.p.memberNames.getD g.j 0 = a.a.p.members[g.j].cvT.name := by
      simp [BlockShape.memberNames, List.getD_eq_getElem?_getD, hjk]
    rw [hmn, BitVec.ushiftRight_zero]
    exact hname
  have hjl : (g.j + 1) / 2 < g.ws.length := by rw [hwsl]; omega
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_take heIn)) hm) ?_
  xrun hk
  case ht =>
    rename_i hne
    have hne' := beq_eq_false_iff_ne.1 hne
    have hj1 : g.j + 1 ≠ a.a.p.members.length := fun h => hne' ((r_allp_inc hrdx hrcx hjk hk32).2 h)
    obtain ⟨hc0, hcl⟩ := r_allp_cells g.ws g.j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)) hjl _ hw0 hwj hv
    xcut (.allp ⟨g.σ, g.x, g.φ, g.rt, g.nz, g.hdr, g.j + 1,
      put32 g.ws (g.j + 1) (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)), g.aw, g.n, g.cb⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hrax, ?_, ?_, hc0, hcl, by omega, ?_,
        r_allp_rdx hrdx (by omega), hrcx⟩
      · rw [length_put32]; exact hgrt
      · rw [length_put32]; exact hwsl
      · rw [hrsi]; exact r_allp_rsi _ 40 g.j
    · rw [r_allp_set g.ws _ g.j hrdx (by omega)] at hm
      have hm' := Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_give heIn)) hm
      xsep hm'
    · show 6 * MB + (a.a.p.members.length - (g.j + 1)) < 6 * MB + (a.a.p.members.length - g.j)
      omega
  case h.h.h.h.h.hf =>
    rename_i heq
    have hj1 : g.j + 1 = a.a.p.members.length := (r_allp_inc hrdx hrcx hjk hk32).1 heq
    obtain ⟨hc0, hcl⟩ := r_allp_cells g.ws g.j (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)) hjl _ hw0 hwj hv
    have hnl : a.a.p.memberNames.length = a.a.p.members.length := by simp [BlockShape.memberNames]
    xcut (.alld ⟨g.σ, g.x, g.φ, g.rt, g.nz, g.hdr, g.j + 1, g.ws,
      put32 g.ws (g.j + 1) (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)), g.n, g.cb⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hrax, ?_, ?_⟩
      · refine r_allp_lps _ _ ?_ ?_ ?_
        · rw [length_put32, hnl]; exact hwsl
        · rw [hnl]; exact hc0
        · intro l hl; exact hcl l (by omega)
      · rw [length_put32]; exact hgrt
    · rw [r_allp_set g.ws _ g.j hrdx (by omega)] at hm
      have hm' := Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_give heIn)) hm
      rw [hrax] at hm'
      xsep hm'
    · show 5 * MB < 6 * MB + (a.a.p.members.length - g.j)
      omega

theorem r_ctp_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.ctp g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, haw, hnc, hn32, hrax, hgrt, hwsl, hw0, hwj, hjn,
    hik, hrsi, hcs, hrdx, hrcx⟩ := hpre
  obtain ⟨-, ⟨-, -, -, hwr⟩, ⟨hRacc, -, -⟩, -⟩ := id hacc
  obtain ⟨cw, hcIn, hcl, hcname⟩ := hcs g.j hjn
  rw [← hrsi] at hcIn
  have hrd := ro_acc hRacc hcIn
  have hwr' : WrOK s.regs.rax.toBitVec (8 * g.ws.length) := by
    have h := hwr.sub (8 * g.aw.length) (8 * g.ws.length) (by have := hroom.le2; omega)
    rw [hrax]; exact h
  have hv : (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)).toNat = (capsA T a g.nz).ctors.getD g.j 0 := by
    rw [BitVec.ushiftRight_zero]; exact hcname
  have hjl : (g.j + 1) / 2 < g.ws.length := by rw [hwsl]; omega
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_take hcIn)) hm) ?_
  xrun hk
  case ht =>
    rename_i hne
    have hne' := beq_eq_false_iff_ne.1 hne
    have hj1 : g.j + 1 ≠ g.n := fun h => hne' ((r_allp_inc hrdx hrcx hjn hn32).2 h)
    obtain ⟨hc0, hcl'⟩ := r_allp_cells g.ws g.j (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) hjl _ hw0 hwj hv
    xcut (.ctp ⟨g.σ, g.x, g.φ, g.rt, g.nz, g.hdr, g.j + 1,
      put32 g.ws (g.j + 1) (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)), g.aw, g.n, g.cb⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, haw, hnc, hn32, hrax, ?_, ?_, hc0, hcl',
        by omega, hik, ?_, hcs, r_allp_rdx hrdx (by omega), hrcx⟩
      · rw [length_put32]; exact hgrt
      · rw [length_put32]; exact hwsl
      · rw [hrsi]; exact r_allp_rsi _ 24 g.j
    · rw [r_allp_set g.ws _ g.j hrdx (by omega)] at hm
      have hm' := Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_give hcIn)) hm
      xsep hm'
    · show 3 * MB + (g.n - (g.j + 1)) < 3 * MB + (g.n - g.j)
      omega
  case h.h.h.h.h.hf =>
    rename_i heq
    have hj1 : g.j + 1 = g.n := (r_allp_inc hrdx hrcx hjn hn32).1 heq
    obtain ⟨hc0, hcl'⟩ := r_allp_cells g.ws g.j (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)) hjl _ hw0 hwj hv
    xcut (.ctd ⟨g.σ, g.x, g.φ, g.rt, g.nz, g.hdr, g.j + 1,
      put32 g.ws (g.j + 1) (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)), g.aw, g.n, g.cb⟩)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hblk, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, haw, ?_, hnc, hn32, hrax, ?_⟩
      · refine r_allp_lps _ _ ?_ ?_ ?_
        · rw [length_put32, ← hnc]; exact hwsl
        · rw [← hnc]; exact hc0
        · intro l hl; exact hcl' l (by omega)
      · rw [length_put32]; exact hgrt
    · rw [r_allp_set g.ws _ g.j hrdx (by omega)] at hm
      have hm' := Satisfies.mono (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <|
        sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left (ro_give hcIn)) hm
      rw [hrax] at hm'
      xsep hm'
    · show 2 * MB < 3 * MB + (g.n - g.j)
      omega

end R1

end ConLecheX86.F2.Prove.F11.G2.Caps
