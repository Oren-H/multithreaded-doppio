import ConLecheX86.F2.Prove.F11.G2.SumCtorSeg
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.SumCtorS1
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.SumCtor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree free8 am_get_bind
  am_bind_ok am_bind_inv am_pure_inv am_pure_eq am_unwrap am_fail_ne viewApp_eq viewFVarTy_eq etag tagOf_eq
  tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok seg1_drop39 seg1_live_of_view seg1_sub_toNat_le
  seg1_room_rd seg1_sat_pure2 seg1_wpS_pure2 seg1_out_pull seg1_ent_last seg1_ent_skip seg1_ibList_mem seg1_join
  seg1_take)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

local syntax "xcallIEk " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEk $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section Seg1

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedVariables false in
theorem seg1_pf {kk : Nat} (hk : XInfixAt code kk) (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hs2 : ∀ (s : MachineData) (g : SG T), P2 T nd a t s g →
      wpS (b0.drop 60) (SegQ T nd kk a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M2 T a R ra t s g)))
    (s : MachineData) (g : SG T) (hp : P1 T nd a t s g) :
    wpS (b0.drop 39) (SegQ T nd kk a R ra t) (SegE T nd a R ra t) s (SepProp.Satisfies (M1 T a R ra t s g)) := by
  obtain ⟨hb, hmod, hcqn, hcqlive, hcqfv, hcq1, hcq2, hbnd⟩ := id hp
  obtain ⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hinH, hsh, hinE, hel, hename, hetype, henidx, hinC, hcl, hcname, hctype, hcnF,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, henvS⟩ := id hb
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, hi, -, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, -⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (96 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs88 : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 88) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 88#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 96) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hinE' : InRO a.a.R s.regs.rbp.toBitVec g.e := by rw [hrbp]; exact hinE
  have hinC' : InRO a.a.R s.regs.r12.toBitVec g.cw := by rw [hr12]; exact hinC
  have hre : RdOK s.regs.rbp.toBitVec (8 * g.e.length) := roAcc_rd hRacc hinE'
  have hrc : RdOK s.regs.r12.toBitVec (8 * g.cw.length) := roAcc_rd hRacc hinC'
  have hel4 : 4 < g.e.length := by rw [hel]; decide
  have hcl2 : 2 < g.cw.length := by rw [hcl]; decide
  rw [seg1_drop39]
  simp only [List.cons_append, List.nil_append]
  delta M1 SegMem
  refine seg1_take hinE' (by xent) ?_
  refine seg1_take hinC' (by xent) ?_
  have hmI : sms a.a ∈ a.a.p.members := by
    show a.a.p.members.getD a.a.i default ∈ _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hty : LiveE g.σ.store (sms a.a).cvT.type := ((hlive.1 _ hmI).1.1.2).ext hext
  have hwf : g.σ.store.WF := hrep.1.wf
  have hcq32 : g.cq.2 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hcqlive
  have hNP32 : a.a.p.nP < 2 ^ 32 := by
    obtain ⟨-, -, hNP, -⟩ := id hsh
    rw [← hNP]; exact BitVec.isLt _
  have hnF32 : (sc a.a).2 < 2 ^ 32 := by rw [← hcnF]; exact BitVec.isLt _
  xrun hk
  xcallIEk hop with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.p.nP, (sms a.a).cvT.type, 0⟩⟩ : IArgs T OpA) (frame := F1)
  case hxargs => trivial
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨hr13, ?_, rfl, hty⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.e.getD 0 0#64 >>> 32))).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hetype
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact Satisfies.mono (by seg1Drop) hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    rcases v1 with _ | ⟨tq, tr⟩
    · delta IAt
      dsimp only
      xrun hk
      · xend
        refine ibXC.out_end T GiveUp.decline h14 h15 rfl hkept ?_
        exact Satisfies.mono (by seg1Drop) hm
      · rename_i hz _
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres1
        rw [h0] at hz; simp at hz
    · delta IAt RoomWith
      dsimp only
      refine wpS_conseq (M' := SepProp.Satisfies (⌜?φ⌝ ∗ (⌜?ψ⌝ ∗ ?Y))) (fun m hm => ?h1)
        (seg1_wpS_pure2 (fun hlen1 hb1 => ?h2))
      case h1 =>
        rw [seg1_out_pull] at hm
        exact hm
      case h2 =>
        have hb1' : g.rt.toNat ≤ s1.regs.rdx.toBitVec.toNat ∧
            s1.regs.rdx.toBitVec.toNat + 4 * tq.length ≤ rt1.toNat := hb1
        have hres1' : s1.regs.rax.toBitVec.toNat = tr ∧ LiveE σ1.store tr ∧
            ∀ f ∈ tq, ∃ i ty, σ1.store.viewE? f = some (.fvar i ty) ∧ LiveE σ1.store ty := hres1
        clear hb1 hres1
        xrun hk
        · xend
          refine ibXC.out_end T GiveUp.decline h14 h15 rfl hkept ?_
          exact Satisfies.mono (by seg1Drop) hm
        delta Room1
        refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ?F3) (by xtgt) hsd
          (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
            ⟨a.a.mode, g.cqL, s1.regs.rdx.toBitVec, g.cq.1, tq, a.a.p.nP, 0⟩⟩ : KArgs T.V DomsA)
          ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt, u32s]
          xent
        case h14 => rw [h14]; exact hS
        case h15 => rw [h15]; exact hB
        case hregs =>
          refine ⟨rfl, rfl, hr13, rfl, show a.a.p.nP ≤ g.cq.1.length by omega, show a.a.p.nP ≤ tq.length by omega,
            fun h hh => ?_, fun h hh => ?_, show 0 + a.a.p.nP < 2 ^ 62 by omega⟩
          · obtain ⟨i, ty, hv, -⟩ := hcqfv h hh
            exact (seg1_live_of_view hv).ext hext1
          · obtain ⟨i, ty, hv, -⟩ := hres1'.2.2 h hh
            exact seg1_live_of_view hv
        case hxa => rfl
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact hka1
        case hxacc =>
          have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
          have hrl0 : g.rt.toNat ≤ a.rl.toNat := hroom.le2
          show RdOK g.cqL (4 * g.cq.1.length) ∧ RdOK s1.regs.rdx.toBitVec (4 * tq.length)
          exact ⟨seg1_room_rd hra.2.2.2 (by omega) (by omega), seg1_room_rd hra.2.2.2 (by omega) (by omega)⟩
        case harea => exact harea'
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact Satisfies.mono (by seg1Drop) hm'
        case hret =>
          intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xrun hk
          · xend
            refine ibXC.out_end T GiveUp.decline h14 h15 rfl hkept ?_
            exact Satisfies.mono (by seg1Drop) hm
          have hz2 : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          have hv2 := resB_true hres2 hz2
          subst hv2
          have hφ2' : φ2 ≤ φ1 := hφ2
          have hext2' : σ1.store.Ext σ2.store := hext2
          have hext2'_pk := hext2_pk
          have hgeo2' : KGeom T.V x1 x2 := hgeo2
          have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
          have hka2 : KAcc T.V a.S a.B x2 := hka1.of_geom hgeo2'
          have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
          have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
          xcallIEk hop with (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt1, a.rl,
              ⟨(sc a.a).2, g.cq.2, a.a.p.nP⟩⟩ : IArgs T OpA) (frame := F4)
          case hxargs => trivial
          case hmem =>
            delta IAt
            dsimp only
            xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB
          case hregs =>
            refine ⟨?_, ?_, hr13, (hcqlive.ext hext1).ext hext2'⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 1 0#64 >>> 0))).toNat = _
              rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hcnF
            · show (BitVec.ofNat 64 g.cq.2).toNat = g.cq.2
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hcq32 (by decide))
          case hrep => exact hrep2'
          case htop => exact Nat.le_trans hφ2' (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
          case hlo => exact hlim
          case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hroom => exact hroom1
          case hacc => exact hka2
          case hracc => exact hra.mono (Nat.le_trans hrt hrt1') hrl1
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · exact Satisfies.mono (by seg1Drop) hm'
          case hret =>
            intro s3 v3 σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
            rcases v3 with _ | ⟨xq1, xr⟩
            · delta IAt
              dsimp only
              xrun hk
              · xend
                refine ibXC.out_end T GiveUp.decline h14 h15 rfl hkept ?_
                exact Satisfies.mono (by seg1Drop) hm
              · have hz : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
                exfalso
                have h0 : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres3
                rw [h0] at hz; simp at hz
            · delta IAt RoomWith
              dsimp only
              refine wpS_conseq (M' := SepProp.Satisfies (⌜?φ3⌝ ∗ (⌜?ψ3⌝ ∗ ?Y3))) (fun m hm => ?k1)
                (seg1_wpS_pure2 (fun hlen3 hb3 => ?k2))
              case k1 =>
                rw [seg1_out_pull] at hm
                exact hm
              case k2 =>
                have hb3' : rt1.toNat ≤ s3.regs.rdx.toBitVec.toNat ∧
                    s3.regs.rdx.toBitVec.toNat + 4 * xq1.length ≤ rt3.toNat := hb3
                have hres3' : s3.regs.rax.toBitVec.toNat = xr ∧ LiveE σ3.store xr ∧
                    ∀ f ∈ xq1, ∃ i ty, σ3.store.viewE? f = some (.fvar i ty) ∧ LiveE σ3.store ty := hres3
                clear hb3 hres3
                xrun hk
                · xend
                  refine ibXC.out_end T GiveUp.decline h14 h15 rfl hkept ?_
                  exact Satisfies.mono (by seg1Drop) hm
                have hxr : s3.regs.rax.toBitVec = BitVec.ofNat 64 xr := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, ← hres3'.1, Nat.mod_eq_of_lt (BitVec.isLt _)]
                have hX : (g.cqL + BitVec.ofNat 64 (4 * a.a.p.nP)).toNat = g.cqL.toNat + 4 * a.a.p.nP := by
                  have := g.rt.isLt
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                have hJ := seg1_join (X := g.cqL + BitVec.ofNat 64 (4 * a.a.p.nP)) (rt0 := g.rt)
                  (L := s1.regs.rdx.toBitVec) (rt1 := rt1) (Y := s3.regs.rdx.toBitVec) (hs := tq) hX hcq2
                  hb1'.1 hb1'.2 hb3'.1
                have hG : (ROCells a.a.R ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* g.e)) ∗ (s.regs.r12.toBitVec ↦₆₄ᵣ* g.cw) ⊢
                    ROCells a.a.R :=
                  SepProp.entails_trans (sepConj_mono_left (ro_give hinE')) (ro_give hinC')
                rw [hxr, hlen3]
                refine wpS_ent' (SepProp.entails_trans ?e1 (SepProp.entails_trans
                  (sepConj_mono_left (Q := ?F) (sepConj_mono hJ hG)) ?e2))
                  (hs2 _ ⟨g.hdr, g.e, g.cw, g.cq, g.cqL, (xq1, xr), s3.regs.rdx.toBitVec, g.hd, g.xargs, σ3, x3, φ3,
                    rt3⟩ ?hp2)
                case e1 => xent
                case e2 =>
                  delta M2 SegMem Room2 free8
                  dsimp only
                  try simp only [u32s]
                  xent
                case hp2 =>
                  obtain ⟨σa, σb, ds, cbody, hm1, hm2, hm3, hm4⟩ := hmod
                  have hext3' : σ2.store.Ext σ3.store := hext3
                  have hext3'_pk := hext3_pk
                  have hφ3' : φ3 ≤ φ2 := hφ3
                  have hφ1' : φ1 ≤ g.φ := hφ1
                  have hrt3' : rt1.toNat ≤ rt3.toNat := hrt3
                  have hgeo1' : IGeom T g.x x1 := hgeo1
                  have hgeo3' : IGeom T x2 x3 := hgeo3
                  have hext1' : g.σ.store.Ext σ1.store := hext1
                  have hext1'_pk := hext1_pk
                  refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
                    hinH, hsh, hinE, hel, hename, hetype, henidx, hinC, hcl, hcname, hctype, hcnF,
                    hrep3, IGeom.trans T (IGeom.trans T hgeo hgeo1') (IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2') hgeo3'),
                    hka3, ConLecheX86.Model.Store.Ext.trans hext (ConLecheX86.Model.Store.Ext.trans hext1' (ConLecheX86.Model.Store.Ext.trans hext2' hext3')),
                    Nat.le_trans hφ3' (Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ)), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ConLecheX86.Model.Store.Ext.trans hext1' (ConLecheX86.Model.Store.Ext.trans hext2' hext3')) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' (ConLecheX86.Model.Store.Ext.trans hext2' hext3') hext1'_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3' hext2'_pk hext3'_pk))),
                    Nat.le_trans hrt (Nat.le_trans hrt1' hrt3'), hroom3,
                    henv3.trans ((hgeo2'.2.2.1).trans (henv1.trans henvS))⟩,
                    ⟨σa, σb, g.σ, σ1, σ2, ds, cbody, (tq, tr), hm1, hm2, hm3, hm4, hM1, hM2, hM3⟩,
                    hcqn, fun f hf => ?_, hlen3, hres3'.2.1, hres3'.2.2, hcq1, ?_, ?_, hbnd⟩
                  · first | rfl | exact hdf
                  · obtain ⟨i, ty, hv, -⟩ := hcqfv f hf
                    exact (((seg1_live_of_view hv).ext hext1').ext hext2').ext hext3'
                  · show g.cqL.toNat + 4 * a.a.p.nP ≤ s3.regs.rdx.toBitVec.toNat
                    omega
                  · show s3.regs.rdx.toBitVec.toNat + 4 * (sc a.a).2 ≤ rt3.toNat
                    rw [← hlen3]; exact hb3'.2

end Seg1

end ConLecheX86.F2.Prove.F11.G2.SumCtor
