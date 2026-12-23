import ConLecheX86.F2.Prove.F11.G2.SumCtorCuts
import X86WP.Heap.Words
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F11.G2.SumCtorR3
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
open ConLecheX86.Prove.F11.G2.SumCtor (b0 b1 b2 b4 b5 b6 sms sc St zx wpS_ent' roAcc_rd ro_agree am_get_bind
  am_bind_ok am_bind_inv am_pure_inv am_pure_eq am_unwrap am_fail_ne viewApp_eq viewFVarTy_eq etag tagOf_eq
  tagOf_none getAppFn_ro getAppArgs_ro fvarTypeD_fvar structDomsB_ok r_doms_at16 r_doms_drop r_doms_hi)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section R3

variable [XHost] (T : TierI)

omit [XHost] in
/-- A free-variable node of the store image: inside the arena (below `2^32`), its units `h + 2`, `h + 3`
the index and the type (`u64At us (h + 2) = pack i ty`), the index below `2^32` (`Node.fits`). -/
theorem r_doms_fvar {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty : Handle} {i : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) :
    h + 4 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ u64At img.us (h + 2) = pack i ty ∧ i < 2 ^ 32 := by
  have hn : st.node? h = some (.e (.fvar i ty)) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hn; cases hv; exact hn
    · exact nomatch hv
  obtain ⟨ent, he, hen⟩ : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e (.fvar i ty) := by
    unfold Store.node? at hn
    cases hh : st.nodes[h]? with
    | none => rw [hh] at hn; exact nomatch hn
    | some ent => rw [hh] at hn; exact ⟨ent, rfl, by simpa using hn⟩
  have hs := hok.wf2.span h ent he
  have hf := (hok.arena.node h ent he).2
  have hfit := hok.wf2.fits h ent he
  rw [hen] at hs hf hfit
  have ht := hok.wf2.top_le
  have hc := hok.wf2.cap_le
  have hl := hok.arena.len
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at hs
  simp only [Node.fits, decide_eq_true_eq] at hfit
  refine ⟨?_, ?_, hf, hfit⟩
  · simp only [Handle] at hs ht hl ⊢; omega
  · omega

set_option maxHeartbeats 4000000 in
theorem r_doms_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcr : (constsResolveK T nd).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (a : IArgs T SumA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((sumC T nd).Outcome 0 a R ra t) (.doms g) := by
  xenter hk
  obtain ⟨hb, hrbx, hjF, htake, hdone⟩ := hpre
  have hb' := hb
  obtain ⟨htsp, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh, hinE, hel,
    hnidx, hinC, hcl, hnF, hpm, hxq, hcq, hxa, hext0, hext9, hrep, hgeo, hka, hext, hφ, hext_pk, hr1, hr2, hr3, hr4,
    hroom, henvB⟩ := hb'
  obtain ⟨-, hra, ⟨hRacc, -⟩, harea⟩ := id hacc
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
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
  have hpm' := hpm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlx, hlc, hlq, -⟩ := hpm'
  have hinC' : InRO a.a.R s.regs.r12.toBitVec g.st.cw := by rw [hr12]; exact hinC
  have hrc : RdOK s.regs.r12.toBitVec (8 * g.st.cw.length) := roAcc_rd hRacc hinC'
  have hcl1 : 1 < g.st.cw.length := by rw [hcl]; decide
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hrX : RdOK g.st.xqL (4 * (sc a.a).2) := by
    have := RdOK.of_wr (hwr.sub (g.st.xqL.toNat - a.rt.toNat) (4 * (sc a.a).2) (by
      have := hroom.le2; omega))
    rwa [show a.rt + BitVec.ofNat 64 (g.st.xqL.toNat - a.rt.toNat) = g.st.xqL by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := g.st.xqL.isLt; omega] at this
  have hlX : (u32s g.st.xq.1).length = (sc a.a).2 := by simp [u32s, hlq]
  have hnF32 : (sc a.a).2 < 2 ^ 32 := by rw [← hnF]; exact BitVec.isLt _
  have hnI32 : (sms a.a).nIdx < 2 ^ 32 := by rw [← hnidx]; exact BitVec.isLt _
  delta LoopMem
  refine wpS_conseq (fun m hm => Satisfies.mono (r_doms_at16 (ro_take hinC')) hm) ?_
  xrun hk
  case ht.h =>
    have heq : s.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.cw.getD 1 0#64 >>> 0)) := by
      assumption
    have hjn : g.j = (sc a.a).2 := by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.ushiftRight_zero, zx] at h1
      have e1 : (lo32 g.st.cw 1).toNat = (BitVec.setWidth 32 (g.st.cw.getD 1 0#64)).toNat := rfl
      omega
    xcut (.idx ⟨g.st, 0, g.σ, g.x, g.φ⟩)
    · refine ⟨hb, rfl, Nat.zero_le _, htake, g.σ, ?_, ?_⟩
      · have hd : @DoneF RState T.I a.fe g.st.xq.1 g.st.σ9 g.st.xq.1.length g.σ := by
          rw [hlq, ← hjn]; exact hdone
        exact @DoneF.last RState T.I a.fe g.st.xq.1 g.st.σ9 g.σ hd
      · exact @DoneI.zero RState T.I a.fe (g.st.xargs.drop a.a.p.nP) g.σ
    · delta LoopMem
      dsimp only
      refine Satisfies.mono (r_doms_at16 (ro_give hinC')) ?_
      xsep hm
    · show (sms a.a).nIdx - 0 < 2 ^ 62 + ((sc a.a).2 - g.j)
      omega
  case h.h.hf.h =>
    have hne : (s.regs.rbx.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.cw.getD 1 0#64 >>> 0))) =
        false := by assumption
    have hjn : g.j < (sc a.a).2 := by
      have h0 : s.regs.rbx.toBitVec ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (g.st.cw.getD 1 0#64 >>> 0)) := by
        simpa using hne
      have h1 : s.regs.rbx.toBitVec.toNat ≠ (BitVec.setWidth 32 (g.st.cw.getD 1 0#64)).toNat := by
        intro h; apply h0; apply BitVec.eq_of_toNat_eq; rw [BitVec.ushiftRight_zero, zx]; exact h
      have e1 : (lo32 g.st.cw 1).toNat = (BitVec.setWidth 32 (g.st.cw.getD 1 0#64)).toNat := rfl
      omega
    have hjn' : s.regs.rbx.toBitVec.toNat < (u32s g.st.xq.1).length := by rw [hlX]; omega
    have hrX' : RdOK g.st.xqL (4 * (u32s g.st.xq.1).length) := by rw [hlX]; exact hrX
    xrun hk
    have hjl : g.j < g.st.xq.1.length := by omega
    obtain ⟨fi, fty, hvf9, hlty9⟩ := hxq _ (List.getElem_mem hjl)
    have hwf : g.σ.store.WF := hrep.1.wf
    have hvf : g.σ.store.viewE? (g.st.xq.1[g.j]'hjl) = some (.fvar fi fty) := hext9.viewE? hvf9
    have hlty : LiveE g.σ.store fty := LiveE.ext hext9 hlty9
    obtain ⟨hsp3, hlen, hw1, hfi⟩ := r_doms_fvar hrep.1 hvf
    have hf32 : g.st.xq.1[g.j]'hjl < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf (by unfold LiveE; rw [hvf]; rfl)
    have hty32 : fty < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hlty
    have hgd : (u32s g.st.xq.1).getD s.regs.rbx.toBitVec.toNat 0#32 = BitVec.ofNat 32 (g.st.xq.1[g.j]'hjl) := by
      simp only [u32s, List.getD_eq_getElem?_getD, List.getElem?_map, hrbx, List.getElem?_eq_getElem hjl,
        Option.map_some, Option.getD_some]
    have hrax : (BitVec.setWidth 64 ((u32s g.st.xq.1).getD s.regs.rbx.toBitVec.toNat 0#32)).toNat =
        g.st.xq.1[g.j]'hjl := by
      rw [hgd, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32,
        Nat.mod_eq_of_lt (Nat.lt_trans hf32 (by decide))]
    have hcell : (BitVec.setWidth 64 ((u32s g.st.xq.1).getD s.regs.rbx.toBitVec.toNat 0#32)).toNat + 3 <
        g.x.img.us.length := by rw [hrax]; simp only [Handle] at hsp3 ⊢; omega
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15, hB]
    have hBw : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hB']; exact hka.1.2.1
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    rw [← hB']
    xrun hk
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
    xcallK hcr with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨fty⟩⟩ : KArgs T.V E1) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [hB']
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, hlty⟩
      have hu := (ConLecheX86.Prove.Store.u64At_pack hw1 hfi hty32).2
      have hv := ConLecheX86.Prove.Store.unit_val hu hty32
      first
        | exact hv
        | (rw [hrax]; exact hv)
        | (simp only [hrax]; exact hv)
    case hrep => exact hrep
    case hn => exact hφa
    case htop => exact hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 22 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hrv : s1.regs.rax.toBitVec.toNat = v.toNat := hres1
      have hc1 : @constsResolveFFastF2 RState T.I a.fe fty g.σ = .ok (v, σ1) := hM1
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      case ht =>
        xend
        exact ibXC.out_end T GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept (r_doms_drop hm)
      case h.hf.h =>
        have hnz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
        have hv : v = true := by
          cases v with
          | true => rfl
          | false =>
            exfalso
            have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrv]; rfl)
            rw [h0] at hnz
            simp at hnz
        subst hv
        have hvI : (T.I.store g.σ).viewE? (g.st.xq.1[g.j]'hjl) = some (.fvar fi fty) := by
          rw [T.store_eq]; exact hvf
        have hd1 := @DoneF.step RState T.I a.fe g.st.xq.1 g.st.σ9 g.σ σ1 g.j hjl hdone fi fty hvI hc1
        xcut (.doms ⟨g.st, g.j + 1, σ1, x1, φ1⟩)
        · refine ⟨⟨htsp, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh,
            hinE, hel, hnidx, hinC, hcl, hnF, hpm, hxq, hcq, hxa, hext0, hext9.trans hext1, hrep1,
            IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1, hext.trans hext1,
            Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hr1, hr2, hr3, hr4, hroom, hgeo1.2.2.1.trans henvB⟩, ?_,
            (show g.j + 1 ≤ (sc a.a).2 by omega), htake, hd1⟩
          · first | rfl | exact hdf
          · show (s.regs.rbx.toBitVec + 1#64).toNat = g.j + 1
            rw [BitVec.toNat_add, hrbx]; simp only [BitVec.toNat_ofNat]; omega
        · delta LoopMem
          dsimp only
          refine Satisfies.mono (r_doms_at16 (ro_give hinC')) ?_
          xsep hm
        · show 2 ^ 62 + ((sc a.a).2 - (g.j + 1)) < 2 ^ 62 + ((sc a.a).2 - g.j)
          omega

end R3

end ConLecheX86.F2.Prove.F11.G2.SumCtor
