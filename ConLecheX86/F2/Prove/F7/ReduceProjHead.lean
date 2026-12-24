import ConLecheX86.F2.Prove.F7.ReduceProj
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.Spine2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- The head region: the tag test, the projection table of `sn` read in place, the level count; `none` on every
miss. -/
theorem r_head {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ1 : RState) (φ1 : Nat) (e' : Handle) (cur : Nat)
    (acc : List Handle) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.head x1 σ1 φ1 e' cur acc) := by
  xenter hk
  obtain ⟨⟨hmid, hdx, hax, hfn, hargs, hlc, hbd⟩, hna0⟩ := hpre
  have hmid0 := hmid
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep1, hgeo1, hext1,
    hφ1, hext1_pk, hm1', hlv1, hbx, h12, h13, vn, hvn1⟩ := hmid
  have hok1 := hrep1.1
  have hwf1 := hok1.wf
  have hacc1 := hacc.of_geom hgeo1
  have hRd : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  have henv : F2.Prove.Env.EnvRep σ1.store x.fe x1.img x1.env := hrep1.2.2.1.1
  have heA : EnvAcc x1.env := hacc1.2.2.1
  obtain ⟨hwE0, hwE1, hwE2, hwE3⟩ := heA
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc1.1.1
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hwS
  have hcur32 := hlc.lt32 hwf1
  have he'32 := hlv1.lt32 hwf1
  have he'N : @LT.lt Nat _ e' (2 ^ 32) := he'32
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlc
  obtain ⟨htag, hfl, hone, hspan, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok1 hv
  have hdx' : s.regs.r9.toBitVec.toNat + 3 ≤ x1.img.us.length := by omega
  have hdi' : s.regs.rdi.toBitVec.toNat + 5 < x1.img.us.length := by
    rw [hbx]; exact ConLecheX86.F2.Prove.Env.name_word_lt hok1 hvn1
  have hL : x1.img.us.length ≤ 2 ^ 32 := hok1.arena.len ▸ hok1.wf2.cap_le
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have hR2 : ∀ B : BitVec 64, (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S B x1.env =
      EnvCells x.S x1.env := fun _ => rfl
  simp only [BodyMem, KCells, StoreCells2, hR2, EnvCells]
  rw [← h14, ← h15]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; omega)) (by decide)
  xstep 8
  rotate_right 1
  ·
    have h4 := ‹BitVec.setWidth 8 (x1.img.us.getD _ 0#32) = 4#8›
    rw [hdx] at h4
    have ht4 := tag8_is hok1.arena hv (by decide) h4
    obtain ⟨kk, us, rfl⟩ : ∃ kk us, v = .const kk us := by
      cases v <;> simp [tagOf] at ht4 <;> exact ⟨_, _, rfl⟩
    have hnz : (x1.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hbx] at hnz
    have hne : nw x1.img.us x.a.sn ≠ 0 := by rw [nw_eqU]; exact u32_neU hnz
    obtain ⟨kc, c, hc, hoff, hfind, -, htab⟩ := findTableV_of_nw henv hvn1 rfl hne
    have hcrec := henv.crec kc c _ hc hoff
    have hetl := henv.et_le
    have hcap := henv.ews_cap
    have hb : nw x1.img.us x.a.sn + 6 ≤ x1.env.ews.length := by have := hcrec.1; omega
    have ho32 := nw_ltU x1.img.us x.a.sn
    have hoN : (BitVec.ofNat 64 (nw x1.img.us x.a.sn)).toNat = nw x1.img.us x.a.sn := ofNat_toNat32 ho32
    rw [hbx, sw_nwU]
    xstep 6
    rotate_right 1
    ·
      have hk4 : BitVec.setWidth 8 (x1.env.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x1.img.us x.a.sn) * 8#64) / 8)
          0#64) = 4#8 := by assumption
      have hc5 : (BitVec.setWidth 32 (x1.env.ews.getD ((BitVec.ofNat 64 (nw x1.img.us x.a.sn) * 8#64 + 40#64).toNat / 8)
          0#64) == 0#32) = false := by assumption
      rw [idx_o ho32] at hk4
      rw [idx_o5 ho32] at hc5
      have hkind : kindOf x1.env.ews (nw x1.img.us x.a.sn) = 4 := sw8_eq hk4
      have hc5' : c5Of x1.env.ews (nw x1.img.us x.a.sn) ≠ 0 := sw32_ne hc5
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hc5'⟩)] at htab
      have hin := henv.tables_in kc c _ hc hoff hkind hc5'
      have hpb : c5Of x1.env.ews (nw x1.img.us x.a.sn) + 2 ≤ x1.env.ews.length := by
        unfold tableWords at hin; omega
      have hp32 := lo32_lt (x1.env.ews.getD (nw x1.img.us x.a.sn + 5) 0#64)
      have hpN : (BitVec.ofNat 64 (c5Of x1.env.ews (nw x1.img.us x.a.sn))).toNat = c5Of x1.env.ews (nw x1.img.us x.a.sn) :=
        ofNat_toNat32 hp32
      rw [idx_o5 ho32, sw_c5]
      xstep 5
      rotate_right 1
      ·
        have hlt : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (x1.env.ews.getD (BitVec.ofNat 64 (c5Of x1.env.ews (nw x1.img.us x.a.sn))).toNat 0#64 >>> 32))) = true := by
          assumption
        rw [hpN] at hlt
        have hi : x.a.i < (tableAt x1.env.ews (c5Of x1.env.ews (nw x1.img.us x.a.sn)) c).numFields := by
          have := ult_hi hlt; rw [h12] at this; exact this
        have hfpv : x.fe.findProjV σ1.store x.a.sn x.a.i =
            some ((tableAt x1.env.ews (c5Of x1.env.ews (nw x1.img.us x.a.sn)) c).entryH x.a.i) := by
          rw [findProjV_eq, htab]; simp only [hi, ↓reduceIte]
        obtain ⟨hql, hq0, -⟩ := hcrec.2.2.1
        have hq32 : ConLecheX86.Prove.Store.fld (x1.env.ews.getD (nw x1.img.us x.a.sn + 1) 0#64) 32 32 < 2 ^ 32 :=
          Nat.mod_lt _ (by decide)
        generalize hq : ConLecheX86.Prove.Store.fld (x1.env.ews.getD (nw x1.img.us x.a.sn + 1) 0#64) 32 32 = q
          at hql hq0 hq32
        have hqlt : q < x1.env.ews.length := by unfold listWords at hql; omega
        have hqN : (BitVec.ofNat 64 q).toNat = q := ofNat_toNat32 hq32
        have hX : BitVec.setWidth 64 (BitVec.setWidth 32 (x1.env.ews.getD (nw x1.img.us x.a.sn + 1) 0#64 >>> 32)) =
            BitVec.ofNat 64 q := by
          apply BitVec.eq_of_toNat_eq
          rw [sw_hi, hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hq32 (by decide))]
        rw [hoN, hX]
        xrun hk
        xcut (.hit ⟨x1, σ1, φ1, e', tableAt x1.env.ews (c5Of x1.env.ews (nw x1.img.us x.a.sn)) c,
          c5Of x1.env.ews (nw x1.img.us x.a.sn)⟩ cur acc)
        · refine ⟨⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep1, hgeo1,
            hext1, hφ1, hext1_pk, hm1', hlv1, hfpv, hi, rfl, rfl, rfl, hpb⟩, ⟨?_, h12, ?_⟩, h13, hdx, hax, hfn, hargs,
            hlc, hbd, kk, us, hv⟩
          · show x1.env.eb + BitVec.ofNat 64 (c5Of x1.env.ews (nw x1.img.us x.a.sn)) * 8#64 = _
            rw [mul8]
            rfl
          · first
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (x1.env.ews.getD _ 0#64))).toNat = _
               rw [sw_low]
               first | rw [idx_o hq32] | rw [hqN] | skip
               exact hq0)
            | (simp only [sw_low, idx_o hq32, hqN]; exact hq0)
        · simp only [BodyMem, KCells, StoreCells2, hR2, EnvCells]
          rw [← h14, ← h15]
          xsep hm
        all_goals (show @LT.lt Nat _ (2 ^ 41) (2 ^ 42 + cur); omega)
      ·
        have hge : s.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32
            (x1.env.ews.getD (BitVec.ofNat 64 (c5Of x1.env.ews (nw x1.img.us x.a.sn))).toNat 0#64 >>> 32))) = false := by
          assumption
        rw [hpN] at hge
        have hi : ¬x.a.i < (tableAt x1.env.ews (c5Of x1.env.ews (nw x1.img.us x.a.sn)) c).numFields := by
          have := ult_hi_false hge; rw [h12] at this; exact this
        have hfpv : x.fe.findProjV σ1.store x.a.sn x.a.i = none := by
          rw [findProjV_eq, htab]; simp only [hi, ↓reduceIte]
        xrun hk
        xend
        refine ret_out W K none σ1 x1 φ1 hsp rfl hdf hbp hkept
          ⟨run_none hm1' hfpv, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
        simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2, EnvCells]
        rw [← h14, ← h15]
        xent
    ·
      have hk4 : (BitVec.setWidth 8 (x1.env.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw x1.img.us x.a.sn) * 8#64) / 8)
          0#64) == 4#8) = false := by assumption
      rw [idx_o ho32] at hk4
      have hkind : kindOf x1.env.ews (nw x1.img.us x.a.sn) ≠ 4 := sw8_ne hk4
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hkind h.1))] at htab
      have hfpv : x.fe.findProjV σ1.store x.a.sn x.a.i = none := by rw [findProjV_eq, htab]
      xrun hk
      xend
      refine ret_out W K none σ1 x1 φ1 hsp rfl hdf hbp hkept
        ⟨run_none hm1' hfpv, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2, EnvCells]
      rw [← h14, ← h15]
      xent
    ·
      have hc5 : BitVec.setWidth 32 (x1.env.ews.getD ((BitVec.ofNat 64 (nw x1.img.us x.a.sn) * 8#64 + 40#64).toNat / 8)
          0#64) = 0#32 := by assumption
      rw [idx_o5 ho32] at hc5
      have hc5' : c5Of x1.env.ews (nw x1.img.us x.a.sn) = 0 := sw32_eq hc5
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 hc5'))] at htab
      have hfpv : x.fe.findProjV σ1.store x.a.sn x.a.i = none := by rw [findProjV_eq, htab]
      xrun hk
      xend
      refine ret_out W K none σ1 x1 φ1 hsp rfl hdf hbp hkept
        ⟨run_none hm1' hfpv, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2, EnvCells]
      rw [← h14, ← h15]
      xent
  ·
    have h4f := ‹(BitVec.setWidth 8 (x1.img.us.getD _ 0#32) == 4#8) = false›
    rw [hdx] at h4f
    have ht4 := tag8_not hok1.arena hv (by decide) h4f
    have hna : ∀ f a, v ≠ .app f a := by rintro f a rfl; exact hna0 f a hv
    have hnc : ∀ kk us, v ≠ .const kk us := by rintro kk us rfl; exact ht4 rfl
    have hfnh : Red.appFnS σ1.store e' = some cur := by
      rw [hfn, ConLecheX86.Prove.F5.Spine.appFnS_other hv hna]
    xrun hk
    xend
    refine ret_out W K none σ1 x1 φ1 hsp rfl hdf hbp hkept
      ⟨run_notconst0 hm1' hfnh hv hnc, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2, EnvCells]
    rw [← h14, ← h15]
    xent
  ·
    have h4 := ‹BitVec.setWidth 8 (x1.img.us.getD _ 0#32) = 4#8›
    have hz : x1.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hbx] at hz
    have h0 : nw x1.img.us x.a.sn = 0 := by rw [nw_eqU]; exact u32_eqU hz
    have hfpv : x.fe.findProjV σ1.store x.a.sn x.a.i = none := by
      rw [findProjV_eq, findTableV_of_nw_zero henv h0]
    xrun hk
    xend
    refine ret_out W K none σ1 x1 φ1 hsp rfl hdf hbp hkept
      ⟨run_none hm1' hfpv, rfl, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, hR2, EnvCells]
    rw [← h14, ← h15]
    xent

end Region

end ConLecheX86.F2.Prove.F7.ReduceProj
