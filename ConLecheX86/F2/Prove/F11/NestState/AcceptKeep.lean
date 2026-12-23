import ConLecheX86.F2.Prove.F11.NestState.Accept
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestSt.Accept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc nsOut NfsChain GrpRO)

variable (T : TierI) [XHost]

/-- **A give-up of `ib_nest_accept_group`** at the keep-env contract: `ibKWC.out_end`, whose `ends` are
`ibC`'s. Stated as `accept_out_end` is, so that the goal's state fixes `st` before the arguments are
elaborated. -/
theorem accept_out_endK {x : IArgs T AGArgs} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ F) :
    (acceptKC T).Outcome 0 x F ra t ⟨st, pc⟩ := by
  simp only [acceptKC]
  exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T ha h14 h15 hdf hkept hm

set_option maxHeartbeats 8000000 in
/-- **The entry region, with the env image kept.** -/
theorem r_entryK {k : Nat} (hk : XInfixAt acceptCode k)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T AGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((acceptKC T).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hgle⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ := id hargs
  obtain ⟨hka, hra, hnsacc, harea⟩ := id hacc
  rw [pre_eq]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 from by rw [h14]]
  xnormt
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  xrun hk
  case ht =>
    xend
    exact accept_out_endK T ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf
      hkept (end_any hm (by xent))
  rename_i hult
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult; exact hult
  have h72 : x.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim; omega
  have h80 : x.lo.toNat + 80 ≤ s.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlim; omega
  simp only [KeyRO]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun kw => wpS_pureL fun hkw => ?_
  simp only [GrpRO]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun gws => wpS_pureL fun hgw => ?_
  rw [show NsCells x.a.C x.a.ns = (∃∗ kh, ∃∗ ah, ∃∗ nh, ∃∗ nn, NsOpen x.a.C kh ah nh nn x.a.ns) from rfl]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun kh => wpS_sepExists fun ah => wpS_sepExists fun nh =>
    wpS_sepExists fun nn => ?_
  rw [← hsp', frame72 h72, region24_words]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  refine wpS_sepExists fun w0 => wpS_sepExists fun w1 => wpS_sepExists fun w2 => ?_
  have hL3 : [w0, w1, w2].length = 3 := rfl
  have hrdK : RdOK s.regs.rsi.toBitVec 24 := by rw [hsi]; exact hkw.2.2.2.2
  have hrdG : RdOK s.regs.rdx.toBitVec (8 + 8 * x.a.grp.length) := by
    have e : 8 + 8 * x.a.grp.length = 8 * (x.a.grp.length + 1) := by omega
    rw [hdx, e]; exact hgw.2.2.1
  have hkwl : kw.length = 3 := hkw.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  rw [← hsi, ← hdx]
  xnormt
  xrun hk
  xcut (.loop 0 kh ah nh nn x.rt (kw.getD 1 0#64)
    [putW w0 4 Width.W32 (BitVec.setWidth 32 (kw.getD 0 0#64 >>> 32)), kw.getD 1 0#64,
      putW (putW w2 0 Width.W32 (BitVec.setWidth 32 (kw.getD 2 0#64 >>> 0))) 4 Width.W32
        (BitVec.setWidth 32 (kw.getD 2 0#64 >>> 32))] gws)
  ·
    have hgl : x.a.grp.length < 2 ^ 64 := by have := hgw.2.2.2; omega
    refine ⟨⟨by rw [hsp'], hdi, by rw [hsp'], ?_, by simp [hdx], hsaved.2.2.2.2.1,
        hsaved.2.2.2.2.2, hdf, hkept⟩,
      ⟨Nat.zero_le _, ⟨rfl, ?_, rfl, ?_⟩, Nat.le_refl _, hroom⟩,
      ⟨by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
        ⟨hgw.1, hgw.2.1, by have := hgw.2.2.2; omega,
          by have e : 8 + 8 * x.a.grp.length = 8 * (x.a.grp.length + 1) := by omega
             rw [e]; exact hgw.2.2.1, hgw.2.2.2⟩, hrep, hφ, hlim, hsp' ▸ h80, hroom, hka, hra,
        hnsacc, hsp' ▸ harea, hsp' ▸ hal, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
    ·
      simp only [BitVec.toNat_ofNat, Nat.sub_zero]
      exact Nat.mod_eq_of_lt hgl
    ·
      show (BitVec.setWidth 32 (putW w0 4 Width.W32 _ >>> 32)).toNat = x.a.k.lvls
      rw [hi32_putW_hi]; exact hkw.2.2.1
    ·
      show (BitVec.setWidth 32 (putW (putW w2 0 Width.W32 _) 4 Width.W32 _)).toNat = x.a.k.ds.length
      rw [lo32_putW_lo_hi, show (kw.getD 2 0#64 >>> 0) = kw.getD 2 0#64 from by simp]
      exact hkw.2.2.2.1
  ·
    rw [hsp', h14, hsi, hdx, hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1] at hm
    simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at hm
    have hm2 := sat_keyRO_hs (A := x.a.K) (k := x.a.k) (dsp := kw.getD 1 0#64)
      hkw.1 hkw.2.1 hkw.2.2.1 hkw.2.2.2.1 hkw.2.2.2.2 rfl (by xent) hm
    simp only [LoopMem, KnotWords, LimitCell, FuelCell, TowerCell, GrpOpen, nsAt_zero, memRegion_zero,
      emp_sepConj, Nat.sub_self, roomBytes_zero, sepConj_emp]
    xsep hm2
  ·
    have hgl : x.a.grp.length < 2 ^ 64 := by have := hgw.2.2.2; omega
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
/-- **The loop region, with the env image kept.** -/
theorem r_loopK {k : Nat} (hk : XInfixAt acceptCode k)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T AGArgs) (hrb : 0 < x.rb.toNat) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (kh ah nh nn rti dsp : BitVec 64) (kws gws : List (BitVec 64)) :
    (cuts T x R ra t).Region ((acceptKC T).Outcome 0 x R ra t)
      (.loop i kh ah nh nn rti dsp kws gws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix⟩ := hpre
  have hneed := hfix.need
  have hrsplt := t.regs.rsp.toBitVec.isLt
  have h72 : (t.regs.rsp.toBitVec - 72#64).toNat = t.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [LoopMem]
  xrun hk
  case ht.h =>
    rename_i heq
    have h120 : s.regs.r12.toBitVec.toNat = 0 := by rw [heq]; rfl
    have hile := hok.ile
    have hi : i = x.a.grp.length := by omega
    have ht72 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; bv_omega
    have e48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; bv_omega
    have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; bv_omega
    have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hsp]; bv_omega
    have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; bv_omega
    have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [hsp]; bv_omega
    obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 72) (by omega)
    have hsr' : RdOK s.regs.rsp.toBitVec 80 := by rw [hsp]; exact hsr
    rw [ht72]
    xnormt
    xrun hk
    xend
    have hks : keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i
        = nestAcceptGroup x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys := keysAt_all _ _ _ _ (by omega)
    have hkl : 8 * kws.length = 24 := by rw [hok.fields.1]
    rw [acceptKC]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret T (nsAt x.a i) x.σ x.x x.φ rti ?_ ?_ ?_ ?_ ?_ rfl ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht72]; bv_omega
    · first | rfl | exact hdf
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · exact hkept
    · refine ⟨?_, trivial, hfix.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl _), hfix.acc, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, hok.rtle, hok.room⟩
      simp only [nsAt, hks]
      rfl
    · have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono (GrpOpen_RO hfix.grp)
              (sepConj_mono (NsOpen_NsCells _ _ _ _ _ _)
                (sepConj_mono (words64_region _ kws (by rw [hok.fields.1]; omega))
                  (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
                    (sepConj_mono (pointsTo64_memRegion _ _)
                      (sepConj_mono (pointsTo64_memRegion _ _)
                        (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))))))) hm
      rw [hkl] at hm2
      replace hm2 := (Satisfies.mono (show _ ⊢ HsRO dsp x.a.k.ds ∗ _ by xent) hm2).drop_left
      simp only [acceptSig, AGArgs.cells, ConLecheX86.Prove.F11.Nest.nsOutR]
      rw [frame72 (show x.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat by omega), ← hsp,
        e48, e32, e24, e16, e8, ht72]
      xsep hm2
  case h.hf =>
    rename_i hne
    have hgl : gws.length = x.a.grp.length := hfix.grp.len
    have hkl3 : kws.length = 3 := hok.fields.1
    have hne' : s.regs.r12.toBitVec ≠ 0#64 := beq_eq_false_iff_ne.1 hne
    have hr12 : s.regs.r12.toBitVec.toNat ≠ 0 := fun h => hne' (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hile := hok.ile
    have hlt : i < x.a.grp.length := by omega
    obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 80) (by omega)
    have hr80 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 80 := by
      rw [hsp]; bv_omega
    have hsr' : RdOK (s.regs.rsp.toBitVec - 8#64) 88 := by rw [hr80]; exact hsr
    have hsw' : WrOK (s.regs.rsp.toBitVec - 8#64) 88 := by rw [hr80]; exact hsw
    have hbpsp : s.regs.rbp.toBitVec = s.regs.rsp.toBitVec := by rw [hbp, hsp]
    have hkw : WrOK s.regs.rbp.toBitVec 24 := by rw [hbpsp]; exact hsw'.within (by bv_omega)
    have hkr : RdOK s.regs.rbp.toBitVec 24 := RdOK.of_wr hkw
    have hnsw : WrOK (s.regs.rbx.toBitVec + 88#64) 32 := by rw [hbx]; exact hfix.nsacc
    have hnsr : RdOK (s.regs.rbx.toBitVec + 88#64) 32 := RdOK.of_wr hnsw
    have hgrd : RdOK s.regs.r13.toBitVec 4 := by
      have h0 := hfix.grp.rd.sub (8 + 8 * i) 4 (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← h13] at h0
    have hcell : ((x.a.G + 8#64) ↦₆₄ᵣ* gws) =
        (s.regs.r13.toBitVec ↦₆₄ᵣ gws.getD i 0#64) ∗
          (((x.a.G + 8#64) ↦₆₄ᵣ* gws.take i) ∗
            ((s.regs.r13.toBitVec + 8#64) ↦₆₄ᵣ* gws.drop (i + 1))) := by
      rw [h13, WordList.wordsRO_cell (x.a.G + 8#64) gws i (by omega)]
    simp only [GrpOpen, NsOpen]
    rw [hcell]
    rw [show ((t.regs.rsp.toBitVec - 72#64) ↦₆₄* kws) = (s.regs.rbp.toBitVec ↦₆₄* kws) from by
      rw [hbp]]
    rw [show ((x.a.C + 88#64) ↦₆₄ kh) = ((s.regs.rbx.toBitVec + 88#64) ↦₆₄ kh) from by rw [hbx]]
    rw [memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec - 72#64) (n := 8) (by omega)]
    xrun hk
    rw [← hr80]
    have hfacts : KIKw.facts ⟨kh, (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).toList.reverse,
        s.regs.rbp.toBitVec,
        kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64))),
        keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1, dsp⟩ := by
      refine ⟨by rw [List.length_set]; exact hkl3, ?_, ?_, ?_, hkr, ?_⟩
      · show (lo32 (kws.set 0 _) 0).toNat = (x.a.grp[i]).1
        rw [lo32, getD_set_eq _ _ _ _ (by omega), ConLecheX86.Prove.Walk.lo_putW0]
        exact (hfix.grp.ent i hlt).1
      · show (hi32 (kws.set 0 _) 0).toNat = x.a.k.lvls
        rw [hi32, getD_set_eq _ _ _ _ (by omega), ConLecheX86.Prove.Walk.hi_putW0]
        exact hok.fields.2.1
      · show (lo32 (kws.set 0 _) 2).toNat = x.a.k.ds.length
        rw [lo32, ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (show (0 : Nat) ≠ 2 by omega)]
        exact hok.fields.2.2.2
      · rw [ConLecheX86.Prove.Walk.getD_set_ne _ _ _ (show (0 : Nat) ≠ 1 by omega)]
        exact hok.fields.2.2.1
    xcallHe (keyIn_lent_meets hki) with
      (⟨kh, (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).toList.reverse, s.regs.rbp.toBitVec,
        kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64))),
        keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1, dsp⟩ : KIKw) (frame := F1)
    case hd => omega
    case hal =>
      have h16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
        rw [hsp, h72]; have := hfix.al; omega
      exact h16
    case hdf => first | rfl | exact hdf
    case hargs => exact ⟨⟨rfl, rfl⟩, hfacts⟩
    case hacc => trivial
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hsr'.within (by bv_omega), hsw'.within (by bv_omega)⟩
    case hend => intro ra' a' s' hg _; exact hg.elim
    case hmem =>
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (HsRO_dup dsp x.a.k.ds))))))))) ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_left (KChain_dup kh
                (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).toList.reverse))))))))))))))))) ?_
      simp only [lendC, keyInKwC]
      xent
    case hret =>
      intro s1 hres
      have hrax : s1.regs.rax.toBitVec =
          (if (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).contains
            (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) then 1#64 else 0#64) := by
        rw [← chain_contains]; exact hres
      xrun hk
      ·
        rename_i hz
        have hc : (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).contains
            (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) = false := by
          cases hcon : (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).contains
              (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) with
          | false => rfl
          | true =>
            simp only [hcon] at hrax
            simp at hrax
            rw [hrax] at hz
            first
              | (revert hz; decide)
              | simp at hz
              | (revert hz; simp)
        have hkeep : keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys (i + 1)
            = (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).push
              (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) := by
          rw [keysAt_succ _ _ _ _ hlt, hc]; simp
        have hS : s.regs.r14.toBitVec = x.S := by rw [h14, hfix.S]
        have hracc2 : IbRoomAcc s.regs.r14.toBitVec rti x.rl := by
          rw [hS]; exact roomAcc_mono hfix.racc hok.rtle hok.room.le2
        have h16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
          rw [hsp, h72]; have := hfix.al; omega
        xcallHe hia with (⟨x.rb, rti, x.rl⟩ : AllocArgs) (frame := F2)
        case hd => first | decide | omega
        case hmem =>
          simp only [ibAllocC, callEntry_regs_r14, memRegion_zero, emp_sepConj]
          rw [hS]
          xnormt
          xent
        case hal => exact h16
        case hdf => first | rfl | exact hdf
        case hargs => exact hok.room
        case hacc =>
          first
            | exact hracc2
            | (show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec rti x.rl
               rw [F7.callEntry_r14]; exact hracc2)
            | (simp only [F7.callEntry_r14, callEntry_regs_r14]; exact hracc2)
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact ⟨hsr'.within (by bv_omega), hsw'.within (by bv_omega)⟩
        case hend =>
          intro ra' a' s' hg hm'
          refine Runs.done (Or.inl ?_)
          first
            | (rw [acceptKC]; refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg ?_ ?_ hkept ?_)
            | refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg ?_ ?_ hkept ?_
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · fkdrop hm'
        case hret =>
          intro s2 hres2
          have hrax2 : s2.regs.rax.toBitVec = rti := hres2.1
          simp only [ibAllocC, callEntry_regs_r14, callEntry_regs_rdi, round8, memRegion_zero,
            emp_sepConj]
          simp only [sepConj_assoc]
          rw [sepConj_pure_left_comm]
          refine wpS_pureL fun hpost => ?_
          have hfit : 32 ≤ x.rl.toNat - rti.toNat := by
            first
              | exact hpost.1
              | simpa using hpost.1
              | (have := hpost.1; simp only [BitVec.toNat_ofNat] at this; omega)
          refine wpS_words_mid (k := 4) (by omega) fun cw hcw => ?_
          obtain ⟨c0, c1, c2, c3, rfl⟩ := list4 cw hcw
          rw [hS]
          simp only [lendC, keyInKwC, sepConj_emp]
          xnormt
          have hwr32 : WrOK s2.regs.rax.toBitVec 32 := by
            rw [hrax2]
            exact hracc2.2.2.2.within (by simp only [BitVec.sub_self, BitVec.toNat_ofNat]; omega)
          have hrd32 : RdOK s2.regs.rax.toBitVec 32 := RdOK.of_wr hwr32
          first
            | rw [show (rti ↦₆₄* [c0, c1, c2, c3]) = (s2.regs.rax.toBitVec ↦₆₄* [c0, c1, c2, c3]) from by
                rw [hrax2]]
            | skip
          xrun hk
          have hA : rti ≠ 0#64 := by
            intro h0
            have h1 : rti.toNat = 0 := by rw [h0]; rfl
            have h2 := hok.room.le1
            omega
          have hrdr : RdOK rti 32 := by rw [← hrax2]; exact hrd32
          obtain ⟨htop, hroom'⟩ := room_alloc32 hok.room hfit
          have h12lt := s.regs.r12.toBitVec.isLt
          xcut (.loop (i + 1) rti ah nh nn (rti + 32#64) dsp
            (kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64)))) gws)
          · refine ⟨⟨hsp, hbx, hbp, ?_, ?_, h14, h15, (by first | rfl | exact hdf), hkept⟩,
              ⟨by omega, ⟨hfacts.1, hfacts.2.2.1, hfacts.2.2.2.2.2, hfacts.2.2.2.1⟩, ?_, hroom'⟩, hfix⟩
            · show (s.regs.r12.toBitVec - 1#64).toNat = x.a.grp.length - (i + 1)
              simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
              omega
            · show s.regs.r13.toBitVec + 8#64 = x.a.G + 8#64 + BitVec.ofNat 64 (8 * (i + 1))
              rw [h13, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
            · show x.rt.toNat ≤ (rti + 32#64).toNat
              rw [htop]; have := hok.rtle; omega
          ·
            rw [hrax2] at hm
            simp only [List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero,
              List.getD_cons_succ] at hm
            have f2 : (lo32 [putW (putW c1 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64 >>> 32)),
                (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64,
                putW (putW c3 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64 >>> 32))] 0).toNat
                = (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1).cname := by
              show (BitVec.setWidth 32 (putW (putW c1 0 Width.W32 _) 4 Width.W32 _)).toNat = _
              rw [lo32_put04]
              exact hfacts.2.1
            have f3 : (hi32 [putW (putW c1 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64 >>> 32)),
                (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64,
                putW (putW c3 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64 >>> 32))] 0).toNat
                = (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1).lvls := by
              show (BitVec.setWidth 32 (putW (putW c1 0 Width.W32 _) 4 Width.W32 _ >>> 32)).toNat = _
              rw [hi32_putW4]
              exact hfacts.2.2.1
            have f4 : (lo32 [putW (putW c1 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64 >>> 32)),
                (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64,
                putW (putW c3 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64 >>> 32))] 2).toNat
                = (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1).ds.length := by
              show (BitVec.setWidth 32 (putW (putW c3 0 Width.W32 _) 4 Width.W32 _)).toNat = _
              rw [lo32_put04]
              exact hfacts.2.2.2.1
            have f6 : [putW (putW c1 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64 >>> 32)),
                (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64,
                putW (putW c3 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64 >>> 32))].getD 1 0#64 = dsp := by
              show (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64 = dsp
              exact hfacts.2.2.2.2.2
            have hchain := sat_cell_chainR (k := keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1)
              (A := rti) (nx := kh) (dsp := dsp)
              (kw := [putW (putW c1 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 0 0#64 >>> 32)),
                (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 1 0#64,
                putW (putW c3 0 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64))) 4 Width.W32
                  (BitVec.setWidth 32 ((kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64)))).getD 2 0#64 >>> 32))])
              (ks := (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).toList.reverse)
              hA hrdr rfl f2 f3 f4 f6 (by xent) hm
            have hle2 : rti.toNat ≤ (rti + 32#64).toNat := by rw [htop]; omega
            have e32 : RoomBytes rti 32 = RoomBytes rti ((rti + 32#64).toNat - rti.toNat) := by
              rw [htop, Nat.add_sub_cancel_left]
            replace hchain := Satisfies.mono
              (show _ ⊢ (RoomBytes x.rt (rti.toNat - x.rt.toNat) ∗ RoomBytes rti 32) ∗ _ by xent) hchain
            rw [e32] at hchain
            replace hchain := Satisfies.mono
              (sepConj_mono_left (ConLecheX86.Prove.F11.Nest.roomSpan_join hok.rtle hle2)) hchain
            simp only [LoopMem, GrpOpen, NsOpen, nsAt, hkeep, push_reverse, memRegion_zero, emp_sepConj]
            rw [hcell]
            rw [show ((t.regs.rsp.toBitVec - 72#64) ↦₆₄* (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64))))) =
                (s.regs.rbp.toBitVec ↦₆₄* (kws.set 0 (putW (kws.getD 0 0#64) 0 Width.W32 (BitVec.setWidth 32 (gws.getD i 0#64))))) from by rw [hbp]]
            rw [show ((x.a.C + 88#64) ↦₆₄ rti) = ((s.regs.rbx.toBitVec + 88#64) ↦₆₄ rti) from by rw [hbx]]
            rw [memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec - 72#64) (n := 8) (by omega),
              show t.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 8#64 from by rw [hsp]]
            xsep hchain
          · omega
      ·
        rename_i hz
        have hc : (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).contains
            (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) = true := by
          cases hcon : (keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i).contains
              (keyOf x.a.k.lvls x.a.k.ds (x.a.grp[i]).1) with
          | true => rfl
          | false =>
            simp only [hcon] at hrax
            simp at hrax
            rw [hrax] at hz
            first
              | (revert hz; decide)
              | simp at hz
              | (revert hz; simp)
        have hkeep : keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys (i + 1)
            = keysAt x.a.k.lvls x.a.k.ds x.a.grp x.a.ns.keys i := by
          rw [keysAt_succ _ _ _ _ hlt, hc]; simp
        have h12lt := s.regs.r12.toBitVec.isLt
        xrun hk
        xcut (.loop (i + 1) kh ah nh nn rti dsp
          (kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64)))) gws)
        · refine ⟨⟨hsp, hbx, hbp, ?_, ?_, h14, h15, (by first | rfl | exact hdf), hkept⟩,
            ⟨by omega, ⟨hfacts.1, hfacts.2.2.1, hfacts.2.2.2.2.2, hfacts.2.2.2.1⟩, hok.rtle, hok.room⟩,
            hfix⟩
          · show (s.regs.r12.toBitVec - 1#64).toNat = x.a.grp.length - (i + 1)
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          · show s.regs.r13.toBitVec + 8#64 = x.a.G + 8#64 + BitVec.ofNat 64 (8 * (i + 1))
            rw [h13, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
        · simp only [LoopMem, GrpOpen, NsOpen, nsAt, hkeep, memRegion_zero, emp_sepConj]
          rw [hcell]
          rw [show ((t.regs.rsp.toBitVec - 72#64) ↦₆₄*
              (kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64))))) =
              (s.regs.rbp.toBitVec ↦₆₄*
              (kws.set 0 (putW (kws.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (gws.getD i 0#64))))) from by
            rw [hbp]]
          rw [show ((x.a.C + 88#64) ↦₆₄ kh) = ((s.regs.rbx.toBitVec + 88#64) ↦₆₄ kh) from by rw [hbx]]
          rw [memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec - 72#64) (n := 8) (by omega),
            show t.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 8#64 from by rw [hsp]]
          simp only [lendC, keyInKwC, sepConj_emp] at hm
          xsep hm
        · omega

theorem accept_meets_keep_code {k : Nat} (hk : XInfixAt acceptCode k)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun
      | .entry => r_entryK T hk hki hia x R ra t
      | .loop i kh ah nh nn rti dsp kws gws =>
          r_loopK T hk hki hia x hargs.2 R ra t i kh ah nh nn rti dsp kws gws)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem ib_nest_accept_group_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group") := by
  replace hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k := ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk
  rw [code_split] at hk
  exact accept_meets_keep_code T hk.append_right.append_left hki hia

end ConLecheX86.F2.Prove.F11.NestSt.Accept
