import ConLecheX86.F2.Prove.F7.IotaRecBFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 4000000 in
theorem r_cp {k : Nat} (hk : XInfixAt code k) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hpl, hax, hi,
    hbx, htk, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hnl : NL g = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).length := ConLecheX86.Prove.F7.IotaRecB.nl_fire hpl
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht.h =>
    rename_i heq _
    have hiN : i = NL g := by
      have := congrArg BitVec.toNat heq; omega
    have htk' : hs g.lvs = ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htk; exact htk
    have hfl : ∀ rl ∈ x.a.rules, FireLive x.σ.store rl.fire := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hrl : g.rl ∈ x.a.rules := List.mem_of_find?_eq_some hMB.2.2.1
    xcut (.sub g (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire) 0)
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩,
        by first | trivial | omega, by first | trivial | rfl, hnl.symm, by first | exact htk' | simp [htk'], ?_, ?_, hrun⟩
      · exact fun p hp => ConLecheX86.Prove.F7.IotaRecB.decodeL_isSome_ext hext (ConLecheX86.Prove.F7.IotaRecB.fireLive_lvls (hfl g.rl hrl) p hp)
      · intro v hv; simp [hs] at hv
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [← hbp]
      xsep hm
    · omega
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hru : RuleAt g.aws g.alim g.rw g.rl := hMB.2.1
    obtain ⟨-, -, -, -, hfa⟩ := hru
    obtain ⟨hf0, hflim, hfv⟩ := ConLecheX86.Prove.F7.IotaRecB.fire_at hfa hpl
    have hs17 : slot g.fr 17 = x.a.base + BitVec.ofNat 64 (8 * fld (g.aws.getD (g.rw + 1) 0) 32 32) := by
      rw [hFrB.2.1, fireOf, ConLecheX86.Prove.F7.IotaRec.fireAddr, if_neg (by omega)]
    obtain ⟨hRA, -, -⟩ := hra
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    rw [← henv] at hRA
    obtain ⟨hlimA, hwA, hgA, hEA⟩ := area_split hRA hrep.2.2.1.1 (henv ▸ haccx.2.2.1)
    have he : s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64 =
        x.a.base + BitVec.ofNat 64 (8 * (fld (g.aws.getD (g.rw + 1) 0) 32 32 + 1)) + BitVec.ofNat 64 (4 * i) := by
      rw [hax, hs17]; bv_omega
    have hrd : RdOK (s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 :=
      ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he (by omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he)
      (fun hr => ?_)
    have h18' : g.fr.getD 18 0#64 = g.lb := h18
    have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
    have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; have := g.mb.isLt; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hu32 := fld_lt (g.aws.getD (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1 + i / 2) 0#64) (32 * (i % 2)) 32
    refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs)
      (v := BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)) (by xent) hk4 (by omega)
      (by omega)) (fun hw => ?_)
    xrun hk
    have hmb := g.mb.isLt
    have hlt : u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i < 2 ^ 32 := by
      unfold u32At; exact hu32
    have hvn : (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)).toNat =
        (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire)[i]'(by omega) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hfv i (by omega)
    have hi4 : 4 * i / 4 = i := by omega
    rw [hi4]
    have hil : i < g.lvs.length := by omega
    have htk2 : hs ((g.lvs.set i (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))).take
        (i + 1)) = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).take (i + 1) := by
      rw [hs_take_set hil, htk, hvn, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.cp { g with lvs := (g.lvs.set i
      (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))) } (i + 1))
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩,
        ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩, hpl, hax,
        by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', htk2, hrun⟩
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
      rw [← hbp]
      xsep hm
    · omega

set_option maxHeartbeats 4000000 in
theorem r_lp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd ≤ 65536)
    (hml : (mkLParamRK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hpl, hi, hbx,
    hlv, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, -⟩, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hT0
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hnl : NL g = g.cvj.lps.length := ConLecheX86.Prove.F7.IotaRecB.nl_plain hpl
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht.h =>
    rename_i heq _
    have hiN : i = NL g := by
      have := congrArg BitVec.toNat heq; omega
    have htk' : g.lvs.take i = g.lvs := List.take_of_length_le (by omega)
    have hwf : g.σc.store.WF := hrep.1.wf
    have hr2 : theRun W K n x x.σ = SR W K n x g (hs g.lvs) 0 [] g.σc := by
      rw [hrun]; unfold LR SR; rw [lp_end (by omega), htk']
    xcut (.sub g (hs g.lvs) 0)
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩,
        by first | trivial | omega, by first | trivial | rfl, by simp [hs, hlvs], by first | trivial | rfl,
        ?_, ?_, by first | exact hr2 | simpa using hr2⟩
      · intro p hp
        rw [htk'] at hlv
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlv p hp)
        exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv
      · intro v hv; simp [hs] at hv
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [← hbp]
      xsep hm
    · omega
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hil : i < g.cvj.lps.length := by omega
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    obtain ⟨ws, lim, o, hCj, hok, hlimw, hwA, hgA, hEA⟩ :=
      crec_split (henv ▸ hMB.1) hrep.2.2.1.1 (henv ▸ hacc.2.2.1)
    obtain ⟨ho6, -, hLA, -, -⟩ := hok
    obtain ⟨hpL, -, hLi⟩ := hLA
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.1.2.1
    have h10 : g.fr.getD 10 0#64 = g.baseJ := hFrB.1.2.2.1
    have he1 : g.fr.getD 9 0#64 + 12#64 = g.baseJ + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (4 * 3) := by
      rw [h9, hCj] <;> bv_omega
    have hrd1 : RdOK (g.fr.getD 9 0#64 + 12#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he1 (by omega) (by omega)
    have hp32 : u32At ws o 3 < 2 ^ 32 := by unfold u32At; exact fld_lt _ _ _
    have hpf : u32At ws o 3 = fld (ws.getD (o + 1) 0) 32 32 := rfl
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he1)
      (fun hr1 => ?_)
    generalize hpv : u32At ws o 3 = pv at hr1 hp32 hpf
    have hH := lp_Hide.mk (And.intro hIn0 (And.intro hFrB (And.intro hMB (And.intro hMB2 (And.intro hlim (And.intro h12 (And.intro hmn (And.intro hK (And.intro hus (And.intro husl (And.intro hspl (And.intro h18 (And.intro h19 (And.intro hlvs (And.intro hlbm (And.intro hpl (And.intro hi (And.intro hbx (And.intro hlv (And.intro hrun (And.intro hT (And.intro hbp (And.intro hsp (And.intro h14 (And.intro h15 (And.intro hdf (And.intro hkept (And.intro hal (And.intro hlo (And.intro hsf (And.intro hrep (And.intro hgeo (And.intro hext (And.intro hφ (And.intro hext_pk (And.intro hfr (And.intro hfe (And.intro hra (And.intro hS (And.intro hB (And.intro hregs (And.intro hφt (And.intro hslack (And.intro hacc (And.intro harea (And.intro hlimt (And.intro hfbn (And.intro hnl (And.intro hne (And.intro hiN (And.intro hil (And.intro henv (And.intro hCj (And.intro ho6 (And.intro hpL (And.intro hLi (And.intro hlimw (And.intro hwA (And.intro hgA (And.intro hEA (And.intro h9 (And.intro h10 (And.intro he1 (And.intro hp32 (And.intro hpv hpf)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    clear hpf hpv hp32 he1 h10 h9 hEA hgA hwA hlimw hLi hpL ho6 hCj henv hil hiN hne hnl hfbn hlimt harea hacc hslack hφt hregs hB hS hra hfe hfr hext_pk hφ hext hgeo hrep hsf hlo hal hkept hdf h15 h14 hsp hbp hT hrun hlv hbx hi hpl hlbm hlvs h19 h18 hspl husl hus hK hmn h12 hlim hMB2 hMB hFrB hIn0
    xrun hk
    obtain ⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl, hspl, h18, h19, hlvs, hlbm, hpl, hi, hbx, hlv, hrun, hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra, hS, hB, hregs, hφt, hslack, hacc, harea, hlimt, hfbn, hnl, hne, hiN, hil, henv, hCj, ho6, hpL, hLi, hlimw, hwA, hgA, hEA, h9, h10, he1, hp32, hpv, hpf⟩ := hH.out
    clear hH
    clear hr1 hrd1
    generalize hq : BitVec.setWidth 64 (BitVec.ofNat 32 pv) = q
    have hqn : q.toNat = pv := by rw [← hq]; exact ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hp32
    have hbs := s.regs.rbx.toBitVec.isLt
    have hpL' : pv + listWords g.cvj.lps.length ≤ lim := by rw [hpf]; exact hpL
    unfold listWords at hpL'
    have he2 : g.fr.getD 10 0#64 + q * 8#64 + s.regs.rbx.toBitVec * 4#64 + 4#64 =
        g.baseJ + BitVec.ofNat 64 (8 * pv) + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [h10]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hqn, hbx]
      omega
    have hrd2 : RdOK (g.fr.getD 10 0#64 + q * 8#64 + s.regs.rbx.toBitVec * 4#64 + 4#64) 4 :=
      ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he2 (by omega) (by omega)
    have hv2 : u32At ws pv (i + 1) = g.cvj.lps[i] := by rw [hpf]; exact hLi i hil
    have hv32 : g.cvj.lps[i] < 2 ^ 32 := by rw [← hv2]; unfold u32At; exact fld_lt _ _ _
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he2)
      (fun hr2 => ?_)
    xrun hk
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
    have hσ1 : g.σ₁.store.Ext g.σc.store := hMB.2.2.2.2.2.2.2.2.2.2.1
    have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
    have hmb := g.mb.isLt
    have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
    have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
    have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have h18' : g.fr.getD 18 0#64 = g.lb := h18
    have hil' : i < g.lvs.length := by omega
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hi4 : 4 * i / 4 = i := by omega
    xcallK2 hml with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨g.cvj.lps[i]⟩ : N1)) (frame := F1)
    case F1 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        (((ConLecheX86.Prove.Store.pointsToWords32 g.lb g.lvs ∗
        memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, emp_sepConj]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ConLecheX86.Prove.F7.IotaRec.isName_ext hσ1 (hmn.2.2 _ (List.getElem_mem _))⟩
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws pv (i + 1)))).toNat = g.cvj.lps[i]
      rw [hv2]; exact ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hv32
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 v σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, emp_sepConj]
      have hax : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hvl : (σ2.store.viewL? v).isSome := hres1.2
      have hvw : v < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRecB.lp_viewL_lt32 hrep2.1.wf hvl
      have hvv : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hvw
      refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec)
        (by xent) hk4 (by omega) (by omega)) (fun hw => ?_)
      xrun hk
      rw [hi4]
      have hst : LR W K n x g i (hs (g.lvs.take i)) g.σc =
          LR W K n x g (i + 1) (hs (g.lvs.take i) ++ [v]) σ2 := by
        unfold LR; exact lp_step hil hm1
      have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
      have htk2 : hs ((g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1)) =
          hs (g.lvs.take i) ++ [v] := by
        rw [hs_take_set hil', hvv]
      xcut (.lp { g with xc := x2, σc := σ2, φc := φ2, lvs := g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec) }
        (i + 1))
      · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩,
          hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hlim, h12, hmn, hK, hext2.viewLs? hus, husl⟩,
          ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩, hpl,
          by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', ?_, ?_⟩
        · rw [htk2]
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (hlv w hw)
          · rw [List.mem_singleton.1 hw]; exact hvl
        · rw [htk2, hrun, hst]; rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm
      · omega

omit [XHost] in
theorem sb_nl_lt32 {rl : RecRuleH} {L : List Handle} {ws ws' : List (BitVec 64)} {lim lim' f p : Nat}
    (hfa : FireAt ws lim f rl.fire) (hL : ListAt ws' lim' p L) : recFireLevelCountH rl L < 2 ^ 32 := by
  unfold recFireLevelCountH
  cases h : rl.fire with
  | plain => rw [← hL.2.1]; unfold u32At; exact fld_lt _ _ _
  | levels lvls => rw [h] at hfa; show lvls.length < 2 ^ 32; rw [← hfa.2.2.2.1]; exact fld_lt _ _ _
  | nested lvls pins => rw [h] at hfa; show lvls.length < 2 ^ 32; rw [← hfa.2.2.2.1]; exact fld_lt _ _ _

omit [XHost] in
/-- The comparand buffer given back as free bytes: its cells and its padding are the bytes up to `mb`. -/
theorem sb_buf_region {lb mb : BitVec 64} {cs : List (BitVec 32)} (hm : lb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = mb.toNat)
    (h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length) :
    (ConLecheX86.Prove.Store.pointsToWords32 lb cs ∗
      memRegion (lb + BitVec.ofNat 64 (4 * cs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length)) ⊢
      memRegion lb (mb.toNat - lb.toNat) := by
  have hmb := mb.isLt
  rw [show mb.toNat - lb.toNat = 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) by omega,
    memRegion_split lb (4 * cs.length) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) (by omega)]
  exact sepConj_mono (ConLecheX86.Prove.F7.IotaRecB.sb_words32_region lb cs (by omega)) (SepProp.entails_refl _)

/-- A run from an address written another way. -/
theorem sb_runs_at {a b : Int64} (h : a = b) {s : MachineData} {T : MachineState → Prop} (r : Runs b s T) : Runs a s T := h ▸ r

set_option maxHeartbeats 4000000 in
theorem r_sub {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd ≤ 65536)
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hica : (ConLecheX86.F2.Prove.F7.IotaB.iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_case_at"))
    (hD : ∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (hC : ∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ps : List Handle) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hi, hbx, hpsl,
    hdrop, hpsd, htk, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨-, -, -, -, hφn, hφt, -, -⟩, -⟩, -, -⟩ := hT0
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have henv : g.xc.env = x.x.env := hgeo.2.2.1
  have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
  have hmb := g.mb.isLt
  have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
  have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
  have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
      s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
  obtain ⟨hlsT, hlsT2, hus32, husl32, hlsc, hlsH, hlsD⟩ := lsnode hrep.1 hus
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hpi : i < ps.length := by omega
    have hil : i < g.lvs.length := by omega
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hrb : RdOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := RdOK.of_wr hwb
    have hi4 : 4 * i / 4 = i := by omega
    have hli : (g.lvs.getD i 0#32).toNat = ps[i] := ConLecheX86.Prove.F7.IotaRecB.sb_drop_get hdrop hil hpi
    refine wpS_rd (MemRd.of_words32_in (a := g.lb) (vs := g.lvs) (by xent) hk4 (by omega) (by omega))
      (fun hr => ?_)
    xrun hk
    obtain ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩ := hfe
    obtain ⟨⟨q, hq25, hqH⟩, hs26⟩ := hFrB.2.2
    have hn' : ILA.n ⟨.env x.a.base q, .arena (x.a.us + 4), x.a.cv.lps, g.usL, ps[i]⟩ = x.a.cv.lps.length := by
      simp only [ILA.n]; rw [husl, Nat.min_self]
    xcallKX2 hls with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
      (⟨.env x.a.base q, .arena (x.a.us + 4), x.a.cv.lps, g.usL, ps[i]⟩ : ILA)) (frame := F1)
    case F1 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        (((ConLecheX86.Prove.Store.pointsToWords32 g.lb g.lvs ∗
        memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, ILA.xcells, KLoc.cells, emp_sepConj]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact h14t
    case h15 => rw [h15]; exact h15t
    case hregs =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hpsd _ (List.getElem_mem _)⟩
      · show g.fr.getD 25 0#64 = x.a.base + BitVec.ofNat 64 (4 * q)
        exact hq25
      · show s.regs.r15.toBitVec + g.fr.getD 2 0#64 * 4#64 + 16#64 =
          s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.a.us + 4))
        have h2 : (g.fr.getD 2 0#64).toNat = x.a.us := hs2
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h2]
        omega
      · show (g.fr.getD 26 0#64).toNat = _
        rw [hn']; exact hs26
      · show (BitVec.setWidth 64 (g.lvs.getD (4 * i / 4) 0#32)).toNat = ps[i]
        rw [hi4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]
        exact hli
      · intro v hv
        exact hlsD v (List.mem_of_mem_take hv)
    case hxi =>
      refine ⟨?_, ?_⟩
      · show ConLecheX86.F2.Prove.F7.KLoc.Holds g.xc.img g.xc.env (ILA.n _) x.a.cv.lps (KLoc.env x.a.base q)
        rw [hn', henv]; exact hqH
      · show ConLecheX86.F2.Prove.F7.KLoc.Holds g.xc.img g.xc.env (ILA.n _) g.usL (KLoc.arena (x.a.us + 4))
        rw [hn', ← husl]; exact hlsH _
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact haccx.of_geom hgeo
    case hxacc => exact ⟨trivial, trivial⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 v σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, ILA.xcells, KLoc.cells, emp_sepConj]
      have hax : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hvl : (σ2.store.viewL? v).isSome := hres1.2
      have hv32 : v < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRecB.sb_viewL_lt32 hrep2.1.wf hvl
      have hvv : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hv32
      refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec)
        (by xent) hk4 (by omega) (by omega)) (fun hw => ?_)
      xrun hk
      rw [hi4]
      have hst : SR W K n x g ps i (hs (g.lvs.take i)) g.σc =
          SR W K n x g ps (i + 1) (hs (g.lvs.take i) ++ [v]) σ2 := by
        unfold SR; exact sub_step hpi hm1
      have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
      have htk2 : hs ((g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1)) =
          hs (g.lvs.take i) ++ [v] := by
        rw [hs_take_set hil, hvv]
      xcut (.sub { g with xc := x2, σc := σ2, φc := φ2, lvs := g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec) }
        ps (i + 1))
      · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩, hra⟩,
          hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hlim, h12, hmn, hK, hext2.viewLs? hus, husl⟩,
          ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩,
          by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', hpsl,
          by rw [hs_drop_set]; exact ConLecheX86.Prove.F7.IotaRecB.sb_drop_succ hdrop,
          fun p hp => ConLecheX86.Prove.F7.IotaRecB.decodeL_isSome_ext hext2 (hpsd p hp), ?_, ?_⟩
        · rw [htk2]
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (htk w hw)
          · rw [List.mem_singleton.1 hw]; exact hvl
        · rw [htk2, hrun, hst]; rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm
      · omega
  case ht.h =>
    rename_i heq af
    have hiN : i = NL g := by have := congrArg BitVec.toNat heq; omega
    have hmnI : IsName g.σc.store g.induct := ConLecheX86.Prove.F7.IotaRec.isName_ext hMB.2.2.2.2.2.2.2.2.2.2.1 hmn.2.1
    have hC1 := hMB.1
    rw [← henv] at hC1
    obtain ⟨ws, lim, o, hCj, hok, hlimw, hwA, hgA, hEA⟩ := crec_split hC1 hrep.2.2.1.1 (henv ▸ haccx.2.2.1)
    have hfa := hMB.2.1.2.2.2.2
    have hnl32 : NL g < 2 ^ 32 := sb_nl_lt32 (L := g.cvj.lps) hfa hok.2.2.1
    have hind : u32At ws o 5 = g.induct := hok.2.2.2.2.2.1
    have hind32 : g.induct < 2 ^ 32 := by rw [← hind]; unfold u32At; exact fld_lt _ _ _
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.1.2.1
    have he : g.fr.getD 9 0#64 + 20#64 = g.baseJ + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (4 * 5) := by
      rw [h9, hCj] <;> bv_omega
    have hrd : RdOK (g.fr.getD 9 0#64 + 20#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he (by have := hok.1; omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _))
      (by have := hok.1; omega) he) (fun hr => ?_)
    xrun hk
    have htkA : ∀ v ∈ hs g.lvs, (g.σc.store.viewL? v).isSome := by
      rw [List.take_of_length_le (by omega)] at htk; exact htk
    xcallK2 hica with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
      (⟨⟨false, g.induct, g.lb, g.lvs⟩, g.fr.getD 5 0#64⟩ : ConLecheX86.F2.Prove.F7.IotaB.CaseD)) (frame := F2)
    case F2 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        ((memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, ConLecheX86.F2.Prove.F7.IotaB.caseSigD, BufCells]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact h14t
    case h15 => rw [h15]; exact h15t
    case hregs =>
      refine ⟨⟨rfl, ?_, ?_, ?_, hmnI, ?_, ?_, ?_, ?_⟩, rfl⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws o 5))).toNat = g.induct
        rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 (by rw [hind]; exact hind32), hind]
      · show g.fr.getD 18 0#64 = g.lb
        exact h18'
      · show s.regs.r12.toBitVec.toNat = g.lvs.length
        rw [h12, hlvs]
      · show g.lb.toNat % 4 = 0
        rw [← hspl]; omega
      · show g.lb.toNat + 4 * g.lvs.length < 2 ^ 64
        omega
      · show g.lvs.length < 2 ^ 32
        omega
      · intro v hv
        exact htkA v.toNat (List.mem_map_of_mem hv)
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact haccx.of_geom hgeo
    case hxacc =>
      show RdOK g.lb (4 * g.lvs.length)
      refine RdOK.of_wr (harea.2.2.within ?_)
      have := x.lo.isLt
      rw [BitVec.toNat_sub]
      omega
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 b σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, ConLecheX86.F2.Prove.F7.IotaB.caseSigD, BufCells]
      have hb : s1.regs.rax.toBitVec.toNat = b.toNat := hres1
      have hs5 : (g.fr.getD 5 0#64).toNat = x.a.d := hfe.2.2.2.2.1
      have hcase : iotaCase3HF2 x.fe x.e (K x.fe n x.e) x.a.d false g.induct (hs g.lvs) g.σc = .ok (b, σ2) := by rw [← hs5]; exact hm1
      have hend' : SR W K n x g ps i (hs (g.lvs.take i)) g.σc = AL W K n x g (hs g.lvs) g.σc := by
        rw [List.take_of_length_le (by omega)]; unfold SR AL; rw [sub_end (by omega)]
      have hbr := sb_buf_region (lb := g.lb) (mb := g.mb) (cs := g.lvs) (by rw [hlvs]; exact hlbm)
        (by rw [hlvs]; exact hr16)
      have hcmp : ∀ v ∈ hs g.lvs, (σ2.store.viewL? v).isSome := fun v hv => ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (htkA v hv)
      xstep
      ·
        rename_i hz
        obtain rfl := ConLecheX86.Prove.F7.IotaRecB.sb_b_false hb hz
        have hrd : theRun W K n x x.σ = RD W x { g with xc := x2, σc := σ2, φc := φ2 } σ2 := by
          rw [hrun, hend']; unfold AL; rw [afterL_false hcase]; rfl
        refine exit_runs (fun m hm => runs_trans (hD { g with xc := x2, σc := σ2, φc := φ2 } _ ?_)
          (fun st h => Runs.done (Or.inl h)))
        refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩, hFrB.1, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hmn,
          by show g.sp.toNat ≤ g.mb.toNat; rw [hspl]; omega, hlim, hrd, ?_⟩
        show m ⊨ InMem W x R ra t { g with xc := x2, σc := σ2, φc := φ2 }
          (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)
        simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
        rw [← hbp, hspl]
        rw [hsp, hspl] at hm
        exact SepProp.Satisfies.mono (ConLecheX86.Prove.F7.IotaRecB.sb_mono_frame (by xent) hbr (by xent)) hm
      ·
        rename_i hz
        obtain rfl := ConLecheX86.Prove.F7.IotaRecB.sb_b_true hb hz
        have hrc : theRun W K n x x.σ = RC W K n x { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs } σ2 := by
          rw [hrun, hend']; unfold AL; rw [afterL_true hcase]; rfl
        refine wpS_nil (fun m hm => ?_)
        refine sb_runs_at (b := ccAddr k) (by unfold ccAddr ccOff; simp only [List.length_append, Nat.add_assoc]) ?_
        refine runs_trans (hC { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs } _ ?_)
          (fun st h => Runs.done (Or.inl h))
        refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩, hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hmn,
          hspl, hlim, h12, h18, h19, hlvs, rfl, hcmp, hext2.viewLs? hus, husl, by rw [hlvs]; exact hlbm, hrc, ?_⟩
        show m ⊨ InMem W x R ra t { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs }
          (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)
        simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm

end Cuts

end ConLecheX86.F2.Prove.F7.IotaRecB
