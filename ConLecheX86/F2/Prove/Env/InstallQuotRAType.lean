import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Prove.Env.InstallQuotReads
import ConLecheX86.F2.Roots.SetNW
import ConLecheX86.Prove.Env.InstallQuotRA
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt
open ConLecheX86.Prove.Env.InstallQuot (D topAddr Copied TypeWords envWith thm0_of_crec rz_of_crec
  ra_code ra_q0 ra_q1 ra_q2 ra_q3 ra_q4 ra_meas0 ra_any_of ra_name_node ra_live_lt ra_split ra_Keep ra_split_app
  ra_agree ra_lm ra_lm_length ra_typewords)

/-! ## The entry: the dispatch on the slot code -/

variable [XHost]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨htop, hsi⟩ := hpre
  have hbase := htop.2.2.1
  xrun hk
  all_goals first
    | (xcut .type
       case pre => exact ⟨htop, ra_q0 (ra_code hsi (n := 0) (by decide) (by assumption))⟩
       case mem => exact hm
       all_goals exact ra_meas0)
    | (xcut .ctor
       case pre => exact ⟨htop, ra_q1 (ra_code hsi (n := 1) (by decide) (by assumption))⟩
       case mem => exact hm
       all_goals exact ra_meas0)
    | (xcut .sound
       case pre => exact ⟨htop, ra_q4 (ra_code hsi (n := 4) (by decide) (by assumption))⟩
       case mem => exact hm
       all_goals exact ra_meas0)
    | (xcut .recA
       case pre =>
         have hq := ra_q2 (ra_code hsi (n := 2) (by decide) (by assumption))
         refine ⟨htop, Or.inl hq, ?_⟩
         rw [hq]; rfl
       case mem => exact hm
       all_goals exact ra_meas0)
    | (xcut .recA
       case pre =>
         have hq := ra_q3 (ra_code hsi (n := 3) (by decide) (by assumption))
         refine ⟨htop, Or.inr hq, ?_⟩
         rw [hq]; rfl
       case mem => exact hm
       all_goals exact ra_meas0)
    | skip
  xend
  obtain ⟨h14, h15, hdf, hkept⟩ := hbase
  exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, ra_any_of (by xent) hm⟩

omit [XHost] in
/-- Name word 0: the name is not declared. -/
theorem ra_undeclared {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {h : Handle} {v : NodeN}
    (hr : EnvRep st (EnvV.ofT E wk) img e) (hn : st.node? h = some (.n v)) (h0 : nw img.us h = 0) :
    E.declared st h = false := by
  have hd : st.declOf h = 0 := ((hr.word h v hn).1).2 h0
  show (EnvT.findH st E h).isSome = false
  delta EnvT.findH
  rw [hd]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem r_type {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) .type := by
  xenter hk
  obtain ⟨htop, hq⟩ := hpre
  have htop' := htop
  obtain ⟨hsp, hsaved, ⟨h14, h15, hdf, hkept⟩, hal, hdi, hst, hacc, hstk⟩ := htop'
  have hsa := hacc.1
  obtain ⟨⟨hSw, hBw, hT1, hT2, hT3⟩, hVa, ⟨hEw, hOw, hMw, hRw⟩, ⟨-, hDw, hBlw⟩, hHr⟩ := hacc
  have hr : x.r = .quotDecl x.q x.cv := by
    rcases hst.kind with h | ⟨h, -⟩
    · exact h
    · rw [hq] at h; cases h
  have hrcd := hst.rcd
  rw [hr, hq] at hrcd
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hw3⟩ := hrcd
  obtain ⟨b, ps, -, -, hdn, hdt⟩ := hit_parts hst.img.wf hst.hit
  obtain ⟨vn, hvn⟩ := ra_name_node hdn
  have hty32 : x.cv.type < 2 ^ 32 :=
    ra_live_lt hst.img.wf (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hdt]; rfl))
  have hnw := name_word_lt hst.img hvn
  have hWN : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.cv.name * 4#64 + 16#64) 4 := by
    rw [h15]
    exact (hsa.nodes hst.img).nm hvn (by rw [BitVec.toNat_ofNat]; have := hst.img.wf2.cap_le; have := hst.img.arena.len; simp only [Handle] at hnw; omega)
  have hjl := hst.jlt
  have hdg := hst.dgeom
  have hdiN : s.regs.rdi.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have henv := hst.env
  have het_le := henv.et_le
  have hews32 := (Nat.le_of_lt henv.ews_cap)
  have heb := henv.eb_geom
  delta Cells CellsAt StoreCells2 EnvCells ConLecheX86.Prove.F1.Decl.DeclCells at hmem ⊢
  rw [ra_split x.e.eb x.e.ews x.e.et het_le]
  rw [← h14] at hSw hVa hHr ⊢
  rw [← h15] at hBw ⊢
  obtain ⟨nm, hnm⟩ : ∃ n : Nat, x.cv.name = n := ⟨_, rfl⟩
  rw [hnm] at hWN
  have hnw2 : nm + 5 < x.img.us.length := hnm ▸ hnw
  have hi1 : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = nm := by
    simp only [BitVec.toNat_setWidth]; rw [← hnm, ← hname]; omega
  have he1 : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat = 8 * (4 * x.j + 1) := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have he12 : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat = 8 * (4 * x.j + 1) + 4 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha1 : RdOK (s.regs.rdi.toBitVec + 8#64) 4 := RdOK.within hDw (by rw [he1]; omega)
  have ha12 : RdOK (s.regs.rdi.toBitVec + 12#64) 4 := RdOK.within hDw (by rw [he12]; omega)
  have hi12a : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi12b : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat % 8 = 4 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨lo, hlo⟩ : ∃ n : Nat, (x.d.dw.getD (4 * x.j + 1) 0#64).toNat / 2 ^ 32 = n := ⟨_, rfl⟩
  have hlo32 : lo < 2 ^ 32 := by
    have := (x.d.dw.getD (4 * x.j + 1) 0#64).isLt; omega
  have hloE : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> 32)) =
      BitVec.ofNat 64 lo := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hlo] at hlps
  have hlpsb : lo + (x.cv.lps.length + 2) / 2 ≤ x.d.top := hlps.1
  have htopb := hst.top_le
  have hlo64 : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨p, hpd⟩ : ∃ n : Nat, x.cv.lps.length = n := ⟨_, rfl⟩
  have hu0 : (x.d.bw.getD lo 0#64).toNat % 2 ^ 32 = p := by
    have h0 : (x.d.bw.getD (lo + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 = x.cv.lps.length := hlps.2.1
    rw [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    omega
  have hpE : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD lo 0#64)) = BitVec.ofNat 64 p := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hp32 : p < 2 ^ 32 := by omega
  have hwlE : (BitVec.ofNat 64 p + 2#64) >>> 1 = BitVec.ofNat 64 ((p + 2) / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hszE : BitVec.ofNat 64 ((p + 2) / 2) + 8#64 = BitVec.ofNat 64 ((p + 2) / 2 + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hetE : BitVec.ofNat 64 (8 * x.e.et) >>> 3 = BitVec.ofNat 64 x.e.et := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hroomE : (BitVec.ofNat 64 (8 * x.e.ews.length) - BitVec.ofNat 64 (8 * x.e.et)) >>> 3 =
      BitVec.ofNat 64 (x.e.ews.length - x.e.et) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hAE : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64)) = BitVec.ofNat 64 nm := by
    apply BitVec.eq_of_toNat_eq; rw [hA, BitVec.toNat_ofNat]; omega
  have hwl64 : (BitVec.ofNat 64 ((p + 2) / 2)).toNat = (p + 2) / 2 := by rw [BitVec.toNat_ofNat]; omega
  have hlo_lt : lo < x.d.bw.length := by omega
  have hdrop : (x.e.ews.drop x.e.et).length = x.e.ews.length - x.e.et := List.length_drop
  have hi16a : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat / 8 = 4 * x.j + 2 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi16b : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat % 8 = 0 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hi8b : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat % 8 = 0 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  replace htop := ra_Keep.intro htop
  replace hq := ra_Keep.intro hq
  replace hsp := ra_Keep.intro hsp
  replace hsaved := ra_Keep.intro hsaved
  replace h14 := ra_Keep.intro h14
  replace h15 := ra_Keep.intro h15
  replace hdf := ra_Keep.intro hdf
  replace hkept := ra_Keep.intro hkept
  replace hal := ra_Keep.intro hal
  replace hst := ra_Keep.intro hst
  replace hstk := ra_Keep.intro hstk
  replace hT1 := ra_Keep.intro hT1
  replace hT2 := ra_Keep.intro hT2
  replace hT3 := ra_Keep.intro hT3
  replace hVa := ra_Keep.intro hVa
  replace hOw := ra_Keep.intro hOw
  replace hMw := ra_Keep.intro hMw
  replace hRw := ra_Keep.intro hRw
  replace hHr := ra_Keep.intro hHr
  replace hr := ra_Keep.intro hr
  replace hw0 := ra_Keep.intro hw0
  replace hname := ra_Keep.intro hname
  replace hlps := ra_Keep.intro hlps
  replace hty := ra_Keep.intro hty
  replace hw3 := ra_Keep.intro hw3
  replace hdn := ra_Keep.intro hdn
  replace hdt := ra_Keep.intro hdt
  replace hvn := ra_Keep.intro hvn
  replace hty32 := ra_Keep.intro hty32
  replace hnw := ra_Keep.intro hnw
  replace henv := ra_Keep.intro henv
  replace hews32 := ra_Keep.intro hews32
  replace hnm := ra_Keep.intro hnm
  replace hlo := ra_Keep.intro hlo
  replace hlo32 := ra_Keep.intro hlo32
  replace hmem := ra_Keep.intro hmem
  replace hu0 := ra_Keep.intro hu0
  replace hlpsb := ra_Keep.intro hlpsb
  replace htopb := ra_Keep.intro htopb
  replace hpd := ra_Keep.intro hpd
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) he1 (by omega)) ha1)) WrM.reg32 ?_
  xnorm
  simp only [hAE]
  xstep 2
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14.get, h15.get, hdf.get, hkept.get⟩, ra_any_of (by xent) hm⟩
  rename_i hnz0
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (re_rd_hi (a := x.d.db) (ws := x.d.dw) 12 (4 * x.j + 1) (by xent) he12 (by omega)) ha12)) WrM.reg32 ?_
  xnorm
  simp only [hloE]
  xstep 2
  simp only [hlo64, hpE]
  xstep 10
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14.get, h15.get, hdf.get, hkept.get⟩, ra_any_of (by xent) hm⟩
  rename_i hroom0
  have hroomN : x.e.et + 6 + (p + 2) / 2 + 2 ≤ x.e.ews.length := by
    simp only [hwlE, hszE, hroomE, BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt,
      BitVec.toNat_ofNat] at hroom0
    omega
  simp only [hwlE, hszE, hroomE]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.e.eb) ∗
      ((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.et))) ∗
      ((x.e.eb + BitVec.ofNat 64 (8 * x.e.et)) ↦₆₄* List.drop x.e.et x.e.ews) ∗ (x.d.db ↦₆₄* x.d.dw))
    (by xent) (fun F0 hF0 => ?_)
  xstep 9
  refine ConLecheX86.F2.Store.Given.wpS_rd (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) he1 (by omega)) (fun _ => ?_)
  xstep 3
  have he16 : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat = 8 * (4 * x.j + 2) := by omega
  refine ConLecheX86.F2.Store.Given.wpS_rd (re_rd_lo (a := x.d.db) (ws := x.d.dw) 16 (4 * x.j + 2) (by xent) he16 (by omega)) (fun _ => ?_)
  xstep 15
  refine ConLecheX86.F2.Store.Given.wpS_rd (re_rd_lo (a := x.d.db) (ws := x.d.dw) 8 (4 * x.j + 1) (by xent) he1 (by omega)) (fun _ => ?_)
  xstep 1
  subst hF0
  simp only [hi1, hAE, hi16a, hetE, hwl64]
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_frame (A := X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ (x.d.bb ↦₆₄* x.d.bw))
    (by xent) (fun F0 hF0 => ?_)
  xstep 4
  xrun hk
  subst hF0
  simp only [hlo64, hpE]
  have hnm32 : nm < 2 ^ 32 := by rw [← hA]; simp only [BitVec.toNat_setWidth]; omega
  have hnm64 : (BitVec.ofNat 64 nm).toNat = nm := by rw [BitVec.toNat_ofNat]; omega
  have hsw32 : BitVec.setWidth 32 (BitVec.ofNat 64 x.e.et) = BitVec.ofNat 32 x.e.et := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hNW : setNW x.img.us x.cv.name x.e.et = x.img.us.set ((BitVec.ofNat 64 nm).toNat + 4)
      (BitVec.setWidth 32 (BitVec.ofNat 64 x.e.et)) := by
    rw [hnm64, hsw32, hnm.get, rd_setNW]
  have h1256 : x.e.eb + BitVec.ofNat 64 (8 * (x.e.et + 6 + (p + 2) / 2 + 2)) =
      x.e.eb + BitVec.ofNat 64 (8 * x.e.et) + BitVec.ofNat 64 ((p + 2) / 2 + 8) * 8#64 := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hlen1 : (x.e.ews.take x.e.et ++ ra_lm x.e.ews x.e.et p nm
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64)))).length = x.e.ews.length := by
    rw [List.length_append, List.length_take, ra_lm_length]; omega
  have hv2 : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64)) =
      BitVec.ofNat 64 x.cv.type := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [hty.get, Nat.mod_eq_of_lt hty32.get]
  xcut (.tcopy { x.img with us := setNW x.img.us x.cv.name x.e.et }
    (x.e.ews.take x.e.et ++ ra_lm x.e.ews x.e.et p nm
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64)))))
  case pre =>
    refine ⟨htop.get, hq.get, hr.get, rfl, ?_, ?_, ?_⟩
    · rw [hnm64] at hnz0
      have h0 := (ConLecheX86.F2.Prove.Env.LitRes.nw_eq_zero_iff x.img.us nm).mp hnz0
      rw [← hnm.get] at h0
      exact ra_undeclared henv.get hvn.get h0
    · rw [hpd.get]; omega
    · refine ⟨?_, rfl, ?_, ?_, ?_, ra_agree _ _ _ het_le, ?_, ?_, ?_⟩
      · have h8 : BitVec.ofNat 64 lo * 8#64 = BitVec.ofNat 64 (8 * lo) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
        show x.d.bb + BitVec.ofNat 64 lo * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x)
        rw [h8]; delta lpsOff; rw [hlo.get]
      · show (BitVec.ofNat 64 p + 1#64).toNat = x.cv.lps.length + 1
        rw [hpd.get, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      · show (0#64).toNat < x.cv.lps.length + 1
        simp
      · exact hlen1
      · rw [hpd.get, hnm.get]
        exact ra_typewords x.e.ews x.e.et p nm x.cv.type _ hroomN hews32.get hnm32 hp32 hv2
      · rw [hpd.get]; omega
      · intro i hi; simp at hi
  case mem =>
    rw [hpd.get]
    delta CellsAt StoreCells2 EnvCells ConLecheX86.Prove.F1.Decl.DeclCells envWith
    dsimp only
    rw [← h14.get, ← h15.get, ra_split_app x.e.eb x.e.ews _ x.e.et het_le, h1256, hlen1, hNW]
    delta ra_lm
    xsep hm
  all_goals ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega)

end ConLecheX86.F2.Prove.Env.InstallQuot
