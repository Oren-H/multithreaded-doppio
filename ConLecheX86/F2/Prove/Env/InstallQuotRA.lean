import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.F2.Roots.SetNW
import ConLecheX86.Prove.Env.InstallQuotRA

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
  have hnw2 : nm + 5 < x.img.us.length := hnm ▸ hnw
  have hi1 : (s.regs.rdi.toBitVec + 8#64 - x.d.db).toNat / 8 = 4 * x.j + 1 := by
    rw [hdi]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64))).toNat = nm := by
    simp only [BitVec.toNat_setWidth]; rw [← hnm, ← hname]; omega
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
  xstep 2
  simp only [hi1, hAE]
  xstep 2
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.reject, h14.get, h15.get, hdf.get, hkept.get⟩, ra_any_of (by xent) hm⟩
  rename_i hnz0
  xstep 2
  simp only [hi12a, hi12b, hloE]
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
  xstep 27
  xstep 1
  simp only [hi1, hAE, hi16a, hetE, hwl64]
  xstep 4
  xrun hk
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

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt SepProp
open ConLecheX86.Prove.Env.InstallQuot (D topAddr Copied TypeWords envWith thm0_of_crec rz_of_crec
  ra_name_node ra_live_lt ra_crecSize ra_c5Of ra_pk_hi ra_getD_drop ra_rsplit ra_put ra_put_len ra_put_other
  ra_put_take ra_drop_put ra_copied_step ra_copied_pad ra_even ra_odd ra_ne ra_succ ra_mul4 ra_rdi ra_v ra_v_toNat
  ra_cv_ind ra_tw_keep ra_crec ra_laid)

/-! ## The frame at the tail jump -/

/-- The frame handed to `env_lit_res`: the store's cells but its arena, the other tables, ENV,
DECL, the caller's frame. -/
def ra_frame (V : Tables2) (x : Args V) (S : BitVec 64) (img : StoreImg2) (vi : V.Img) (e : EnvImg) (R : SepProp) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗ V.cells S vi ∗ EnvCells S e ∗ ConLecheX86.Prove.F1.Decl.DeclCells S x.d ∗ R

/-! ## The post -/

/-- `QPost` from its witnesses and the cells. -/
theorem ra_qpost {V : Tables2} {x : Args V} {B S : BitVec 64} (c : CInfoH) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (img2 : StoreImg2) (e2 : EnvImg)
    (hp : quotAtHF2 x.st x.q x.cv = some (c, st1) ∧ StoreImgOK2 st1 img1 ∧ V.ok st1 img1 vi1 ∧ V.acc S vi1 ∧
      Grow2 x.img img1 ∧ x.E.declared st1 c.cv.name = false ∧ EnvRep st1 (EnvV.ofT x.E x.wk) img1 x.e)
    (hpush : PushOK img1 x.e c img2 e2) :
    (V.cells S vi1 ∗ ConLecheX86.Prove.F1.Decl.DeclCells S x.d ∗ (StoreCells2 B S img2 ∗ EnvCells S e2 ∗
      ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr img2.us x.hs c.cv.name) ∗
        X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)) ⊢ QPost V x B S := by
  unfold QPost
  refine entails_trans ?_ (sepExists_intro c)
  refine entails_trans ?_ (sepExists_intro st1)
  refine entails_trans ?_ (sepExists_intro img1)
  refine entails_trans ?_ (sepExists_intro vi1)
  refine entails_trans ?_ (pure_intro hp)
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold installPostL
  refine entails_trans ?_ (sepExists_intro img2)
  refine entails_trans ?_ (sepExists_intro e2)
  exact pure_intro hpush

/-! ## The CREC of `Quot` (k = 0) -/

theorem ra_grow_refl (img : StoreImg2) : Grow2 img img :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ra_push {V : Tables2} {x : Args V} {ewsf : List (BitVec 64)}
    (hroom : x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2 ≤ x.e.ews.length)
    (hlen : ewsf.length = x.e.ews.length) (hagr : AgreeBelow x.e.ews ewsf x.e.et)
    (htw : TypeWords ewsf x.e.et x.cv.lps.length x.cv.name x.cv.type)
    (hcop : Copied x.d.bw ewsf (lpsOff V x) x.e.et (x.cv.lps.length + 1))
    (hlps : ConLecheX86.Prove.F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps)
    (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32) (het : 1 ≤ x.e.et)
    (hcap : x.e.ews.length ≤ 2 ^ 32) :
    PushOK x.img x.e (.indInfo x.cv quotCapsH) { x.img with us := setNW x.img.us x.cv.name x.e.et }
      (envWith x.e ewsf (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) := by
  have htw' := htw
  obtain ⟨h0, -, -, -, -, h5, -, -⟩ := htw'
  have hsz : crecSize ewsf x.e.et = (x.cv.lps.length + 2) / 2 + 2 + 6 := by
    rw [ra_crecSize, h0]; exact ra_pk_hi (by decide) (by omega)
  refine ⟨rfl, rfl, hlen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagr, ?_, hroom, ?_, ?_, ?_⟩
  · show x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2 = x.e.et + crecSize ewsf x.e.et
    rw [hsz]; omega
  · exact ra_crec htw hcop hlps rfl hname hty het (by omega)
  · show c5Of ewsf x.e.et = 0
    rw [ra_c5Of, h5]
    rfl
  · exact ⟨ra_laid htw hname het (by omega),
      thm0_of_crec (ra_crec htw hcop hlps rfl hname hty het (by omega)) (by simp [ckOf]),
      rz_of_crec (ra_crec htw hcop hlps rfl hname hty het (by omega)) (by simp [ckOf])⟩

variable [XHost]

/-- **The tail jump's outcomes**: a return of `env_lit_res` entered at `u` (the entry's stack,
callee-saved registers and machine constants) is a return of `env_install_quot` entered at `t`, when the callee's
post with the frame gives `QPost`. -/
theorem ra_tail {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {st : MachineState}
    {y : ConLecheX86.F2.Prove.Env.LitRes.Args} {R' : SepProp} (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec)
    (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u)
    (hE : ∀ v : MachineData, ConLecheX86.F2.Prove.Env.LitRes.litResC.post y u.noMem v ∗ R' ⊢
      QPost V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∗ R)
    (h : ConLecheX86.F2.Prove.Env.LitRes.litResC.Outcome D y R' ra u st) :
    (installQuotC V).Outcome D x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, trivial⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (hE _) h) h) hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · exact False.elim he

theorem ra_exit (hQ : QuotTypeFact)
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {e2 : EnvImg}
    (hsp : u.regs.rsp = t.regs.rsp) (hal : u.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : u.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u)
    (hdi : u.regs.rdi.toBitVec.toNat = x.cv.name) (hn32 : x.cv.name < 2 ^ 32)
    (hstk : StackAt D t.regs.rsp.toBitVec) (hst : Stat V x)
    (hacc : AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec)
    (hq : x.q = .type) (hdec : x.E.declared x.st x.cv.name = false)
    (hpush : PushOK x.img x.e (.indInfo x.cv quotCapsH) { x.img with us := setNW x.img.us x.cv.name x.e.et } e2)
    (hm : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
      (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et }
        x.vi e2 ∗ R)) :
    Runs (Kraken.Labels.label! "env_lit_res") u ((installQuotC V).Outcome D x R ra t) := by
  obtain ⟨hokx, hvok, hrep, hwk, hhok, -, -, hhit, -, -, -, -⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, hVa, -, -, hH⟩ := hacc
  have h14 : u.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : u.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hlen2 : (setNW x.img.us x.cv.name x.e.et).length = x.img.us.length := setNW_length _ _ _
  have hslot : ∀ k : WkN, (x.hs.getD k.idx 0#32).toNat + 5 ≤ (setNW x.img.us x.cv.name x.e.et).length := by
    intro k
    rw [(hhok k).2, hlen2]
    obtain ⟨v, hv⟩ := ra_name_node (hwk k)
    exact Nat.le_of_lt (name_word_lt hokx hv)
  have h101 : 101 ≤ x.hs.length := (hhok .stringOfByteArrayName).1
  have hlits : ∀ i ∈ LitRes.litSlots, LitRes.hsl x.hs i + 5 ≤ (setNW x.img.us x.cv.name x.e.et).length := by
    intro i hi
    simp only [LitRes.litSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hslot .natName
    · exact hslot .natZeroName
    · exact hslot .natSuccName
    · exact hslot .byteArrayName
    · exact hslot .byteArrayMkName
    · exact hslot .arrayName
    · exact hslot .arrayMkName
    · exact hslot .uint8Name
    · exact hslot .uint8OfNatName
    · exact hslot .listName
    · exact hslot .listNilName
    · exact hslot .listConsName
    · exact hslot .stringName
    · exact hslot .stringOfByteArrayName
    · exact hslot .charOfNatName
  have hqa : quotAtHF2 x.st x.q x.cv = some (.indInfo x.cv quotCapsH, x.st) := by
    rw [hq]; exact hQ hokx (by rw [← hq]; exact hhit)
  have hu : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  refine Contract.Meets.use (Contract.Meets.mono_room hlr (d' := 96) (by decide) (by decide))
    (x := ⟨setNW x.img.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩)
    (R := ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R)
    (ra := ra) ⟨?_, hdf, ?_⟩ ⟨hdi, hn32, h101, hlits⟩ ?_ ?_ ?_
  · exact hal
  · have hm3 : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 96) 96 ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
          X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗ ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗
          ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R) := by
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right ?_)) hm
      unfold CellsAt StoreCells2 ra_frame
      dsimp only
      xent
    have e : ConLecheX86.F2.Prove.Env.LitRes.litResC.pre ⟨setNW x.img.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩
        u.noMem =
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
          X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗
          ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) := by
      rw [ConLecheX86.F2.Prove.Env.LitRes.litResC_pre]
      rw [show u.noMem.regs = u.regs from rfl, h14, h15]
    rw [e]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h)
      (sat_split_retCell hm3)
  · show RdOK u.regs.r15.toBitVec (4 * (setNW x.img.us x.cv.name x.e.et).length) ∧
      RdOK (u.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧ WrOK (u.regs.r14.toBitVec + 704#64) 8
    rw [h14, h15, hlen2]
    exact ⟨RdOK.of_wr hB, hH, hS.sub 704 8 (by omega)⟩
  · show StackAt 96 u.regs.rsp.toBitVec
    rw [hsp]
    exact hstk
  · intro st hst
    refine Eventually.done _ (ra_tail hu hsaved hkept (fun v => ?_) hst)
    show (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec (setNW x.img.us x.cv.name x.e.et) ∗
        X86WP.Heap.pointsToWords32 (u.regs.r14.toBitVec + 8192#64) x.hs ∗
        ((u.regs.r14.toBitVec + 704#64) ↦₆₄
          ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr (setNW x.img.us x.cv.name x.e.et) x.hs x.cv.name)) ∗
        ra_frame V x t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi e2 R ⊢ _
    rw [h14, h15]
    refine entails_trans ?_ (sepConj_mono_left (ra_qpost (B := t.regs.r15.toBitVec) (.indInfo x.cv quotCapsH)
      x.st x.img x.vi _ e2 ⟨hqa, hokx, hvok, hVa, ra_grow_refl _, hdec, hrep⟩ hpush))
    rw [ra_cv_ind]
    unfold StoreCells2 ra_frame
    dsimp only
    xent

set_option maxHeartbeats 4000000 in
theorem r_tcopy {k : Nat} (hk : XInfixAt code k) (hQ : QuotTypeFact)
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (img1 : StoreImg2)
    (ews : List (BitVec 64)) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) (.tcopy img1 ews) := by
  xenter hk
  obtain ⟨htop, hq, hr, himg1, hund, hroom, hcr⟩ := hpre
  subst himg1
  have htop0 := htop
  obtain ⟨hrsi, hrax, hr8, hr9, hlen, hagr, htw, hfit, hcop⟩ := hcr
  obtain ⟨hsp, hsaved, ⟨h14, h15, hdf, hkept⟩, hal, hdi, hst, hacc, hstk⟩ := htop
  have hst0 := hst
  have hacc0 := hacc
  obtain ⟨hokx, -, hrepx, -, -, hrcd, -, hhit, hjlt, -, htopl, hbcap⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, -, ⟨he1, -, -, -⟩, ⟨-, hd2, hd3⟩, hH⟩ := hacc
  rw [hr, hq] at hrcd
  obtain ⟨-, ⟨hname, hlps, hty⟩, -⟩ := hrcd
  have hcap := (Nat.le_of_lt hrepx.ews_cap)
  have hbl : lpsOff V x + (x.cv.lps.length + 2) / 2 ≤ x.d.top := hlps.1
  have hlps' : ConLecheX86.Prove.F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps := hlps
  have hn32 : x.cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
  have hty32 : x.cv.type < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, ht⟩ := hit_parts hokx.wf hhit
    exact ra_live_lt hokx.wf (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [ht]; rfl))
  have hstk' : StackAt D t.regs.rsp.toBitVec := by rw [← hsp]; exact hstk
  obtain ⟨i, hi⟩ : ∃ i, s.regs.r9.toBitVec.toNat = i := ⟨_, rfl⟩
  rw [hi] at hr9 hcop
  have hm4 : (s.regs.r9.toBitVec * 4#64).toNat = 4 * i := by rw [ra_mul4 (by omega), hi]
  have hs1 : (s.regs.r9.toBitVec + 1#64).toNat = i + 1 := by rw [ra_succ (by omega), hi]
  have hvv := ra_v_toNat x.d.bw (lpsOff V x) i
  have hdl1 : (x.d.bw.drop (lpsOff V x)).length = x.d.bw.length - lpsOff V x := List.length_drop ..
  have hel : (ews.drop x.e.et).length = ews.length - x.e.et := List.length_drop ..
  have hdl : (x.d.dw.drop (4 * x.j)).length = x.d.dw.length - 4 * x.j := List.length_drop ..
  have hwsi : WrOK s.regs.rsi.toBitVec (8 * (x.d.bw.length - lpsOff V x)) := by
    rw [hrsi]; exact hd3.sub _ _ (by omega)
  have hwax : WrOK s.regs.rax.toBitVec (8 * (ews.length - x.e.et)) := by
    rw [hrax]; exact he1.sub _ _ (by omega)
  have hwdi : WrOK s.regs.rdi.toBitVec (8 * (x.d.dw.length - 4 * x.j)) := by
    rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]; exact hd2.sub _ _ (by omega)
  simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
  rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
    ra_rsplit x.e.eb s.regs.rax.toBitVec ews x.e.et (by omega) hrax,
    ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
      (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega])]
  xrun hk
  ·
    rename_i hne
    have hne' := ra_ne hne
    have hlt : i + 1 < x.cv.lps.length + 1 := by omega
    xcut (.tcopy { x.img with us := setNW x.img.us x.cv.name x.e.et }
      (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)))
    · refine ⟨htop0, hq, hr, rfl, hund, hroom, hrsi, hrax, hr8, ?_, by rw [ra_put_len]; exact hlen,
        fun j hj => ?_, ra_tw_keep htw (fun q hq => ra_put_other (by omega)), hfit, ?_⟩
      · rw [hs1]; exact hlt
      · rw [ra_put_other (by omega)]; exact hagr j hj
      · rw [hs1]; exact ra_copied_step hcop (by omega) hvv
    · rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
        show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
      simp only [ra_getD_drop] at hm
      rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
        ra_v x.d.bw (lpsOff V x) i from rfl] at hm
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_len]
      xsep hm
    · rw [hs1, hi]; omega
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hev : BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 = 0#8 := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by omega
    have hpar : (i + 1) % 2 = 0 := by have := ra_even hev; rw [hs1] at this; exact this
    refine exit_runs (fun m hm => ?_)
    rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
      show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      ra_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi
          (envWith x.e (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i))
            (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) ∗ R) := by
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine ra_exit hQ hlr hsp hal hdf hsaved hkept ?_ hn32 hstk' hst0 hacc0 hq hund ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [ra_rdi, ra_getD_drop]; exact hname
    · exact ra_push hroom (by rw [ra_put_len]; exact hlen)
        (fun j hj => by rw [ra_put_other (by omega)]; exact hagr j hj)
        (ra_tw_keep htw (fun q hq => ra_put_other (by omega)))
        (by rw [show x.cv.lps.length + 1 = i + 1 by omega]; exact ra_copied_step hcop (by omega) hvv)
        hlps' hn32 hty32 hrepx.et_pos hcap
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hod : (BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 == 0#8) = false := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by omega
    have hpar : (i + 1) % 2 = 1 := by have := ra_odd hod; rw [hs1] at this; exact this
    have hm4' : ((s.regs.r9.toBitVec + 1#64) * 4#64).toNat = 4 * (i + 1) := by rw [ra_mul4 (by omega), hs1]
    refine exit_runs (fun m hm => ?_)
    rw [hm4', hm4, show (4 * (i + 1) + 48) / 8 = 6 + (i + 1) / 2 by omega,
      show (4 * (i + 1) + 48) % 8 = 4 * ((i + 1) % 2) by omega,
      show (4 * i + 48) / 8 = 6 + i / 2 by omega, show (4 * i + 48) % 8 = 4 * (i % 2) by omega,
      show 4 * i / 8 = i / 2 by omega, show 4 * i % 8 = 4 * (i % 2) by omega] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put] at hm
    simp only [ra_getD_drop] at hm
    rw [ra_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      ra_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 D) D ∗
        (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec { x.img with us := setNW x.img.us x.cv.name x.e.et } x.vi
          (envWith x.e (ra_put (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32)
            (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 2)) ∗ R) := by
      simp only [CellsAt, ConLecheX86.Prove.F1.Decl.DeclCells, EnvCells, envWith]
      rw [ra_rsplit x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by omega) hrsi,
        ra_rsplit x.e.eb s.regs.rax.toBitVec
          (ra_put (ra_put ews (x.e.et + 6) i (ra_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32) x.e.et
          (by rw [ra_put_len, ra_put_len]; omega) hrax,
        ra_rsplit x.d.db s.regs.rdi.toBitVec x.d.dw (4 * x.j) (by omega)
          (by rw [hdi, show 32 * x.j = 8 * (4 * x.j) by omega]),
        ra_put_take, ra_put_take, ra_put_len, ra_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine ra_exit hQ hlr hsp hal hdf hsaved hkept ?_ hn32 hstk' hst0 hacc0 hq hund ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [ra_rdi, ra_getD_drop]; exact hname
    · exact ra_push hroom (by rw [ra_put_len, ra_put_len]; exact hlen)
        (fun j hj => by rw [ra_put_other (by omega), ra_put_other (by omega)]; exact hagr j hj)
        (ra_tw_keep (ra_tw_keep htw (fun q hq => ra_put_other (by omega)))
          (fun q hq => ra_put_other (by omega)))
        (by
          rw [show x.cv.lps.length + 1 = i + 1 by omega]
          exact ra_copied_pad (ra_copied_step hcop (by omega) hvv) (by rw [ra_put_len]; omega))
        hlps' hn32 hty32 hrepx.et_pos hcap

end ConLecheX86.F2.Prove.Env.InstallQuot
