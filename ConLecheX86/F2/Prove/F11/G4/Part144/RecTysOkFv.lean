import ConLecheX86.F2.Prove.F11.G4.Part144.RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.Code.P5RecTysOk
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5GrtEntry
import ConLecheX86.F2.Prove.F11.G4.P5GrtMeets
import ConLecheX86.F2.Prove.F11.G4.P5GrtModel
import ConLecheX86.F2.Prove.F11.G4.P5GrtRuns
import ConLecheX86.F2.Prove.F11.G4.P5GrtTailWIP
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Model.Ind ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Fv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.F2.Prove.F11.G4.P5
open ConLecheX86.Prove.F11.G4.P5 (RtoA rtoSig CvgRep RsMiRp)
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.Part144.Rto
open ConLecheX86.F2.Prove.F11.G4.P5.CodeRto (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure end_any' callEntry_r14' callEntry_rdi'
  callEntry_rdi)

/-! ## The model: `recTyRest` from the runs of its steps -/

/-- The `hasFV` read: the header bit, the state unchanged. -/
theorem hasFvarFast_ok' {I : IndCtx RState} {fuel : Nat} {s : RState} {e : Handle}
    (hl : LiveE (I.store s) e) :
    @hasFvarFast RState I fuel e s = .ok ((I.store s).hasFV e, s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  simp [hasFvarFast, getStore, hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

/-- **`constOkRest` from its six steps.** -/
theorem cor_run {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {cv : CValH}
    {s0 s1 s2 s3 s4 : RState} {ty u : Handle}
    (hA : @looseBVarsBoundedFast RState I coreWalkFuel 0 cv.type s0 = .ok (true, s0))
    (hB : @hasFvarFast RState I coreWalkFuel cv.type s0 = .ok (false, s0))
    (hC : @allLevelParamsDefined RState I cv.levelParams cv.type s0 = .ok (true, s1))
    (hD : @constsResolveFFastF2 RState I fe cv.type s1 = .ok (true, s2))
    (hI : @inferTypeCore RState I mode fe checkFuel 0 cv.type s2 = .ok (ty, s3))
    (hS : @ensureSortCore RState I mode fe checkFuel 0 ty s3 = .ok (u, s4)) :
    @constOkRest I mode fe cv s0 = .ok ((), s4) := by
  unfold constOkRest
  rw [RM.bind_ok hA]
  simp only [↓reduceIte]
  rw [RM.bind_ok hB]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [RM.bind_ok hC]
  simp only [↓reduceIte]
  rw [RM.bind_ok hD]
  simp only [↓reduceIte]
  rw [RM.bind_ok hI, RM.bind_ok hS]
  rfl

/-- **`recTyRest` from its seven steps.** -/
theorem rtr_run {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {cvRi cv : CValH}
    {s0 s4 s5 : RState}
    (hR : @constOkRest I mode fe cv s0 = .ok ((), s4))
    (hE : @isDefEqCore RState I mode fe checkFuel 0 cvRi.type cv.type s4 = .ok (true, s5)) :
    @recTyRest I mode fe cvRi cv s0 = .ok ((), s5) := by
  unfold recTyRest
  rw [RM.bind_ok hR, RM.bind_ok hE]
  rfl

/-! ## Word facts -/

/-- KCallees' u32 of a run `(bw.drop l).take k` is F1's u32 of `bw` at word `l`. -/
theorem u32At_take_drop {bw : List (BitVec 64)} {l k j : Nat} (hj : j / 2 < k) (hk : l + k ≤ bw.length) :
    (u32At ((bw.drop l).take k) j).toNat = ConLecheX86.Prove.F1.Decl.u32At bw l j := by
  have hg : ((bw.drop l).take k).getD (j / 2) 0#64 = bw.getD (l + j / 2) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, if_true]
  unfold u32At ConLecheX86.Prove.F1.Decl.u32At
  split
  · rename_i hm
    simp only [lo32, hg, BitVec.toNat_setWidth, hm, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rename_i hm
    have h1 : j % 2 = 1 := by omega
    simp only [hi32, hg, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1, Nat.mul_one,
      Nat.shiftRight_eq_div_pow]

/-- **BLOCK's level-parameter list in the chunk form**: `Blk.LpsL` (what `check_constant_val` and the RS records
carry) gives `LpsIn` of the chunk `(bb, bw)` (what `all_lparams_defined` reads), BLOCK's top within its words. -/
theorem lpsIn_of_lpsL {b : Blk} {L : BitVec 64} {lps : List Handle} (htop : b.top ≤ b.bw.length)
    (h : b.LpsL L lps) : LpsIn [(b.bb, b.bw)] L lps := by
  obtain ⟨l, hL, hle, h0, hi⟩ := h
  have hle' : l + (lps.length + 2) / 2 ≤ b.bw.length := by
    have : l + ConLecheX86.Prove.F1.Decl.lpsWords lps.length ≤ b.top := hle
    simp only [ConLecheX86.Prove.F1.Decl.lpsWords] at this; omega
  have hlen : ((b.bw.drop l).take ((lps.length + 2) / 2)).length = (lps.length + 2) / 2 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨(b.bw.drop l).take ((lps.length + 2) / 2),
    ⟨(b.bb, b.bw), List.mem_singleton_self _, l, hL, by rw [hlen]; exact hle', by rw [hlen]⟩, hlen, ?_, ?_⟩
  · rw [u32At_take_drop (by omega) hle']; exact h0
  · intro j hj
    rw [u32At_take_drop (by omega) hle']; exact hi j hj

/-- The CVG words grow by one entry. -/
theorem cvgRep_snoc {v : List CValH} {rs cw : List (BitVec 64)} {cv : CValH} {w0 w1 : BitVec 64}
    (h : CvgRep v rs cw) (h0 : (BitVec.setWidth 32 w0).toNat = cv.name)
    (h1 : (BitVec.setWidth 32 (w0 >>> 32)).toNat = cv.type) (h2 : w1 = rs.getD (6 * v.length + 3) 0#64) :
    CvgRep (v ++ [cv]) rs (cw ++ [w0, w1]) := by
  obtain ⟨hl, hj⟩ := h
  refine ⟨by simp [hl]; omega, fun j hjl => ?_⟩
  rw [List.length_append, List.length_singleton] at hjl
  rcases Nat.lt_or_ge j v.length with hlt | hge
  · obtain ⟨e0, e1, e2⟩ := hj j hlt
    have g0 : (cw ++ [w0, w1]).getD (2 * j) 0#64 = cw.getD (2 * j) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 2 * j < cw.length by omega)]
    have g1 : (cw ++ [w0, w1]).getD (2 * j + 1) 0#64 = cw.getD (2 * j + 1) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 2 * j + 1 < cw.length by omega)]
    rw [List.getElem_append_left hlt]
    exact ⟨by simp only [lo32, g0]; exact e0, by simp only [hi32, g0]; exact e1, by rw [g1]; exact e2⟩
  · have hj' : j = v.length := by omega
    subst hj'
    have g0 : (cw ++ [w0, w1]).getD (2 * v.length) 0#64 = w0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show cw.length ≤ 2 * v.length by omega), hl]
    have g1 : (cw ++ [w0, w1]).getD (2 * v.length + 1) 0#64 = w1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show cw.length ≤ 2 * v.length + 1 by omega),
        hl]
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨by simp only [lo32, g0]; exact h0, by simp only [hi32, g0]; exact h1, by rw [g1]; exact h2⟩

theorem decNs_of_liveNm {st : Store} : ∀ (hs : List Handle), (∀ n ∈ hs, (st.decodeN n).isSome) →
    (st.decNs hs).isSome
  | [], _ => rfl
  | h :: hs, hl => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl h (List.mem_cons_self ..))
    obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (decNs_of_liveNm hs (fun n hn => hl n (List.mem_cons_of_mem _ hn)))
    unfold Store.decNs at hns ⊢
    rw [List.mapM_cons, hn, hns]; rfl

theorem cvLiveN_ext {st st' : Store} (hx : st.Ext st') {cv : CValH} (h : G2.CVLiveN st cv) :
    G2.CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, Leaf.LiveNm.ext hx h.2.1, fun n hn => Leaf.LiveNm.ext hx (h.2.2 n hn)⟩

/-- `movl 4(%r), %e..` of a word whose high half stands for `n`. -/
theorem zx_hi {w : BitVec 64} {n : Nat} (h : (BitVec.setWidth 32 (w >>> 32)).toNat = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (BitVec.setWidth 32 (w >>> 32)).isLt; omega)]
  exact h

/-- The CVG entry's 16 bytes as the text writes them (two u32, one u64), then the rest. -/
theorem cvg_split (r : BitVec 64) (m : Nat) (h : 16 + m ≤ 2 ^ 64) :
    memRegion r (16 + m) = memRegion r 4 ∗ (memRegion (r + 4#64) 4 ∗ (memRegion (r + 8#64) 8 ∗
      memRegion (r + 16#64) m)) := by
  rw [show 16 + m = 4 + (4 + (8 + m)) by omega, memRegion_split r 4 _ (by omega),
    memRegion_split (r + BitVec.ofNat 64 4) 4 _ (by omega),
    memRegion_split (r + BitVec.ofNat 64 4 + BitVec.ofNat 64 4) 8 m (by omega)]
  have e1 : r + BitVec.ofNat 64 4 = r + 4#64 := rfl
  have e2 : r + 4#64 + BitVec.ofNat 64 4 = r + 8#64 := by bv_omega
  have e3 : r + 8#64 + BitVec.ofNat 64 8 = r + 16#64 := by bv_omega
  rw [e1, e2, e3]

/-- Two u32 cells at `a`, `a + 4` are the u64 cell of their little-endian join `y ++ x` (as P1TmajAt's). -/
theorem pts32_pair' (a : BitVec 64) (x y : BitVec 32) :
    ((a ↦₃₂ x) ∗ ((a + 4#64) ↦₃₂ y)) = (a ↦₆₄ (y ++ x)) := by
  rw [pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo64_eq_pointsToBytes]
  have e : unpack64 (y ++ x) = unpack32 x ++ unpack32 y := by
    simp (disch := decide) only [unpack64, unpack32, List.cons_append, List.nil_append,
      BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]
  rw [e, pointsToBytes_append, unpack32_length]

/-- The low u32 of a join `y ++ x` is `x`. -/
theorem lo_append (x y : BitVec 32) : (BitVec.setWidth 32 (y ++ x)).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  have := x.isLt
  omega

/-- The high u32 of a join `y ++ x` is `y`. -/
theorem hi_append (x y : BitVec 32) : (BitVec.setWidth 32 ((y ++ x) >>> 32)).toNat = y.toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append_eq_mul_add, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have := y.isLt
  rw [show (y.toNat * 2 ^ 32 + x.toNat) / 2 ^ 32 = y.toNat by omega]
  omega

/-- A cell given up into a region of its 8 bytes. -/
theorem sat_pt_mr {m : Mem 64} {A F : SepProp} {a v : BitVec 64} (h : A ⊢ (a ↦₆₄ v) ∗ F) (hm : m ⊨ A) :
    m ⊨ memRegion a 8 ∗ F :=
  Satisfies.mono (entails_trans h (sepConj_mono_left (pointsTo64_memRegion a v))) hm

variable (T : TierI) [XHost]

set_option maxHeartbeats 8000000 in
theorem r_fv {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nd nc : Nat) (hnc : nc + 80 ≤ nd)
    (hlp : (allLPK T nc).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hcr : (constsResolveK T nc).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hMH : (ConLecheX86.F2.Prove.F11.G4.P7.mentionsAnyHIC T nc).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (hin : (inferC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "infer"))
    (hes : (ensureSortKC T nc).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hdq : (defeqC T.V T.K fuelTop).Meets 0 (Kraken.Labels.label! "defeq"))
    (a : IArgs T RtoA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Gf T) :
    (cuts T mode nd a R ra t).Region ((rtoC T mode nd).Outcome 0 a R ra t) (.fv g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hiN, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hcwl, hcvg, hvlive, hrep, hgeo, hka, hext, hφ, hext_pk, hrtN, hroom⟩, hdoneF, hrax, hhw, hgtw, hgty32,
    ⟨hiR, hrc⟩, hlive, hlb⟩ := hpre
  obtain ⟨-, -, hregs, -, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hdi, hsi, hhl, hK, hNR, hrsc, htgt, hmirp, hlen3, hc1, hglive, hlive0, htop, -⟩ := id hregs
  obtain ⟨-, hra, ⟨hrh, hrr, hrb⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 144) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hrsl : a.a.rs.length = 6 * a.a.p.recs.length := hrsc.1
  have h6 : 6 * g.i + 6 ≤ a.a.rs.length := by omega
  have hbx : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (a.a.rs.take (6 * g.i)).length) = s.regs.rbx.toBitVec := by
    rw [hrbx, List.length_take, Nat.min_eq_left (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hrdx : RdOK s.regs.rbx.toBitVec (8 * (a.a.rs.drop (6 * g.i)).length) := by
    rw [← hbx, List.length_drop, List.length_take, Nat.min_eq_left (by omega)]
    exact hrr.sub _ _ (by omega)
  have hdl : 6 ≤ (a.a.rs.drop (6 * g.i)).length := by rw [List.length_drop]; omega
  have hrcR : a.a.p.recs[g.i] = g.rc := hrc
  obtain ⟨hnm, hty, hlpsL⟩ := hrsc.2 g.i hiR
  rw [hrcR] at hnm hty hlpsL
  have hg3 : (a.a.rs.drop (6 * g.i)).getD 3 0#64 = a.a.rs.getD (6 * g.i + 3) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hg0 : (a.a.rs.drop (6 * g.i)).getD 0 0#64 = a.a.rs.getD (6 * g.i) 0#64 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  have hcvl : G2.CVLiveN g.σ.store g.rc.cvR := by
    rw [← hrcR]; exact cvLiveN_ext hext (hlive0 _ (List.getElem_mem hiR))
  have hgtwN : (BitVec.setWidth 64 (BitVec.setWidth 32 g.gtw)).toNat = g.gty := zx32 hgtw hgty32
  have hwf : g.σ.store.WF := hrep.1.wf
  obtain ⟨v0, hv0⟩ := LiveE.node hlive
  have hfvi := ConLecheX86.F2.Prove.F5.Wscoped.rd_fv hrep.1.arena hv0
  simp only [FvMem, FrameCells, ArgCells, rtoSig, Blk.cells]
  rw [wordsRO_split (shRecs a.a.hdr) a.a.rs (6 * g.i), hbx]
  xrunH hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept (end_any' hm (by xent))
  rename_i _ hfv0
  have hfvF : g.σ.store.hasFV g.gty = false := by
    rw [hrax, ← hhw] at hfv0; exact hfvi.1 hfv0
  have hB0 : @hasFvarFast RState T.I coreWalkFuel g.gty g.σ = .ok (false, g.σ) := by
    rw [hasFvarFast_ok' (by rw [T.store_eq]; exact hlive), T.store_eq, hfvF]
  xrunH hk
  have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  xcallK hlp with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
      ⟨[(a.a.b.bb, a.a.b.bw)], a.a.rs.getD (6 * g.i + 3) 0#64, g.rc.cvR.lps, g.gty⟩⟩ : KArgs T.V LpsE)
      (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    simp only [ROCells, sepConj_emp]
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, ?_, hlive, lpsIn_of_lpsL htop hlpsL, decNs_of_liveNm _ hcvl.2.2⟩
    · exact hg3
    · first
        | exact hgtwN
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
        | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [hgtw]; omega)
  case hrep => exact hrep
  case hn => exact hφa
  case htop => exact hφa
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => exact ⟨hrb, trivial⟩
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrunH hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (end_any' hm (by xent))
  obtain rfl : v1 = true := F7.resB_true hres1 (by assumption)
  have hM1' : @allLevelParamsDefined RState T.I g.rc.cvR.lps g.gty g.σ = .ok (true, σ1) := hM1
  have hext1' : g.σ.store.Ext σ1.store := hext1
  have hext1'_pk := hext1_pk
  have hφ1a : φ1 ≤ fuelTop := Nat.le_trans hφ1 hφa
  have hka1 : KAcc T.V a.S a.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
  xrunH hk
  xcallK hcr with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨g.gty⟩⟩ : KArgs T.V E1) (frame := F2)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, LiveE.ext hext1' hlive⟩
    first
        | exact hgtwN
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
        | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [hgtw]; omega)
  case hrep => exact hrep1
  case hn => exact hφ1a
  case htop => exact hφ1a
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka1
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  have hM2' : @constsResolveFFastF2 RState T.I a.fe g.gty σ1 = .ok (v2, σ2) := hM2
  have hext2' : g.σ.store.Ext σ2.store := ConLecheX86.Model.Store.Ext.trans hext1' hext2
  have hext2'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2 hext1'_pk hext2_pk)
  have hφ2a : φ2 ≤ fuelTop := Nat.le_trans hφ2 hφ1a
  have hka2 : KAcc T.V a.S a.B x2 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka1 hgeo2
  xrunH hk
  case ht =>
    xrunH hk
    have hrt1 : a.rt.toNat ≤ g.rt.toNat := by omega
    have hrt2 : g.rt.toNat ≤ a.rl.toNat := hroom.le2
    refine wpS_callIW T (F := ?F2u) (by xtgt) hMH
      (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨(x2.hs.getD 24 0#32).toNat, g.gty⟩⟩ : IArgs T NE)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      dsimp only
      simp only [IAt, emp_sepConj, sepConj_emp]
      xent
    case h14 => exact hS14
    case h15 => exact hB15
    case hregs =>
      refine ⟨?_, ?_, ?_, LiveE.ext hext2' hlive⟩
      · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
      · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
      · first
        | exact hgtwN
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
        | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [hgtw]; omega)
    case hrep => exact hrep2
    case htop => exact hφ2a
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hw => rfl
    case hacc => exact hka2
    case hracc =>
      dsimp only
      refine ⟨hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.within ?_⟩
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hret =>
      intro s3 v3 σ3 x3 φ3 rt3 _ _ _ _ _ _ _ _ _
      simp only [IAt]
      xrunH hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
          (end_any' hm (by xent))
      xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
        (end_any' hm (by xent))
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
  obtain rfl : v2 = true := F7.resB_true hres2 (by assumption)
  xrunH hk
  xcallK hin with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨g.gty, false, 0⟩⟩ : KArgs T.V HFD)
    (frame := F3)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, ?_, ?_, LiveE.ext hext2' hlive⟩
    · first
        | exact hgtwN
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
        | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [hgtw]; omega)
    · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
    · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
  case hrep => exact hrep2
  case hn => exact hφ2a
  case htop => exact hφ2a
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  have hM3' : (T.K a.fe fuelTop false).infer 0 g.gty σ2 = .ok (v3, σ3) := hM3
  have hI : @inferTypeCore RState T.I mode a.fe checkFuel 0 g.gty σ2 = .ok (v3, σ3) := by
    show T.I.infer a.fe 0 g.gty σ2 = _
    rw [T.infer_eq]; exact hM3'
  obtain ⟨hv3, hl3⟩ := hres3
  have hv3lt : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hl3
  have hext3' : g.σ.store.Ext σ3.store := ConLecheX86.Model.Store.Ext.trans hext2' hext3
  have hext3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2' hext3 hext2'_pk hext3_pk)
  have hφ3a : φ3 ≤ fuelTop := Nat.le_trans hφ3 hφ2a
  have hka3 : KAcc T.V a.S a.B x3 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka2 hgeo3
  xrunH hk
  xcallK hes with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨v3, 0⟩⟩ : KArgs T.V HD) (frame := F4)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, ?_, hl3⟩
    · first
        | exact zx32 hv3 hv3lt
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact zx32 hv3 hv3lt)
    · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
  case hrep => exact hrep3
  case hn => exact hφ3a
  case htop => exact hφ3a
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka3
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s4 v4 σ4 x4 φ4 hM4 _ hrep4 hgeo4 hext4 hφ4 hext4_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  have hS' : @ensureSortCore RState T.I mode a.fe checkFuel 0 v3 σ3 = .ok (v4, σ4) := hM4
  have hext4' : g.σ.store.Ext σ4.store := ConLecheX86.Model.Store.Ext.trans hext3' hext4
  have hext4'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3' hext4 hext3'_pk hext4_pk)
  have hφ4a : φ4 ≤ fuelTop := Nat.le_trans hφ4 hφ3a
  have hka4 : KAcc T.V a.S a.B x4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka3 hgeo4
  xrunH hk
  xcallK hdq with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim, ⟨g.rc.cvR.type, g.gty, 0⟩⟩ : KArgs T.V HHD)
    (frame := F5)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => exact hB15
  case hregs =>
    refine ⟨?_, ?_, ?_, LiveE.ext hext4' hcvl.1.2, LiveE.ext hext4' hlive⟩
    · first
        | exact zx_hi (by rw [hg0]; exact hty)
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact zx_hi (by rw [hg0]; exact hty))
    · first
        | exact hgtwN
        | (simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; exact hgtwN)
        | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem]; rw [hgtw]; omega)
    · first | rfl | (simp [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem])
  case hrep => exact hrep4
  case hn => exact hφ4a
  case htop => exact hφ4a
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka4
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
  intro s5 v5 σ5 x5 φ5 hM5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrunH hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
      (end_any' hm (by xent))
  obtain rfl : v5 = true := F7.resB_true hres5 (by assumption)
  have hE : @isDefEqCore RState T.I mode a.fe checkFuel 0 g.rc.cvR.type g.gty σ4 = .ok (true, σ5) := by
    show T.I.defeq a.fe 0 _ _ σ4 = _
    rw [T.defeq_eq]; exact hM5
  have hext5' : g.σ.store.Ext σ5.store := ConLecheX86.Model.Store.Ext.trans hext4' hext5
  have hext5'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4' hext5 hext4'_pk hext5_pk)
  have hgeo15 : KGeom T.V g.x x5 :=
    ConLecheX86.F2.Prove.F7.KGeom.trans (ConLecheX86.F2.Prove.F7.KGeom.trans (ConLecheX86.F2.Prove.F7.KGeom.trans (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2) hgeo3) hgeo4) hgeo5
  have hrtlt := g.rt.isLt
  have hrl := hroom.le2
  have hr12n : s.regs.r12.toBitVec.toNat = a.rt.toNat + 16 * g.i := by
    rw [hr12, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hcvgA : a.rt + BitVec.ofNat 64 (8 * g.cw.length) = s.regs.r12.toBitVec := by
    rw [hr12, hcwl]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hsz : 16 * a.a.p.recs.length - 8 * g.cw.length =
      16 + (16 * a.a.p.recs.length - 8 * (2 * g.i + 2)) := by rw [hcwl]; omega
  have hw12 : WrOK s.regs.r12.toBitVec 16 := by
    refine hra.2.2.2.within ?_
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have hrd12 : RdOK s.regs.r12.toBitVec 16 := RdOK.of_wr hw12
  simp only [CvgCells]
  rw [hcvgA, hsz, cvg_split _ _ (by omega)]
  xrunH hk
  obtain ⟨W0, hW0⟩ : ∃ W0 : BitVec 64,
      W0 = BitVec.setWidth 32 g.gtw ++ BitVec.setWidth 32 ((a.a.rs.drop (6 * g.i)).getD 0 0#64 >>> 0) :=
    ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W1 : BitVec 64, W1 = (a.a.rs.drop (6 * g.i)).getD 3 0#64 := ⟨_, rfl⟩
  have hL : (g.cw ++ [W0, W1]).length = 2 * g.i + 2 := by simp [hcwl]
  have hA16 : a.rt + BitVec.ofNat 64 (8 * (2 * g.i + 2)) = s.regs.r12.toBitVec + 16#64 := by
    rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hvl : g.vs.length = g.i := by have := hcvg.1; omega
  have hφ5a : φ5 ≤ a.φ :=
    Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))))
  have hdone := hdoneF σ5 (rtr_run (cor_run hlb hB0 hM1' hM2' hI hS') hE)
  have hlvG : G2.CVLiveN σ5.store (Gf.cvG T g) :=
    cvLiveN_ext hext5' ⟨⟨hcvl.1.1, hlive⟩, hcvl.2.1, hcvl.2.2⟩
  have hc0 : (BitVec.setWidth 32 W0).toNat = (Gf.cvG T g).name := by
    rw [hW0, lo_append, BitVec.ushiftRight_zero, hg0]
    simp only [lo32] at hnm
    exact hnm
  have hc1 : (BitVec.setWidth 32 (W0 >>> 32)).toNat = (Gf.cvG T g).type := by
    rw [hW0, hi_append, BitVec.toNat_setWidth, hgtw]
    exact Nat.mod_eq_of_lt hgty32
  have hc2 : W1 = a.a.rs.getD (6 * g.vs.length + 3) 0#64 := by rw [hW1, hg3, hvl]
  xcut (.loop ⟨g.i + 1, σ5, x5, φ5, g.rt, g.vs ++ [Gf.cvG T g], g.cw ++ [W0, W1]⟩)
  · unfold LoopRegs LoopRegsM LoopModel
    refine ⟨⟨?_, ?_, ?_, (by show g.i + 1 ≤ a.a.p.recs.length; omega), ?_, ?_, ?_, ?_, ?_, ?_, hS, hB,
        ⟨s0, hs0, hargs, hacc⟩, hal⟩,
      ⟨(by rw [hL]; show 2 * g.i + 2 = 2 * (g.i + 1); omega), cvgRep_snoc hcvg hc0 hc1 hc2, ?_, hrep5, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo15),
        ConLecheX86.F2.Prove.F7.KAcc.of_geom hka4 hgeo5, ConLecheX86.Model.Store.Ext.trans hext hext5', hφ5a, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext5' hext_pk hext5'_pk), hrtN, hroom⟩, hdone⟩
    · first | exact htsp | (simp; exact htsp)
    · have e : s.regs.rbx.toBitVec + 48#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * (g.i + 1)) := by
        rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      first | exact e | (simp only [] at e ⊢; exact e) | (simp at e ⊢; exact e)
    · have e : (s.regs.rbp.toBitVec - 1#64).toNat = a.a.p.recs.length - (g.i + 1) := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
        simp only [BitVec.toNat_ofNat]; omega
      first | exact e | (simp only [] at e ⊢; exact e) | (simp at e ⊢; exact e)
    · have e : s.regs.r12.toBitVec + 16#64 = a.rt + BitVec.ofNat 64 (16 * (g.i + 1)) := by
        rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      first | exact e | (simp only [] at e ⊢; exact e) | (simp at e ⊢; exact e)
    · have e : s.regs.r13.toBitVec + 4#64 = a.a.q.RC + BitVec.ofNat 64 (4 * (g.i + 1)) := by
        rw [hr13, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      first | exact e | (simp only [] at e ⊢; exact e) | (simp at e ⊢; exact e)
    · first | exact h14 | (simp; exact h14)
    · first | exact h15 | (simp; exact h15)
    · first | exact hdf | rfl | simp [hdf]
    · first | exact hkept | (simp; exact hkept)
    · intro cv hcv
      rcases List.mem_append.mp hcv with h | h
      · exact cvLiveN_ext hext5' (hvlive cv h)
      · rw [List.mem_singleton.mp h]; exact hlvG
  · simp only [LoopMem, FrameCells, ArgCells, CvgCells, rtoSig, Blk.cells]
    rw [hL, hA16, WordList.words_append, hcvgA, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
      sepConj_emp, hW0, hW1, ← pts32_pair', wordsRO_split (shRecs a.a.hdr) a.a.rs (6 * g.i), hbx]
    have hmr := sat_pt_mr (a := s.regs.rsp.toBitVec + 24#64) (v := g.gtw) (by xent) hm
    simp only [ROCells, sepConj_emp] at hmr
    xsep hmr
  · show 2 * (a.a.p.recs.length - (g.i + 1)) < 2 * (a.a.p.recs.length - g.i) - 1
    omega

end ConLecheX86.F2.Prove.F11.G4.Part144.Rto.Fv
