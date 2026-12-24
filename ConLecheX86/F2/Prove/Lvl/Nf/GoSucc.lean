import ConLecheX86.F2.Prove.Lvl.Nf.GoTail
import ConLecheX86.F2.Prove.Lvl.Nf.Add

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-! ## Words and pieces -/

/-- A piece's fifth word and `2 ^ 32`: one more. -/
theorem up_pc (w0 w1 w2 w3 w4 : BitVec 64) : (⟨w0, w1, w2, w3, ((4294967296#64 + w4).setWidth 32).toNat, ((4294967296#64 + w4) >>> 32).toNat⟩ : Piece) =
    Piece.up ⟨w0, w1, w2, w3, (w4.setWidth 32).toNat, (w4 >>> 32).toNat⟩ := by
  have h1 : ((4294967296#64 + w4).setWidth 32).toNat = (w4.setWidth 32).toNat := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have h2 : ((4294967296#64 + w4) >>> 32).toNat = ((w4 >>> 32).toNat + 1) % 4294967296 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := w4.isLt; lia
  rw [h1, h2]; rfl

/-- Piece `a` with one more at place `j`. -/
def upTo (W : List (BitVec 64)) (j a : Nat) : List (BitVec 64) :=
  putPc W j (W.getD (5 * a) 0#64) (W.getD (5 * a + 1) 0#64) (W.getD (5 * a + 2) 0#64) (W.getD (5 * a + 3) 0#64) (4294967296#64 + W.getD (5 * a + 4) 0#64)

/-- One copy step: piece `a + i` with one more stands at place `p + i`. -/
theorem up_step {W : List (BitVec 64)} {p a i : Nat} (hp : 5 * (p + i) + 5 ≤ W.length) (ha : a + i < p) (h : pcs W p i = (pcs W a i).map Piece.up) :
    pcs (upTo W (p + i) (a + i)) p (i + 1) = (pcs (upTo W (p + i) (a + i)) a (i + 1)).map Piece.up := by
  have hb : ∀ {g n : Nat}, g + n ≤ p + i → pcs (upTo W (p + i) (a + i)) g n = pcs W g n := fun {g n} hg => pcs_congr fun j _ hj => putPc_below hp (by lia) _ _ _ _ _
  have hl : pcAt (upTo W (p + i) (a + i)) (p + i) = (pcAt W (a + i)).up := by
    unfold upTo
    rw [putPc_at hp, up_pc]; rfl
  rw [pcs_last, hb (Nat.le_refl _), hb (by lia), hl, h, pcs_last, List.map_append]
  rfl

/-- Four words as cells. -/
theorem words4 (a v0 v1 v2 v3 : BitVec 64) : (a ↦₆₄* [v0, v1, v2, v3]) = (a ↦₆₄ v0) ∗ (((a + 8#64) ↦₆₄ v1) ∗ (((a + 16#64) ↦₆₄ v2) ∗ ((a + 24#64) ↦₆₄ v3))) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rfl

/-- The array around piece `e`, its set as an array of four words. -/
theorem pool_close4 {P : BitVec 64} {W : List (BitVec 64)} {e : Nat} (he : 5 * e + 5 ≤ W.length) (v0 v1 v2 v3 v4 : BitVec 64) :
    (P ↦₆₄* putPc W e v0 v1 v2 v3 v4) = (P ↦₆₄* W.take (5 * e)) ∗ ((At P e ↦₆₄* [v0, v1, v2, v3]) ∗ (((At P e + 32#64) ↦₆₄ v4) ∗ (At P (e + 1) ↦₆₄* W.drop (5 * e + 5)))) := by
  rw [pool_close he, words4]; ac_rfl

/-- A parameter's piece. -/
theorem par_pc {n : Nat} (hn : n < 256) {G : List (BitVec 64)} (hG : G = [0#64, 0#64, 0#64, 0#64].set (n / 64) (1#64 <<< (n % 64))) :
    G = [(Piece.par n).g0, (Piece.par n).g1, (Piece.par n).g2, (Piece.par n).g3] := by
  subst hG
  have : n / 64 = 0 ∨ n / 64 = 1 ∨ n / 64 = 2 ∨ n / 64 = 3 := by lia
  rcases this with h | h | h | h <;> simp [Piece.par, h]

variable [XHost]

/-- The frame's pool. -/
theorem FrameOK.pool {F : BitVec 64} (h : FrameOK F) {W : List (BitVec 64)} (hl : W.length = 26000) : PoolOK (F + 33096#64) W := by
  have hF := h.top
  have hPt : (F + 33096#64).toNat = F.toNat + 33096 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  exact ⟨hl, by lia, by lia, h.wr.within (by rw [show F + 33096#64 - F = 33096#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)⟩

omit [XHost] in
theorem lim_at (F : BitVec 64) : F + 241056#64 = At (F + 33096#64) 5199 := by unfold At; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_sCopy (hins : insC.Meets (Kraken.Labels.label! "lvl_nf_ins")) (f : Fr) (σ : St) (r : Nat × Nat) (i : Nat) : Goal x d lo R ra t (.sCopy f σ r i) := by
  xenter hk
  obtain ⟨hE, hG, hr1, hr2, hi, hpi, hax, hdx, hcx, h9, hM, hrun⟩ := hpre
  have hfl := hG.st.lens
  have hwl := hfl.W
  have hsp := hG.sp
  have hPO := hE.fr.pool hwl
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hG.rbp]; exact hE.rbp.symm
  have hFr : RdOK (x.F + 304#64) 8 := (RdOK.of_wr hE.fr.wr).within (by rw [show x.F + 304#64 - x.F = 304#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have h12 := hG.r12
  have hslice := slice_pcs hG.st hr1 hr2
  have hlim := lim_at x.F
  simp only [cutMem]
  unfold BM FrM Limits
  rw [hlim]
  generalize hP : x.F + 33096#64 = P at *
  obtain ⟨-, hP0, hPb, hPw⟩ := hPO
  rw [hbp] at hFr ⊢
  xstep 3
  ·
    rename_i hlt
    rw [hcx, BitVec.ult_eq_decide, decide_eq_true_eq, At_toNat hPb (by lia), At_toNat hPb (by lia)] at hlt
    xcut (.fail f)
    · refine ⟨hE, ⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hfl, ?_⟩
      rw [hrun]
      show (if _ then _ else _) = _
      rw [ite_eq_right]
      rw [List.length_map, hslice, pcs_length]; lia
    · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp]; xsep hm
    · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia
  rename_i hlt
  rw [hcx, BitVec.ult_eq_decide, decide_eq_false_iff_not, At_toNat hPb (by lia), At_toNat hPb (by lia)] at hlt
  have hp5 : 5 * (σ.pool.length + i) + 5 ≤ f.W.length := by lia
  have hwe : WrOK s.regs.rcx.toBitVec 40 := hPw.within (by
    rw [hcx]; unfold At
    rw [show P + BitVec.ofNat 64 (40 * (σ.pool.length + i)) - P = BitVec.ofNat 64 (40 * (σ.pool.length + i)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  xstep 2
  ·
    rename_i he
    rw [hax, hdx] at he
    have hin : r.1 + i = r.2 := (At_inj hPb (by lia) (by lia)).mp he
    have hin' : i = r.2 - r.1 := by lia
    rw [pool_open hp5, ← hcx]
    xrun hk
    obtain ⟨b1, b2, b3⟩ := hE.bas
    have har : StackArea lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hE.area.below (n := 80) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hsp, b2]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    obtain ⟨W1, hW1⟩ : ∃ W1, W1 = putPc f.W (σ.pool.length + i) 0#64 0#64 0#64 0#64 4294967296#64 := ⟨_, rfl⟩
    have hl1 : W1.length = 26000 := by rw [hW1, putPc_length hp5]; exact hwl
    have hs1 : SameBelow (5 * σ.pool.length) f.W W1 := ⟨by rw [hl1, hwl], fun j hj => by rw [hW1]; exact putPc_below hp5 (by lia) _ _ _ _ _⟩
    have e1 : (σ.slice r.1 r.2).map Piece.up = pcs W1 σ.pool.length i := by
      rw [hslice, ← hin', ← hM, hW1]
      exact (pcs_congr fun j _ hj => putPc_below hp5 (by lia) _ _ _ _ _).symm
    have e2 : Piece.num 1 = pcAt W1 (σ.pool.length + i) := by rw [hW1, putPc_at hp5]; rfl
    have hgo : go x.d x.l x.σ = match ins (pcs W1 σ.pool.length i) (pcAt W1 (σ.pool.length + i)) σ.b with
        | none => none
        | some (M, b') => St.keep { σ with pool := σ.pool ++ M, b := b' } x.l (σ.pool.length, σ.pool.length + M.length) := by
      rw [hrun, ← e1, ← e2]
      show (if _ then _ else _) = _
      rw [ite_eq_left (by rw [e1, pcs_length]; lia)]
      rfl
    refine wpS_callP hins (⟨P, W1, σ.pool.length, i, σ.b⟩ : InsA) lo
      (F := ((bas t + 72#64) ↦₆₄ ra.toBitVec) ∗ ((bas t + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ anyL (bas t) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗
        (((s.regs.rbp.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((s.regs.rbp.toBitVec + 304#64) ↦₆₄ At P 5199)) ∗ Tab s.regs.rbp.toBitVec f.bits f.tab ∗
          ((s.regs.rbp.toBitVec + 288#64) ↦₃₂ f.left) ∗ ((s.regs.rbp.toBitVec + 292#64) ↦₃₂ f.dep) ∗ ((s.regs.rbp.toBitVec + 296#64) ↦₃₂ f.np)) ∗ R)
      ?_ hG.df har (by show lo.toNat + 8 + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; lia) ⟨⟨hl1, hP0, hPb, hPw⟩, h12, hcx, by show σ.pool.length + i < 5200; lia, hG.r13⟩ ?_
    · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((P ↦₆₄* W1) ∗ _)
      rw [hsp, hW1, pool_close hp5, ← hcx, h9]
      xent
    intro W' s' ⟨g12, gsb, gans⟩
    have hs2 : SameBelow (5 * σ.pool.length) f.W W' := hs1.trans gsb (Nat.le_refl _)
    have hl2 : W'.length = 26000 := by rw [gsb.1]; exact hl1
    show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ ((P ↦₆₄* W') ∗ _)))
    rw [hsp]
    dsimp only at gans
    cases hI : ins (pcs W1 σ.pool.length i) (pcAt W1 (σ.pool.length + i)) σ.b with
    | none =>
      rw [hI] at gans hgo
      have hax : s'.regs.rax.toBitVec = 0#64 := gans
      simp only [afterP]
      xrun hk
      xcut (.fail { f with W := W' })
      · exact ⟨hE, ⟨hG.sp, hG.rbp, hG.r15, hG.r14, rfl⟩, ⟨hfl.bits, hfl.tab, hl2⟩, hgo⟩
      · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp]; xsep hm
      · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia
    | some q =>
      obtain ⟨M, b'⟩ := q
      rw [hI] at gans hgo
      obtain ⟨hax, hb, hMl, hMp⟩ := (show s'.regs.rax.toBitVec = At P (σ.pool.length + M.length) ∧ s'.regs.r13.toBitVec.toNat = b' ∧ M.length ≤ i + 1 ∧
        pcs W' σ.pool.length M.length = M from gans)
      have hble := hG.ble
      have hbb := (ins_ok hI).2.2.1
      have hne := At_ne_zero hP0 hPb (show σ.pool.length + M.length ≤ 5200 by lia)
      rw [← hax] at hne
      have hax0 : (s'.regs.rax.toBitVec == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hne
      have hr12 : s'.regs.r12 = s.regs.r12 := g12
      simp only [afterP]
      xrun hk
      xcut (.keep { f with W := W' } { σ with pool := σ.pool ++ M, b := b' } (σ.pool.length, σ.pool.length + M.length))
      · have hln : (σ.pool ++ M).length = σ.pool.length + M.length := List.length_append
        refine ⟨hE, ⟨⟨hG.sp, hG.rbp, hG.r15, hG.r14, rfl⟩, hG.rbx, ?_, hb, by show b' ≤ _; lia, (hG.st.write hs2).grow hMp (by lia) b',
          Ok.grow hG.ok (fun q hq => fit_pcs W' σ.pool.length M.length q (by rw [hMp]; exact hq)) (by lia) (by lia), hG.new⟩,
          Nat.le_add_right _ _, Nat.le_of_eq hln.symm, ⟨?_, ?_⟩, hgo⟩
        · rw [hP]; show s'.regs.rax.toBitVec = At P (σ.pool ++ M).length; rw [hln]; exact hax
        · rw [hP]; show s'.regs.r12.toBitVec = _; rw [hr12]; exact h12
        · rw [hP]; exact hax
      · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp]; xsep hm
      · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia
  ·
    rename_i he
    have hin : r.1 + i < r.2 := by
      rcases Nat.lt_or_ge (r.1 + i) r.2 with h | h
      · exact h
      · rw [hax, hdx, show r.1 + i = r.2 by lia, beq_self_eq_true] at he; cases he
    have hfs : r.1 + i < σ.pool.length := by lia
    have hwa : RdOK s.regs.rax.toBitVec 40 := (RdOK.of_wr hPw).within (by
      rw [hax]; unfold At
      rw [show P + BitVec.ofNat 64 (40 * (r.1 + i)) - P = BitVec.ofNat 64 (40 * (r.1 + i)) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
    have htl : (f.W.take (5 * (σ.pool.length + i))).length = 5 * (σ.pool.length + i) := by rw [List.length_take]; lia
    have hTg : ∀ j, j < 5 * (σ.pool.length + i) → (f.W.take (5 * (σ.pool.length + i))).getD j 0#64 = f.W.getD j 0#64 := fun j hj => take_getD hj
    have hopen : (P ↦₆₄* f.W.take (5 * (σ.pool.length + i))) = _ := pool_open (e := r.1 + i) (by lia)
    rw [hTg _ (by lia), hTg _ (by lia), hTg _ (by lia), hTg _ (by lia), hTg _ (by lia), ← hax] at hopen
    rw [pool_open hp5, ← hcx, hopen]
    xrun hk
    xcut (.sCopy { f with W := upTo f.W (σ.pool.length + i) (r.1 + i) } σ r (i + 1))
    · refine ⟨hE, ⟨⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hG.rbx, ?_, hG.r13, hG.ble, hG.st.write ⟨putPc_length hp5 _ _ _ _ _, fun j hj => putPc_below hp5 (by lia) _ _ _ _ _⟩, hG.ok, hG.new⟩,
        hr1, hr2, by lia, by lia, ?_, ?_, ?_, h9, up_step hp5 hfs hM, hrun⟩
      · rw [hP]; exact h12
      · rw [hP]; show s.regs.rax.toBitVec + 40#64 = _; rw [hax]; exact At_succ P _
      · rw [hP]; exact hdx
      · rw [hP]; show s.regs.rcx.toBitVec + 40#64 = _; rw [hcx]; exact At_succ P _
    · simp only [cutMem]; unfold BM FrM Limits
      rw [hlim, hP, hbp]; unfold upTo; rw [pool_close hp5, ← hcx, hopen, ← h9]
      xsep hm
    · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia

set_option maxHeartbeats 4000000 in
theorem r_param (f : Fr) (y : Name) : Goal x d lo R ra t (.param f y) := by
  xenter hk
  obtain ⟨hE, hG, hl, hrun⟩ := hpre
  have hfl := hG.st.lens
  have hwl := hfl.W
  have hsp := hG.sp
  have hPO := hE.fr.pool hwl
  have hbp : x.F = s.regs.rbp.toBitVec := by rw [hG.rbp]; exact hE.rbp.symm
  have hFw := hE.fr.wr
  have hFr : RdOK (x.F + 304#64) 8 := (RdOK.of_wr hE.fr.wr).within (by rw [show x.F + 304#64 - x.F = 304#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have h12 := hG.r12
  have hnp := hG.st.np
  have hpar := hG.st.par
  have hroom := hG.st.room
  have hlim := lim_at x.F
  simp only [cutMem]
  unfold BM FrM Limits
  rw [hlim]
  generalize hP : x.F + 33096#64 = P at *
  obtain ⟨-, hP0, hPb, hPw⟩ := hPO
  rw [hbp] at hFr hFw ⊢
  xrun hk
  ·
    rename_i h
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h
    replace h : 256 ≤ f.np.toNat := Nat.le_of_not_lt h
    xcut (.fail f)
    · refine ⟨hE, ⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hfl, ?_⟩
      rw [hrun]; unfold kPar; rw [ite_eq_right (by lia)]
    · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp]; xsep hm
    · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia
  ·
    rename_i h
    rw [h12, BitVec.ult_eq_decide, decide_eq_true_eq, At_toNat hPb (by lia), At_toNat hPb (by lia)] at h
    xcut (.fail { f with np := f.np + 1#32 })
    · refine ⟨hE, ⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, ⟨hfl.bits, hfl.tab, hfl.W⟩, ?_⟩
      rw [hrun]; unfold kPar; rw [ite_eq_right (by lia)]
    · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp]; xsep hm
    · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia
  rename_i h256 _ _ _ _ h
  rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h256
  replace h256 : f.np.toNat < 256 := h256
  rw [h12, BitVec.ult_eq_decide, decide_eq_false_iff_not, At_toNat hPb (by lia), At_toNat hPb (by lia)] at h
  have hp5 : 5 * x.σ.pool.length + 5 ≤ f.W.length := by lia
  have hwe : WrOK s.regs.r12.toBitVec 40 := hPw.within (by
    rw [h12]; unfold At
    rw [show P + BitVec.ofNat 64 (40 * x.σ.pool.length) - P = BitVec.ofNat 64 (40 * x.σ.pool.length) by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  have hix : (BitVec.setWidth 64 (f.np >>> 6)).toNat = f.np.toNat / 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have hix4 : (BitVec.setWidth 64 (f.np >>> 6)).toNat < 4 := by lia
  have hwx : WrOK (s.regs.r12.toBitVec + BitVec.setWidth 64 (f.np >>> 6) * 8#64) 8 := hwe.within (by
    rw [show s.regs.r12.toBitVec + BitVec.setWidth 64 (f.np >>> 6) * 8#64 - s.regs.r12.toBitVec = BitVec.setWidth 64 (f.np >>> 6) * 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia)
  rw [pool_open hp5, ← h12]
  xstep 4
  refine Add.wk_mem (P' := (s.regs.r12.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((s.regs.r12.toBitVec + 32#64) ↦₆₄ f.W.getD (5 * x.σ.pool.length + 4) 0#64) ∗
    ((s.regs.rbp.toBitVec + 296#64) ↦₃₂ (f.np + 1#32)) ∗ ((bas t + 72#64) ↦₆₄ ra.toBitVec) ∗ ((bas t + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ anyL (bas t) ∗ memRegion lo ((bas t).toNat - lo.toNat) ∗
    X86WP.Heap.pointsToWords32 x.B x.us ∗ (s.regs.rbp.toBitVec ↦₆₄* [0#64, 0#64, 0#64, 0#64]) ∗ ((s.regs.rbp.toBitVec + 304#64) ↦₆₄ At P 5199) ∗ Tab s.regs.rbp.toBitVec f.bits f.tab ∗
    ((s.regs.rbp.toBitVec + 288#64) ↦₃₂ f.left) ∗ ((s.regs.rbp.toBitVec + 292#64) ↦₃₂ f.dep) ∗ (P ↦₆₄* f.W.take (5 * x.σ.pool.length)) ∗
    (At P (x.σ.pool.length + 1) ↦₆₄* f.W.drop (5 * x.σ.pool.length + 5)) ∗ R) (by rw [words4 s.regs.r12.toBitVec]; xent) ?_
  xrun hk
  have hsh : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 f.np)).toNat &&& 63 = x.σ.par.length % 64 := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero, ← hnp]
    lia
  have hl256 : x.σ.par.length < 256 := by lia
  rw [hsh, hix, hnp, par_pc hl256 rfl]
  obtain ⟨W1, hW1⟩ : ∃ W1, W1 = putPc f.W x.σ.pool.length (Piece.par x.σ.par.length).g0 (Piece.par x.σ.par.length).g1 (Piece.par x.σ.par.length).g2 (Piece.par x.σ.par.length).g3
    (BitVec.setWidth 64 (f.np + 1#32)) := ⟨_, rfl⟩
  have hs1 : SameBelow (5 * x.σ.pool.length) f.W W1 := ⟨by rw [hW1]; exact putPc_length hp5 _ _ _ _ _, fun j hj => by rw [hW1]; exact putPc_below hp5 hj _ _ _ _ _⟩
  have hv : (f.np + 1#32).toNat = x.σ.par.length + 1 := by rw [BitVec.toNat_add, hnp, BitVec.toNat_ofNat]; lia
  have hM : pcs W1 x.σ.pool.length [Piece.par x.σ.par.length].length = [Piece.par x.σ.par.length] := by
    show pcs W1 x.σ.pool.length 1 = _
    have e1 : ((BitVec.setWidth 64 (f.np + 1#32)).setWidth 32).toNat = x.σ.par.length + 1 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hv]; lia
    have e2 : (BitVec.setWidth 64 (f.np + 1#32) >>> 32).toNat = 0 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, hv]; lia
    rw [pcs_succ, pcs_zero, hW1, putPc_at hp5, e1, e2]
    rfl
  have hln : (x.σ.pool ++ [Piece.par x.σ.par.length]).length = x.σ.pool.length + 1 := List.length_append
  xcut (.keep { f with np := f.np + 1#32, W := W1 } { x.σ with pool := x.σ.pool ++ [Piece.par x.σ.par.length], par := x.σ.par ++ [y] } (x.σ.pool.length, x.σ.pool.length + 1))
  · refine ⟨hE, ⟨⟨hG.sp, hG.rbp, hG.r15, hG.r14, hG.df⟩, hG.rbx, ?_, hG.r13, hG.ble, ((hG.st.write hs1).name (x := y) hv hl256).grow hM (by show x.σ.pool.length + 1 ≤ 5200; lia) x.σ.b,
      Ok.grow (Ok.name hG.ok (x := y) hl256) (fun q hq => by rw [List.mem_singleton.1 hq]; exact Piece.Fit.par hl256) (by show x.σ.pool.length + 1 ≤ 5200; lia) hG.ble, hG.new⟩,
      Nat.le_succ _, Nat.le_of_eq hln.symm, ⟨?_, ?_⟩, ?_⟩
    · rw [hP]; show s.regs.r12.toBitVec + 40#64 = At P (x.σ.pool ++ [Piece.par x.σ.par.length]).length; rw [hln, h12]; exact At_succ P _
    · rw [hP]; exact h12
    · rw [hP]; show s.regs.r12.toBitVec + 40#64 = _; rw [h12]; exact At_succ P _
    · rw [hrun]; unfold kPar; rw [ite_eq_left ⟨hl256, by lia⟩]
  · simp only [cutMem]; unfold BM FrM Limits; rw [hlim, hP, hbp, hW1, pool_close4 hp5, ← h12]; xsep hm
  · show cutMeas x _ < cutMeas x _; simp only [cutMeas]; lia

end

end ConLecheX86.F2.Prove.Lvl.Nf
