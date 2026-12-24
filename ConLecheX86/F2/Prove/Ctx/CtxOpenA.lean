import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode

/-- **The made node's last two units are 0** where the store did not have it: one intern makes at most one node, at or above the old top. -/
theorem made_free {st st' : Store} {v : NodeE} {r : Handle} {img img' : StoreImg2} (hi : st.internE2 v = some (r, st')) (htop : img.top = st.top)
    (hf : Fresh02 img img' r 2) : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none → u64At img'.us (h + 4) = 0#64 := by
  intro h ent h1 h2
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [h1] at h2; exact absurd h2 (by simp)
  · by_cases e : h = placeU st.top (.e v)
    · subst e
      exact hf (by rw [htop]; exact top_le_place _ _)
    · exfalso
      revert h1
      simp only [addNode2, Std.HashMap.getElem?_insert]
      rw [ite_eq_right (by simpa using fun h => e h.symm), h2]
      simp

/-- One intern only adds to the store. -/
theorem made_ext {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hi : st.internE2 v = some (r, st')) : Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact addNode2_ext hwf _

theorem padTo_self {l : List Handle} {d : Nat} (h : l.length = d) : padTo l d = l := by
  rw [padTo_le (by omega), ← h, List.take_length]

section Fill

variable {V : Tables2} {x : OpenArgs V} {p : Nat} {ws : List (BitVec 32)}

/-- One more empty place: its first two words written. -/
theorem TabAt.empty (hT : TabAt x p ws) (hl : x.opened.length ≤ p) (hlow : x.lows.length = x.opened.length) (hp : p < 65536) {b : BitVec 32} (hb : b.toNat = p) :
    TabAt x (p + 1) ((ws.set (4 * p + 0) 0#32).set (4 * p + 1) b) := by
  obtain ⟨tp, h⟩ := hT
  have hL := h.len
  have e : (padTo x.opened p).length = p := padTo_length _ _
  have b0 : 4 * p + 0 < ws.length := by omega
  have b1 : 4 * p + 1 < (ws.set (4 * p + 0) 0#32).length := by rw [List.length_set]; omega
  refine ⟨BitVec.ofNat 64 (p + 1), ?_⟩
  rw [padTo_succ hl, padTo_succ (by rw [hlow]; exact hl)]
  refine h.fill (by rw [e]; exact hp) (by rw [List.length_set, List.length_set]; exact hL) (by rw [e, BitVec.toNat_ofNat]; omega) ?_ ?_ ?_
  · rw [e, cwd_other b1 (by omega) (by omega) (by omega), cwd_same b0 (by omega)]; rfl
  · rw [e, cwd_same b1 (by omega)]; exact hb
  · intro q j hq hj
    rw [e] at hq
    rw [cwd_other b1 (by omega) hj (by omega), cwd_other b0 (by omega) hj (by omega)]

end Fill

variable [XHost]

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 1000000 in
include hk in
/-- `ctx_open__fill`: an empty place more. -/
theorem r_fill (p : Nat) (ws : List (BitVec 32)) (sers : List (BitVec 64)) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.fill p ws sers) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hax, hpd, hlp, hd, hT, hSr⟩ := hpre
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hp : p < 65536 := by omega
  have hL : ws.length = 262144 := hT.choose_spec.len
  rw [← h14] at hwC hwP
  have a0 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) hax hp (by decide) (by omega)
  have a1 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 1) (c := 277872644) hax hp (by decide) (by omega)
  have aP : AtP s.regs.r14.toBitVec _ _ := AtP.word hax hp
  have wP := aP.wr hwP
  have w0 := a0.wr hwC
  have w1 := a1.wr hwC
  have b0 : 4 * p + 0 < ws.length := by omega
  have b1 : 4 * p + 1 < (ws.set (4 * p + 0) 0#32).length := by rw [List.length_set]; omega
  have hb : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = p := by rw [BitVec.toNat_setWidth, hax]; omega
  have hX1 : (s.regs.rax.toBitVec + 1#64).toNat = p + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hax]; omega
  have hT1 := hT.empty hlp hT0.lowsLen hp hb
  have hSr1 := hSr.fill hlp hp
  have bP : p < sers.length := by rw [hSr.len]; exact hp
  have K := fun (_ : Unit) => And.intro hX1 hax
  clear hX1 hax hb
  simp only [OpenMem, CtxCells, PlaceCells]
  rw [← h14, ← h15]
  xstep 3
  refine wr_in (wrC (v := 0#32) rfl a0 (by xent) b0) fun hw0 => ?_
  xstep 1
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rax.toBitVec) rfl a1 (by xent) b1) fun hw1 => ?_
  xstep 1
  refine wr_in (wrP (v := 0#64) rfl aP (by xent) bP) fun hwp => ?_
  xrun hk
  ·
    rename_i hd'
    have hX1 := (K ()).1
    have hne : p + 1 ≠ t.regs.rdi.toBitVec.toNat := by
      intro e
      rw [show s.regs.rax.toBitVec + 1#64 = s.regs.rdi.toBitVec from BitVec.eq_of_toNat_eq (hX1.trans (e.trans (by rw [hdi])))] at hd'
      simp at hd'
    xcut (.fill (p + 1) ((ws.set (4 * p + 0) 0#32).set (4 * p + 1) (BitVec.setWidth 32 s.regs.rax.toBitVec)) (sers.set p 0#64))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hX1, by omega, by omega, hd, hT1, hSr1⟩
    · simp only [OpenMem, CtxCells, PlaceCells]
      rw [← h14, ← h15]
      xsep hm
    · show _ + _ < _ + _
      omega
  ·
    rename_i hd'
    have hX1 := (K ()).1
    have he : p + 1 = t.regs.rdi.toBitVec.toNat := by rw [← hdi, ← hd']; exact hX1.symm
    xcut (.top ((ws.set (4 * p + 0) 0#32).set (4 * p + 1) (BitVec.setWidth 32 s.regs.rax.toBitVec)) (sers.set p 0#64))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hd, by rw [← he]; exact hT1, by rw [← he]; exact hSr1⟩
    · simp only [OpenMem, CtxCells, PlaceCells]
      rw [← h14, ← h15]
      xsep hm
    · show _ < _ + _
      omega

set_option maxHeartbeats 1000000 in
include hk in
/-- `ctx_open`: the ways in. -/
theorem r_entry (hfv : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar")) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  have htop := hT0.top
  have hle := hT0.le
  have hlow := hT0.lowsLen
  have hself : ∀ d, x.opened.length = d → TabAt x d x.ws := fun d h => ⟨x.top, by rw [padTo_self h, padTo_self (hlow.trans h)]; exact hT0⟩
  have K := fun (_ : Unit) => htop
  clear htop
  simp only [OpenMem, CtxCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hd he
    have hd' : t.regs.rdi.toBitVec.toNat < 65536 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hd; rw [← hdi]; exact hd
    have hlen : x.opened.length = t.regs.rdi.toBitVec.toNat := by rw [← K (), he, hdi]
    xcut (.top x.ws x.sers)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hd', hself _ hlen, .start hPT (Nat.le_of_eq hlen.symm)⟩
    · simp only [OpenMem, CtxCells]
      rw [← h14, ← h15]
      exact hm
  ·
    rename_i hd
    have hd' : ¬ t.regs.rdi.toBitVec.toNat < 65536 := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hd; rw [← hdi]; exact hd
    have hbv := Contract.Meets.mono_room hfv (Nat.le_add_right mk 32) hd64
    refine exit_runs (fun m hm' => ?_)
    refine jmp_tail hbv (C := ctxOpenC V) (x := x) (R := R) (ra := ra) (t := t)
      (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
      (F := CtxCells s.regs.r14.toBitVec x.top x.low x.ws ∗ PlaceCells s.regs.r14.toBitVec x.first x.left x.ser x.sers x.tab ∗ ((s.regs.r14.toBitVec + 3744#64) ↦₃₂ x.mq))
      ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends
      (fun _ hst => Or.inl hst)
    case hsp => exact hsp
    case hsv => exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    case hkp => exact hkept
    case hdf => exact hdf
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 8; rw [hsp]; exact hal
    case hd => omega
    case hargs => exact ⟨hiok, hvok, by show (x.st.decodeE s.regs.rsi.toBitVec.toNat).isSome; rw [hsi]; exact hdec⟩
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ V.acc s.regs.r14.toBitVec x.vi ∧ True
      rw [h14, h15]; exact ⟨hacc, hvacc, trivial⟩
    case hstk => show StackAt (mk + 32) s.regs.rsp.toBitVec; rw [hsp]; exact hstk
    case hm =>
      dsimp only
      simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, MachineData.noMem, CtxCells, sepConj_emp]
      rw [hsp]
      xsep hm'
    case hpost =>
      intro u
      simp only [ConLecheX86.F2.Prove.Store.mkFVarVC, mkVC2, sepExists_sepConj]
      refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
      rw [sepConj_assoc]
      refine pure_elim fun hφ => ?_
      obtain ⟨hmk, hok', hvok', hvacc', hgr, hfr, hpad⟩ := hφ
      replace hmk : x.st.mkFVar2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some (u.regs.rax.toBitVec.toNat, st') := by
        rw [← hdi, ← hsi]; exact hmk
      have hm29 : t.regs.rdi.toBitVec.toNat < 2 ^ 29 ∧
          x.st.internE2 (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) = some (u.regs.rax.toBitVec.toNat, st') := by
        unfold Store.mkFVar2 at hmk
        split at hmk
        · exact ⟨by assumption, hmk⟩
        · exact absurd hmk (by simp)
      have hX : Ext x.st st' := made_ext hiok.wf hm29.2
      have hpl : ∀ i v, placed i t.regs.rdi.toBitVec.toNat v = i := fun i v => by unfold placed; rw [ite_eq_right hd']
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right x.top (Entails.sepExists_right x.ws (Entails.sepExists_right x.sers ?_)))))
      simp only [openedAt, lowsAt, mqAt, ite_eq_right hd', hpl]
      refine entails_trans ?_ (SepProp.pure_intro ⟨by unfold openS; rw [ite_eq_right hd', ite_eq_left hm29.1]; exact hm29.2, hok', hvok', by rw [← h14]; exact hvacc', hgr, hok',
        made_free hm29.2 hiok.top (hfr 2 (by simp)), hpad, hT0.ext hX, hP0.grow hT0 hiok hgr, hPT.ext hiok.wf hX⟩)
      simp only [CtxCells, sepConj_emp]
      rw [← h14, ← h15]
      xent
    case hends =>
      intro a u h
      obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
      exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩
  all_goals
    rename_i hd he hlt
    have hd' : t.regs.rdi.toBitVec.toNat < 65536 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hd; rw [← hdi]; exact hd
    have htop := K ()
  ·
    have hlt' : x.opened.length < t.regs.rdi.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [← htop, ← hdi]; exact hlt
    xcut (.fill x.opened.length x.ws x.sers)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, htop, hlt', Nat.le_refl _, hd', hself _ rfl, .start hPT (Nat.le_refl _)⟩
    · simp only [OpenMem, CtxCells]
      rw [← h14, ← h15]
      exact hm
    · show _ + _ < 2 ^ 70
      omega
  ·
    have hlt' : t.regs.rdi.toBitVec.toNat < x.opened.length := by
      have hne : x.top.toNat ≠ s.regs.rdi.toBitVec.toNat := fun h => by
        rw [BitVec.eq_of_toNat_eq h, beq_self_eq_true] at he; exact absurd he (by decide)
      simp only [BitVec.ult, decide_eq_false_iff_not] at hlt
      rw [← htop, ← hdi]; omega
    xcut (.off x.opened.length x.ws)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, htop, hlt', Nat.le_refl _, hself _ rfl⟩
    · simp only [OpenMem, CtxCells]
      rw [← h14, ← h15]
      exact hm
    · show _ + _ < 2 ^ 70
      omega

end Regions

end ConLecheX86.F2.Prove.Ctx
