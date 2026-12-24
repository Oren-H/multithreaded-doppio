import ConLecheX86.F2.Prove.Ctx.CtxOpenTop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode

def linked (ws : List (BitVec 32)) (c d : Nat) (x y z : BitVec 32) : List (BitVec 32) := ((ws.set (4 * c + 2) x).set (4 * d + 1) y).set (4 * d + 2) z

theorem linked_cwd {ws : List (BitVec 32)} {c d : Nat} {x y z : BitVec 32} (hl : ws.length = 262144) (hc : c < d) (hd : d < 65536) {q j : Nat} (hj : j < 4) :
    cwd (linked ws c d x y z) q j = if q = d ∧ j = 2 then z.toNat else if q = d ∧ j = 1 then y.toNat else if q = c ∧ j = 2 then x.toNat else cwd ws q j := by
  unfold linked
  rw [cwd_set (by simp only [List.length_set]; lia) (by decide) hj, cwd_set (by simp only [List.length_set]; lia) (by decide) hj, cwd_set (by lia) (by decide) hj]

variable [XHost]

/-- The access facts at a grown image. -/
theorem acc_grow {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img) (hg : Grow2 img img') : StoreAcc2 B S img' :=
  StoreAcc2.of_geom h hg.len hg.tabs hg.keep

omit [XHost] in
/-- A type that stands at a place stands there in every store that has grown. -/
theorem tyAt_ext {st st' : Store} {l : List Handle} {p : Nat} {T : Handle} (h : tyAt st l p = some T) (hx : Store.Ext st st') : tyAt st' l p = some T := by
  obtain ⟨v, hv, h0, ht⟩ := tyAt_var h
  rw [tyAt_get hv]
  have : st'.varTy v = some T := by
    unfold Store.varTy at ht ⊢
    split at ht
    · rename_i hw; rw [hx.viewE? hw]; exact ht
    · exact absurd ht (by simp)
  simp [h0, this]

omit [XHost] in
/-- Behind the names given an entry is empty. -/
theorem pad_zero {o : List Handle} {d q : Nat} (hq : q < d) (h : o.length ≤ q) : (padTo o d)[q]? = some 0 := by
  unfold padTo
  rw [List.take_of_length_le (by lia), List.getElem?_append_right h, List.getElem?_replicate_of_lt (by lia)]

omit [XHost] in
/-- **What the entry at the place `q` says of the variable there**: the word 0 is an empty place, and the number of any other node is in the store. -/
theorem stands_at {st : Store} (hwf : st.WF) {o : List Handle} {d : Nat} {lows : List Nat} {tp : BitVec 64} {ws : List (BitVec 32)} (h : CtxTab st (padTo o d) lows tp ws) {q : Nat} (hq : q < d) :
    (cwd ws q 0 = 0 → st.mqStandsAt o q = false) ∧ (cwd ws q 0 ≠ 0 → ∃ n T, st.viewE? (cwd ws q 0) = some (.fvar n T) ∧ n < 2 ^ 31 ∧ st.mqStandsAt o q = decide (mqName ≤ n)) := by
  rcases Nat.lt_or_ge q o.length with hl | hl
  · have hw := (padTo_get hq hl).trans (List.getElem?_eq_getElem hl)
    rw [h.node q _ hw]
    unfold Store.mqStandsAt
    rw [List.getElem?_eq_getElem hl]
    dsimp only
    unfold Store.mqHigh
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · cases hv : st.viewE? o[q] with
      | none => rfl
      | some e => exact absurd h0 (Nat.ne_of_gt (ConLecheX86.Link.viewE_pos hwf hv))
    · obtain ⟨T, -, hv⟩ := h.ty hw h0
      have hq' : q < 65536 := by
        have h1 := (List.getElem?_eq_some_iff.mp hw).1
        exact Nat.lt_of_lt_of_le h1 h.le
      have hc : tyCount st (padTo o d) q T ≤ q := by
        unfold tyCount
        exact Nat.le_trans List.countP_le_length (List.length_take_le _ _)
      exact ⟨_, _, hv, by unfold nameBase; lia, by rw [hv]⟩
  · rw [h.node q _ (pad_zero hq hl)]
    refine ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩
    unfold Store.mqStandsAt
    rw [List.getElem?_eq_none hl]

omit [XHost] in
/-- `q` for the number `n`, case by case. -/
theorem mqNum_low {st : Store} {o : List Handle} {mq : BitVec 32} {d n : Nat} (h : n < mqName) : mq = mqNum st o mq d n := (ite_eq_right fun h' => absurd h'.1 (Nat.not_le.mpr h)).symm

omit [XHost] in
theorem mqNum_keep {st : Store} {o : List Handle} {mq : BitVec 32} {d n : Nat} (h : mq.toNat < d) (h1 : st.mqStandsAt o mq.toNat = true) : mq = mqNum st o mq d n :=
  (ite_eq_right fun h' => h'.2 ⟨h, h1⟩).symm

omit [XHost] in
theorem mqNum_new {st : Store} {o : List Handle} {mq : BitVec 32} {d n : Nat} (hn : mqName ≤ n) (h : ¬ (mq.toNat < d ∧ st.mqStandsAt o mq.toNat = true)) : BitVec.ofNat 32 d = mqNum st o mq d n :=
  (ite_eq_left ⟨hn, h⟩).symm

/-- The word behind the opening, from the number asked for. -/
theorem mqNum_place {st₀ st st' : Store} {o : List Handle} {lows : List Nat} {tp : BitVec 64} {ws : List (BitVec 32)} (hT : CtxTab st₀ o lows tp ws) (hx : Ext st₀ st) (hx' : Ext st st') (hwf : st.WF)
    (hwf' : st'.WF) {mq : BitVec 32} {d n : Nat} {v T : Handle} (hv : st'.viewE? v = some (.fvar n T)) : mqNum st o mq d n = st'.mqPlaceAt o mq d v := by
  have zero : ∀ {s : Store}, s.WF → s.viewE? 0 = none := fun h => by
    cases h0 : Store.viewE? _ 0 with
    | none => rfl
    | some e => exact absurd (ConLecheX86.Link.viewE_pos h h0) (Nat.lt_irrefl 0)
  unfold mqNum Store.mqPlaceAt
  rw [mqStandsAt_ext hx' (fun v hp h0 => by obtain ⟨T, h1⟩ := hT.name _ v hp h0; exact ⟨_, hx.viewE? h1⟩) (zero hwf') (zero hwf)]
  have e : st'.mqHigh v = decide (mqName ≤ n) := by unfold Store.mqHigh; rw [hv]
  simp only [e, decide_eq_true_eq]

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
  (hmk : (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar_n"))

set_option maxHeartbeats 1000000 in
include hk in
theorem r_again (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ c : Nat) (sers : List (BitVec 64)) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.again st img vi ws v₀ c sers) := by
  xenter hk
  obtain ⟨hM, hE, hd, ⟨tp, hT⟩, hone, hcx, hr8, hf, hff, hSr⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hdi⟩ := id hM
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  have hT1 := hT.ext hone.made.ext
  have hok1 := hone.made.ok
  have hLen : (padTo x.opened t.regs.rdi.toBitVec.toNat).length = t.regs.rdi.toBitVec.toNat := padTo_length _ _
  have hwl := hT.len
  have hcd : c < t.regs.rdi.toBitVec.toNat := by have := tyAt_lt hf; rwa [hLen] at this
  obtain ⟨hgl, i, hvw, hi⟩ := hT1.number hf hff
  rw [hLen] at hgl hi
  obtain ⟨g, hg⟩ : ∃ g, g = cwd ws c 2 := ⟨_, rfl⟩
  rw [← hg] at hgl hvw
  have hDi : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hdi]
  have hG : (BitVec.setWidth 64 (ws.getD (4 * c + 2) 0#32)).toNat = g := by
    rw [BitVec.toNat_setWidth, hg]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ws.getD (4 * c + 2) 0#32).isLt (by decide))
  rw [← h14] at hwC
  have a1 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 2) (c := 277872648) hcx (by lia) (by decide) (by lia)
  have a2 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 1) (c := 277872644) hDi hd (by decide) (by lia)
  have a3 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 2) (c := 277872648) hDi hd (by decide) (by lia)
  have a4 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) hG (by lia) (by decide) (by lia)
  have r1 := a1.rd hwC
  have w1 := a1.wr hwC
  have w2 := a2.wr hwC
  have w3 := a3.wr hwC
  have r4 := a4.rd hwC
  have b1 : 4 * c + 2 < ws.length := by lia
  obtain ⟨hr24, hw24⟩ := stack_low hstk (n := 24) (by lia)
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  simp only [OpenMem2, CtxCells, StoreCells2]
  rw [← h14] at hwS
  rw [← h14, ← h15, hsp']
  xnormt
  have K := fun (_ : Unit) => And.intro hcx (And.intro hLen (And.intro hwl (And.intro hDi (And.intro hG (And.intro hg hi)))))
  rw [← hr8] at a1 r1 w1
  clear hr8 hcx hLen hwl hDi hG hg hi
  refine rd_in (rdC rfl a1 (by xent) b1) fun h1 => ?_
  xrun hk
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) rfl a1 (by xent) b1) fun h2 => ?_
  xrun hk
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rcx.toBitVec) rfl a2 (by xent) (by simp only [List.length_set]; have := (K ()).2.2.1; lia)) fun h3 => ?_
  xrun hk
  refine wr_in (wrC (v := ws.getD (4 * c + 2) 0#32) rfl a3 (by xent) (by simp only [List.length_set]; have := (K ()).2.2.1; lia)) fun h4 => ?_
  xrun hk
  obtain ⟨wf, hwf⟩ : ∃ wf, wf = linked ws c t.regs.rdi.toBitVec.toNat (BitVec.setWidth 32 s.regs.rdi.toBitVec) (BitVec.setWidth 32 s.regs.rcx.toBitVec) (ws.getD (4 * c + 2) 0#32) :=
    ⟨_, rfl⟩
  rw [show ((ws.set (4 * c + 2) (BitVec.setWidth 32 s.regs.rdi.toBitVec)).set (4 * t.regs.rdi.toBitVec.toNat + 1) (BitVec.setWidth 32 s.regs.rcx.toBitVec)).set
      (4 * t.regs.rdi.toBitVec.toNat + 2) (ws.getD (4 * c + 2) 0#32) = wf from hwf.symm]
  have W : ∀ q j, j < 4 → cwd wf q j = if q = t.regs.rdi.toBitVec.toNat ∧ j = 2 then g else if q = t.regs.rdi.toBitVec.toNat ∧ j = 1 then c else
      if q = c ∧ j = 2 then t.regs.rdi.toBitVec.toNat else cwd ws q j := by
    intro q j hq
    obtain ⟨hcx, hLen, hwl, hDi, hG, hg, hi⟩ := K ()
    rw [hwf, linked_cwd hwl hcd hd hq]
    have e1 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = t.regs.rdi.toBitVec.toNat := by rw [BitVec.toNat_setWidth, hDi]; lia
    have e2 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = c := by rw [BitVec.toNat_setWidth, hcx]; lia
    rw [e1, e2, hg]; rfl
  have hwfl : wf.length = 262144 := by rw [hwf]; unfold linked; simp only [List.length_set]; exact (K ()).2.2.1
  have hAx : (BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat = cwd ws g 0 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wf.getD (4 * g) 0#32).isLt (by decide))]
    have := W g 0 (by decide)
    simp only [Nat.reduceEqDiff, and_false, ite_false] at this
    exact this
  have hcnt : tyCount st (padTo x.opened t.regs.rdi.toBitVec.toNat) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat ≤ 65536 := by
    unfold tyCount
    exact Nat.le_trans List.countP_le_length (Nat.le_trans (List.length_take_le _ _) (Nat.le_of_lt hd))
  have hi32 : i + 1 < 2 ^ 32 := by have := (K ()).2.2.2.2.2.2; unfold nameBase at this; lia
  obtain ⟨-, hF, -, hsp6, -⟩ := live_facts2 hok1 hvw
  have hsp6' : cwd ws g 0 + 6 ≤ img.us.length := hsp6
  have hT32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := (kid_facts2 hiok hdec).2.2
  have hnum : (img.us.getD (cwd ws g 0 + 2) 0#32) = BitVec.ofNat 32 i := (u64At_pack (show u64At img.us (cwd ws g 0 + 2) = pack i t.regs.rsi.toBitVec.toNat from hF) (by lia) hT32).1
  have hix : (BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat + 2 < img.us.length := by rw [hAx]; lia
  have hcap : img.us.length ≤ 2 ^ 32 := by rw [hok1.arena.len]; exact hok1.wf2.cap_le
  have hB1 : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hone.made.grow.len, h15]; exact hwB
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 by rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hr24 hw24
  have K2 := fun (_ : Unit) => And.intro W (And.intro hAx (And.intro hnum hwf))
  have hN : (img.us.getD ((BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat + 2) 0#32 + 1#32).toNat = i + 1 := by
    rw [hAx, hnum, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have hN64 : (BitVec.setWidth 64 (img.us.getD ((BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat + 2) 0#32 + 1#32)).toNat = i + 1 := by
    rw [BitVec.toNat_setWidth, hN]; lia
  have NK : ∀ q, q = mqNum st x.opened x.mq t.regs.rdi.toBitVec.toNat (i + 1) →
      NamedOK x t st ws wf c q (BitVec.setWidth 64 (img.us.getD ((BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat + 2) 0#32 + 1#32)).toNat := fun q hq => by
    obtain ⟨-, -, -, -, -, hg, -⟩ := K ()
    rw [hN64]
    exact ⟨hf, hff, hwfl, by rw [← hg]; exact W, ⟨i, by rw [← hg]; exact hvw, rfl⟩, hq⟩
  have hreg : ∀ u : MachineData, u.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → u.regs.rbx = s.regs.rbx → u.regs.rbp = s.regs.rbp → u.regs.r12 = s.regs.r12 → u.regs.r13 = s.regs.r13 →
      u.regs.r14 = s.regs.r14 → u.regs.r15 = s.regs.r15 → u.df = s.df → Kept t u → u.regs.rsi = t.regs.rsi → NamedRegs t u :=
    fun u e1 e2 e3 e4 e5 e6 e7 e8 hk e9 => ⟨by rw [e1, hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), e2.trans hbx, e3.trans hbp, e4.trans h12, e5.trans h13, e6.trans h14, e7.trans h15, e8.trans hdf, hk, e9⟩
  have hD32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 32 t.regs.rdi.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdi]
  have hlt : ∀ b, (img.us.getD ((BitVec.setWidth 64 (wf.getD (4 * g) 0#32)).toNat + 2) 0#32 + 1#32).ult 2147483647#32 = b → (b = true ↔ i + 1 < mqName) := by
    intro b hb
    rw [← hb]
    simp only [BitVec.ult, decide_eq_true_eq, hN]
    exact Iff.rfl
  have hmq : ∀ b, x.mq.ult (BitVec.setWidth 32 s.regs.rdi.toBitVec) = b → (b = true ↔ x.mq.toNat < t.regs.rdi.toBitVec.toNat) := by
    intro b hb
    rw [← hb, hD32]
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by lia)]
  have hmem3 : ∀ {m : DataMem} (q : BitVec 32), m ⊨ (((s.regs.r14.toBitVec + 3744#64) ↦₃₂ q) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) wf ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 mk) mk ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ V.cells s.regs.r14.toBitVec vi ∗ (((s.regs.r14.toBitVec + 3672#64) ↦₆₄ (t.regs.rdi.toBitVec + 1#64)) ∗
        ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low)) ∗ PlaceCells s.regs.r14.toBitVec x.first x.left x.ser sers x.tab) ∗ R) →
      m ⊨ OpenMem3 V mk x R ra t img vi (t.regs.rdi.toBitVec + 1#64) wf sers q := by
    intro m q hm
    simp only [OpenMem3, CtxCells]
    rw [← h14, ← h15, hsp', ← hdi]
    xnormt
    rw [← hdi] at hm
    xsep hm
  clear hN hN64 hnum hF hsp6 hcnt a1 a2 a3 r1 w1 w2 w3 b1 h1 h2 h3 h4
  refine rd_in (rdC rfl a4 (by xent) (by lia)) fun h5 => ?_
  xrun hk
  · rename_i ha
    xcut (.named st img vi ws wf v₀ c x.mq sers)
    · exact ⟨hreg _ rfl rfl rfl rfl rfl rfl rfl rfl hkept rfl, hE, hd, ⟨tp, hT⟩, hone, NK _ (mqNum_low ((hlt _ ha).mp rfl)), hSr⟩
    · exact hmem3 _ (by simp only [StoreCells2]; xsep hm)
  ·
    rename_i ha hb _ _
    have hmq' := (hmq _ hb).mp rfl
    have a5 : AtC s.regs.r14.toBitVec _ _ := AtC.word (X := BitVec.setWidth 64 x.mq) (p := x.mq.toNat) (k := 0) (c := 277872640) (by rw [BitVec.toNat_setWidth]; lia) (by lia) (by decide) (by lia)
    have r5 := a5.rd hwC
    obtain ⟨z0, z1⟩ := stands_at hok1.wf hT1 hmq'
    have hw0 : cwd wf x.mq.toNat 0 = cwd ws x.mq.toNat 0 := by rw [W _ 0 (by decide)]; simp
    have hE64 : (BitVec.setWidth 64 (wf.getD (4 * x.mq.toNat) 0#32)).toNat = cwd ws x.mq.toNat 0 := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (wf.getD (4 * x.mq.toNat) 0#32).isLt (by decide))]; exact hw0
    have hix2 : (BitVec.setWidth 64 (wf.getD (4 * x.mq.toNat) 0#32)).toNat + 2 < img.us.length := by
      rw [hE64]
      by_cases h0 : cwd ws x.mq.toNat 0 = 0
      · lia
      · obtain ⟨n, T, hv, -, -⟩ := z1 h0
        have h1 : cwd ws x.mq.toNat 0 + 6 ≤ img.us.length := (live_facts2 hok1 hv).2.2.2.1
        lia
    have hbig : mqName ≤ i + 1 := Nat.not_lt.mp fun h => absurd ((hlt _ ha).mpr h) (by decide)
    have num : ∀ {E : BitVec 64}, E.toNat = cwd ws x.mq.toNat 0 → cwd ws x.mq.toNat 0 ≠ 0 →
        ((img.us.getD (E.toNat + 2) 0#32).ult 2147483647#32 = true → st.mqStandsAt x.opened x.mq.toNat = false) ∧
        ((img.us.getD (E.toNat + 2) 0#32).ult 2147483647#32 = false → st.mqStandsAt x.opened x.mq.toNat = true) := by
      intro E hE0 h0
      obtain ⟨n, T, hv, hn31, hst⟩ := z1 h0
      have hTd : (st.decodeE T).isSome := by
        have h3 := ConLecheX86.Link.decodeE_isSome_of_view hok1.wf hv
        rw [decodeE.eq_def, hv] at h3
        dsimp only at h3
        split at h3
        · rwa [Option.isSome_map] at h3
        · exact nomatch h3
      have hnum' : img.us.getD (cwd ws x.mq.toNat 0 + 2) 0#32 = BitVec.ofNat 32 n :=
        (u64At_pack (show u64At img.us (cwd ws x.mq.toNat 0 + 2) = pack n T from (live_facts2 hok1 hv).2.1) (by lia) (kid_facts2 hok1 hTd).2.2).1
      rw [hE0, hnum', hst]
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, decide_eq_false_iff_not]
      rw [Nat.mod_eq_of_lt (by lia)]
      exact ⟨fun h => Nat.not_le.mpr h, fun h => Nat.not_lt.mp h⟩
    refine rd_in (rdC rfl a5 (by xent) (by lia)) fun h6 => ?_
    xrun hk
    ·
      rename_i _ hz hn
      have h0 : cwd ws x.mq.toNat 0 ≠ 0 := by
        rw [← hw0]
        intro e
        rw [show wf.getD (4 * x.mq.toNat) 0#32 = 0#32 from BitVec.eq_of_toNat_eq e] at hz
        exact absurd hz (by decide)
      have hst := (num hE64 h0).2 hn
      xcut (.named st img vi ws wf v₀ c x.mq sers)
      · exact ⟨hreg _ rfl rfl rfl rfl rfl rfl rfl rfl hkept rfl, hE, hd, ⟨tp, hT⟩, hone, NK _ (mqNum_keep hmq' hst), hSr⟩
      · exact hmem3 _ (by simp only [StoreCells2]; xsep hm)
    ·
      rename_i _ hz
      xcut (.named st img vi ws wf v₀ c (BitVec.setWidth 32 s.regs.rdi.toBitVec) sers)
      · refine ⟨hreg _ rfl rfl rfl rfl rfl rfl rfl rfl hkept rfl, hE, hd, ⟨tp, hT⟩, hone, NK _ ?_, hSr⟩
        rw [hD32]
        exact mqNum_new hbig fun h => absurd h.2 (by rw [z0 (hw0.symm.trans (congrArg BitVec.toNat hz))]; decide)
      · exact hmem3 _ (by simp only [StoreCells2]; xsep hm)
    ·
      rename_i _ hz hn
      have h0 : cwd ws x.mq.toNat 0 ≠ 0 := by
        rw [← hw0]
        intro e
        rw [show wf.getD (4 * x.mq.toNat) 0#32 = 0#32 from BitVec.eq_of_toNat_eq e] at hz
        exact absurd hz (by decide)
      have hst := (num hE64 h0).1 hn
      xcut (.named st img vi ws wf v₀ c (BitVec.setWidth 32 s.regs.rdi.toBitVec) sers)
      · refine ⟨hreg _ rfl rfl rfl rfl rfl rfl rfl rfl hkept rfl, hE, hd, ⟨tp, hT⟩, hone, NK _ ?_, hSr⟩
        rw [hD32]
        exact mqNum_new hbig fun h => absurd h.2 (by rw [hst]; decide)
      · exact hmem3 _ (by simp only [StoreCells2]; xsep hm)
  · rename_i ha hb
    xcut (.named st img vi ws wf v₀ c (BitVec.setWidth 32 s.regs.rdi.toBitVec) sers)
    · refine ⟨hreg _ rfl rfl rfl rfl rfl rfl rfl rfl hkept rfl, hE, hd, ⟨tp, hT⟩, hone, NK _ ?_, hSr⟩
      rw [hD32]
      exact mqNum_new (Nat.not_lt.mp fun h => absurd ((hlt _ ha).mpr h) (by decide)) fun h => absurd ((hmq _ hb).mpr h.1) (by decide)
    · exact hmem3 _ (by simp only [StoreCells2]; xsep hm)

set_option maxHeartbeats 1000000 in
include hk hmk in
/-- `ctx_open__named`: the variable of the number asked for is made. -/
theorem r_named (st : Store) (img : StoreImg2) (vi : V.Img) (ws wf : List (BitVec 32)) (v₀ c : Nat) (q : BitVec 32) (sers : List (BitVec 64)) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.named st img vi ws wf v₀ c q sers) := by
  xenter hk
  obtain ⟨hM, hE, hd, ⟨tp, hT⟩, hone, hN, hSr⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hrsi⟩ := id hM
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hf, hff, hwfl, W, ⟨i, hvw, hni⟩, hq⟩ := hN
  have hT1 := hT.ext hone.made.ext
  have hok1 := hone.made.ok
  have hLen : (padTo x.opened t.regs.rdi.toBitVec.toNat).length = t.regs.rdi.toBitVec.toNat := padTo_length _ _
  have hcd : c < t.regs.rdi.toBitVec.toNat := by have := tyAt_lt hf; rwa [hLen] at this
  obtain ⟨hgl, i', hvw', hi⟩ := hT1.number hf hff
  obtain rfl : i' = i := by rw [hvw] at hvw'; cases hvw'; rfl
  rw [hLen] at hgl hi
  have hcnt : tyCount st (padTo x.opened t.regs.rdi.toBitVec.toNat) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat ≤ 65536 := by
    unfold tyCount
    exact Nat.le_trans List.countP_le_length (Nat.le_trans (List.length_take_le _ _) (Nat.le_of_lt hd))
  have hi32 : i' + 1 < 2 ^ 32 := by unfold nameBase at hi; lia
  have hdec1 : (st.decodeE t.regs.rsi.toBitVec.toNat).isSome := by
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hdec
    rw [decodeE_ext hone.made.ext hX]; rfl
  obtain ⟨hr24, hw24⟩ := stack_low hstk (n := 32) (by lia)
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hr24 hw24
  simp only [OpenMem3, CtxCells, StoreCells2]
  rw [← h14, ← h15, hsp']
  xnormt
  clear hcnt hgl hvw'
  xrun hk
  xcallHe hmk with (⟨st, img, vi⟩ : MkArgs2 V) (frame := F)
  case F =>
    exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 3672#64) ↦₆₄ (t.regs.rdi.toBitVec + 1#64)) ∗
      ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) wf ∗
      PlaceCells s.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((s.regs.r14.toBitVec + 3744#64) ↦₃₂ q) ∗ R
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2]
    rw [show s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hok1, hone.vok, by rw [hni]; exact hi32, by rw [hrsi]; exact hdec1⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨acc_grow hacc hone.made.grow, hone.vacc, trivial⟩
  case hstk =>
    show StackAt mk (s.regs.rsp.toBitVec - 8)
    rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact stack_sub hstk (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
    exact X86WP.Runs.done (Or.inl (open_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_tr hkept hk'⟩ (to_any hm' (by xent))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2]
    refine open3 fun st2 img2 vi2 hφ => ?_
    obtain ⟨hrun, hok2, hvok2, hva2, hgr2, hfr2, hpads2⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hva2 hfr2
    rw [hni, hrsi] at hrun
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells2]
    xrun hk
    obtain ⟨hm2, hview2⟩ := Made.one hok1 hdec1 hrun hok2 hgr2 (hfr2 2 (by simp)) hpads2
    have hT2 := hT1.ext hm2.ext
    have hv0 : s'.regs.rax.toBitVec.toNat ≠ 0 := by
      have := (live_facts2 hok2 hview2).2.2.1
      lia
    have hview : st2.viewE? s'.regs.rax.toBitVec.toNat = some (.fvar (nameBase + tyCount st2 (padTo x.opened t.regs.rdi.toBitVec.toNat)
        (padTo x.opened t.regs.rdi.toBitVec.toNat).length t.regs.rsi.toBitVec.toNat) t.regs.rsi.toBitVec.toNat) := by
      rw [hT1.count_ext hm2.ext, hLen, ← hi]; exact hview2
    have hpos : 0 < tyCount st (padTo x.opened t.regs.rdi.toBitVec.toNat) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (tyCount_pos hcd (by rw [hLen]; exact Nat.le_refl _) hf)
    have hput : PutOK x t st2 img2 vi2 wf s'.regs.rax.toBitVec.toNat :=
      { made := hone.made.trans hm2, vok := hvok2, vacc := by rw [← h14]; exact hva2
        run := openS_again hd hone.run (by rw [nameCount_padTo hok1.wf, hLen]; lia) (by rw [nameCount_padTo hok1.wf, hLen, ← hi]; exact hrun)
        view := ⟨_, _, hview2⟩, fresh := hT2.fresh hv0 hview, len := hwfl
        tab := fun ws' m tp' hl' ht' h0' h3' hm' hs' => by
          refine hT2.push_again (by rw [hLen]; exact hd) hv0 hview (tyAt_ext hf hm2.ext) hff hl' (by rw [hLen]; exact ht') (by rw [hLen]; exact h0') ?_ ?_ (by rw [hLen]; exact h3') hm' ?_ ?_
          · rw [hLen, hs' _ 1 (by decide) (by simp), W _ 1 (by decide)]; simp
          · rw [hLen, hs' _ 2 (by decide) (by simp), W _ 2 (by decide)]; simp
          · rw [hLen, hs' _ 2 (by decide) (by simp), W _ 2 (by decide)]
            have : c ≠ t.regs.rdi.toBitVec.toNat := Nat.ne_of_lt hcd
            rw [ite_eq_right (fun h => this h.1), ite_eq_right (fun h => this h.1), ite_eq_left ⟨rfl, rfl⟩]
          · intro q j hq hj4 hne
            rw [hLen] at hq
            have : q ≠ t.regs.rdi.toBitVec.toNat := Nat.ne_of_lt hq
            rw [hs' q j hj4 (fun h => this h.1), W q j hj4]
            rw [ite_eq_right (fun h => this h.1), ite_eq_right (fun h => this h.1), ite_eq_right hne]
        prev := fun hrdx => by
          obtain ⟨h0, w, hw, hz⟩ := hj hrdx hd
          refine ⟨h0, ?_⟩
          rw [hT.before hT0.lowsLen h0 hw hz, W _ 3 (by decide)]
          simp }
    xcut (.put st2 img2 vi2 wf s'.regs.rax.toBitVec.toNat sers)
    · exact ⟨⟨by show (⟨s.regs.rsp.toBitVec + 24#64⟩ : UInt64) = _; rw [← hsp'], ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, rfl, rfl, rfl⟩, hE, hd, rfl, rfl, hput, hSr⟩
    · simp only [OpenMem, CtxCells, StoreCells2]
      rw [open_split _ hd64, ← h14, ← h15, hsp', ← mqNum_place hT0 hone.made.ext hm2.ext hok1.wf hok2.wf hview2, ← hni, ← hq]
      xnormt
      xsep hm

end Regions

end ConLecheX86.F2.Prove.Ctx
