import ConLecheX86.F2.Prove.Ctx.CtxOpenTop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode ConLecheX86.F2.Prove.Ctx.PlaceWrite

section Model

variable {V : Tables2} {x : OpenArgs V} {t : MachineData} {st : Store} {img : StoreImg2} {vi : V.Img} {ws : List (BitVec 32)} {v₀ : Nat}

/-- A variable's node is not 0. -/
theorem var_ne_zero (hwf : st.WF) {v i T : Nat} (hv : st.viewE? v = some (.fvar i T)) : v ≠ 0 := by
  rintro rfl
  have h1 := varTy_zero hwf
  have h2 : st.varTy 0 = some T := by unfold Store.varTy; rw [hv]
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- **A new type's first variable**: with the words 1 and 2 of its place written, what the end needs. -/
theorem PutOK.first [XHost] (hd : t.regs.rdi.toBitVec.toNat < 65536) (hargs : (ctxOpenC V).args x t) (hT : TabAt x t.regs.rdi.toBitVec.toNat ws) (h1 : One x t st img vi v₀)
    (hn : ∀ q, tyAt st (padTo x.opened t.regs.rdi.toBitVec.toNat) q ≠ some t.regs.rsi.toBitVec.toNat) {b : BitVec 32} (hb : b.toNat = t.regs.rdi.toBitVec.toNat) :
    PutOK x t st img vi ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 1) b).set (4 * t.regs.rdi.toBitVec.toNat + 2) b) v₀ := by
  obtain ⟨-, -, -, hT0, -, -, hj⟩ := hargs
  obtain ⟨tp, hTd⟩ := hT
  have hL := hTd.len
  have hTs := hTd.ext h1.made.ext
  generalize hdd : t.regs.rdi.toBitVec.toNat = d at *
  have hlen : (padTo x.opened d).length = d := padTo_length _ _
  have b1 : 4 * d + 1 < ws.length := by lia
  have b2 : 4 * d + 2 < (ws.set (4 * d + 1) b).length := by rw [List.length_set]; lia
  have hwf := h1.made.ok.wf
  have hcnt : tyCount st (padTo x.opened d) (padTo x.opened d).length t.regs.rsi.toBitVec.toNat = 0 := by
    rw [tyCount_none (q := 0) (Nat.zero_le _) (Nat.le_refl _) fun r _ _ => hn r, tyCount_zero]
  have hz := var_ne_zero hwf h1.view
  refine
    { made := h1.made, vok := h1.vok, vacc := h1.vacc
      run := by rw [hdd]; exact openS_first hd h1.run (by rw [nameCount_padTo hwf]; exact hcnt)
      view := ⟨_, _, h1.view⟩
      fresh := ?_, len := by rw [List.length_set, List.length_set]; exact hL, tab := ?_, prev := ?_ }
  · rw [hdd]
    rintro w hw rfl
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hw
    refine hn q ?_
    rw [tyAt_get hq, ite_eq_right hz]
    unfold Store.varTy; rw [h1.view]
  · intro ws' m tp' hl' ht' h0 h3 hm hsame
    rw [hdd] at ht' h0 h3 hsame ⊢
    have hs : ∀ q j, q < d → j < 4 → cwd ws' q j = cwd ws q j := fun q j hq hj => by
      rw [hsame q j hj (by lia), cwd_other b2 (by lia) hj (by lia), cwd_other b1 (by lia) hj (by lia)]
    have hcd : (padTo x.opened d).length < 65536 := by rw [hlen]; exact hd
    refine hTs.push_first hcd hz (by rw [hcnt]; exact h1.view) hn hl' (by rw [hlen]; exact ht') (by rw [hlen]; exact h0) ?_ ?_ (by rw [hlen]; exact h3) hm
      (fun q j hq hj => hs q j (by rw [hlen] at hq; exact hq) hj)
    · rw [hlen, hsame d 1 (by lia) (by lia), cwd_other b2 (by lia) (by lia) (by lia), cwd_same b1 (by lia)]; exact hb
    · rw [hlen, hsame d 2 (by lia) (by lia), cwd_same b2 (by lia)]; exact hb
  · intro hx
    rw [hdd]
    obtain ⟨h0, w, hw, hwz⟩ := hj hx hd
    refine ⟨h0, ?_⟩
    rw [cwd_other b2 (by lia) (by lia) (by lia), cwd_other b1 (by lia) (by lia) (by lia)]
    exact hTd.before hT0.lowsLen h0 hw hwz

end Model

variable [XHost]

/-- **The return**: the return cell and the reservation back, the post beside `R`. -/
theorem open_ret {V : Tables2} {mk : Nat} {x : OpenArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : mk + 32 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (mk + 32)) (mk + 32) ∗
      ((ctxOpenC V).post x t.noMem st.noMem ∗ R))) : (ctxOpenC V).Outcome (mk + 32) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- **The post from the pieces**: `b` the nest's least handle. -/
theorem PutOK.post {V : Tables2} {x : OpenArgs V} {t : MachineData} {st : Store} {img : StoreImg2} {vi : V.Img} {ws : List (BitVec 32)} {v : Nat} (hP : PutOK x t st img vi ws v)
    (hVP : VPlace V) (hargs : (ctxOpenC V).args x t) (hd : t.regs.rdi.toBitVec.toNat < 65536)
    {sers : List (BitVec 64)} (hSr : SersAt x t.regs.rdi.toBitVec.toNat sers) {q : MachineData} {a b p : BitVec 32} {tp : BitVec 64}
    (hq : q.regs.rax.toBitVec.toNat = v) (ha : a.toNat = v) (hp : p.toNat = t.regs.rdi.toBitVec.toNat) (htp : tp.toNat = t.regs.rdi.toBitVec.toNat + 1)
    (hb : b.toNat = if decide (t.regs.rdx.toBitVec = 0#64) then v else min v (x.lows[t.regs.rdi.toBitVec.toNat - 1]?.getD 0)) :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec { img with us := img.us.set (v + 5) p } ∗ V.cells t.regs.r14.toBitVec vi ∗
      CtxCells t.regs.r14.toBitVec tp x.low ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) a).set (4 * t.regs.rdi.toBitVec.toNat + 3) b) ∗
      PlaceCells t.regs.r14.toBitVec x.first x.left x.ser (sers.set t.regs.rdi.toBitVec.toNat 0#64) x.tab ∗
      ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ st.mqPlaceAt x.opened x.mq t.regs.rdi.toBitVec.toNat v)) ⊢ (ctxOpenC V).post x t.noMem q.noMem := by
  obtain ⟨hiok, -, -, hT0, hP0, hPT, -⟩ := hargs
  obtain ⟨i, T, hview⟩ := hP.view
  have hspan : v + 6 ≤ img.us.length := (live_facts2 hP.made.ok hview).2.2.2.1
  have hL := hP.len
  have hpe : p = BitVec.ofNat 32 t.regs.rdi.toBitVec.toNat := BitVec.eq_of_toNat_eq (by rw [hp, BitVec.toNat_ofNat]; lia)
  have hpl : placed img t.regs.rdi.toBitVec.toNat v = { img with us := img.us.set (v + 5) p } := by unfold placed; rw [ite_eq_left hd, hpe]
  have b0 : 4 * t.regs.rdi.toBitVec.toNat + 0 < ws.length := by lia
  have b3 : 4 * t.regs.rdi.toBitVec.toNat + 3 < (ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) a).length := by rw [List.length_set]; lia
  have hlen : (padTo x.opened t.regs.rdi.toBitVec.toNat).length = t.regs.rdi.toBitVec.toNat := padTo_length _ _
  refine Entails.sepExists_right st (Entails.sepExists_right img (Entails.sepExists_right vi (Entails.sepExists_right tp
    (Entails.sepExists_right ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) a).set (4 * t.regs.rdi.toBitVec.toNat + 3) b)
      (Entails.sepExists_right (sers.set t.regs.rdi.toBitVec.toNat 0#64) ?_)))))
  simp only [MachineData.noMem]
  rw [hq, hpl, openedAt_near hd, lowsAt_near hd, show mqAt st x.opened x.mq t.regs.rdi.toBitVec.toNat v = st.mqPlaceAt x.opened x.mq t.regs.rdi.toBitVec.toNat v from ite_eq_left hd]
  refine SepProp.pure_intro ⟨hP.run, place_ok hP.made.ok hview p, hVP p hP.made.ok hview hP.vok, hP.vacc, hP.made.grow, hP.made.ok, fun h ent h1 h2 => (hP.made.new h ent h1 h2).2, hP.made.pads, ?_, ?_, ?_⟩
  · refine hP.tab _ _ tp (by rw [List.length_set, List.length_set]; exact hL) htp ?_ ?_ ?_ ?_
    · rw [cwd_other b3 (by lia) (by lia) (by lia), cwd_same b0 (by lia)]; exact ha
    · rw [cwd_same b3 (by lia)]; exact hb
    · split
      · exact Nat.le_refl _
      · exact Nat.min_le_left _ _
    · intro r j hj hr
      rw [cwd_other b3 (by lia) hj (by lia), cwd_other b0 (by lia) hj (by lia)]
  · exact CtxPlaces.push ((hP0.grow hT0 hiok hP.made.grow).padTo _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hspan) (by rw [hlen]; exact hp) hP.fresh
  · rw [← openedAt_near hd]; exact hSr.opened hiok.wf hP.made.ext hPT hd v

omit [XHost] in
/-- `cmpl b, a; cmovb a, b`: the smaller one. -/
theorem toNat_min (a b : BitVec 32) : (if a.ult b = true then a else b).toNat = min b.toNat a.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> lia

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 1000000 in
include hk in
/-- `ctx_open__first`: the type is new. -/
theorem r_first (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ : Nat) (sers : List (BitVec 64)) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.first st img vi ws v₀ sers) := by
  xenter hk
  obtain ⟨hM, hE, hd, hT, h1, hax, hn, hSr⟩ := hpre
  obtain ⟨hargs, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hrsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hdi⟩ := hM
  have hdiN : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hdi]
  have hL : ws.length = 262144 := hT.choose_spec.len
  rw [← h14] at hwC
  have a1 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 1) (c := 277872644) hdiN hd (by decide) (by lia)
  have a2 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 2) (c := 277872648) hdiN hd (by decide) (by lia)
  have w1 := a1.wr hwC
  have w2 := a2.wr hwC
  have b1 : 4 * t.regs.rdi.toBitVec.toNat + 1 < ws.length := by lia
  have b2 : 4 * t.regs.rdi.toBitVec.toNat + 2 < (ws.set (4 * t.regs.rdi.toBitVec.toNat + 1) (BitVec.setWidth 32 s.regs.rdi.toBitVec)).length := by rw [List.length_set]; lia
  have hb : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = t.regs.rdi.toBitVec.toNat := by rw [BitVec.toNat_setWidth, hdiN]; lia
  have hP := PutOK.first hd hargs hT h1 hn hb
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hrsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hrs := (stack_low hstk (n := 16) (by lia)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec from hrsp.symm] at hrs
  clear hdiN hb hL
  simp only [OpenMem2, CtxCells]
  rw [← h14, ← h15, ht]
  xnormt
  xstep 5
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) rfl a1 (by xent) b1) fun hw1 => ?_
  xstep 1
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rdi.toBitVec) rfl a2 (by xent) b2) fun hw2 => ?_
  xrun hk
  xcut (.put st img vi ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 1) (BitVec.setWidth 32 s.regs.rdi.toBitVec)).set (4 * t.regs.rdi.toBitVec.toNat + 2)
    (BitVec.setWidth 32 s.regs.rdi.toBitVec)) v₀ sers)
  · refine ⟨⟨?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, rfl, rfl⟩, hE, hd, hax, rfl, hP, hSr⟩
    show ({ toBitVec := s.regs.rsp.toBitVec + 16#64 } : UInt64) = t.regs.rsp
    rw [← ht]
  · simp only [OpenMem, CtxCells]
    rw [open_split _ hd64, ← h14, ← h15, ht, mqPlaceAt_first h1.view]
    rw [show s.regs.rsp.toBitVec + 16#64 - 8#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec + 16#64 - 16#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 16#64 - 24#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec + 16#64 - 32#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm

set_option maxHeartbeats 1000000 in
include hk in
/-- `ctx_open__put`: the variable's place word, the entry's node, the nest's least handle, the return. -/
theorem r_put (hVP : VPlace V) (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v : Nat) (sers : List (BitVec 64)) :
    (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.put st img vi ws v sers) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hd, hax, hr8, hP, hSr⟩ := hpre
  obtain ⟨hargs, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hdiN : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hdi]
  obtain ⟨i, T, hview⟩ := hP.view
  have hL := hP.len
  have hspan : v + 6 ≤ img.us.length := (live_facts2 hP.made.ok hview).2.2.2.1
  have hv32 : v < 2 ^ 32 := (live_facts2 hP.made.ok hview).2.2.2.2
  have hcap : img.us.length ≤ 2 ^ 32 := by rw [hP.made.ok.arena.len]; exact hP.made.ok.wf2.cap_le
  have hwB : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hP.made.grow.len, h15]; exact hacc.2.1
  have hkw := (StoreAcc2.of_geom hacc hP.made.grow.len hP.made.grow.tabs hP.made.grow.keep).nodes hP.made.ok
  have hW16 : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 16#64) 4 := by rw [h15]; exact hkw.t1 (ConLecheX86.Prove.Store.viewE?_some.mp hview) rfl hax
  have h20x : WrOK (s.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64 + 20#64) 4 := by rw [h15]; exact hkw.t2 (ConLecheX86.Prove.Store.viewE?_some.mp hview) rfl hax
  have hix : s.regs.rax.toBitVec.toNat + 5 < img.us.length := by rw [hax]; lia
  have hrs := (stack_low hstk (n := 0) (Nat.zero_le _)).1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, hsp]] at hrs
  rw [← h14] at hwC hwP
  have aP : AtP s.regs.r14.toBitVec _ _ := AtP.word hdiN hd
  have wP := aP.wr hwP
  have bP : t.regs.rdi.toBitVec.toNat < sers.length := by rw [hSr.len]; exact hd
  have a0 : AtC s.regs.r14.toBitVec (s.regs.r14.toBitVec + s.regs.r8.toBitVec + 277872640#64) (4 * t.regs.rdi.toBitVec.toNat + 0) := by
    rw [hr8]; exact AtC.word (k := 0) (c := 277872640) hdiN hd (by decide) (by lia)
  have a3 : AtC s.regs.r14.toBitVec (s.regs.r14.toBitVec + s.regs.r8.toBitVec + 277872652#64) (4 * t.regs.rdi.toBitVec.toNat + 3) := by
    rw [hr8]; exact AtC.word (k := 3) (c := 277872652) hdiN hd (by decide) (by lia)
  have w0 := a0.wr hwC
  have w3 := a3.wr hwC
  have b0 : 4 * t.regs.rdi.toBitVec.toNat + 0 < ws.length := by lia
  have K := fun (_ : Unit) => And.intro hdiN (And.intro hax hL)
  clear hdiN hax hL
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = st.mqPlaceAt x.opened x.mq t.regs.rdi.toBitVec.toNat v := ⟨_, rfl⟩
  simp only [OpenMem, CtxCells, PlaceCells, StoreCells2]
  rw [← h14, ← h15, ← hsp, ← hQ]
  xstep 1
  refine wr_in (wrP (v := 0#64) rfl aP (by xent) bP) fun hwp => ?_
  xstep 2
  refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rax.toBitVec) rfl a0 (by xent) b0) fun hw0 => ?_
  have hb3 : 4 * t.regs.rdi.toBitVec.toNat + 3 < (ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).length := by
    rw [List.length_set, (K ()).2.2]; lia
  xrun hk
  · rename_i hx
    have hx' : t.regs.rdx.toBitVec ≠ 0#64 := by
      rw [← hdx]; intro e; rw [e] at hx; simp at hx
    obtain ⟨h1, hlow⟩ := hP.prev hx'
    have a2 : AtC s.regs.r14.toBitVec (s.regs.r14.toBitVec + s.regs.r8.toBitVec + 277872636#64) (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) := by
      rw [hr8]; exact ⟨before_at _ _ 277872636 (K ()).1 h1 (Nat.le_of_lt hd), by lia⟩
    have r2 := a2.rd hwC
    have b2 : 4 * (t.regs.rdi.toBitVec.toNat - 1) + 3 < (ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).length := by
      rw [List.length_set, (K ()).2.2]; lia
    refine rd_in (rdC rfl a2 (by xent) b2) fun hrd => ?_
    xrun hk
    refine wr_in (wrC (v := if ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).getD (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) 0#32).ult
      (BitVec.setWidth 32 s.regs.rax.toBitVec) = true then (ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).getD
        (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) 0#32 else BitVec.setWidth 32 s.regs.rax.toBitVec) rfl a3 (by xent) hb3) fun hw3 => ?_
    xrun hk
    xend
    obtain ⟨hdiN, hax, hL⟩ := K ()
    have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = v := by rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hv32
    have hw : ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).getD (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) 0#32).toNat =
        x.lows[t.regs.rdi.toBitVec.toNat - 1]?.getD 0 := by
      rw [hlow]
      exact cwd_other (q := t.regs.rdi.toBitVec.toNat - 1) (j := 3) b0 (by lia) (by lia) (by lia)
    refine open_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (hP.post hVP hargs hd hSr (a := BitVec.setWidth 32 s.regs.rax.toBitVec)
        (b := if ((ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).getD (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) 0#32).ult
          (BitVec.setWidth 32 s.regs.rax.toBitVec) = true then (ws.set (4 * t.regs.rdi.toBitVec.toNat + 0) (BitVec.setWidth 32 s.regs.rax.toBitVec)).getD
            (4 * (t.regs.rdi.toBitVec.toNat - 1) + 3) 0#32 else BitVec.setWidth 32 s.regs.rax.toBitVec)
        (p := BitVec.setWidth 32 s.regs.rdi.toBitVec)
        (tp := t.regs.rdi.toBitVec + 1#64) hax hv (by rw [BitVec.toNat_setWidth, hdiN]; lia) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) ?_)))) ?_
    · refine (toNat_min _ _).trans ?_
      rw [hw, hv]
      exact (ite_eq_right (by rw [decide_eq_true_eq]; exact hx')).symm
    · rw [← hQ, ← hsp, ← h14, ← h15, ← hax]
      simp only [CtxCells, PlaceCells, StoreCells2]
      xsep hm
  · rename_i hx
    refine wr_in (wrC (v := BitVec.setWidth 32 s.regs.rax.toBitVec) rfl a3 (by xent) hb3) fun hw3 => ?_
    xrun hk
    xend
    obtain ⟨hdiN, hax, hL⟩ := K ()
    have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = v := by rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hv32
    refine open_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
      (hP.post hVP hargs hd hSr (a := BitVec.setWidth 32 s.regs.rax.toBitVec) (b := BitVec.setWidth 32 s.regs.rax.toBitVec) (p := BitVec.setWidth 32 s.regs.rdi.toBitVec)
        (tp := t.regs.rdi.toBitVec + 1#64) hax hv (by rw [BitVec.toNat_setWidth, hdiN]; lia) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
        (by rw [hv, ← hdx, hx]; rfl))))) ?_
    rw [← hQ, ← hsp, ← h14, ← h15, ← hax]
    simp only [CtxCells, PlaceCells, StoreCells2]
    xsep hm

end Regions

end ConLecheX86.F2.Prove.Ctx
