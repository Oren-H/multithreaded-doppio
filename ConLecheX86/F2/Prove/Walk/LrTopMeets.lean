import ConLecheX86.F2.Prove.Walk.LrTopJoin
import ConLecheX86.F2.Prove.Walk.LrTopCL

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (u32Of LvOK)
open ConLecheX86.Hand.Lx (LxOK poolBase poolWs PoolGot PoolOK)
open ConLecheX86.Hand.Lx.PoolIntern (pm)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lvl_fact rdTagU rdNameU rdU32 lpIdPairs_true lpIdPairs_false)
open ConLecheX86.Hand.Kept.LrTab (IsKey Means valsOf)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF topFl revTop twoTop idle PinP PinOK Stays)
open ConLecheX86.F2.Prove.Walk.LrTopWays

variable [XHost] {V V0 : Tables2} {fe : EnvV}

theorem pool_rd {lxb : BitVec 64} (h : WrOK lxb (8 * ConLecheX86.Hand.Lx.lxWordsN)) : RdOK (poolBase lxb) ConLecheX86.Hand.Lx.poolBytes := by
  have := h.sub 16777216 16777216 (by unfold ConLecheX86.Hand.Lx.lxWordsN; lia)
  exact RdOK.of_wr this

section

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (K : KeepSide V fe) (N : NumSide V V0) {dm dd : Nat} (cal : TopCal V dm)
  (hcl : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear")) (go_ : GoCal V0 dm)
  (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (G : TopG V dm dd x t) (hf : x.e.n = 0 → fe.base.findH x.st x.cn = some x.c)
  (hn32 : x.ks.length < 2 ^ 32)

/-! ## The pins and behind them -/

include hk N cal hcl go_ G in
/-- From the pins on: the stack pointer is not below the limit. -/
theorem pin_runs (hw : WalkCase fe x t) (kp : Kp) (pooled : Bool) (pa : Nat) {s : MachineData} (hs : InF t s) (hdi : s.regs.rdi = t.regs.rdi)
    (hsi : s.regs.rsi = t.regs.rsi) (h10 : s.regs.r10.toBitVec.toNat = x.ks.length) (h11 : s.regs.r11.toBitVec = lvAt x t)
    (hbx : s.regs.rbx.toBitVec = (pinP x t pooled pa).w0) (hpin : PinOK (pinP x t pooled pa) x.lxws) (hok : kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L)
    (hl : x.lim.toNat ≤ (fp t).toNat)
    (hm : Satisfies (frMem dd x R ra t (kp.mem K (fp t))) s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__pin") s ((topC V topFl dm dd).Outcome dd x R ra t) := by
  refine runs_trans ((pcuts K N dd x R ra t).runs_label (fun i => match i with
    | .pin kp pooled pa => r_pin hk K N hcl x R ra t G hw kp pooled pa
    | .gen kp pooled pa c => r_gen hk K N go_ x R ra t G hw hl kp pooled pa c) (.pin kp pooled pa) rfl
    ⟨hs, hdi, hsi, h10, h11, hbx, hpin, hok⟩ hm) ?_
  rintro ⟨d, pc⟩ (h | ⟨hpc, hin, st', img', vi', tp, kk, g, ws, c, lxws, hD, hm'⟩)
  · exact Runs.done h
  · simp only at hpc hin hD hm' ⊢
    rw [hpc]
    exact out_runs hk cal x R ra t G hin hD hm'

/-! ## The names in the pool -/

include hk N cal hcl go_ G in
/-- From the look at the stack and the question to the names' places on. -/
theorem names_runs (hw : WalkCase fe x t) (kp : Kp) {s : MachineData} (hfr : FR x t s)
    (hok : kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L) (hm : Satisfies (frMem dd x R ra t (kp.mem K (fp t))) s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__names") s ((topC V topFl dm dd).Outcome dd x R ra t) := by
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩ := hfr
  have hP := G.args.1
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hP.rec_ hP.et
  have hlen : x.lxws.length = 4194304 := hP.lx.1
  have hof32 : nmOff x < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hEw : WrOK x.e.eb (8 * x.e.ews.length) := hea.1
  have hn1 : 1 ≤ x.ks.length := List.length_pos_iff.mpr hw.names
  have hebl := hP.eb.2
  have hk32 : ∀ i, i < x.ks.length → x.ks.getD i 0 < 2 ^ 32 := fun i hi => by
    have := hnames i hi
    show x.c.cv.lps.getD i 0 < _
    rw [← this]; exact ConLecheX86.F2.Prove.F5c.ILPTop.u32Of_lt _ _
  have hea1 : ∀ (i : Nat) (w : BitVec 64), i < x.ks.length → w.toNat = i →
      (nmAt x + w * 4#64 - x.e.eb).toNat = 4 * (2 * nmOff x + 1 + i) := fun i w hi hw' => by
    have h1 : 2 * nmOff x + 1 + x.ks.length ≤ 2 * x.e.ews.length := hfitl
    have hb := x.e.eb.isLt
    unfold nmAt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw']
    lia
  let a : LrTopPool.PA := ⟨s, x.lxb, poolWs x.lxws, x.ks.length, x.ks, poolF dd x R ra t (kp.mem K (fp t)), t.regs.rcx.toBitVec, BitVec.ofNat 32 x.cn, x.nmOf⟩
  have hF : LrTopPool.Facts a := by
    refine ⟨hn1, hw.names32, rfl, hk32, hP.lx.2.2.1, ?_, ?_, ?_, h10⟩
    · show RdOK (s.regs.r14.toBitVec + 3632#64) 8
      rw [h14]; exact hlx.2.1
    · exact pool_rd hlx.1
    · intro Q i w hi hw'
      have hi' : i < x.ks.length := hi
      have he := hea1 i w hi' hw'
      have h1 : 2 * nmOff x + 1 + x.ks.length ≤ 2 * x.e.ews.length := hfitl
      show RdOK (s.regs.r9.toBitVec + w * 4#64) 4 ∧ MemRd (Satisfies (Q ∗ poolF dd x R ra t (kp.mem K (fp t)))) (s.regs.r9.toBitVec + w * 4#64) .W32
        (BitVec.ofNat 32 (x.ks.getD i 0))
      rw [h9]
      refine ⟨RdOK.within_wr hEw (by rw [he]; lia), ?_⟩
      obtain ⟨F, hF⟩ := poolF_ews dd x R ra t (kp.mem K (fp t)) Q
      have := ConLecheX86.Hand.Lx.PoolIntern.rdCell (m := 2 * nmOff x + 1 + i) hF he (by lia)
      rwa [show u32Of x.e.ews (2 * nmOff x + 1 + i) = x.ks.getD i 0 from hnames i hi'] at this
  have hmp : Satisfies (pm s.regs.r14.toBitVec x.lxb (poolWs x.lxws) (poolF dd x R ra t (kp.mem K (fp t)))) s.dmem := by
    rw [h14, ← fr_pool dd x R ra t _ hlen]; exact hm
  have hN : LrTopPool.NFacts a := by
    obtain ⟨hcn, -, hL7, ⟨w, hw'⟩, hcn32, -, -, hL32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hP.ok hP.view
    have tcn : (BitVec.ofNat 32 x.cn).toNat = x.cn := by rw [BitVec.toNat_ofNat]; lia
    have hrcx : t.regs.rcx.toBitVec.toNat = x.L := G.args.2.1
    have n1 := G.nums.1
    refine ⟨fun Q => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, hlx.2.2.trans (by rw [← h14]), hP.na, ?_, fun h0 => ?_⟩
    · show RdOK (s.regs.rsp.toBitVec + 56#64) 8
      have := StackOK.rd G.stk G.dd64 (j := 112) (n := 8) (by lia) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec + 56#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    · show MemRd (Satisfies (Q ∗ poolF dd x R ra t (kp.mem K (fp t)))) (s.regs.rsp.toBitVec + 56#64) .W64 t.regs.rcx.toBitVec
      rw [hsp]
      obtain ⟨F, hF⟩ := poolF_L dd x R ra t (kp.mem K (fp t)) Q
      exact MemRd.of_pts64 hF
    · show RdOK (s.regs.r15.toBitVec + t.regs.rcx.toBitVec * 4#64 + 8#64) 4
      rw [h15]
      refine RdOK.within hsa.2.1 ?_
      have hb := t.regs.r15.toBitVec.isLt
      show (t.regs.r15.toBitVec + t.regs.rcx.toBitVec * 4#64 + 8#64 - t.regs.r15.toBitVec).toNat + 4 ≤ 4 * x.img.us.length
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]
      lia
    · show MemRd (Satisfies (Q ∗ poolF dd x R ra t (kp.mem K (fp t)))) (s.regs.r15.toBitVec + t.regs.rcx.toBitVec * 4#64 + 8#64) .W32 (BitVec.ofNat 32 x.cn)
      rw [h15]
      obtain ⟨F, hF⟩ := poolF_us dd x R ra t (kp.mem K (fp t)) Q
      exact rdNameU hF hrcx (by lia) (by lia) hcn
    · exact hlx.1.sub 16777216 16777216 (by unfold ConLecheX86.Hand.Lx.lxWordsN; lia)
    · show x.nmOf (BitVec.ofNat 32 x.cn).toNat = some x.ks
      rw [tcn]; exact hP.name hw.ovl
    · have h1 := congrArg BitVec.toNat h0
      have h2 := (ConLecheX86.Prove.Store.handle_bounds hP.ok.wf hw').1
      rw [show a.nm.toNat = x.cn from tcn] at h1
      rw [h1] at h2; exact absurd h2 (by decide)
  have hlr : LrTopPool.LimRd a x.lim := by
    refine ⟨?_, fun Q => ?_⟩
    · show RdOK (s.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hsa.1.sub 56 8 (by decide))
    · show MemRd (Satisfies (Q ∗ poolF dd x R ra t (kp.mem K (fp t)))) (s.regs.r14.toBitVec + 56#64) .W64 x.lim
      rw [h14]
      obtain ⟨F, hF⟩ := poolF_lim dd x R ra t (kp.mem K (fp t)) Q
      exact MemRd.of_pts64 hF
  rcases Nat.lt_or_ge (fp t).toNat x.lim.toNat with hlt | hl
  ·
    refine runs_trans (LrTopPool.pool_exh_runs hk a hlr (by show s.regs.rsp.toBitVec.toNat < _; rw [hsp]; exact hlt) hmp) ?_
    rintro ⟨d, pc⟩ ⟨hpc, hK, hm2⟩
    simp only at hpc hK hm2 ⊢
    subst hpc
    refine Runs.done (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, hK.r14.trans h14, hK.r15.trans h15, ?_, Kept.intro⟩, Satisfies.mono ?_ hm2⟩)
    · exact hK.2.2.2.2.2.2.2.2.2.2.2.2.trans hdf
    · show pm s.regs.r14.toBitVec x.lxb (poolWs x.lxws) (poolF dd x R ra t (kp.mem K (fp t))) ⊢ _
      rw [h14, ← fr_pool dd x R ra t _ hlen]
      unfold frMem
      simp only [← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)
  refine LrTopPool.pool_look_runs hk a hF hN hlr (by show _ ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; exact hl) hmp fun s2 pws hK hnow hm2 hb => ?_
  obtain ⟨hpok, hext, hna⟩ := hnow
  obtain ⟨k1, k2, k3, k4, k5, k6, -, -, -, k10, k11, -, k13⟩ := hK
  have hin2 : InF t s2 := ⟨by rw [k6]; exact hsp, k10.trans h14, k11.trans h15, k13.trans hdf⟩
  have hpw : poolWs (withPool x pws).lxws = pws := ConLecheX86.Hand.Lx.poolWs_append (ConLecheX86.Hand.Lx.tblWs_length hlen)
  have hlx1 : LxOK x.st x.lxb (ConLecheX86.Hand.Lx.tblWs x.lxws ++ pws) := ConLecheX86.Hand.Lx.LxOK_poolExt hP.lx hext hpok hpok.1
  have hna1 : ConLecheX86.Hand.Lx.NaOK x.nmOf x.lxb (ConLecheX86.Hand.Lx.tblWs x.lxws ++ pws) := by
    unfold ConLecheX86.Hand.Lx.NaOK
    rw [show poolWs (ConLecheX86.Hand.Lx.tblWs x.lxws ++ pws) = pws from hpw]; exact hna
  have G1 := TopG.withPool G hlx1 hna1
  have hw1 := WalkCase.withPool hw pws
  have hm3 : Satisfies (frMem dd (withPool x pws) R ra t (kp.mem K (fp t))) s2.dmem := by
    rw [fr_pool dd (withPool x pws) R ra t _ hlx1.1, hpw, poolF_with dd x R ra t _ pws hlen, ← h14]; exact hm2
  have h10' : s2.regs.r10.toBitVec.toNat = x.ks.length := by rw [k4]; exact h10
  have h11' : s2.regs.r11.toBitVec = lvAt x t := by rw [k5]; exact h11
  rcases hb with hb | ⟨pa, hgot, hb⟩
  · exact pin_runs hk K N cal hcl go_ (withPool x pws) R ra t G1 hw1 kp false 0 hin2 (k1.trans hdi) (k2.trans hsi) h10' h11' hb (fun h => nomatch h) hok hl hm3
  · obtain ⟨-, -, g1, g2, g3, g4⟩ := hgot
    exact pin_runs hk K N cal hcl go_ (withPool x pws) R ra t G1 hw1 kp true pa hin2 (k1.trans hdi) (k2.trans hsi) h10' h11' hb
      (fun _ => by rw [hpw]; exact ⟨g1, g2, g3, g4⟩) hok hl hm3

/-! ## The names that stand for themselves -/

include hk K N cal hcl go_ G hf hn32 in
/-- From the loop over the pairs on. -/
theorem idl_join (hc : Case0 x t) (kp : Kp) {s : MachineData} (hfr : FR x t s) (h8 : s.regs.r8.toBitVec = 0#64) (hdx : s.regs.rdx = t.regs.rdx)
    (hok : kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L) (hm : Satisfies (frMem dd x R ra t (kp.mem K (fp t))) s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__idl") s ((topC V topFl dm dd).Outcome dd x R ra t) := by
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩ := id hfr
  obtain ⟨hP, -, hrdx, -, -, -, hkp, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  have hdd := G.dd64
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  obtain ⟨hcnt, hfitl, hoffl, hnames, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hP.rec_ hP.et
  obtain ⟨-, -, -, -, -, hus32, husd, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hP.ok hP.view
  obtain ⟨usL, hvl, -, hnl32, htopl, -, hcell, hall⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hP.ok husd
  rw [hP.lvls] at hvl
  obtain rfl := Option.some.inj hvl
  have hof32 : nmOff x < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hEw : WrOK x.e.eb (8 * x.e.ews.length) := hea.1
  have hB : RdOK t.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hn1 : 1 ≤ x.ks.length := List.length_pos_iff.mpr hc.names
  have hebl := hP.eb.2
  have hlenus : x.us.length = x.ks.length := hP.len
  have h1l : 2 * nmOff x + 1 + x.ks.length ≤ 2 * x.e.ews.length := hfitl
  have htop' : x.img.top ≤ x.img.us.length := by
    have h1 := hP.ok.wf2.top_le
    have h2 := hP.ok.arena.len
    have h3 := hP.ok.top
    lia
  have husl4 : 4 * x.img.us.length < 2 ^ 64 := by
    have h1 := hP.ok.wf2.cap_le
    have h2 := hP.ok.arena.len
    lia
  obtain ⟨F1, hF1⟩ := fr_us dd x R ra t (kp.mem K (fp t))
  obtain ⟨F2, hF2⟩ := fr_ews dd x R ra t (kp.mem K (fp t))
  have hk32 : ∀ i, i < x.ks.length → x.ks.getD i 0 < 2 ^ 32 := fun i hi => by
    rw [← show u32Of x.e.ews (2 * nmOff x + 1 + i) = x.ks.getD i 0 from hnames i hi]; exact ConLecheX86.F2.Prove.F5c.ILPTop.u32Of_lt _ _
  have hu32 : ∀ i, i < x.ks.length → x.us.getD i 0 < 2 ^ 32 := fun i hi => by
    rw [← hcell i (by lia)]; exact BitVec.isLt _
  have hlv := fun i (hi : i < x.ks.length) => lvl_fact hP.ok (hall (x.us.getD i 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia : i < x.us.length), Option.getD_some]; exact List.getElem_mem _))
  let a : LrTopIdl.IA := ⟨s, x.ks.length, x.ks, x.us, fun i => BitVec.setWidth 8 (x.img.us.getD (x.us.getD i 0) 0#32), fun i => x.img.us.getD (x.us.getD i 0 + 2) 0#32,
    t.regs.r13.toBitVec, t.regs.r12.toBitVec, t.regs.rbp.toBitVec, t.regs.rbx.toBitVec, frMem dd x R ra t (kp.mem K (fp t))⟩
  have hself : ∀ i, i < x.ks.length → (LrTopIdl.Self a i ↔ IdPair x.st x.ks x.us i) := fun i hi => by
    obtain ⟨lv, hv, htag, hv3, hv32, hpar⟩ := hlv i hi
    have hk' := hk32 i hi
    have htg : BitVec.setWidth 8 (x.img.us.getD (x.us.getD i 0) 0#32) = BitVec.ofNat 8 (tagOf (.l lv)) := by
      have htag' : (x.img.us.getD (x.us.getD i 0) 0#32).toNat % 256 = tagOf (.l lv) := htag
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← htag']; lia
    unfold LrTopIdl.Self IdPair
    show (BitVec.setWidth 8 (x.img.us.getD (x.us.getD i 0) 0#32) = 20#8 ∧ x.img.us.getD (x.us.getD i 0 + 2) 0#32 = BitVec.ofNat 32 (x.ks.getD i 0)) ↔ _
    rw [htg, hv]
    constructor
    · rintro ⟨h1, h2⟩
      cases lv with
      | param n =>
        obtain ⟨hn, hu⟩ := hpar n rfl
        have hn' : n < 2 ^ 32 := Nat.lt_trans hn hv32
        rw [show x.img.us.getD (x.us.getD i 0 + 2) 0#32 = BitVec.ofNat 32 n from hu] at h2
        rw [(ConLecheX86.F2.Prove.F5c.ILPTop.ofNat32_inj hn' hk').mp h2]
      | _ => simp only [tagOf] at h1; exact absurd h1 (by decide)
    · intro h
      cases h
      exact ⟨rfl, (hpar _ rfl).2⟩
  have hrsv : ∀ (o : Nat) (v : BitVec 64) (F : SepProp), 136 ≤ o → o ≤ 160 → frMem dd x R ra t (kp.mem K (fp t)) ⊢ ((s.regs.rsp.toBitVec + BitVec.ofNat 64 o) ↦₆₄ v) ∗ F →
      RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 o) 8 ∧ MemRd (Satisfies (frMem dd x R ra t (kp.mem K (fp t)))) (s.regs.rsp.toBitVec + BitVec.ofNat 64 o) .W64 v :=
    fun o v F h1 h2 h => ⟨by
      have := StackOK.rd G.stk hdd (j := 168 - o) (n := 8) (by lia) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (168 - o) = s.regs.rsp.toBitVec + BitVec.ofNat 64 o by
        rw [hsp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at this, MemRd.of_pts64 h⟩
  have hF : LrTopIdl.Facts a := by
    refine ⟨hn1, h10, fun i w hi hw' => ?_, fun i w hi hw' => ?_, fun i hi => ?_, fun i hi _ => ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hi' : i < x.ks.length := hi
      have he : (lvAt x t + w * 4#64 - t.regs.r15.toBitVec).toNat = 4 * (x.usn + 4 + i) := by
        have hb := t.regs.r15.toBitVec.isLt
        unfold lvAt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw']
        lia
      show RdOK (s.regs.r11.toBitVec + w * 4#64) 4 ∧ MemRd (Satisfies (frMem dd x R ra t (kp.mem K (fp t)))) (s.regs.r11.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (x.us.getD i 0))
      rw [h11]
      exact ⟨RdOK.within hB (by rw [he]; lia), rdU32 hF1 he (by lia) (hcell i (by lia))⟩
    ·
      have hi' : i < x.ks.length := hi
      have he : (nmAt x + w * 4#64 - x.e.eb).toNat = 4 * (2 * nmOff x + 1 + i) := by
        have hb := x.e.eb.isLt
        unfold nmAt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw']
        lia
      show RdOK (s.regs.r9.toBitVec + w * 4#64) 4 ∧ MemRd (Satisfies (frMem dd x R ra t (kp.mem K (fp t)))) (s.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (x.ks.getD i 0))
      rw [h9]
      have := ConLecheX86.Hand.Lx.PoolIntern.rdCell (m := 2 * nmOff x + 1 + i) hF2 he (by lia)
      rw [show u32Of x.e.ews (2 * nmOff x + 1 + i) = x.ks.getD i 0 from hnames i hi'] at this
      exact ⟨RdOK.within_wr hEw (by rw [he]; lia), this⟩
    ·
      have hi' : i < x.ks.length := hi
      obtain ⟨lv, hv, htag, hv3, hv32, hpar⟩ := hlv i hi'
      have hw9 : (BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0))).toNat = x.us.getD i 0 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have he : (t.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64 - t.regs.r15.toBitVec).toNat = 4 * x.us.getD i 0 := by
        have hb := t.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]
        lia
      show RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64) 1 ∧ MemRd (Satisfies (frMem dd x R ra t (kp.mem K (fp t))))
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64) .W8 (BitVec.setWidth 8 (x.img.us.getD (x.us.getD i 0) 0#32))
      rw [h15]
      have := rdTagU hF1 hw9 (by lia) (by lia)
      rw [hw9] at this
      exact ⟨RdOK.within hB (by rw [he]; lia), this⟩
    ·
      have hi' : i < x.ks.length := hi
      obtain ⟨lv, hv, htag, hv3, hv32, hpar⟩ := hlv i hi'
      have hw9 : (BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0))).toNat = x.us.getD i 0 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      have he : (t.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64 + 8#64 - t.regs.r15.toBitVec).toNat = 4 * x.us.getD i 0 + 8 := by
        have hb := t.regs.r15.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9]
        lia
      show RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64 + 8#64) 4 ∧ MemRd (Satisfies (frMem dd x R ra t (kp.mem K (fp t))))
        (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (x.us.getD i 0)) * 4#64 + 8#64) .W32 (x.img.us.getD (x.us.getD i 0 + 2) 0#32)
      rw [h15]
      exact ⟨RdOK.within hB (by rw [he]; lia), rdNameU hF1 hw9 (by lia) (by lia) rfl⟩
    · refine hrsv 136 _ ?_ (by decide) (by decide) ?_
      rotate_left
      · rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 136 = t.regs.rsp.toBitVec - 32#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        unfold frMem savedMem
        xent
    · refine hrsv 144 _ ?_ (by decide) (by decide) ?_
      rotate_left
      · rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 144 = t.regs.rsp.toBitVec - 24#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        unfold frMem savedMem
        xent
    · refine hrsv 152 _ ?_ (by decide) (by decide) ?_
      rotate_left
      · rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 152 = t.regs.rsp.toBitVec - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        unfold frMem savedMem
        xent
    · refine hrsv 160 _ ?_ (by decide) (by decide) ?_
      rotate_left
      · rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 160 = t.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        unfold frMem savedMem
        xent
  refine LrTopIdl.idl_runs hk a hF h8 hm (fun s2 hK hm2 hx => ?_) fun s2 hD hm2 hx => ?_
  ·
    obtain ⟨j, hj, hnj⟩ := hx
    have hid : idle x.ks x.us x.st = false := by
      rw [← lpIdPairs_idle]
      exact lpIdPairs_false rfl hlenus ⟨j, hj, fun h => hnj ((hself j hj).mpr h)⟩
    have hw : WalkCase fe x t := ⟨hc.lp, hc.opn, hc.ovl, hc.k16, hc.rng, hkp hc.opn, hc.names, hn32, hid, hf hc.ovl⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := hK
    have hfr2 : FR x t s2 := ⟨⟨by rw [k9]; exact hsp, k13.trans h14, k14.trans h15, k16.trans hdf⟩, k4.trans hdi, k5.trans hsi, by rw [k6]; exact h9,
      by rw [k7]; exact h10, by rw [k8]; exact h11⟩
    exact names_runs hk K N cal hcl go_ x R ra t G hw kp hfr2 hok hm2
  ·
    have hid : idle x.ks x.us x.st = true := by
      rw [← lpIdPairs_idle]
      exact lpIdPairs_true rfl hlenus fun j hj => (hself j hj).mp (hx j hj)
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := hD
    have hsame : Same t s2 := by
      refine ⟨d1.trans hdi, d2.trans hsi, d3.trans hdx, ?_, ⟨?_, ?_, ?_, ?_, d9.trans h14, d10.trans h15⟩, d12.trans hdf⟩
      · apply UInt64.toBitVec_inj.mp
        rw [d4]
        show s.regs.rsp.toBitVec + 168#64 = _
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · exact UInt64.toBitVec_inj.mp d8
      · exact UInt64.toBitVec_inj.mp d7
      · exact UInt64.toBitVec_inj.mp d6
      · exact UInt64.toBitVec_inj.mp d5
    have h6 : ∀ q kw W, kp = .some q kw W → W.length = 6 := by
      intro q kw W h; subst h; exact hok.2.2.1
    refine rev_runs hk cal x R ra t G hsame ?_ (Satisfies.mono (entails_trans (fr_out K n1 hdd x R ra t kp h6) (out_jmp n1 hdd x R ra t)) hm2)
    unfold Lr.topF
    rw [ite_eq_right (by rw [hc.lp]; decide), ite_eq_right (by rw [hc.opn]; decide), ite_eq_right, ite_eq_left hid]
    have h16 := hc.k16
    rintro (hp | hp | hp | hp)
    · simp [TopArgs.ph, hc.ovl] at hp
    · rw [size_args] at hp; lia
    · rw [size_args, hc.rng] at hp; cases hp
    · exact hc.names hp

/-! ## The key, and the look at its place -/

include hk K N cal hcl go_ G hf hn32 in
/-- From `inst_lr__miss` on. -/
theorem miss_join (hc : Case0 x t) (kp : Kp) {s : MachineData} (hfr : FR x t s) (hdx : s.regs.rdx = t.regs.rdx)
    (hok : kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L) (hm : Satisfies (frMem dd x R ra t (kp.mem K (fp t))) s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__miss") s ((topC V topFl dm dd).Outcome dd x R ra t) := by
  refine runs_trans ((zcuts (frMem dd x R ra t (kp.mem K (fp t))) x t).runs_label (r_miss hk x t _) () rfl ⟨hfr, hdx⟩ hm) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hfr2, h8, hdx2, hm2⟩
  simp only at hpc hfr2 h8 hdx2 hm2 ⊢
  rw [hpc]
  exact idl_join hk K N cal hcl go_ x R ra t G hf hn32 hc kp hfr2 h8 hdx2 hok hm2

include hk K N cal hcl go_ G hf hn32 in
/-- From the key's loop on. -/
theorem cp_join (hc : Case0 x t) (hk11 : x.vs.length ≤ 11) {W : List (BitVec 64)} {s : MachineData} (hfr : FR x t s) (hdx : s.regs.rdx = t.regs.rdx)
    (h8 : s.regs.r8.toBitVec = 0#64 - t.regs.rdx.toBitVec)
    (hkey0 : ConLecheX86.Hand.Kept.LrTab.KeyCells x.L x.vs.length (fun j => (x.vs.getD j 0).toNat) 0 W)
    (hm : Satisfies (frMem dd x R ra t (keyZ t W)) s.dmem) :
    Runs (Kraken.Labels.label! "inst_lr__cp") s ((topC V topFl dm dd).Outcome dd x R ra t) := by
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h9, h10, h11⟩ := id hfr
  obtain ⟨hP, -, hrdx, htop, hrdi, hE, hkp, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  have hdd := G.dd64
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  have hsav : s.regs.rsp.toBitVec = fp t := hsp
  have hlen := K.length hP.vok
  obtain ⟨c64, c72, hm1⟩ := fr_key K dd x R ra t s hP.vok W hm
  have hF : LrTopKey.Facts (keyA K dd x R ra t s c64 c72) := by
    refine ⟨hkp hc.opn, hk11, ?_, ?_, ?_, ?_, ?_, K.mask64, ?_, ?_, ?_, ?_⟩
    · show s.regs.rdx.toBitVec.toNat = x.vs.length
      rw [hdx]; exact hrdx
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact hrdi
    · show WrOK (s.regs.rsp.toBitVec + 64#64) 64
      have := StackOK.wr G.stk hdd (j := 104) (n := 64) (by lia) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec + 64#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    · show RdOK (s.regs.r14.toBitVec + 3600#64) 16
      rw [h14]; exact RdOK.of_wr (hsa.1.sub 3600 16 (by decide))
    · show WrOK K.base (8 * (K.ws x.vi).length)
      rw [hlen]; exact K.acc hP.vok hva
    · show K.mask.toNat + 64 ≤ 8 * (K.ws x.vi).length
      rw [hlen]; exact K.room
    · show K.base.toNat + 8 * (K.ws x.vi).length ≤ 2 ^ 64
      rw [hlen]; exact K.wrap
    · show RdOK (s.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)
      rw [hsi]; exact hra
    · show 4 * x.vs.length ≤ s.regs.rsi.toBitVec.toNat
      rw [hsi]; exact htop
  refine runs_trans (LrTopKey.key_runs hk _ hF (Q := LrTopKey.post (keyA K dd x R ra t s c64 c72)) hkey0 ?_ ?_ fun _ h => h) ?_
  · show s.regs.r8.toBitVec = 0#64 - s.regs.rdx.toBitVec
    rw [hdx]; exact h8
  · show Satisfies (LrTopKey.mem _ s.regs.rsp.toBitVec s.regs.r14.toBitVec s.regs.rsi.toBitVec W c64 c72) s.dmem
    rw [hsav, h14, hsi]; exact hm1
  rintro ⟨d, pc⟩ ⟨W', q, kw, hq, hW6, hkey, hK, hm2, hend⟩
  simp only at hK hm2 hend ⊢
  have hq' : 8 * q + 8 ≤ K.len := by rw [← hlen]; exact hq
  have hkey' : IsKey t.regs.rdi.toBitVec.toNat x.vs x.L (LrTopKey.keyOf kw W') := by rw [← hdi]; exact hkey
  have hm3 : Satisfies (frMem dd x R ra t ((Kp.some q kw W').mem K (fp t))) d.dmem := by
    show Satisfies (frMem dd x R ra t (((fp t + 64#64) ↦₆₄ (K.base + BitVec.ofNat 64 (64 * q))) ∗ (((fp t + 72#64) ↦₆₄ kw) ∗ (((fp t + 80#64) ↦₆₄* W') ∗
      memRegion (fp t + 128#64) 8)))) _
    rw [fr_keep K dd x R ra t s c64 c72 hP.vok, ← hsav, ← h14, ← hsi]
    exact hm2
  have hkpok : (Kp.some q kw W').OK K t.regs.rdi.toBitVec.toNat x.vs x.L := ⟨hk11, hq', hW6, hkey'⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := hK
  have hfr2 : FR x t d := ⟨⟨by rw [k9]; exact hsp, k11.trans h14, k12.trans h15, k14.trans hdf⟩, k4.trans hdi, k5.trans hsi, by rw [k6]; exact h9,
    by rw [k7]; exact h10, by rw [k8]; exact h11⟩
  rcases hend with hpc | ⟨hpc, hsl, hax⟩
  · rw [hpc]
    exact miss_join hk K N cal hcl go_ x R ra t G hf hn32 hc _ hfr2 (k3.trans hdx) hkpok hm3
  ·
    rw [hpc]
    have hw0 : (K.ws x.vi).getD (8 * q) 0 = kw := (List.cons.inj hsl).1
    have hbit : ConLecheX86.F2.Prove.Kept.MemoTable.lrBit ((K.ws x.vi).getD (8 * q) 0) = true := by
      obtain ⟨w0', w1', w2', w3', w5', w6', w7', he, h0, -⟩ := hkey'
      have : kw = w0' := (List.cons.inj he).1
      rw [hw0, this]; exact kw_bit h0 hk11 hrdi
    obtain ⟨e', vs', L', cn', usn', c', us', q1, q2, q3, q4, q5, q6, q7⟩ := K.read hP.vok hsl hbit
    obtain ⟨rfl, rfl, rfl⟩ := ConLecheX86.Hand.Kept.LrTab.IsKey.inj q1 hkey' q2 hrdi q3 hk11
    rw [hP.view] at q4
    simp only [Option.some.injEq, NodeE.const.injEq] at q4
    obtain ⟨rfl, rfl⟩ := q4
    rw [hf hc.ovl] at q5
    obtain rfl := Option.some.inj q5
    rw [hP.lvls] at q6
    obtain rfl := Option.some.inj q6
    obtain ⟨hrun, hdec⟩ := q7.here hP.ok.wf2
    have hr32 : ((K.ws x.vi).getD (8 * q + 4) 0).toNat < 2 ^ 32 := ConLecheX86.F2.Prove.Walk.Lr.handle_lt32' hP.ok hdec
    have hax' : d.regs.rax.toBitVec.toNat = ((K.ws x.vi).getD (8 * q + 4) 0).toNat := by
      rw [hax]
      show (BitVec.setWidth 64 (BitVec.setWidth 32 ((K.ws x.vi).getD (8 * q + 4) 0))).toNat = _
      simp only [BitVec.toNat_setWidth]; lia
    have h6 : ∀ q0 kw0 W0, Kp.some q kw W' = .some q0 kw0 W0 → W0.length = 6 := by
      intro q0 kw0 W0 h; cases h; exact hW6
    refine out_runs hk cal x R ra t G hfr2.1 (st' := x.st) (img' := x.img) (vi' := x.vi) (tp := x.top0) (kk := x.k0) (gen' := x.gen) (ws' := x.ws) (c' := x.c0)
      (lxws' := x.lxws) ⟨?_, hP.ok, hP.vok, hva, Grow2.refl _, Ext.refl _, hP.wlen, hP.stamps, hP.lx, hP.na⟩ (Satisfies.mono (fr_out K n1 hdd x R ra t _ h6) hm3)
    rw [hax', show x.ph = false by simp [TopArgs.ph, hc.ovl]]
    exact hrun

/-! ## The whole -/

include hk K N cal hcl go_ G hf hn32 in
/-- From the entry on. -/
theorem top_runs (hdf : t.df = false) (hm : Satisfies (jmpMem dd x R ra t) t.dmem) :
    Runs (Kraken.Labels.label! "inst_lr") t ((topC V topFl dm dd).Outcome dd x R ra t) := by
  refine runs_trans ((ecuts dd x R ra t).runs_label (fun i => match i with | .entry => r_entry hk x R ra t G hdf | .nokeep => r_nokeep hk x R ra t G)
    .entry rfl rfl hm) ?_
  rintro ⟨d, pc⟩ h
  cases h with
  | rev hpc hs hlp hm => simp only at hpc hs hm ⊢; rw [hpc]; exact rev_runs hk cal x R ra t G hs (by unfold Lr.topF; rw [ite_eq_left hlp]) hm
  | lv hpc hs hcx hlp hcl hm =>
    simp only at hpc hs hcx hm ⊢
    rw [hpc]
    exact lv_runs hk cal x R ra t G hs hcx (by unfold Lr.topF; rw [ite_eq_right (by rw [hlp]; decide), ite_eq_left hcl]) hm
  | two hpc hs hlp hop hwhy hm =>
    simp only at hpc hs hm ⊢
    rw [hpc]
    refine two_runs hk cal x R ra t G hs ?_ hm
    unfold Lr.topF
    rw [ite_eq_right (by rw [hlp]; decide), ite_eq_right (by rw [hop]; decide), ite_eq_left]
    rcases hwhy with h | h | h | h
    · exact Or.inl (by simp [TopArgs.ph, h])
    · exact Or.inr (Or.inl (by rw [size_args]; exact h))
    · exact Or.inr (Or.inr (Or.inl (by rw [size_args]; exact h)))
    · exact Or.inr (Or.inr (Or.inr h))
  | cp W hpc hfr hdx h8 hc hk11 hkey hm =>
    simp only at hpc hfr hdx h8 hm ⊢
    rw [hpc]
    exact cp_join hk K N cal hcl go_ x R ra t G hf hn32 hc hk11 hfr hdx h8 hkey hm
  | miss hpc hfr hdx hc hm =>
    simp only at hpc hfr hdx hm ⊢
    rw [hpc]
    exact miss_join hk K N cal hcl go_ x R ra t G hf hn32 hc .none hfr hdx trivial hm

end

/-- **`inst_lr` meets its contract**, over the kept answers, at every reservation: from `inst_rev_range_m`, `wm_lv`, `inst_rev_n_clear` and the one walk
`inst_lr_go`, this one at the view without the cells of the numbered walk's table. -/
theorem inst_lr_meets {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (V : Tables2) (g : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (fe : EnvV) {dm : Nat}
    (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) (cal : TopCal (imL V g fe) dm)
    (hcl : ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "inst_rev_n_clear"))
    (go_ : ∀ (p : PinP) (d : Nat), (Lr.lrGoC (imN V g fe) (Lr.lvSide p) dm d).Meets d (Kraken.Labels.label! "inst_lr_go")) (dd : Nat) :
    (topCL V g fe dm dd).Meets dd (Kraken.Labels.label! "inst_lr") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hargs, hf, hn⟩ := hargs
    have G : TopG (imL V g fe) dm dd x t := ⟨hargs, hacc, hstk, hdd, hal, hsl⟩
    have hvok := hargs.1.vok
    have hg : ConLecheX86.F2.Prove.Kept.MemoTable.TblGeom g := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hvok.2.2.1
      exact hvok.2.1.geom.of_same ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm⟩
    exact top_runs hk (imL_side V g fe hg) (imL_num V g fe) cal hcl go_ x R ra t G hf hn hdf hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.LrTop
