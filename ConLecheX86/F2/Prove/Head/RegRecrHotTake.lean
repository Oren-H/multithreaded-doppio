import ConLecheX86.F2.Prove.Head.RegRecrBase
import ConLecheX86.F2.Prove.UwL.RCBase
import ConLecheX86.F2.Prove.F7.Infer.BindCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The lambdas in front of the kept form are counted -/

omit [XHost] in
theorem lamsLe_lam {st : Store} {m : Nat} {q ty bd : Handle} (h : st.viewE? q = some (.lam ty bd)) : lamsLe st m q = (match m with | 0 => false | m + 1 => lamsLe st m bd) := by
  cases m <;> (conv => lhs; unfold lamsLe; rw [h])

omit [XHost] in
theorem lamsLe_other {st : Store} {m : Nat} {q : Handle} {v : NodeE} (h : st.viewE? q = some v) (hv : ∀ ty bd, v ≠ .lam ty bd) : lamsLe st m q = true := by
  cases m <;> (unfold lamsLe; rw [h]; cases v <;> first | rfl | exact absurd rfl (hv _ _))

omit [XHost] in
theorem rcLams_yes {P : WmP} {s : MS} {r : RcA} {Q : Handle} {σ : RState} (h : lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) Q = true) : rcLams P s r Q σ = rcTake P s r Q σ := by
  show (if lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) Q = true then rcTake P s r Q else rcBack P s r) σ = _
  rw [ite_eq_left h]

omit [XHost] in
theorem rcLams_no {P : WmP} {s : MS} {r : RcA} {Q : Handle} {σ : RState} (h : lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) Q = false) : rcLams P s r Q σ = rcBack P s r σ := by
  show (if lamsLe σ.store (s.sb - (s.a + (r.mI + 1))) Q = true then rcTake P s r Q else rcBack P s r) σ = _
  rw [ite_eq_right (by rw [h]; decide)]

omit [XHost] in
/-- The tag 6 is a lambda's. -/
theorem lam_of_tag {w : BitVec 32} {v : NodeE} (h : (BitVec.setWidth 8 w).toNat = tagOf (.e v)) (h6 : BitVec.setWidth 8 w = 6#8) : ∃ ty bd, v = .lam ty bd := by
  rw [h6] at h
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

set_option maxHeartbeats 4000000 in
/-- `wm_run__rec_xl`: how many arguments wait behind the major. -/
theorem r_xl {k : Nat} (hc : XInfixAt code_wm_run k) {T : MachineState → Prop} {g : G W} {r : RcA} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀) (g' : G W) (Q : Handle) :
    (rcuts L K C wm n y R ra t b g r).Region T (.xl g' Q) := by
  xenter hc
  obtain ⟨hS, h12, hax, hwt, hmo, hv, hlb, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have es := hS.s
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hlQ : LiveE g'.σ.store Q := by obtain ⟨ty, bd, hv⟩ := hv; show (g'.σ.store.viewE? Q).isSome = true; rw [hv]; rfl
  have hQ32 : Q < 2 ^ 32 := hlQ.lt32 hS.way.rep.1.wf
  have hrc : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = BitVec.ofNat 64 Q := by
    refine zx32_eax ?_
    rw [hax, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hQ32 (by decide)), Nat.mod_eq_of_lt hQ32]
  have hwsb : g'.w.sb = slotAt s.regs.rbp.toBitVec g.s.sb := by rw [hS.hw.sb (by decide), es]
  have hdx : g'.w.sb - s.regs.r13.toBitVec - g'.w.w88 = BitVec.ofNat 64 (4 * (g.s.sb - (g.s.a + (r.mI + 1)))) := by
    rw [hwsb, hS.r13, hS.w88]
    unfold slotAt Area.off
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [Mem, HwC] at hmem ⊢
  xrun hc stops ["wm_run__rec_xi"]
  xcut (.xi g' Q Q (g.s.sb - (g.s.a + (r.mI + 1))))
  · refine ⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hax, hwt, hmo, hv, hlb, hrc, hlQ, hdx, by omega, by rw [es], hst⟩
  · simp only [Mem, HwC]
    xsep hm
  · show 9800 + (g.s.sb - (g.s.a + (r.mI + 1))) < 11800; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `wm_run__rec_xi`: one lambda more against the arguments. -/
theorem r_xi {k : Nat} (hc : XInfixAt code_wm_run k) {T : MachineState → Prop} {g : G W} {r : RcA} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .recr g q₀) (hx : RcFix y g r)
    (g' : G W) (Q q : Handle) (cnt : Nat) : (rcuts L K C wm n y R ra t b g r).Region T (.xi g' Q q cnt) := by
  xenter hc
  obtain ⟨hS, h12, hax, hwt, hmo, hv, hlb, hcx, hlq, hdx, hm4, hle, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hok := hS.way.rep.1
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hS.way.geom).1.2.1
  obtain ⟨v, hvq⟩ := Option.isSome_iff_exists.mp hlq
  obtain ⟨-, hq3, hlen, hqL, hq32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.Bind.blive_facts hok hlq
  have hcn : s.regs.rcx.toBitVec.toNat = q := by rw [hcx, BitVec.toNat_ofNat]; omega
  have hcl : s.regs.rcx.toBitVec.toNat + 2 < g'.x.img.us.length := by omega
  have htg : (g'.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32).toNat % 256 = tagOf (.e v) := by rw [hcn]; exact ConLecheX86.F2.Prove.F7.Infer.Body.Bind.tag_word hok.arena hvq
  have hv1 := viewE_grow hS.way.ext hx.view
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv1
  have hgt : g.s.t + 8 ≤ g'.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  obtain ⟨-, -, hc32, hu32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
  obtain ⟨-, hu3⟩ := u64At_pack hpk hc32 hu32
  have hbn : (BitVec.ofNat 64 g.s.t).toNat = g.s.t := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))
  have hb3 : (BitVec.ofNat 64 g.s.t).toNat + 3 < g'.x.img.us.length := by rw [hbn]; exact Nat.lt_of_lt_of_le (by omega) hgt
  have hedx : BitVec.setWidth 64 (g'.x.img.us.getD ((BitVec.ofNat 64 g.s.t).toNat + 3) 0#32) = BitVec.ofNat 64 r.us := by
    have h0 : g'.x.img.us.getD (g.s.t + 3) 0#32 = BitVec.ofNat 32 r.us := hu3
    rw [hbn, h0]; exact zx32_nat hu32
  have hwd : (BitVec.setWidth 8 (g'.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32)).toNat = tagOf (.e v) := by rw [BitVec.toNat_setWidth]; exact htg
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [← hr15, hS.w96] at hmem ⊢
  xrun hc stops ["wm_run__rec_xt", "wm_run__rec_xi", "wm_run__rec_y"]
  ·
    rename_i hne
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.xt g' Q) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hax, hwt, hmo, hv, hlb, hst.trans (rcLams_yes (hle.trans (lamsLe_other hvq fun ty bd he => ?_)))⟩, ?_, by show 9700 < 9800 + cnt; omega⟩
    · subst he
      rw [show BitVec.setWidth 8 (g'.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) = 6#8 from BitVec.eq_of_toNat_eq hwd] at hne
      exact absurd hne (by decide)
    · show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15, hS.w96]
      xsep hm
  ·
    rename_i hte hge
    obtain ⟨ty, bd, rfl⟩ := lam_of_tag hwd hte
    have hcn1 : 1 ≤ cnt := by
      rw [hdx] at hge
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge; omega
    obtain ⟨-, hlb', -, hbi⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.Bind.kids_mkB hok.wf2 (show g'.σ.store.viewE? q = some (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.mkB false ty bd) from hvq)
    have hu2 := (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.word1_mkB hok.arena (show g'.σ.store.viewE? q = some (ConLecheX86.F2.Prove.F7.Infer.Body.Bind.mkB false ty bd) from hvq)).2
    have hbd32 : bd < 2 ^ 32 := Nat.lt_trans hbi hq32
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.xi g' Q bd (cnt - 1)) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hax, hwt, hmo, hv, hlb, ?_, hlb', ?_, by omega, hle.trans ?_, hst⟩, ?_, by show 9800 + (cnt - 1) < 9800 + cnt; omega⟩
    · show BitVec.setWidth 64 (g'.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32) = _
      rw [hcn, show g'.x.img.us.getD (q + 2) 0#32 = BitVec.ofNat 32 bd from hu2]; exact zx32_nat hbd32
    · show s.regs.rdx.toBitVec - 4#64 = _
      rw [hdx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
      rw [lamsLe_lam hvq]; rfl
    · show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g'
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15, hS.w96]
      xsep hm
  ·
    rename_i hte hlt
    obtain ⟨ty, bd, rfl⟩ := lam_of_tag hwd hte
    have hcn0 : cnt = 0 := by
      rw [hdx] at hlt
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt; omega
    subst hcn0
    refine exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.y g') rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hS.w88, hst.trans (rcLams_no (hle.trans (lamsLe_lam hvq)))⟩, ?_, by show 9500 < 9800 + 0; decide⟩
    show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g'
    rw [hedx] at hm
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [← hr15, hS.w96, hS.w80]
    xsep hm

end

end ConLecheX86.F2.Prove.Head
