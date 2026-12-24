import ConLecheX86.F2.Prove.F7.Infer.RawGot
import ConLecheX86.F2.Prove.Env.BlockRep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env (EnvImg EnvCells CRecOK)
open ConLecheX86.F2.Prove.F7.DomMatchLv (domMatchLv)
open ConLecheX86.F2.Prove.Env (EnvRep nw)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- A domain that is no variable and not closed without level names: the match is the one with the levels to come. -/
theorem rawMatch_asked {st : Store} {ks us : List Handle} {dom ta : Handle} {acc : Array Handle} (hnb : ∀ c, st.viewE? dom ≠ some (.bvar c))
    (h : ¬ (st.hasLP dom = false ∧ st.lbr dom = 0)) : rawMatch st ks us dom acc ta = domMatchLv st ks us acc acc.size acc.size dom 0 ta := by
  unfold rawMatch
  split
  · rename_i c hc; exact absurd hc (hnb c)
  · rw [ite_eq_right h]

/-- The upper half of a word, as the 32-bit load reads it. -/
theorem hi32_fld (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = Store.fld w 32 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Store.fld]; omega

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (F : RawFns)

set_option maxHeartbeats 6000000 in
/-- `infer_body__rlv`. -/
theorem rw_lv {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat) (hF : RawFnsOK F) (hself : SelfOK K n)
    (hdm : (dmLvK W).Meets 0 (Kraken.Labels.label! "dom_match_lv"))
    (Bd : RM Handle) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (hd : Handle) (g : G W) (ta : Handle) :
    (rcuts L W K F Bd n y R ra t hd).Region ((bodyC L W K n).Outcome 0 y R ra t) (.lv g ta) := by
  xenter hk
  obtain ⟨⟨hR, hi', hlvt, dom, body, σ₀, hv0, hv2, hM, hc, hinf⟩, hax, dom1, body1, hv3, hdi, hnb, hncl⟩ := hpre
  rw [hv2] at hv3
  cases hv3
  obtain ⟨⟨hbp, hsp, hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hnd16, hnd, hlim, hik, hlty, hlargs, hrep, hgeo, hext, hφ, hext_pk, hacc⟩, hf, he, hH, hb, ha0, hrg⟩ := id hR
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hlo16 : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hst := stack2 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega)
  have hax' : s.regs.rax.toBitVec = BitVec.ofNat 64 ta := by
    apply BitVec.eq_of_toNat_eq; rw [hax, BitVec.toNat_ofNat]; have := hlvt.lt32 hok.wf; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hta32 : ta < 2 ^ 32 := hlvt.lt32 hok.wf
  obtain ⟨hld, hlb⟩ := pi_live hok.wf hv2
  obtain ⟨-, hdom3, -, -, hd32⟩ := live_facts hok hld
  have hsat : s.regs.r13.toBitVec.toNat < satLbr := by have : satLbr = 65535 := rfl; have := hb.2; omega
  have hrd := (pi_range hok.wf hv2 hrg hsat).1
  have hplen : (pend W g s.regs.r13.toBitVec.toNat).size = s.regs.r13.toBitVec.toNat := by
    rw [List.size_toArray, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
  have hsz : (pend W g s.regs.r13.toBitVec.toNat).size ≤ 65534 := by rw [hplen]; have := hb.2; omega
  have h01 : lbrCut g.σ.store dom 0 = false → lbrCut g.σ.store dom (pend W g s.regs.r13.toBitVec.toNat).size = true := fun _ => by
    rw [hplen]
    simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have : satLbr = 65535 := rfl; omega, hrd⟩
  have h00 : lbrCut g.σ.store dom 0 = false → 0 < (pend W g s.regs.r13.toBitVec.toNat).size := by
    intro h0
    rw [hplen]
    rcases Nat.eq_zero_or_pos (s.regs.r13.toBitVec.toNat) with h | h
    · rw [h] at hrd
      have : lbrCut g.σ.store dom 0 = true := by
        simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by have : satLbr = 65535 := rfl; omega, by omega⟩
      exact absurd (h0.symm.trans this) (by decide)
    · exact h
  have hRs : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t g hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    hR.step W hrep (ConLecheX86.F2.Prove.F7.KGeom.refl _) (Store.Ext.refl _) hφ (ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _) e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hno : ∀ (dom' : Handle) (σ₂ σ₃ : RState), F.lr y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) g.σ = .ok (dom', σ₂) →
      defeqArgH (K y.fe n y.e) y.fe y.a.d (g.args.getD s.regs.r13.toBitVec.toNat 0) ta dom' σ₂ = .ok (true, σ₃) →
      AtWalk L W K F Bd n y g hd body (s.regs.r13.toBitVec.toNat + 1) σ₃ := fun dom' σ₂ σ₃ h2 h3 =>
    gotStep_built hF hself hM hi' hv0 hc hinf hok.wf2 hH hb.1 hsz h00 h01 (Or.inr ⟨hnb, hncl⟩) h2 h3
  have h32p : ∀ a ∈ accOf g.args 0 s.regs.r13.toBitVec.toNat, a < 2 ^ 32 := fun a ha => hlargs.lt32 a (accOf_mem ha)
  obtain ⟨nm, us, usL, c, hvh, hvl, hfd, hle, h1, hown⟩ := id hH
  obtain ⟨hnmU, husU, hhd7, ⟨wn, hwn⟩, hnm32, hus32, hdl, hhd32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hvh
  have hnm8 : nm + 5 < g.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt hok hwn
  have henv : EnvRep g.σ.store y.fe g.x.img g.x.env := hrep.2.2.1.1
  have hEacc : ConLecheX86.Prove.Env.EnvAcc g.x.env := hacc.2.2.1
  have hrec := rec_of_link henv hwn hfd
  obtain ⟨-, hlpsb, hoffl, -, ho6⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.crec_lps hrec henv.et_le
  have hmt : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ =
      .ok (domMatchLv g.σ.store c.cv.lps usL (pend W g s.regs.r13.toBitVec.toNat) (pend W g s.regs.r13.toBitVec.toNat).size (pend W g s.regs.r13.toBitVec.toNat).size dom 0 ta, g.σ) := by
    rw [mt_eq hF hvh hvl hfd, rawMatch_asked hnb hncl]
  have hhdN : (BitVec.ofNat 64 hd).toNat = hd := ofNat64_toNat hhd32
  simp only [RawMem, KCells_env] at hmem ⊢
  rw [hst] at hmem ⊢
  rw [← h15', ← h14']
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := (h15' ▸ hacc.1.2.1)
  have hwE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hEacc.1
  have hw1 : WrOK s.regs.rsp.toBitVec 48 := harea.2.2.within (by
    have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
      rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hw3 : WrOK (s.regs.rsp.toBitVec - 16#64) 16 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hdil : s.regs.rdi.toBitVec.toNat < g.x.img.us.length := by rw [hdi]; omega
  obtain ⟨A, hA⟩ : ∃ A, X86WP.Heap.pointsToWords32 s.regs.rbp.toBitVec (g.args.map (BitVec.ofNat 32)) = A := ⟨_, rfl⟩
  rw [hA] at hmem ⊢
  have hLU : (g.x.img.us.getD (nm + 4) 0#32).toNat = nw g.x.img.us nm := (ConLecheX86.F2.Prove.Env.Block.nw_eq g.x.img.us nm).symm
  xstep 3
  ·
    xcut (.sm g ta)
    case pre => exact ⟨hRs _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, hv2, hno⟩
    case mem =>
      simp only [RawMem, KCells_env]
      rw [hst, ← h15', ← h14', hA]
      xsep hm
    case meas => omega
  have hhdl : (BitVec.ofNat 64 hd).toNat + 7 < g.x.img.us.length := by rw [hhdN]; exact hhd7
  xstep 8
  rw [hhdN, hnmU]
  have hnmN : (BitVec.setWidth 64 (BitVec.ofNat 32 nm)).toNat = nm := zx_unit rfl hnm32
  have hnml : (BitVec.setWidth 64 (BitVec.ofNat 32 nm)).toNat + 5 < g.x.img.us.length := by rw [hnmN]; exact hnm8
  xstep 1
  rw [hnmN]
  have hoN : (BitVec.setWidth 64 (g.x.img.us.getD (nm + 4) 0#32)).toNat = nw g.x.img.us nm := by
    rw [← hLU, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  have hol : (BitVec.setWidth 64 (g.x.img.us.getD (nm + 4) 0#32)).toNat + 1 < g.x.env.ews.length := by rw [hoN]; omega
  xstep 2
  have hoff : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.x.env.ews.getD ((BitVec.setWidth 64 (g.x.img.us.getD (nm + 4) 0#32)).toNat + 1) 0#64 >>> 32))).toNat =
      lpsOff g.x.env (nw g.x.img.us nm) := by
    rw [hoN]; exact hi32_fld _
  xstep 2
  rw [hhdN, husU]
  xstep 1
  obtain ⟨kb, hkb⟩ : ∃ kb, g.x.env.eb + BitVec.setWidth 64 (BitVec.setWidth 32 (g.x.env.ews.getD ((BitVec.setWidth 64 (g.x.img.us.getD (nm + 4) 0#32)).toNat + 1) 0#64 >>> 32)) * 8#64 +
      4#64 = kb := ⟨_, rfl⟩
  have hkb' : kb = g.x.env.eb + BitVec.ofNat 64 (4 * (2 * lpsOff g.x.env (nw g.x.img.us nm) + 1)) := by
    rw [← hkb, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
    have := henv.ews_cap
    have : lpsOff g.x.env (nw g.x.img.us nm) < g.x.env.ews.length := hoffl
    omega
  rw [hkb]
  have hlo8 : y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 16#64).toNat := by
    unfold cStackSlack at hslack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 16#64 - 8#64) := area_in harea
    (by unfold cStackSlack at hslack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    (by unfold cStackSlack at hslack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hal0 : (s.regs.rsp.toBitVec - 16#64).toNat % 16 = 0 := by
    unfold cStackSlack at hslack; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (g.nd - 4 * g.args.length) := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * g.args.length) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hslack; omega)
  rw [← hA, arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) (Nat.le_of_lt hi') rfl, ← xcells_lv hd dom ta us _ kb _]
  refine ConLecheX86.F2.Prove.Head.wpS_callQ _ (F := ?F1) (by xtgt) hdm (kargs W y g.x g.σ g.φ
      (⟨hd, dom, ta, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), kb, us⟩ : LvK))
    ?hmem ?h14 ?h15 ?hregs ?hpf ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [KAt, KCells_env, lvSig]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨hdi, ?_, rfl, rfl, ?_, ?_, dec_of_live hok.wf hld, dec_of_live hok.wf hlvt, dec_of_live32 hok.wf hlargs.acc h32p, rfl, ?_, fun v hv => ?_, fun E hE => ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = ta
      exact zx32 hax hta32
    · show s.regs.r13.toBitVec.toNat = _
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi'), Nat.sub_zero]
    · show 4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    · show s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 us) * 4#64 + 16#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (us + 4))
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have h2 : (BitVec.setWidth 64 (BitVec.ofNat 32 us)).toNat = us := zx_unit rfl hus32
      simp only [BitVec.toNat_add, BitVec.toNat_mul, h2, BitVec.toNat_ofNat]
      omega
    ·
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hv
      show lbrCut g.σ.store (BitVec.ofNat 32 b).toNat 0 = true
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32p b hbm)]
      unfold accOf at hbm
      exact ha0 b (List.mem_of_mem_take hbm)
    ·
      show E.looseBVarsBounded ((accOf g.args 0 _).map (BitVec.ofNat 32)).length = true
      rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
      have h := (ConLecheX86.Link.lbr_spec hok.wf (h := dom) hE).2 (by omega)
      exact ConLeche.Expr.looseBVarsBounded_iff.mpr (by omega)
  case hpf => exact ⟨nm, usL, c, nw g.x.img.us nm, hvh, hvl, hfd, hle, h1, hrec, hkb'⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hslack
  case hneed => exact hlo8
  case hacc => exact hacc
  case hxacc =>
    show RdOK _ (4 * ((accOf g.args 0 _).map (BitVec.ofNat 32)).length)
    refine RdOK.within_wr hw2 ?_
    rw [List.length_map, accOf_length (Nat.zero_le _) (Nat.le_of_lt hi')]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 b σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1 _
    simp only [KAt, KCells_eq, lvSig]
    rw [← h14', ← h15']
    have hm1' : lvH y.fe (⟨hd, dom, ta, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, (accOf g.args 0 s.regs.r13.toBitVec.toNat).map (BitVec.ofNat 32), kb, us⟩ : LvK) g.σ
        = .ok (b, σ1) := hm1
    rw [lvH_ok hvh hvl hfd, lv_args hd dom ta us _ kb h32p] at hm1'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm1'
    obtain ⟨hbv, rfl⟩ := hm1'
    have hr1 : s1.regs.rax.toBitVec.toNat = b.toNat := hres1
    have hR1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → Kept t q → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
        q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.rbx = s.regs.rbx → RawRegs W n y t ⟨g.args, g.nd, g.σ, x1, φ1⟩ hd q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
      hR.step W hrep1 hgeo1 (Store.Ext.refl _) (Nat.le_trans hφ1 hφ) hpk1 e1 e2 e3 e4 e5 e6 e7 e8 e9
    clear hkb hkb' hnmU husU hax' hoff hoN hnmN hbp hst hA
    xstep 4
    ·
      have hbt : b = true := by
        cases b with
        | true => rfl
        | false =>
          exfalso
          have h0 : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
          rw [beq_eq_false_iff_ne] at h0
          apply h0
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, hr1]; rfl
      have hmr : F.mt y.fe hd dom (pend W g s.regs.r13.toBitVec.toNat) ta g.σ = .ok (true, g.σ) := by rw [hmt, hbv, hbt]
      xcut (.next ⟨g.args, g.nd, g.σ, x1, φ1⟩)
      case pre =>
        exact ⟨hR1 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', dom, body, hv2, gotStep_hit hM hi' hv0 hc hinf hmr⟩
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [stack2 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega), ← h15', ← h14',
          arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) (Nat.le_of_lt hi') rfl, ← xcells_lv hd dom ta us _ kb _]
        xsep hm
      case meas => omega
    ·
      xrun hk
      xcut (.sm ⟨g.args, g.nd, g.σ, x1, φ1⟩ ta)
      case pre =>
        exact ⟨hR1 _ rfl rfl (by first | rfl | exact hdf) hkept rfl rfl rfl rfl rfl, hi', hlvt, dom, body, hv2, hno⟩
      case mem =>
        simp only [RawMem, KCells_eq]
        rw [stack2 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega), ← h15', ← h14',
          arrRR s.regs.rbp.toBitVec s.regs.r13.toBitVec g.args dom (Nat.zero_le _) (Nat.le_of_lt hi') rfl, ← xcells_lv hd dom ta us _ kb _]
        xsep hm
      case meas => omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
