import ConLecheX86.Hand.Prove.Lpu2.TopSpec
import ConLecheX86.Hand.Prove.Lpu2.TopMem
import ConLecheX86.Hand.Prove.Lpu2.FirstCall
import ConLecheX86.Hand.Prove.Lpu2.Ask

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)
open ConLecheX86.Prove.F9.Lp (PsOK names lpKind LpP LpKind lpAns)
open ConLecheX86.F2.Prove.F9.Lp (NArgs NCells allLPN lpGoC LpCells LArgs)
open ConLecheX86.Hand.Lp (usedN usedN_spec allLP_of_usedN LpInvU DictOK Claim Claim2 LpInv2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells UArgsOK UPost lpuSetC tOff tWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv TCells)
open ConLecheX86.Hand.Kept (FrLater.Img FrLater.cells FrLater.Holds FrLater.Acc)

namespace ConLecheX86.Hand.Prove.Lpu2.Top

/-- The arguments of `Ask.askC` at the image `i`. -/
def HImg.args (x : TArgs2) (i : HImg) : Ask.AArgs := ⟨{ x.n with gen := i.g, aws := i.aws }, i.D, i.dw, i.ws, i.D2, i.dw2, i.ws2⟩

variable [XHost]

/-- The arguments' facts at an image that keeps what a call keeps. -/
theorem HOK.args {x : TArgs2} {i : HImg} {t : MachineData} (hi : HOK x i) (h : allLPU2.args x t) : Ask.askC.args (i.args x) t := by
  obtain ⟨⟨hwf, har, hve, hps, -, -, hslack, hA, hlo⟩, ⟨-, hRb, -, hRb2, hlo48, -⟩, -⟩ := h
  obtain ⟨⟨hl, hs, -⟩, -, -, hR, hR2, -⟩ := hi
  exact ⟨⟨hwf, har, hve, hps, hl, hs, hslack, hA, hlo⟩, hR, hRb, hR2, hRb2, hlo48⟩

/-- The access facts do not read the image. -/
theorem HImg.acc {x : TArgs2} {t : MachineData} (i : HImg) (h : allLPU2.acc x t) : Ask.askC.acc (i.args x) t := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **An outcome of `Ask.askC` over the image `i`, the list in the frame, is one of `allLPU2`.** -/
theorem outcome_of_ask {x : TArgs2} {i : HImg} {R : SepProp} {ra : Int64} {t : MachineData} (hi : HOK x i) {st : MachineState}
    (ho : Ask.askC.Outcome 0 (i.args x) (FrLater.cells t.regs.r14.toBitVec i.q ∗ R) ra t st) : allLPU2.Outcome 0 x R ra t st := by
  obtain ⟨⟨-, -, hv⟩, hD, hD2, -, -, hq⟩ := hi
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hr⟩
    rw [← sepConj_assoc]
    refine sepConj_mono_left ?_
    intro h hp
    simp only [Ask.askC, sepExists_sepConj] at hp
    obtain ⟨g', aws', D', dw', ws', D2', dw2', ws2', hp⟩ := hp
    dsimp only at hp
    rw [sepConj_assoc, pure_sepConj] at hp
    obtain ⟨⟨⟨hl', hs', hv'⟩, hD', hD2', hR', hR2'⟩, hp⟩ := hp
    refine ⟨g', aws', D', dw', ws', D2', dw2', ws2', i.q, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨⟨⟨hl', hs', fun k hk hne => (hv k hk hne).trans (hv' k hk hne)⟩, hD.trans hD', hD2.trans hD2', hR', hR2', hq⟩, ?_⟩
    simp only [Ask.ACells, sepConj_assoc] at hp
    simp only [TCells2]
    exact hp
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-! ## The cut table -/

inductive HCut
  | entry
  | ask (i : HImg)

def headCuts (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts HCut where
  lab
    | .entry => "all_lparams_defined"
    | .ask _ => "all_lparams_defined__ask"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ allLPU2.args x t ∧ allLPU2.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .ask i => fun s => Ask.APre (i.args x) t s ∧ HOK x i
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (allLPU2.pre x t.noMem ∗ R))
    | .ask i => fun _ => SepProp.Satisfies (Ask.OMem (i.args x) (FrLater.cells t.regs.r14.toBitVec i.q ∗ R) ra t i.D i.dw i.ws)
  meas
    | .entry => fun _ => 1
    | .ask _ => fun _ => 0

omit [XHost] in
/-- The bit 9 of the header word is set: the term has a level name in it. -/
theorem hasLP_of_bit {w : BitVec 32} {b : Bool} (h : (w &&& 512#32 = 0#32) ↔ b = false) (hc : (w &&& 512#32 == 0#32) = false) : b = true := by
  cases b
  · exact absurd (h.mpr rfl) (by simpa using hc)
  · rfl

/-! ## The regions -/

theorem r_ask {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) (i : HImg) : (headCuts x R ra t).Region (allLPU2.Outcome 0 x R ra t) (.ask i) := by
  intro s hp m hm
  obtain ⟨hp, hi⟩ := hp
  exact Runs.mono (Ask.ask_runs hk hw hlp hset hsub hgo2 hsub2 (i.args x) _ ra t (s := { s with dmem := m }) hp hm) fun st ho => Or.inl (outcome_of_ask hi ho)

set_option maxHeartbeats 1000000 in
/-- The head. -/
theorem r_entry {k : Nat} (hk : XInfixAt TopCode.codeTop k) (hfirst : firstC.Meets 0 (Kraken.Labels.label! "names_first"))
    (x : TArgs2) (R : SepProp) (ra : Int64) (t : MachineData) : (headCuts x R ra t).Region (allLPU2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargs, hacc, hal16, hretT⟩ := hpre
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hregs]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hregs]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hregs]
  have hdi : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hsi : s.regs.rsi = t.regs.rsi := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hargsN, hok, hlo96⟩ := id hargs
  obtain ⟨hwf, har, hve, hps, hml, hst, hslack, hA, hlo⟩ := id hargsN
  obtain ⟨haccN, hwR, hwT, hwD2, hwS, hwQ⟩ := id hacc
  obtain ⟨hrB, hrP, hrL, hwG, hr928, hwA, hsa⟩ := id haccN
  have hi0 : HOK x x.img := HOK.refl hml hst hok
  obtain ⟨ve, hvE⟩ := Option.isSome_iff_exists.mp hve
  have hnode := ConLecheX86.Prove.F9.Lp.node_of_viewE hvE
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hnode
  have he32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [Handle] at *; omega
  rw [show allLPU2.pre x t.noMem = TCells2 x.n t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rdi.toBitVec x.n.gen
    x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 x.q t.regs.rsp.toBitVec from rfl]
  simp only [TCells2, TCells, NCells, FrLater.cells]
  rw [← h14, ← h15, ← hdi, ← hspb]
  rw [← h14] at hrL hwG hr928 hwR hwT hwD2 hwS hwQ hok
  rw [← h15] at hrB
  rw [← hdi] at hrP
  rw [← hspb] at hsa hlo hlo96 hal16
  rw [split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
  have hW : WrOK (s.regs.rsp.toBitVec - 24#64) 32 := (StackArea.guard (slack := 24) hsa (by omega)).2
  have hrN : RdOK (s.regs.r14.toBitVec + 58265664#64) 8 := RdOK.of_wr (hwQ.1.within (by simp))
  have hsiN : s.regs.rsi.toBitVec.toNat = t.regs.rsi.toBitVec.toNat := by rw [hsi]
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = s.regs.rsi.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  have hlp : (x.n.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔
      x.n.st.hasLP t.regs.rsi.toBitVec.toNat = false := by
    rw [hsiN]; exact ConLecheX86.F2.Prove.F9.Lp.rd_lp2 har hnode
  have hh : s.regs.rsi.toBitVec.toNat < x.n.us.length := by
    rw [hsiN]; simp only [Handle] at hlive; omega
  obtain ⟨hbx, hbp, h12, h13, -, -⟩ := id hsaved
  have hal16t : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hspb]; exact hal16
  have hs24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  xstep 2
  rw [hz]
  xrun hk
  ·
    rename_i _ hc _
    have hlpT : x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true := hasLP_of_bit hlp hc
    xcut (.ask x.img)
    · exact ⟨⟨by rw [hspb], ⟨hbp, h13, h14, h15⟩, hdi, hdf, hkept, hi0.args hargs, x.img.acc hacc, hal16t, hretT, hlpT⟩, hi0⟩
    · simp only [Ask.OMem, HImg.args, TArgs2.img, NCells, FrLater.cells]
      rw [← h14, ← h15, ← hdi, ← hspb, ← hbx, ← h12, ← hsi]
      xsep hm
  ·
    rename_i _ hc _
    have hlpT : x.n.st.hasLP t.regs.rsi.toBitVec.toNat = true := hasLP_of_bit hlp hc
    generalize Flags.sub x.q.n 0#64 = fl
    refine wpS_callFirst
      (F := ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
      ?_ hfirst x s.regs.r14.toBitVec s.regs.r15.toBitVec s.regs.rdi.toBitVec s.regs.rsi.toBitVec ?_ ?_ ?_ ?_ ?_ hwf har (by rw [hsi]; exact hve) hps hml hst hslack hA hok
      hrB hrP hrL hwG hr928 hwA hwR hwT hwD2 hwS hwQ ?_ ?_ ?_ ?_ ?_ ?_
    · xtgt
    ·
      xnormt
      simp only [HCells, TArgs2.img, TCells2, TCells, NCells, FrLater.cells]
      xent
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt <;> rfl
    · xnormt
      omega
    · xnormt
      exact hsa.below (n := 32) (by omega)
    · xnormt
      omega
    · xnormt <;> exact hdf
    ·
      intro s2 r i hr hrax hi
      rw [hsi] at hr
      rcases r with _ | b
      ·
        have hax : s2.regs.rax.toBitVec = 2#64 := BitVec.eq_of_toNat_eq hrax
        have ht : (s2.regs.rax.toBitVec.setWidth 32 == 2#32) = true := by rw [hax]; rfl
        xrun hk
        xcut (.ask i)
        · exact ⟨⟨by rw [hspb], ⟨hbp, h13, h14, h15⟩, hdi, rfl, Kept.intro, hi.args hargs, i.acc hacc, hal16t, hretT, hlpT⟩, hi⟩
        · simp only [HCells, TCells2, TCells, NCells] at hm
          simp only [Ask.OMem, HImg.args, NCells]
          rw [← h14, ← h15, ← hdi, ← hspb, ← hbx, ← h12, ← hsi]
          xsep hm
      ·
        have hax : s2.regs.rax.toBitVec = BitVec.ofNat 64 b.toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [hrax]; cases b <;> rfl
        have ht : (s2.regs.rax.toBitVec.setWidth 32 == 2#32) = false := by rw [hax]; cases b <;> rfl
        xrun hk
        xend
        refine outcome_of_ask hi (Ask.ask_ret (x := i.args x) (t := t) i.g i.aws i.D i.dw i.ws i.D2 i.dw2 i.ws2 b ?_ rfl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Kept.intro
          ⟨hi.1.1, hi.1.2.1, fun j _ _ => LiveFrom.refl j _ _⟩ (List.prefix_refl _) (List.prefix_refl _) hi.2.2.2.1 hi.2.2.2.2.1 (hr b rfl) ?_ ?_)
        · xnormt
          rw [← hspb]
        · xnormt <;> exact hbx
        · xnormt <;> exact hbp
        · xnormt <;> exact h12
        · xnormt <;> exact h13
        · xnormt <;> exact h14
        · xnormt <;> exact h15
        · xnormt
          rw [hax]
          cases b <;> rfl
        · simp only [HCells, TCells2, TCells, NCells] at hm
          simp only [HImg.args, NCells]
          rw [← h14, ← h15, ← hdi, ← hspb, split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
          xsep hm
    ·
      intro ra' a' s' hg hcl hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨GiveUpAt.trans hg ?_ ?_ ⟨?_, ?_, ?_, ?_⟩, hcl⟩, anyAbs (anyAbs (anyAbs (anyAbs hm')))⟩))
      · xnormt <;> exact h14
      · xnormt <;> exact h15
      · xnormt <;> exact hkept.1
      · xnormt <;> exact hkept.2.1
      · xnormt <;> exact hkept.2.2.1
      · xnormt <;> exact hkept.2.2.2
  ·
    rename_i hc
    xend
    refine outcome_of_ask hi0 (Ask.ask_ret (x := x.img.args x) (t := t) x.n.gen x.n.aws x.D x.dw x.ws x.D2 x.dw2 x.ws2 true ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨hml, hst, fun j _ _ => LiveFrom.refl j _ _⟩ (List.prefix_refl _) (List.prefix_refl _) hi0.2.2.2.1 hi0.2.2.2.2.1
      (by show allLPDefinedH x.n.st (names x.n.pv) _ = _
          rw [ConLecheX86.Prove.F9.Lp.allLPDefinedH_eq hwf.toWF ⟨ve, hvE⟩]
          exact ConLecheX86.Prove.F9.Lp.lpAns_cut_e hnode (hlp.1 hc)) rfl ?_)
    · rw [← hspb]
    · simp only [HImg.args, TArgs2.img, NCells, FrLater.cells]
      rw [← h14, ← h15, ← hdi, ← hspb, split3 (lo := x.n.lo) (r := s.regs.rsp.toBitVec) (by omega)]
      xsep hm

/-- **`all_lparams_defined` meets `allLPU2`** at every placement `k` of its code, given the contracts of
`names_first`, of `walk_wrap`, of `lp_go` at every answer function, of `lpu_go_set`, `lpu_subset`, `lpu2_go` and `lpu2_subset`. -/
theorem allLPU2_meets_code {k : Nat} (hk : XInfixAt TopCode.codeTop k)
    (hfirst : firstC.Meets 0 (Kraken.Labels.label! "names_first"))
    (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (lpGoC ans).Meets 0 (Kraken.Labels.label! "lp_go"))
    (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset"))
    (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (hsub2 : Sub.lpu2SubsetC.Meets 0 (Kraken.Labels.label! "lpu2_subset")) :
    allLPU2.Meets 0 (Kraken.Labels.label! "all_lparams_defined") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (headCuts x R ra t).runs_label (fun
    | .entry => r_entry hk hfirst x R ra t
    | .ask i => r_ask hk hw hlp hset hsub hgo2 hsub2 x R ra t i)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Hand.Prove.Lpu2.Top
