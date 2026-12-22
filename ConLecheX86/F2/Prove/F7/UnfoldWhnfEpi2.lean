import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F7.UnfoldWhnfIface2
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.Prove.F7.WcR3Aux
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.UnfoldWhnfMeets2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.InlineKnotMk
import ConLecheX86.Hand.Prove.F7.InlineKnotMkN

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KRep KAcc KArgs KImg KView)

namespace ConLecheX86.F2.Prove.F7.UnfoldWhnf

variable [XHost]

/-! ## The blocks inside the text -/

/-- The epilogue's text: `w5`, `w6` and the tail block `w7` (the stepping stops at `w7`'s label). -/
def codeEpi : Program :=
  (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f) ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w6 ++
    ConLecheX86.F2.Prove.F7.UnfoldCode.w7

/-- Block `w6` and the tail block `w7` (`w7v ++ w7t`, written out so that the stepping sees `w7v`'s label). -/
def codeFree : Program :=
  ConLecheX86.F2.Prove.F7.UnfoldCode.w6 ++
    (ConLecheX86.F2.Prove.F7.UnfoldCode.w7v ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w7t)

theorem epi_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) : ∃ k', XInfixAt codeEpi k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  have h2 := h1.append_left
  have e : ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w4 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w6 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w7 =
      (ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w4) ++ codeEpi := by
    simp only [codeEpi, List.append_assoc]
  rw [e] at h2
  exact ⟨_, h2.append_right⟩

theorem free_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) : ∃ k', XInfixAt codeFree k' := by
  rw [ConLecheX86.F2.Prove.F7.UnfoldCode.code_eq_text] at hk
  have h1 := hk.append_right
  simp only [ConLecheX86.F2.Prove.F7.UnfoldCode.codeUWC] at h1
  have h2 := h1.append_left
  have e : ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w4 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f) ++
      ConLecheX86.F2.Prove.F7.UnfoldCode.w6 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w7 =
      (ConLecheX86.F2.Prove.F7.UnfoldCode.w0 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w1 ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w2 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w3 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w3f) ++
        ConLecheX86.F2.Prove.F7.UnfoldCode.w4 ++ (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f)) ++ codeFree := by
    simp only [codeFree, ConLecheX86.F2.Prove.F7.UnfoldCode.w7, List.append_assoc]
  rw [e] at h2
  exact ⟨_, h2.append_right⟩

/-! ## Memory -/

/-- **The buffer, its padding and the 80 bytes given back**: with `A = r0 - 80 - bufSz k` (the stack
pointer at the peel's end, `r0` the one at `unfold_whnf_c__lam`), the padding `[A, r0 - 80 - 4 k)`, the `k` cells at
`r0 - 80 - 4 k`, the 80 bytes below `r0` and the stack area below `A` are the stack area below `r0`
(`alloc_split_top`, `memRegion_split_below`). -/
theorem epi_give_back {lo r0 : BitVec 64} {kk : Nat} (cs : List (BitVec 32)) (hcs : cs.length = kk)
    (hn : lo.toNat + 80 + bufSz kk ≤ r0.toNat) :
    memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * kk)) cs ∗
        memRegion (r0 - 80#64) 80 ∗
        memRegion lo ((r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - lo.toNat) ⊢
      memRegion lo (r0.toNat - lo.toNat) := by
  subst hcs
  have hr := r0.isLt
  have hb4 := bufSz_ge cs.length
  have hr1 : (r0 - 80#64).toNat = r0.toNat - 80 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion lo (r0.toNat - lo.toNat) =
      memRegion (r0 - 80#64) 80 ∗ memRegion lo ((r0 - 80#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 80) (by omega)]
    rw [show r0.toNat - 80 = (r0 - 80#64).toNat from hr1.symm]
  rw [hsplit, alloc_split_top (lo := lo) (r := r0 - 80#64) (B := bufSz cs.length) (k := cs.length) (by omega) hb4]
  have hw := ConLecheX86.Prove.F7.WhnfCore.words32_region (r0 - 80#64 - BitVec.ofNat 64 (4 * cs.length)) cs
    (by omega)
  refine SepProp.entails_trans (Q := memRegion (r0 - 80#64) 80 ∗
      (memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz cs.length)) (bufSz cs.length - 4 * cs.length) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * cs.length)) cs ∗
          memRegion lo ((r0 - 80#64 - BitVec.ofNat 64 (bufSz cs.length)).toNat - lo.toNat)))) (by xent) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw))

/-! ## Block w6 -/

/-- Where every run of block `w6` ends: at the tail's `unfold_whnf_c__tail_v` with `rsp` up by `r13`, `rax`, the
callee-saved registers, `df`, `Kept` and the memory of the entry `s0`. -/
def FreeOut (s0 : MachineData) (M : DataMem → Prop) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "unfold_whnf_c__tail_v" ∧
    st.data.regs.rsp.toBitVec = s0.regs.r13.toBitVec + s0.regs.rsp.toBitVec ∧
    st.data.regs.rax = s0.regs.rax ∧
    st.data.regs.rbx = s0.regs.rbx ∧ st.data.regs.rbp = s0.regs.rbp ∧ st.data.regs.r12 = s0.regs.r12 ∧
    st.data.regs.r13 = s0.regs.r13 ∧ st.data.regs.r14 = s0.regs.r14 ∧ st.data.regs.r15 = s0.regs.r15 ∧
    st.data.df = s0.df ∧ Kept s0 st.data ∧ M st.data.dmem

inductive FCut | free

/-- One cut, at `unfold_whnf_c__lam_free` (no loop: measure 0). -/
def cutsF (s0 : MachineData) (M : DataMem → Prop) : Cuts FCut where
  lab | .free => "unfold_whnf_c__lam_free"
  pre | .free => fun s => s.regs = s0.regs ∧ s.df = s0.df ∧ Kept s0 s ∧ WrOK s.regs.r14.toBitVec 4096
  mem | .free => fun _ => M
  meas | .free => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_free {k : Nat} (hk : XInfixAt codeFree k) (s0 : MachineData) (M : DataMem → Prop) :
    (cutsF s0 M).Region (FreeOut s0 M) .free := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hS⟩ := hpre
  xrun hk stops ["unfold_whnf_c__tail_v"]
  refine exit_end (fun m' hm' => ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkept, hm'⟩)
  all_goals first
    | exact hdf
    | (rw [hregs]; rfl)
    | (simp only [hregs]; done)
    | (rw [hregs]; exact BitVec.add_comm _ _)
    | skip

theorem free_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {M : DataMem → Prop}
    {s : MachineData} (hS : WrOK s.regs.r14.toBitVec 4096) (hm : M s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__lam_free") s (FreeOut s M) :=
  (cutsF s M).runs_label
    (fun i => match i with
      | .free => r_free (free_infix hk).choose_spec s M)
    .free rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hS⟩ hm

/-! ## The λ body up to the peel's end: `lbody_peel0_runs` then `peel_runs` -/

section LamPeel

variable (V : KView)

/-- What holds at `unfold_whnf_c__peel_end` after `lbody_peel0_runs` and `peel_runs`: `LBodyPre` at the end state
(the spine's arguments `args` in the buffer at `r0 - 80 - 4 kk`, `r9` its address, `rbx = t`, `rbp = v`, `r12 = kk`,
`r13 = 80 + bufSz kk`, `rsp`, DF, `Kept s0`), the peel's head state `s1` and `PeelOut`. -/
def EpiAt {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk b : Nat)
    (args : List Handle) (r0 : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop :=
  ∃ s1 : MachineData, LBodyPre V y σ t v kk args r0 s0 st.data ∧ PeelOut (lamG V y x σ φ xc F args b r0 kk s1) st

/-- **From `unfold_whnf_c__lbody` to `unfold_whnf_c__peel_end`**: `lbody_peel0_runs`, then `peel_runs` from the
peel's head, composed by `runs_trans`. -/
theorem lbody_peel_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {β : Type}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (t v kk ty b : Nat) (args : List Handle)
    (r0 : BitVec 64) (s0 : MachineData) {s : MachineData}
    (hv : σ.store.viewE? v = some (.lam ty b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hpre : LBodyPre V y σ t v kk args r0 s0 s)
    (hmem : SepProp.Satisfies (LBodyMemG V y x φ xc F args r0 kk) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__lbody") s (EpiAt V y x σ φ xc F t v kk b args r0 s0) := by
  refine runs_trans (lbody_peel0_runs V hk y x σ φ xc F t v kk ty b args r0 s0 hv hrep hacc hpre hmem) ?_
  intro st hst
  obtain ⟨hpre1, hst⟩ := hst
  rcases hst with ⟨hpc, hhead, hm⟩ | hout
  · rw [hpc]
    refine runs_trans (peel_runs hk _ hhead hm) ?_
    intro st2 hout
    have hout' := hout
    obtain ⟨-, hinv2, -, -⟩ := hout'
    obtain ⟨h152, -, -, -, -, -, -, -, hsp2, h92, hsv2, -, hdf2⟩ := hinv2
    obtain ⟨hbx2, hbp2, h122, h132, h142, -⟩ := hsv2
    obtain ⟨hargs, hlen, hkk1, hbx1, hbp1, h121, h131, h141, -, hsp1, h91, hlim1, hnw1, hdf1, -⟩ := hpre1
    refine Runs.done ⟨st.data, ⟨hargs, hlen, hkk1, ?_, ?_, ?_, ?_, ?_, h152, ?_, ?_, hlim1, hnw1, hdf2.trans hdf1,
      Kept.intro⟩, hout⟩
    · show st2.data.regs.rbx.toBitVec.toNat = t
      rw [hbx2]; exact hbx1
    · show st2.data.regs.rbp.toBitVec.toNat = v
      rw [hbp2]; exact hbp1
    · show st2.data.regs.r12.toBitVec.toNat = kk
      rw [h122]; exact h121
    · show st2.data.regs.r13.toBitVec.toNat = 80 + bufSz kk
      rw [h132]; exact h131
    · show st2.data.regs.r14 = s0.regs.r14
      rw [h142]; exact h141
    · show st2.data.regs.rsp.toBitVec = r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)
      rw [hsp2]; exact hsp1
    · show st2.data.regs.r9.toBitVec = r0 - 80#64 - BitVec.ofNat 64 (4 * kk)
      rw [h92]; exact h91
  · exact Runs.done ⟨st.data, hpre1, hout⟩

end LamPeel

/-! ## The λ path's model fact, at the second form -/

section SecondForm

open ConLeche
open ConLecheX86.Model.M3c

omit [XHost] in
/-- **The λ path's model fact**: at the peel's end (`t'` the term, `i` the counter, the peel's relation from
the value's body `bd` over `betaPeelHF2`, `i = k` or `t'` not a λ), with `inst_rev_range_m`'s answer `e1` on the
buffer's first `i` cells and, when `i < k`, `mk_app_n`'s answer `a` on `(e1, args, i, k)` (else `a = e1`), every
answer `r` of the knot's `whnfCore true d` on `a` is `M3c.unfoldWhnfCHF2`'s at the entry (`TailPre`'s model fact).
By `UnfoldWhnfM2`'s `uwp_take`, `uwp_end`, `uwp_stop` and `uwc_lam`. -/
theorem epi_modelF2 {k : KnotH} {fe : EnvV} {d : Nat} {e hd n us v ty bd t' e1 a : Handle} {cv : CValH}
    {x : Handle} {b : ReducibilityHint} {args : List Handle} {i : Nat} {σ σ1 σA σB : RState}
    (h1 : Red.appFnS σ.store e = some hd) (h2 : σ.store.viewE? hd = some (.const n us))
    (hf : fe.findV σ.store n = some (.defnInfo cv x b)) (hl : σ.store.lsLen? us = some cv.lps.length)
    (hv : constValAtFH fe (constValMissHF2 fe) hd σ = .ok (v, σ1))
    (ha : Red.appArgsAccS σ1.store e [] = some args) (hne : args ≠ [])
    (hw : σ1.store.viewE? v = some (.lam ty bd))
    (hpeel : betaPeelHF2 bd 0 args.toArray 1 σ1 = betaPeelHF2 t' 0 args.toArray i σ1)
    (hik : i ≤ args.length)
    (hexit : i = args.length ∨ ∃ tv, σ1.store.viewE? t' = some tv ∧ ∀ ty b, tv ≠ .lam ty b)
    (hI : Red.instRevRangeF2 t' (args.take i).toArray 0 i 0 σ1 = .ok (e1, σA))
    (hM : (i = args.length ∧ a = e1 ∧ σB = σA) ∨
      (i < args.length ∧ Red.mkAppRangeF2 e1 args.toArray i args.length σA = .ok (a, σB))) :
    ∀ r σ', k.whnfCore true d a σB = .ok (r, σ') → M3c.unfoldWhnfCHF2 k fe d e σ = .ok (some r, σ') := by
  intro r σ' hr
  have hI' := uwp_take hik hI
  have hp : betaPeelHF2 bd 0 args.toArray 1 σ1 = .ok (.cont a, σB) := by
    rw [hpeel]
    rcases hM with ⟨hik', rfl, rfl⟩ | ⟨hlt, hM'⟩
    · exact uwp_end hik' hI'
    · rcases hexit with heq | ⟨tv, htv, hnl⟩
      · omega
      · exact uwp_stop hlt htv hnl hI' hM'
  exact uwc_lam h1 h2 hf hl hv ha hne hw hp hr

end SecondForm

section TailR

open ConLecheX86.F2.Prove.F7 (KGeom)
open ConLecheX86.Prove.F7 (HD LiveE)

variable (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- `TailPre` without its model fact, and the λ path's run facts in its place (`σa` the state after
`const_val_at` and `spine_fill`, `σ1` the state after the two callees). -/
def TailPreE (n nu : Nat) (x : KArgs V HD) (t : MachineData) (σa σ1 : RState) (x1 : KImg V) (φ1 : Nat)
    (v ty bd t' : Handle) (args : List Handle) (i : Nat) (a : Handle) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec.toNat = a ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  (uwcC2 V K n nu).args x t.noMem ∧ (uwcC2 V K n nu).acc x t.noMem ∧
  KRep V x.fe x1 σ1 ∧ KGeom V x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧ LiveE σ1.store a ∧
  HeadM V x v σa ∧ Red.appArgsAccS σa.store x.a.i [] = some args ∧ args ≠ [] ∧
  σa.store.viewE? v = some (.lam ty bd) ∧
  betaPeelHF2 bd 0 args.toArray 1 σa = betaPeelHF2 t' 0 args.toArray i σa ∧ 1 ≤ i ∧ i ≤ args.length ∧
  (i = args.length ∨ ∃ tv, σa.store.viewE? t' = some tv ∧ ∀ ty b, tv ≠ .lam ty b) ∧
  ∃ (e1 : Handle) (σb : RState), Red.instRevRangeF2 t' args.toArray 0 i 0 σa = .ok (e1, σb) ∧
    ((i = args.length ∧ a = e1 ∧ σ1 = σb) ∨
      (i < args.length ∧ Red.mkAppRangeF2 e1 args.toArray i args.length σb = .ok (a, σ1)))

def AtTailE (n nu : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) :
    Prop :=
  st.pc = Kraken.Labels.label! "unfold_whnf_c__tail_v" ∧
  ∃ (σa σ1 : RState) (x1 : KImg V) (φ1 : Nat) (v ty bd t' : Handle) (args : List Handle) (i : Nat) (a : Handle),
    TailPreE V K n nu x t σa σ1 x1 φ1 v ty bd t' args i a st.data ∧
    SepProp.Satisfies (TailMem V x R ra t x1 φ1 st.data.regs.rsp.toBitVec) st.data.dmem

theorem atTailE_atTail {n nu : Nat} {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData}
    {st : MachineState} (h : AtTailE V K n nu x R ra t st) : AtTail V K n nu x R ra t st := by
  obtain ⟨hpc, σa, σ1, x1, φ1, v, ty, bd, t', args, i, a, hpre, hmem⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h13p, h14, hhead, hargs, hne, hw, hpeel, -, hik, hexit,
    e1, σb, hI, hM⟩ := hpre
  obtain ⟨hd, nn, us, cv, xv, b, hh1, hh2, hh3, hh4, hh5⟩ := hhead
  refine ⟨hpc, σ1, x1, φ1, a, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h13p, h14, ?_⟩, hmem⟩
  exact epi_modelF2 hh1 hh2 hh3 hh4 hh5 hargs hne hw hpeel hik hexit
    ((ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take hik).trans hI) hM

omit [XHost] in
/-- **The head's memory at `unfold_whnf_c__lam` is `lam_runs`'s entry memory**: `TailMem` at the stack
pointer `b` is the knot form `KAt` at the ghost `⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, x.a⟩`, `xc = emp`,
with `TailFr ra t b ∗ R` as the frame. -/
theorem tailMem_kat (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (σ1 : RState)
    (x1 : KImg V) (φ1 : Nat) (b : BitVec 64) :
    TailMem V x R ra t x1 φ1 b ⊢
      KAt V (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, x.a⟩ : KArgs V HD) x1 φ1 emp b (TailFr ra t b ∗ R) := by
  simp only [TailMem, KAt]
  xent

end TailR

/-! ## Block w5: the two calls (continuation form) -/

section Calls

open ConLecheX86.F2.Prove.F7 (KAt KGeom)
open ConLecheX86.Prove.F7 (HD)

variable (W : KView)

omit [XHost] in
/-- A live handle stays live in every later store. -/
theorem liveE_ext2 {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : ConLecheX86.Prove.F7.LiveE st h) : ConLecheX86.Prove.F7.LiveE st' h := by
  unfold ConLecheX86.Prove.F7.LiveE Store.viewE? at hl ⊢
  cases hn : st.node? h with
  | none => rw [hn] at hl; simp at hl
  | some w =>
    rw [hn] at hl
    cases w with
    | e x => rw [hx.node? hn]; exact hl
    | l _ => simp at hl
    | ls _ => simp at hl
    | n _ => simp at hl
    | s _ => simp at hl
    | bs _ => simp at hl

/-- What holds at `unfold_whnf_c__peel_end` (the state `s0`) for the two calls: `r14`/`r15` the state
block and the arena, `rdi = t'`, `rsi = i`, `r12 = kk`, `rsp = A` (the stack), `r9 = Bf` (the buffer), `A + r13 =
Bf + 4 kk + 80` (the loop `unfold_whnf_c__mk` reads its cells below `rsp + r13 - 80`, the buffer's end), DF clear. -/
def callsPre (y : KArgs (KView.withEnv W) HD) (t' i kk : Nat) (A Bf : BitVec 64) (s0 s : MachineData) : Prop :=
  s = s0 ∧ s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧ s.regs.rdi.toBitVec.toNat = t' ∧
  s.regs.rsi.toBitVec.toNat = i ∧ s.regs.r12.toBitVec.toNat = kk ∧ s.regs.rsp.toBitVec = A ∧
  s.regs.r9.toBitVec = Bf ∧ A.toNat + s.regs.r13.toBitVec.toNat = Bf.toNat + 4 * kk + 80 ∧ s.df = false

inductive ECut | pe

def cutsE (y : KArgs (KView.withEnv W) HD) (x : KImg (KView.withEnv W)) (φ : Nat) (F : SepProp)
    (cs : List (BitVec 32)) (t' i kk : Nat) (A Bf : BitVec 64) (s0 : MachineData) : Cuts ECut where
  lab | .pe => "unfold_whnf_c__peel_end"
  pre | .pe => callsPre W y t' i kk A Bf s0
  mem | .pe => fun _ => SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp A (ConLecheX86.Prove.Store.pointsToWords32 Bf cs ∗ F))
  meas | .pe => fun _ => 0

set_option maxHeartbeats 4000000 in
/-- **Blocks `w5` and `w5f`, the call and the loop**: from `unfold_whnf_c__peel_end` with the knot
form's memory at the stack pointer `A` and the buffer's `kk` cells at `Bf` (in `r9`), every run reaches a give-up of a
callee or `unfold_whnf_c__lam_free` with `inst_rev_range_m`'s answer (and, when `i < kk`, the answer of the loop
`unfold_whnf_c__mk`, `Red.mkAppRangeF2`'s), in continuation form: `Post` is any end predicate that accepts the four
ends (`hgive1`, `hend1`, `hgive2`, `hend2`). -/
theorem r_calls {k : Nat} (hk : XInfixAt codeEpi k) (y : KArgs (KView.withEnv W) HD) (x : KImg (KView.withEnv W))
    (σ : RState) (φ : Nat) (F : SepProp) (args : List Handle) (t' i kk nd : Nat) (A Bf : BitVec 64)
    (Post : MachineState → Prop) (s0 : MachineData)
    (hc1 : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hacc : KAcc (KView.withEnv W) y.S y.B x) (hrep : KRep (KView.withEnv W) y.fe x σ)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hφ : φ ≤ ConLecheX86.Prove.F7.fuelTop) (hneed : y.lo.toNat + nd + 8 ≤ A.toNat)
    (harea : StackArea y.lo (A - 8#64)) (hal : A.toNat % 16 = 0)
    (hlen : args.length = kk) (hi1 : 1 ≤ i) (hik : i ≤ kk) (hwrap : Bf.toNat + 4 * kk + 80 < 2 ^ 64)
    (hrdA : RdOK Bf (4 * i))
    (ht' : (σ.store.decodeE t').isSome) (hcs : ∀ v ∈ args.map (BitVec.ofNat 32), (σ.store.decodeE v.toNat).isSome)
    (hgive1 : ∀ (tc : MachineData) (a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt tc a' s'.noMem →
      tc.regs.r14 = s0.regs.r14 → tc.regs.r15 = s0.regs.r15 → Kept s0 tc → (s'.dmem ⊨ SepProp.anyHeap ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (Bf + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
          ((args.map (BitVec.ofNat 32)).drop i) ∗ F)) → Post ⟨s', a'⟩)
    (hend1 : ∀ (st : MachineState) (v : Handle) (σ2 : RState) (x2 : KImg (KView.withEnv W)) (φ2 : Nat),
      st.pc = Kraken.Labels.label! "unfold_whnf_c__lam_free" → i = kk →
      Red.instRevRangeF2 t' ((((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat).toArray) 0 i 0 σ = .ok (v, σ2) →
      st.data.regs.rax.toBitVec.toNat = v → ConLecheX86.Prove.F7.LiveE σ2.store v →
      KRep (KView.withEnv W) y.fe x2 σ2 → KGeom (KView.withEnv W) x x2 → σ.store.Ext σ2.store → φ2 ≤ φ →
      ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ2.store x.img x2.img →
      st.data.regs.rsp = s0.regs.rsp →
      st.data.regs.r12 = s0.regs.r12 → st.data.regs.r13 = s0.regs.r13 → st.data.regs.r14 = s0.regs.r14 →
      st.data.regs.r15 = s0.regs.r15 → st.data.df = false → Kept s0 st.data →
      st.data.dmem ⊨ (KCells (KView.withEnv W) y.S y.B x2 ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ2 y.e ∗
        ConLecheX86.Prove.Store.pointsToWords32 Bf ((args.map (BitVec.ofNat 32)).take i) ∗
        memRegion y.lo (A.toNat - y.lo.toNat) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (Bf + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
          ((args.map (BitVec.ofNat 32)).drop i) ∗ F) → Post st)
    (nm : Nat) (hV : ConLecheX86.Prove.Store.TablesKeep2 (KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hneedm : y.lo.toNat + nm + 8 ≤ A.toNat) (hrdAll : RdOK Bf (4 * kk))
    (hcsL : ∀ v ∈ args.map (BitVec.ofNat 32), ConLecheX86.Prove.F7.LiveE σ.store v.toNat)
    (hgive2 : ∀ (tc : MachineData) (a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt tc a' s'.noMem →
      tc.regs.r14 = s0.regs.r14 → tc.regs.r15 = s0.regs.r15 → Kept s0 tc → (s'.dmem ⊨ SepProp.anyHeap ∗ F) →
      Post ⟨s', a'⟩)
    (hend2 : ∀ (st : MachineState) (v : Handle) (σ2 : RState) (a : Handle) (σ3 : RState)
        (x3 : KImg (KView.withEnv W)) (φ3 : Nat),
      st.pc = Kraken.Labels.label! "unfold_whnf_c__lam_free" → i < kk →
      Red.instRevRangeF2 t' ((((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat).toArray) 0 i 0 σ = .ok (v, σ2) →
      Red.mkAppRangeF2 v (((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray) i kk σ2 = .ok (a, σ3) →
      st.data.regs.rax.toBitVec.toNat = a → ConLecheX86.Prove.F7.LiveE σ3.store a →
      KRep (KView.withEnv W) y.fe x3 σ3 → KGeom (KView.withEnv W) x x3 → σ.store.Ext σ3.store → φ3 ≤ φ →
      ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ3.store x.img x3.img →
      st.data.regs.rsp = s0.regs.rsp →
      st.data.regs.r12 = s0.regs.r12 → st.data.regs.r13 = s0.regs.r13 → st.data.regs.r14 = s0.regs.r14 →
      st.data.regs.r15 = s0.regs.r15 → st.data.df = false → Kept s0 st.data →
      st.data.dmem ⊨ (KCells (KView.withEnv W) y.S y.B x3 ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ3 y.e ∗
        ConLecheX86.Prove.Store.pointsToWords32 Bf (args.map (BitVec.ofNat 32)) ∗
        memRegion y.lo (A.toNat - y.lo.toNat) ∗ F) → Post st) :
    (cutsE W y x φ F (args.map (BitVec.ofNat 32)) t' i kk A Bf s0).Region Post .pe := by
  xenter hk
  obtain ⟨rfl, h14, h15, hdi, hsi, h12, hsp, h9, h13, hdf⟩ := hpre
  subst hsp
  subst h9
  simp only [KAt] at hmem ⊢
  rw [← h14]
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  xrun hk stops ["unfold_whnf_c__lam_free"]
  have hrsi : s.regs.rsi.toBitVec * 4#64 = BitVec.ofNat 64 (4 * i) :=
    ConLecheX86.Prove.F7.WhnfCore.mul4_eq hsi
  have hcl : ((args.map (BitVec.ofNat 32)).take i).length = i := by
    rw [List.length_take, List.length_map, hlen]; omega
  have htop : s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 -
      BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length) = s.regs.r9.toBitVec := by
    rw [hrsi, hcl]; exact BitVec.add_sub_cancel _ _
  let y1 : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.RangeA :=
    ⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim,
      ⟨t', s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64, (args.map (BitVec.ofNat 32)).take i, 0⟩⟩
  refine wpS_callK (KView.withEnv W)
    (F := ConLecheX86.Prove.Store.pointsToWords32
        (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
        ((args.map (BitVec.ofNat 32)).drop i) ∗ F)
    (fun mm _ pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hc1 y1 ?hmem h14 h15 ?hregs hrep hφ hφ hlo
    ?hneed hacc ?hxacc harea hal hdf ?hret ?hend
  case hmem =>
    simp only [y1, KAt, ConLecheX86.Prove.F7.RangeA.xcells]
    rw [htop, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
    rw [h14]
    xent
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ht', fun v hv => hcs v (List.mem_of_mem_take hv)⟩
    · show (callEntry _ 0).noMem.regs.rdi.toBitVec.toNat = t'
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact hdi
    · show (callEntry _ 0).noMem.regs.rsi.toBitVec = s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · show (callEntry _ 0).noMem.regs.rdx.toBitVec.toNat = ((args.map (BitVec.ofNat 32)).take i).length
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [hcl]; exact hsi
    · show (callEntry _ 0).noMem.regs.rcx.toBitVec.toNat = 0
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rfl
    · show 4 * ((args.map (BitVec.ofNat 32)).take i).length ≤ (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64).toNat
      rw [hrsi, hcl, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.r9.toBitVec.isLt
      omega
  case hneed =>
    exact hneed
  case hxacc =>
    show RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 -
      BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length)) (4 * ((args.map (BitVec.ofNat 32)).take i).length)
    rw [htop, hcl]; exact hrdA
  case hend =>
    intro ra a' s' hg hm
    exact Runs.done (Or.inl (hgive1 _ a' s' hg rfl rfl Kept.intro hm))
  case hret =>
    intro s2 v σ2 x2 φ2 hmd hres hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [afterCall, KAt]
    xrun hk stops ["unfold_whnf_c__lam_free", "unfold_whnf_c__mk"]
    · rename_i heq
      have hmd' : Red.instRevRangeF2 t' ((((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat).toArray) 0 i 0 σ =
          .ok (v, σ2) := by
        have h := hmd
        simp only [y1, ConLecheX86.Prove.F7.RangeA.args] at h
        rw [hcl] at h; exact h
      refine exit_end (fun m' hm' => hend1 _ v σ2 x2 φ2 rfl ?_ hmd' hres.1 hres.2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        rfl rfl rfl rfl rfl rfl Kept.intro ?_)
      · have hkl : kk < 2 ^ 64 := by omega
        first
          | (have h := congrArg BitVec.toNat heq
             simp only [BitVec.toNat_sub, hsi, h12, BitVec.toNat_ofNat, Nat.zero_mod] at h
             omega)
          | (have h : s.regs.rsi.toBitVec - s.regs.r12.toBitVec = 0#64 := by simpa using heq
             have h' := congrArg BitVec.toNat h
             simp only [BitVec.toNat_sub, hsi, h12, BitVec.toNat_ofNat, Nat.zero_mod] at h'
             omega)
      · refine SepProp.Satisfies.mono ?_ hm'
        simp only [y1, ConLecheX86.Prove.F7.RangeA.xcells]
        rw [htop]
        xent
    · rename_i hne
      have hiK : i < kk := by
        have : i ≠ kk := by
          intro h
          have hq : s.regs.rsi.toBitVec = s.regs.r12.toBitVec := BitVec.eq_of_toNat_eq (by rw [hsi, h12, h])
          first
            | exact hne hq
            | exact hne (by rw [hq, BitVec.sub_self])
            | simp [hq] at hne
        omega
      have hmd' : Red.instRevRangeF2 t' ((((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat).toArray) 0 i 0 σ =
          .ok (v, σ2) := by
        have h := hmd
        simp only [y1, ConLecheX86.Prove.F7.RangeA.args] at h
        rw [hcl] at h; exact h
      obtain ⟨wv, hwv⟩ := Option.isSome_iff_exists.mp hres.2
      have hv32 := (live_facts2 hrep2.1 hwv).2.2.2.2
      have hra : s2.regs.rax.toBitVec.toNat = v := hres.1
      have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v := by
        simp only [BitVec.toNat_setWidth]; omega
      have hclen : (args.map (BitVec.ofNat 32)).length = kk := by rw [List.length_map, hlen]
      have hEpi := hk
      simp only [codeEpi] at hEpi
      have h56 := hEpi.append_left
      have h6 := h56.append_right
      have e5f : ConLecheX86.F2.Prove.F7.UnfoldCode.w5f =
          ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkNbp "unfold_whnf_c__mk" ++ [] := rfl
      have hbM : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkNbp "unfold_whnf_c__mk" ++ [])
          (k + ConLecheX86.F2.Prove.F7.UnfoldCode.w5.length) := by
        rw [← e5f]; exact h56.append_left.append_right
      have heM : k + ConLecheX86.F2.Prove.F7.UnfoldCode.w5.length +
          (ConLecheX86.Hand.Prove.F5.InlineLoopsN.mkBlkNbp "unfold_whnf_c__mk").length + ([] : Program).length =
          k + (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f).length := by
        simp only [e5f, List.length_append, List.length_nil] <;> omega
      have hl6 : Kraken.Labels.label! "unfold_whnf_c__lam_free" =
          Host.addrOf (k + (ConLecheX86.F2.Prove.F7.UnfoldCode.w5 ++ ConLecheX86.F2.Prove.F7.UnfoldCode.w5f).length) :=
        label_head h6 rfl
      have hcl2 : (args.map (BitVec.ofNat 32)).length = kk := hclen
      have hwbM : 4 * (args.map (BitVec.ofNat 32)).length + s.regs.r9.toBitVec.toNat ≤ 2 ^ 64 := by
        rw [hcl2]; omega
      have hneedM0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
      have hraM : RdOK s.regs.r9.toBitVec (4 * (args.map (BitVec.ofNat 32)).length) := by
        rw [hcl2]; exact hrdAll
      refine ConLecheX86.Hand.Prove.F7.InlineKnotN.mk_exit_knotNbp (KView.withEnv W) hV hbM heM 0
        (by have := s.regs.rsp.toBitVec.isLt; omega) hmk y x2 σ2 φ2 F v i (kk - i) s.regs.r9.toBitVec
        (args.map (BitVec.ofNat 32))
        ?hmemM h14 h15 hal rfl ?hbxM ?hjM (by omega) (by rw [hcl2]; omega) hwbM hra hres.2
        (fun u hu => liveE_ext2 hext2 (hcsL u hu)) hrep2 (ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo2)
        hraM hneedM0 harea ?hretM ?hguM
      case hmemM =>
        intro m hm
        refine SepProp.Satisfies.mono ?_ hm
        simp only [y1, KAt, ConLecheX86.Prove.F7.RangeA.xcells]
        rw [htop, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
        xent
      case hbxM =>
        show s.regs.rsi.toBitVec - s.regs.r12.toBitVec = 0#64 - BitVec.ofNat 64 (kk - i)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, hsi, h12, BitVec.toNat_ofNat]
        omega
      case hjM =>
        have hr13 := s.regs.r13.toBitVec.isLt
        have hrsp := s.regs.rsp.toBitVec.isLt
        first
          | (simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
             omega)
          | (simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Int64.toBitVec_neg,
               Int64.toBitVec_ofNat, BitVec.toNat_neg]
             omega)
      case hguM =>
        intro st hg hm
        exact Runs.done (Or.inl (hgive2 _ st.pc st.data hg rfl rfl Kept.intro hm))
      case hretM =>
        intro s4 a st' img' hK hbx4 hW hr hlr hrep3 hgeo3 hext3 hpads3
        have hmd2 : Red.mkAppRangeF2 v (((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray) i kk σ2 =
            .ok (a, { σ2 with store := st' }) := by
          refine ConLecheX86.F2.Prove.F5.MkAppNK.mkAppRange_of_W _ (kk - i) rfl (by simp [hlen]) ?_
          simp only [← List.map_drop, ← List.map_take] at hW ⊢
          exact hW
        refine wpS_nil (fun m hm => ?_)
        rw [← hl6]
        exact Runs.done (Or.inl (hend2 _ v σ2 a { σ2 with store := st' }
          (ConLecheX86.F2.Prove.F5.MkAppNK.imgOf (KView.withEnv W) x2 img') φ2 rfl hiK hmd' hmd2 hr hlr hrep3
          (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo2 hgeo3) (hext2.trans hext3) hφ2
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hpads3)
          rfl rfl rfl rfl rfl rfl Kept.intro
          (SepProp.Satisfies.mono (by simp only [KAt]; xent) hm)))

theorem calls_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) (y : KArgs (KView.withEnv W) HD)
    (x : KImg (KView.withEnv W)) (σ : RState) (φ : Nat) (F : SepProp) (args : List Handle) (t' i kk nd : Nat)
    (Post : MachineState → Prop) {s0 : MachineData}
    (hpre : callsPre W y t' i kk s0.regs.rsp.toBitVec s0.regs.r9.toBitVec s0 s0)
    (hmem : SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp s0.regs.rsp.toBitVec
      (ConLecheX86.Prove.Store.pointsToWords32 s0.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) ∗ F)) s0.dmem)
    (hR : (cutsE W y x φ F (args.map (BitVec.ofNat 32)) t' i kk s0.regs.rsp.toBitVec s0.regs.r9.toBitVec s0).Region
      Post .pe) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__peel_end") s0 Post :=
  (cutsE W y x φ F (args.map (BitVec.ofNat 32)) t' i kk s0.regs.rsp.toBitVec s0.regs.r9.toBitVec s0).runs_label
    (fun i => match i with | .pe => hR) .pe rfl hpre hmem

/-- **The peel's memory is the calls' memory**: at the peel's end, `PeelMem` of the λ body's ghost
(with `xc = emp`) is the knot form at the image `x`, the fuel `φ - 2`, the stack pointer `r0 - 80 - bufSz kk`, with
the buffer's cells at `r0 - 80 - 4 kk` and, as the frame, the padding, the 80 bytes and `F` (`calls_runs`'s
`hmem`). -/
theorem peel_mem_calls {β : Type} (V : KView) (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (F : SepProp)
    (args : List Handle) (b : Handle) (r0 : BitVec 64) (kk : Nat) (s1 : MachineData) :
    PeelMem (lamG V y x σ φ emp F args b r0 kk s1) ⊢
      KAt V y x (φ - 2) emp (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk))
        (ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * kk)) (args.map (BitVec.ofNat 32)) ∗
          (memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
            memRegion (r0 - 80#64) 80 ∗ F)) := by
  simp only [PeelMem, lamG, lamP, KAt, kcells_split]
  xent

end Calls

/-! ## The λ body from `unfold_whnf_c__lbody` to the tail, and the λ path -/

section LamPath

open ConLecheX86.F2.Prove.F7 (KAt KGeom rmC)
open ConLecheX86.Prove.F7 (HD)

variable (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The λ body of `unfold_whnf_c`**: `LBodyRuns` of `UwLBody` at the knot view `KView.withEnv W`. From every
state at `unfold_whnf_c__lbody` that `LBodyH` and `LBodyMem` admit, every run reaches `unfold_whnf_c__tail_v` with
`AtTail`, or ends in a give-up outcome of `uwcC2` (of `inst_rev_range_m` or `st_mk_app`). Composed of
`lbody_peel_runs` (the λ's body and the peel), `calls_runs` with `r_calls` (the two calls), `free_runs` (block `w6`),
`epi_give_back` (the memory) and `atTailE_atTail` (the model fact). Hypotheses: `hnu` (the entry's room), `hnd`/`hnm`
(the callees' stack needs fit in the slack), the two callee contracts (`inst_rev_range_m`, `st_mk_app` in the loop
`unfold_whnf_c__mk`) and `TablesKeep2` of the view's tables. -/
theorem lbody_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu nd nm : Nat}
    (hnu : 128 ≤ nu) (hnd : nd + 8 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hnm : nm + 8 ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hIR : (instRevRangeK (KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    (hV : ConLecheX86.Prove.Store.TablesKeep2 (KView.withEnv W).T)
    (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    LBodyRuns (KView.withEnv W) K n nu := by
  intro x R ra t σ1 x1 φ1 v kk ty b args s hpre hmem
  obtain ⟨hdf, -, h14, h15, hal, hargsC, haccC, hrep1, hgeo1, hext1, hφ1, hext1_pk, hhead, hkk1, hnk, hti, hlv,
    hvlam, hφ2, hargs, hlen, hbx, hbp, h12, h13, hsp, h9, hlimS, hnwS⟩ := hpre
  have hargsC' := hargsC
  have haccC' := haccC
  obtain ⟨hS, hB, ⟨hdi0, hdx0, hlive0⟩, hrep, hφn, hφt, hlim, hneed⟩ := hargsC'
  obtain ⟨hacc, -, harea⟩ := haccC'
  simp only [LBodyMem] at hmem
  obtain ⟨r0, hr0⟩ : ∃ r0 : BitVec 64, t.regs.rsp.toBitVec - 40#64 = r0 := ⟨_, rfl⟩
  rw [hr0] at hsp h9 hmem
  have htN := t.regs.rsp.toBitVec.isLt
  have hr0L := r0.isLt
  have hr0N : r0.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [← hr0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb16 := bufSz_mod kk
  have hb4 := bufSz_ge kk
  have hsN : s.regs.rsp.toBitVec.toNat = r0.toNat - 80 - bufSz kk := by omega
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hneed' : x.lo.toNat + nu ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hareaR : StackArea x.lo r0 := by
    have := harea'.below (n := 40) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = r0 from hr0] at this
  have hacc1 : KAcc (KView.withEnv W) x.S x.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  let y : KArgs (KView.withEnv W) HD := ⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, x.a⟩
  have hnwB : (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat + 80 + bufSz kk = r0.toNat := by
    rw [← hsp]; omega
  have hlimB : y.lim.toNat ≤ (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat := by
    rw [← hsp]; exact hlimS
  refine runs_trans (lbody_peel_runs (KView.withEnv W) hk y x1 σ1 φ1 emp (TailFr ra t r0 ∗ R) x.a.i v kk ty b args
    r0 s hvlam hrep1 hacc1 ⟨hargs, hlen, hkk1, hbx, hbp, h12, h13, rfl, h15s, hsp, h9, hlimB, hnwB, hdf, Kept.intro⟩
    (SepProp.Satisfies.mono (by simp only [LBodyMemG, lamP]; xent) hmem)) ?_
  intro st hst
  obtain ⟨s1, hpre1, hout⟩ := hst
  obtain ⟨-, -, -, hbx1, hbp1, h121, h131, h141, -, hsp1, h91, hlim1, hnw1, hdf1, -⟩ := hpre1
  obtain ⟨hpc, hinv, hexitP, hmemP⟩ := hout
  obtain ⟨h15', hcx, hi1, hik, hlive, hpeel, hok, hrd, hspS, h9S, hsv, hkS, hdfS⟩ := hinv
  rw [hpc]
  obtain ⟨kE, hkE⟩ := epi_infix hk
  have hsal : r0.toNat % 16 = 0 := by omega
  have hstN : st.data.regs.rsp.toBitVec.toNat = r0.toNat - 80 - bufSz kk := by
    rw [hsp1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h9N : st.data.regs.r9.toBitVec.toNat = r0.toNat - 80 - 4 * kk := by
    rw [h91]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlimA : x.lim.toNat ≤ st.data.regs.rsp.toBitVec.toNat := by rw [hsp1]; exact hlim1
  have hlen' : args.length = kk := hlen
  have hlo' : x.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ x.lim.toNat := hlim
  have hneedA : y.lo.toNat + nd + 8 ≤ st.data.regs.rsp.toBitVec.toNat := by show x.lo.toNat + nd + 8 ≤ _; omega
  have hneedM : y.lo.toNat + nm + 8 ≤ st.data.regs.rsp.toBitVec.toNat := by show x.lo.toNat + nm + 8 ≤ _; omega
  have hwf := hok.wf
  have hargsL : ∀ a ∈ args, ConLecheX86.Prove.F7.LiveE σ1.store a :=
    ConLecheX86.Prove.F7.WhnfCore.appArgs_live hwf x.a.i [] args hargs (by simp)
  have h15st : st.data.regs.r15 = t.regs.r15 := by
    have : st.data.regs.r15.toBitVec = t.regs.r15.toBitVec := h15'.trans hB.symm
    first | exact Int64.toBitVec_inj.mp this | exact UInt64.toBitVec_inj.mp this
  have h14st : st.data.regs.r14 = t.regs.r14 := h141.trans h14
  have hargs32 : ∀ a ∈ args, a < 2 ^ 32 := by
    intro a ha
    obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp (hargsL a ha)
    exact (live_facts2 hok hav).2.2.2.2
  have hmapid : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id args)
    intro a ha
    simp only [Function.comp, BitVec.toNat_ofNat, id]
    exact Nat.mod_eq_of_lt (hargs32 a ha)
  have hcsl : (args.map (BitVec.ofNat 32)).length = kk := by simp [hlen']
  have hne : args ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
  have hlo9 : x.lo.toNat ≤ st.data.regs.r9.toBitVec.toNat := by omega
  have h9lo : (st.data.regs.r9.toBitVec - x.lo).toNat = st.data.regs.r9.toBitVec.toNat - x.lo.toNat := by
    simp only [BitVec.toNat_sub]; have := x.lo.isLt; omega
  refine runs_trans (post := fun st => AtTail (KView.withEnv W) K n nu x R ra t st ∨
      (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st) (calls_runs W hk y x1 σ1 (φ1 - 2)
    (memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
      memRegion (r0 - 80#64) 80 ∗ (TailFr ra t r0 ∗ R))
    args st.data.regs.rdi.toBitVec.toNat st.data.regs.rsi.toBitVec.toNat kk nd
    (fun st => Runs st.pc st.data (fun st => AtTail (KView.withEnv W) K n nu x R ra t st ∨
      (uwcC2 (KView.withEnv W) K n nu).Outcome 0 x R ra t st)) (s0 := st.data)
    ⟨rfl, by rw [h141]; exact h14s, h15', rfl, rfl, h121, rfl, rfl, by rw [h131]; omega, hdf1⟩
    (by
      rw [hsp1, h91]
      exact SepProp.Satisfies.mono (peel_mem_calls (KView.withEnv W) y x1 σ1 φ1 _ args b r0 kk s1) hmemP)
    (r_calls W hkE y x1 σ1 (φ1 - 2) _ args _ _ kk nd _ _ _ st.data hIR hacc1 hrep1 hlim (by omega)
      hneedA ?harea (by omega) hlen' hi1 (by rw [← hlen']; exact hik) (by omega) ?hrdA
      (ConLecheX86.Prove.F7.WhnfCore.decode_of_live hwf hlive) ?hcs ?hgive1 ?hend1 nm hV hmk hneedM
      ?hrdAll ?hcsL ?hgive2 ?hend2)) (fun st2 h2 => h2)
  case harea =>
    have h := hareaR.below (n := 88 + bufSz kk) (by show x.lo.toNat + _ ≤ _; omega)
    have he : r0 - BitVec.ofNat 64 (88 + bufSz kk) = st.data.regs.rsp.toBitVec - 8#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [he] at h; exact h
  case hrdA =>
    obtain ⟨hl1, hl2, hW⟩ := hareaR
    refine RdOK.within_wr hW ?_
    have hik' : st.data.regs.rsi.toBitVec.toNat ≤ kk := by rw [← hlen']; exact hik
    rw [h9lo]
    omega
  case hcs =>
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    have hl := hargsL a ha
    obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp hl
    have hlt := (live_facts2 hok hav).2.2.2.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ConLecheX86.Prove.F7.WhnfCore.decode_of_live hwf hl
  case hrdAll =>
    obtain ⟨hl1, hl2, hW⟩ := hareaR
    refine RdOK.within_wr hW ?_
    rw [h9lo]
    omega
  case hcsL =>
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    have hl := hargsL a ha
    obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp hl
    have hlt := (live_facts2 hok hav).2.2.2.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hl
  case hgive1 =>
    intro tc a' s' hg h14c h15c hkc hm'
    exact Runs.done (Or.inr (ConLecheX86.F2.Prove.F7.rmC.out_end_of (KView.withEnv W) hg (h14c.trans h14st)
      (h15c.trans h15st) Kept.intro
      (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by simp only [TailFr]; xent))))
  case hgive2 =>
    intro tc a' s' hg h14c h15c hkc hm'
    exact Runs.done (Or.inr (ConLecheX86.F2.Prove.F7.rmC.out_end_of (KView.withEnv W) hg (h14c.trans h14st)
      (h15c.trans h15st) Kept.intro
      (ConLecheX86.Prove.F7.UnfoldDef.any_drop hm' (by simp only [TailFr]; xent))))
  case hend1 =>
    intro st2 v2 σ2 x2 φ2 hpc2 hik2 hI hrax hlv hrep2 hgeo2 hext2 hφ2 hext2_pk hsp2 h122 h132 h142 h152 hdf2
      hkept2 hm2
    rw [hpc2]
    have hS2 : WrOK st2.data.regs.r14.toBitVec 4096 := by
      rw [h142, h141, h14s]; exact hacc.1.1
    refine runs_trans (free_runs hk hS2 hm2) ?_
    intro st3 h3
    obtain ⟨hpc3, hsp3, hdi3, hbx3, hbp3, h123, h133, h143, h153, hdf3, hkept3, hm3⟩ := h3
    have hsp3' : st3.data.regs.rsp.toBitVec = r0 := by
      rw [hsp3, h132, hsp2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      omega
    have hI' : Red.instRevRangeF2 st.data.regs.rdi.toBitVec.toNat args.toArray 0 st.data.regs.rsi.toBitVec.toNat 0 σ1 =
        .ok (v2, σ2) := by
      rw [← ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take (L := args)
        (show st.data.regs.rsi.toBitVec.toNat ≤ args.length from hik), ← hI]
      rw [List.map_take, hmapid]
    obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hlv
    have hv32 := (live_facts2 hrep2.1 hvv).2.2.2.2
    refine Runs.done (Or.inl (atTailE_atTail (KView.withEnv W) K ⟨hpc3, σ1, σ2, x2, φ2, v, ty, b,
      st.data.regs.rdi.toBitVec.toNat, args, st.data.regs.rsi.toBitVec.toNat, v2,
      ⟨hsp3'.trans hr0.symm, hdf3.trans hdf2, Kept.intro,
        h143.trans (h142.trans h14st), h153.trans (h152.trans h15st), ?_, hal,
        hargsC, haccC, hrep2,
        ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2, hext1.trans hext2, by omega,
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hlv, hhead, hargs, hne, hvlam,
        hpeel, hi1, hik, hexitP, v2, σ2, hI', Or.inl ⟨by rw [hik2, hlen'], rfl, rfl⟩⟩, ?_⟩))
    · rw [hdi3]
      exact hrax
    · have htk : (args.map (BitVec.ofNat 32)).take st.data.regs.rsi.toBitVec.toNat = args.map (BitVec.ofNat 32) := by
        rw [hik2]; exact List.take_of_length_le (by omega)
      have hdr : (args.map (BitVec.ofNat 32)).drop st.data.regs.rsi.toBitVec.toNat = [] := by
        rw [hik2]; exact List.drop_of_length_le (by omega)
      rw [htk, hdr, hsp1, h91] at hm3
      have hg := epi_give_back (lo := x.lo) (r0 := r0) (kk := kk) (args.map (BitVec.ofNat 32)) hcsl
        (by omega)
      refine SepProp.Satisfies.mono ?_ hm3
      rw [hsp3']
      simp only [TailMem, y, ConLecheX86.Prove.Store.pointsToWords32_nil]
      refine SepProp.entails_trans (Q := (memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * kk)) (args.map (BitVec.ofNat 32)) ∗
          memRegion (r0 - 80#64) 80 ∗
          memRegion x.lo ((r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - x.lo.toNat)) ∗
        (TailFr ra t r0 ∗ (KCells (KView.withEnv W) x.S x.B x2 ∗
          ConLecheX86.Prove.F7.KnotWords x.S x.lim φ2 x.e) ∗ R)) (by xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hg) ?_
      xent
  case hend2 =>
    intro st2 v2 σ2 a3 σ3 x2 φ2 hpc2 hik2 hI hM hrax hlv hrep2 hgeo2 hext2 hφ2 hext2_pk hsp2 h122 h132 h142 h152
      hdf2 hkept2 hm2
    rw [hpc2]
    have hS2 : WrOK st2.data.regs.r14.toBitVec 4096 := by
      rw [h142, h141, h14s]; exact hacc.1.1
    refine runs_trans (free_runs hk hS2 hm2) ?_
    intro st3 h3
    obtain ⟨hpc3, hsp3, hdi3, hbx3, hbp3, h123, h133, h143, h153, hdf3, hkept3, hm3⟩ := h3
    have hsp3' : st3.data.regs.rsp.toBitVec = r0 := by
      rw [hsp3, h132, hsp2]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add]
      omega
    have hikA : st.data.regs.rsi.toBitVec.toNat ≤ args.length := hik
    have hI' : Red.instRevRangeF2 st.data.regs.rdi.toBitVec.toNat args.toArray 0 st.data.regs.rsi.toBitVec.toNat 0 σ1 =
        .ok (v2, σ2) := by
      rw [← ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take (L := args) hikA, ← hI]
      rw [List.map_take, hmapid]
    have hM' : Red.mkAppRangeF2 v2 args.toArray st.data.regs.rsi.toBitVec.toNat args.length σ2 = .ok (a3, σ3) := by
      rw [hmapid, ← hlen'] at hM; exact hM
    obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hlv
    have hv32 := (live_facts2 hrep2.1 hvv).2.2.2.2
    refine Runs.done (Or.inl (atTailE_atTail (KView.withEnv W) K ⟨hpc3, σ1, σ3, x2, φ2, v, ty, b,
      st.data.regs.rdi.toBitVec.toNat, args, st.data.regs.rsi.toBitVec.toNat, a3,
      ⟨hsp3'.trans hr0.symm, hdf3.trans hdf2, Kept.intro,
        h143.trans (h142.trans h14st), h153.trans (h152.trans h15st), ?_, hal,
        hargsC, haccC, hrep2,
        ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2, hext1.trans hext2, by omega,
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), hlv, hhead, hargs, hne, hvlam,
        hpeel, hi1, hik, hexitP, v2, σ2, hI', Or.inr ⟨by rw [hlen']; exact hik2, hM'⟩⟩, ?_⟩))
    · rw [hdi3]
      exact hrax
    · rw [hsp1, h91] at hm3
      have hg := epi_give_back (lo := x.lo) (r0 := r0) (kk := kk) (args.map (BitVec.ofNat 32)) hcsl
        (by omega)
      refine SepProp.Satisfies.mono ?_ hm3
      rw [hsp3']
      simp only [TailMem, y]
      refine SepProp.entails_trans (Q := (memRegion (r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)) (bufSz kk - 4 * kk) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (r0 - 80#64 - BitVec.ofNat 64 (4 * kk)) (args.map (BitVec.ofNat 32)) ∗
          memRegion (r0 - 80#64) 80 ∗
          memRegion x.lo ((r0 - 80#64 - BitVec.ofNat 64 (bufSz kk)).toNat - x.lo.toNat)) ∗
        (TailFr ra t r0 ∗ (KCells (KView.withEnv W) x.S x.B x2 ∗
          ConLecheX86.Prove.F7.KnotWords x.S x.lim φ2 x.e) ∗ R)) (by xent) ?_
      refine SepProp.entails_trans (sepConj_mono_left hg) ?_
      xent

set_option maxHeartbeats 8000000 in
/-- **The λ path of `unfold_whnf_c`**: `LamPathRuns` of `UnfoldWhnfMeets2` at the knot view `KView.withEnv W`,
given the λ body's run (`LBodyRuns`, `lbody_runs`). From every state at `unfold_whnf_c__lam` that `LamPre` and
`TailMem` admit, every run reaches `unfold_whnf_c__tail_v` with `AtTail`, or ends in a give-up outcome of `uwcC2`.
`lam_runs` to `cl_exhausted` (a give-up) or to `unfold_whnf_c__lbody`, where `LBodyH` and `LBodyMem` hold. -/
theorem lamPath_runs {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.unfold_def k) {n nu : Nat}
    (hnu : 128 ≤ nu) (hLB : LBodyRuns (KView.withEnv W) K n nu) :
    LamPathRuns (KView.withEnv W) K n nu := by
  intro x R ra t σ1 x1 φ1 v kk ty b s hpre hmem
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hal, hargsC, haccC, hrep1, hgeo1, hext1, hφ1, hext1_pk⟩, hhead, hbx, hbp,
    h12, hkk1, hnk, hti, hlv, hvlam⟩ := hpre
  have hargsC' := hargsC
  have haccC' := haccC
  obtain ⟨hS, hB, ⟨hdi0, hdx0, hlive0⟩, hrep, hφn, hφt, hlim, hneed⟩ := hargsC'
  obtain ⟨hacc, -, harea⟩ := haccC'
  have hneed' : x.lo.toNat + nu ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
  have harea' : StackArea x.lo t.regs.rsp.toBitVec := harea
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea'.below (n := 40) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hsp]] at this
  have hacc1 : KAcc (KView.withEnv W) x.S x.B x1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc hgeo1
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  let y : KArgs (KView.withEnv W) HD := ⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, x.a⟩
  refine runs_trans (lam_runs (KView.withEnv W) hk y x1 σ1 φ1 emp (TailFr ra t s.regs.rsp.toBitVec ∗ R)
    x.a.i v kk (SepProp.Satisfies.mono (tailMem_kat (KView.withEnv W) x R ra t σ1 x1 φ1 _) hmem)
    h14s h15s hbx hbp h12 hkk1 hnk hti hrep1 hacc1 hareaS hlim (by omega) (by omega) hdf) ?_
  intro st hst
  rcases hst with ⟨hpc, he14, he15, hedf, hekept, hem⟩ | ⟨hpc, hφ2, args, hpreL, hmemL⟩
  ·
    refine Runs.done (Or.inr ?_)
    rw [hpc]
    exact rmC.out_end (KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted (he14.trans h14) (he15.trans h15)
      (hedf.trans hdf) Kept.intro
      (ConLecheX86.Prove.F7.UnfoldDef.any_drop hem (by xent))
  ·
    rw [hpc]
    obtain ⟨hargs, hlen, -, hbx1, hbp1, h121, h131, h141, h151, hsp1, h91, hlim1, hnw1, hdf1, -⟩ := hpreL
    have h15st : st.data.regs.r15 = t.regs.r15 := by
      have : st.data.regs.r15.toBitVec = t.regs.r15.toBitVec := h151.trans hB.symm
      first | exact Int64.toBitVec_inj.mp this | exact UInt64.toBitVec_inj.mp this
    rw [hsp] at hmemL
    refine hLB x R ra t σ1 x1 φ1 v kk ty b args st.data
      ⟨hdf1, Kept.intro, h141.trans h14, h15st, hal, hargsC, haccC, hrep1, hgeo1, hext1, hφ1, hext1_pk, hhead, hkk1,
        hnk, hti, hlv, hvlam, hφ2, hargs, hlen, hbx1, hbp1, h121, h131, by rw [hsp1, hsp], by rw [h91, hsp],
        by rw [hsp1]; exact hlim1, by rw [hsp1]; omega⟩ ?_
    refine SepProp.Satisfies.mono ?_ hmemL
    simp only [LBodyMem, LBodyMemG, lamP, y]
    xent

end LamPath

end ConLecheX86.F2.Prove.F7.UnfoldWhnf
