import ConLecheX86.Hand.Prove.F1.PsLinesInlineSep
import ConLecheX86.Hand.Prove.F1.PsLinesPiSite
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.PaPi
import ConLecheX86.Prove.F10.TwinC

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesMkInline
open ConLecheX86.Hand.Prove.F1.PsLinesInlineSep (loopRegs_succ)
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (EndH)
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off stk_call)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem)
open ConLecheX86.Prove.Twin (IdKeep)

variable {V : Tables2} {W : RestView} [XHost]

/-- The one cut of each block. -/
inductive MkCut where
  | entry

/-- A run from `ps_lines__next` of line `j + 1` reaches `T`, with `IdKeep` from the image `q` of line `j`. -/
def NextQH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ (p' : PState) (q' : PImg V W) (s : MachineData), LoopRegs room dc x t (j + 1) p' q' s →
    IdKeep q.ids q'.ids → Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__next") s T

/-- `pa_lam`'s three numbers in `ps_lines__lam_mk`'s registers: the index in `r10`, the type in `rax`, the body
in `r8`. -/
def LamR (i vT vB : Nat) (s : MachineData) : Prop :=
  s.regs.r10.toBitVec.toNat = i ∧ s.regs.rax.toBitVec.toNat = vT ∧ s.regs.r8.toBitVec.toNat = vB

/-- `pa_pi`'s three numbers in `ps_lines__pi_mk`'s registers: the index in `rax`, the type in `r10`, the body in
`r8`. -/
def PiR (i vT vB : Nat) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = i ∧ s.regs.r10.toBitVec.toNat = vT ∧ s.regs.r8.toBitVec.toNat = vB

/-- What holds at the block's label: the registers of `s0` but `rbx` (the next line's address), and the
applier's three numbers (`A`). -/
def MkF (x : LsArgs V W) (j : Nat) (s0 : MachineData) (A : MachineData → Prop) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ s.regs.r14 = s0.regs.r14 ∧ s.regs.r15 = s0.regs.r15 ∧ s.regs.rbp = s0.regs.rbp ∧
    s.regs.r12 = s0.regs.r12 ∧ s.regs.r13 = s0.regs.r13 ∧ s.df = false ∧
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) ∧ A s

/-- The cut table of a block at label `l`. -/
def mkcuts (l : String) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (q : PImg V W) (s0 : MachineData) (A : MachineData → Prop) : Cuts MkCut where
  lab
    | .entry => l
  pre
    | .entry => fun s => MkF x j s0 A s
  mem
    | .entry => fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
/-- The region of `ps_lines__lam_mk`. -/
theorem r_lamMk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (hnext : NextQH room dc x R ra t j q T)
    (i : Nat) (bi : BinderInfoRec) (v1 v2 v3 : Nat) {s0 : MachineData} (hL0 : LoopRegs room dc x t j p q s0)
    (hj : j < x.ls.length) (hst : lineStep room p x.ls[j] = exprEntryF2 p i (.lam v2 bi v3 v1)) :
    (mkcuts "ps_lines__lam_mk" dc x R ra t j q s0 (LamR i v3 v1)).Region
      (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  obtain ⟨hsp, h14, h15, hbp, h12, h13, hdf, hbx, hi, hT, hB⟩ := hpre
  have hL0c := hL0
  obtain ⟨hsp0, hal0, h140, h150, -, -, -, -, -, hlm, hok, hacc, hgr, hkp, -, -, -, hstk, hdc, -⟩ := hL0
  have hspt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; exact hsp0
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact hal0
  have h14t : s.regs.r14 = t.regs.r14 := h14.trans h140
  have h15t : s.regs.r15 = t.regs.r15 := h15.trans h150
  have hio := hok.1
  have hlen := hio.ex.len
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsz := hio.ex.size
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14t, h15t]; exact hacc.1
  have hS := hsa.state
  have hNm := hacc.2.2.1.1
  have hLv := hacc.2.2.1.2.1
  have hEx := hacc.2.2.1.2.2
  simp only [LoopMem, PCells, IdCells]
  rw [← h14t, ← h15t]
  xrun hk stops ["ps_lines__next"]
  rotate_left 4
  rename_i hne hcp hfn har
  have hfn' : s.regs.rax.toBitVec.toNat < q.ids.ne := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hfn; omega
  have har' : s.regs.r8.toBitVec.toNat < q.ids.ne := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at har; omega
  xrun hk stops ["ps_lines__next"]
  have hf : v3 < p.exprs.size := by omega
  have ha : v1 < p.exprs.size := by omega
  xcallHe hmk with (⟨p.st, q.img, p.exprs[v3], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hacc => exact hsa
  case hstk => exact stk_call hspt hstk hdc
  case hargs =>
    have i1 : (s.regs.rax.toBitVec * 4#64).toNat / 4 = v3 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have i2 : (s.regs.r8.toBitVec * 4#64).toNat / 4 = v1 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨hio.st, hio.exDec _ (Array.getElem_mem hf), hio.exDec _ (Array.getElem_mem ha), ?_, ?_⟩
    · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.rax.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        p.exprs[v3]
      rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v3 0#32).isLt; omega)]
      exact hio.ex.cell v3 hf
    · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        p.exprs[v1]
      rw [i2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v1 0#32).isLt; omega)]
      exact hio.ex.cell v1 ha
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hE a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14t,
      hends.2.2.2.1.trans h15t, hends.2.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩ (by xdrop_s hm')))
  case hret =>
    intro s4 _
    refine ConLecheX86.Prove.F1.Apply.wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk2, hok', hgr'⟩ := hφ
    have hnc : q.ids.ne < q.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    simp only [afterCall] at hmk2
    have hie : i = p.exprs.size := by
      rw [← hi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hf))
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem ha))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLam2_spec hio.st.wf hef hea hmk2
    have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec').2.2
    have hv32 : (BitVec.setWidth 32 s4.regs.rax.toBitVec).toNat = s4.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    have hentry := ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_lam (n := v2) (bi := bi) hie (by omega) hf ha hmk2
    obtain ⟨p', hp'⟩ : ∃ p' : PState, p' = { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } :=
      ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q' : PImg V W, q' = ⟨img', q.vi, { q.ids with ex := ⟨q.ids.ex.base,
        q.ids.ex.cells.set q.ids.ne (BitVec.setWidth 32 s4.regs.rax.toBitVec)⟩, ne := q.ids.ne + 1 },
        q.wi⟩ := ⟨_, rfl⟩
    have hlm' : linesM room x.p (x.ls.take (j + 1)) = .ok p' := by
      subst hp'; exact ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj hlm (hst.trans hentry)
    have hok2 : ConLecheX86.F2.Prove.F1.PsView.POK V W p' q' := by
      subst hp' hq'
      exact ⟨ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hio hX hok' hdec' hnc hv32,
        hV.lam hmk2 hio.st hok' hgr' hok.2.1, W.keepE hok.2.2 hentry⟩
    have hacc2 : ConLecheX86.F2.Prove.F1.PsView.PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' := by
      subst hq'; exact ⟨StoreAcc2.of_grow hacc.1 hgr', hacc.2.1, hacc.2.2.1, hacc.2.2.2⟩
    have hgr2 : Grow2 x.q.img q'.img := by subst hq'; exact Grow2.trans' hgr hgr'
    have hkp2 : W.keep x.q.wi q'.wi := by subst hq'; exact hkp
    have hidk2 : IdKeep q.ids q'.ids := by subst hq'; exact ⟨rfl, rfl, rfl, rfl⟩
    xstep 4
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec)) ?_ ?_
    · intro m hm
      have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      subst hq'
      simp only [LoopMem, PCells, IdCells]; rw [← h14t, ← h15t]; xsep hm
    xrun hk stops ["ps_lines__next"]
    exact exit_end fun m hm => hnext p' q' _ (loopRegs_succ hL0c hsp h14 h15 (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl⟩ hbp hbx h12 h13 hj hlm' hok2 hacc2 hgr2 hkp2) hidk2 hm
    all_goals omega
  all_goals
    xend
    exact hE _ _ ⟨by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl),
      h14t, h15t, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (by have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm; xdrop_s h0)

/-- **From `ps_lines__lam_mk` every run reaches `T`**: `pa_lam`'s body in place on `(I, T, B)` in
`(r10, rax, r8)`, to the next line with the pushed image, or to a give-up. -/
theorem lamMk_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkLamC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (hnext : NextQH room dc x R ra t j q T)
    (i : Nat) (bi : BinderInfoRec) (v1 v2 v3 : Nat) {s0 : MachineData} (hL0 : LoopRegs room dc x t j p q s0)
    (hj : j < x.ls.length) (hst : lineStep room p x.ls[j] = exprEntryF2 p i (.lam v2 bi v3 v1))
    {s : MachineData} (hF : MkF x j s0 (LamR i v3 v1) s)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__lam_mk") s T := by
  have hreg : ∀ c, (mkcuts "ps_lines__lam_mk" dc x R ra t j q s0 (LamR i v3 v1)).Region
      (fun st => Runs st.pc st.data T) c
    | .entry => r_lamMk hk room dc hV hmk x R ra t j p q hE hnext i bi v1 v2 v3 hL0 hj hst
  exact runs_trans ((mkcuts "ps_lines__lam_mk" dc x R ra t j q s0 (LamR i v3 v1)).runs_label hreg
    .entry rfl hF hm) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- The region of `ps_lines__pi_mk`. -/
theorem r_piMk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (hnext : NextQH room dc x R ra t j q T)
    (i : Nat) (bi : BinderInfoRec) (v1 v2 v3 : Nat) {s0 : MachineData} (hL0 : LoopRegs room dc x t j p q s0)
    (hj : j < x.ls.length) (hst : lineStep room p x.ls[j] = exprEntryF2 p i (.forallE v2 bi v3 v1)) :
    (mkcuts "ps_lines__pi_mk" dc x R ra t j q s0 (PiR i v3 v1)).Region
      (fun st => Runs st.pc st.data T) .entry := by
  xenter hk
  obtain ⟨hsp, h14, h15, hbp, h12, h13, hdf, hbx, hi, hT, hB⟩ := hpre
  have hL0c := hL0
  obtain ⟨hsp0, hal0, h140, h150, -, -, -, -, -, hlm, hok, hacc, hgr, hkp, -, -, -, hstk, hdc, -⟩ := hL0
  have hspt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; exact hsp0
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact hal0
  have h14t : s.regs.r14 = t.regs.r14 := h14.trans h140
  have h15t : s.regs.r15 = t.regs.r15 := h15.trans h150
  have hio := hok.1
  have hlen := hio.ex.len
  have hle := hio.ex.le
  have hcap := hio.cap
  have hsz := hio.ex.size
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14t, h15t]; exact hacc.1
  have hS := hsa.state
  have hNm := hacc.2.2.1.1
  have hLv := hacc.2.2.1.2.1
  have hEx := hacc.2.2.1.2.2
  simp only [LoopMem, PCells, IdCells]
  rw [← h14t, ← h15t]
  xrun hk stops ["ps_lines__next"]
  rotate_left 4
  rename_i hne hcp hfn har
  have hfn' : s.regs.r10.toBitVec.toNat < q.ids.ne := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hfn; omega
  have har' : s.regs.r8.toBitVec.toNat < q.ids.ne := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at har; omega
  xrun hk stops ["ps_lines__next"]
  have hf : v3 < p.exprs.size := by omega
  have ha : v1 < p.exprs.size := by omega
  xcallHe hmk with (⟨p.st, q.img, p.exprs[v3], p.exprs[v1]⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args)
    (frame := F4)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hacc => exact hsa
  case hstk => exact stk_call hspt hstk hdc
  case hargs =>
    have i1 : (s.regs.r10.toBitVec * 4#64).toNat / 4 = v3 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have i2 : (s.regs.r8.toBitVec * 4#64).toNat / 4 = v1 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨hio.st, hio.exDec _ (Array.getElem_mem hf), hio.exDec _ (Array.getElem_mem ha), ?_, ?_⟩
    · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.r10.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        p.exprs[v3]
      rw [i1, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v3 0#32).isLt; omega)]
      exact hio.ex.cell v3 hf
    · show (BitVec.setWidth 64 (q.ids.ex.cells.getD ((s.regs.r8.toBitVec * 4#64).toNat / 4) 0#32)).toNat =
        p.exprs[v1]
      rw [i2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (q.ids.ex.cells.getD v1 0#32).isLt; omega)]
      exact hio.ex.cell v1 ha
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hE a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14t,
      hends.2.2.2.1.trans h15t, hends.2.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩ (by xdrop_s hm')))
  case hret =>
    intro s4 _
    refine ConLecheX86.Prove.F1.Apply.wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk2, hok', hgr'⟩ := hφ
    have hnc : q.ids.ne < q.ids.cap := by
      rw [hne] at hcp
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
      exact hcp
    simp only [afterCall] at hmk2
    have hie : i = p.exprs.size := by
      rw [← hi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hf))
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem ha))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkForallE2_spec hio.st.wf hef hea hmk2
    have hdec' : (st'.decodeE s4.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec').2.2
    have hv32 : (BitVec.setWidth 32 s4.regs.rax.toBitVec).toNat = s4.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
    have hentry := ConLecheX86.F2.Prove.F1.PaPi.exprEntry_forallE (n := v2) (bi := bi) hie (by omega) hf ha hmk2
    obtain ⟨p', hp'⟩ : ∃ p' : PState, p' = { p with st := st', exprs := p.exprs.push s4.regs.rax.toBitVec.toNat } :=
      ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q' : PImg V W, q' = ⟨img', q.vi, { q.ids with ex := ⟨q.ids.ex.base,
        q.ids.ex.cells.set q.ids.ne (BitVec.setWidth 32 s4.regs.rax.toBitVec)⟩, ne := q.ids.ne + 1 },
        q.wi⟩ := ⟨_, rfl⟩
    have hlm' : linesM room x.p (x.ls.take (j + 1)) = .ok p' := by
      subst hp'; exact ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj hlm (hst.trans hentry)
    have hok2 : ConLecheX86.F2.Prove.F1.PsView.POK V W p' q' := by
      subst hp' hq'
      exact ⟨ConLecheX86.F2.Prove.F1.Apply.ImgOK.pushE hio hX hok' hdec' hnc hv32,
        hV.pi hmk2 hio.st hok' hgr' hok.2.1, W.keepE hok.2.2 hentry⟩
    have hacc2 : ConLecheX86.F2.Prove.F1.PsView.PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' := by
      subst hq'; exact ⟨StoreAcc2.of_grow hacc.1 hgr', hacc.2.1, hacc.2.2.1, hacc.2.2.2⟩
    have hgr2 : Grow2 x.q.img q'.img := by subst hq'; exact Grow2.trans' hgr hgr'
    have hkp2 : W.keep x.q.wi q'.wi := by subst hq'; exact hkp
    have hidk2 : IdKeep q.ids q'.ids := by subst hq'; exact ⟨rfl, rfl, rfl, rfl⟩
    xstep 4
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x R ra t q' s.regs.rsp.toBitVec)) ?_ ?_
    · intro m hm
      have i4 : (BitVec.ofNat 64 q.ids.ne * 4#64).toNat / 4 = q.ids.ne := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have i1 : BitVec.ofNat 64 q.ids.ne + 1#64 = BitVec.ofNat 64 (q.ids.ne + 1) := by
        rw [BitVec.ofNat_add]
      rw [i4, i1] at hm
      subst hq'
      simp only [LoopMem, PCells, IdCells]; rw [← h14t, ← h15t]; xsep hm
    xrun hk stops ["ps_lines__next"]
    exact exit_end fun m hm => hnext p' q' _ (loopRegs_succ hL0c hsp h14 h15 (by first | rfl | exact hdf)
      ⟨rfl, rfl, rfl, rfl⟩ hbp hbx h12 h13 hj hlm' hok2 hacc2 hgr2 hkp2) hidk2 hm
    all_goals omega
  all_goals
    xend
    exact hE _ _ ⟨by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl),
      h14t, h15t, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (by have h0 := ConLecheX86.Prove.F1.Apply.any_frame hm; xdrop_s h0)

/-- **From `ps_lines__pi_mk` every run reaches `T`**: `pa_pi`'s body in place on `(I, T, B)` in
`(rax, r10, r8)`, to the next line with the pushed image, or to a give-up. -/
theorem piMk_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.mkPiC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (hnext : NextQH room dc x R ra t j q T)
    (i : Nat) (bi : BinderInfoRec) (v1 v2 v3 : Nat) {s0 : MachineData} (hL0 : LoopRegs room dc x t j p q s0)
    (hj : j < x.ls.length) (hst : lineStep room p x.ls[j] = exprEntryF2 p i (.forallE v2 bi v3 v1))
    {s : MachineData} (hF : MkF x j s0 (PiR i v3 v1) s)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__pi_mk") s T := by
  have hreg : ∀ c, (mkcuts "ps_lines__pi_mk" dc x R ra t j q s0 (PiR i v3 v1)).Region
      (fun st => Runs st.pc st.data T) c
    | .entry => r_piMk hk room dc hV hmk x R ra t j p q hE hnext i bi v1 v2 v3 hL0 hj hst
  exact runs_trans ((mkcuts "ps_lines__pi_mk" dc x R ra t j q s0 (PiR i v3 v1)).runs_label hreg
    .entry rfl hF hm) fun _ h => h

end ConLecheX86.Hand.Prove.F1.PsLinesMkInline
