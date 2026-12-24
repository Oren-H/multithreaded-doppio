import ConLecheX86.F2.Prove.Head.Lim
import ConLecheX86.F2.Prove.Head.CountsC
import ConLecheX86.F2.Prove.F5c.ILPTopCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The model -/

section Model

variable {P : WmP} {s : MS} {σ : RState} {x : Handle}

omit [XHost]

theorem hasLP_run {h : Handle} : hasLPM h σ = .ok (σ.store.hasLP h, σ) := rfl
theorem lbr_run {h : Handle} : lbrM h σ = .ok (σ.store.lbr h, σ) := rfl

theorem dx_copy (h : ¬ (σ.store.hasLP x = true ∧ σ.store.lbr x = 0)) :
    rDefnXF2 P s x σ = (do let v ← asks (M3c.constValHF2 P.fe s.t); rDefnV s v : RM Next) σ := by
  unfold rDefnXF2
  rw [runBind hasLP_run, runBind lbr_run, ite_eq_right h]

/-- The table says: copy. -/
theorem dx_asked (h : σ.store.hasLP x = true ∧ σ.store.lbr x = 0) (ha : P.C.askRaw s.t σ = .ok (false, σ)) :
    rDefnXF2 P s x σ = (do let v ← asks (M3c.constValHF2 P.fe s.t); rDefnV s v : RM Next) σ := by
  unfold rDefnXF2
  rw [runBind hasLP_run, runBind lbr_run, ite_eq_left h, runBind ha]
  rfl

/-- The table says: as the file has it. -/
theorem dx_raw (h : σ.store.hasLP x = true ∧ σ.store.lbr x = 0) {σ' : RState} (ha : P.C.askRaw s.t σ = .ok (true, σ')) :
    rDefnXF2 P s x σ = .ok ((.ldisp, { s with t := x, L := s.t }), σ') := by
  unfold rDefnXF2
  rw [runBind hasLP_run, runBind lbr_run, ite_eq_left h, runBind ha]
  rfl

end Model

omit [XHost] in
theorem cell_lt {i n : Nat} (h : i < n) : 8 * i + 4 ≤ 8 * n := by lia

omit [XHost] in
theorem cell_lt' {i n : Nat} (h : i < n) : 8 * i + 4 + 4 ≤ 8 * n := by lia

/-- A state with `rcx` written as the value it holds. -/
private theorem wpS_rcx {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A : DataMem → Prop} {a : BitVec 64}
    (ha : s.regs.rcx.toBitVec = a) (h : wpS rest Q E { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } A) : wpS rest Q E s A := by
  have e : { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } = s := by rw [← ha, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

theorem defn_val {x : KImg (KView.withEnv W)} {σ : RState} {cv : CValH} {v : Handle} {hint : ConLeche.ReducibilityHint} {o : Nat} {r9 : BitVec 64}
    (hacc : KAcc (KView.withEnv W) y.S y.B x) (hrep : KRep (KView.withEnv W) y.fe x σ)
    (hcr : ConLecheX86.Prove.Env.CRecOK x.env.ews x.env.et o (.defnInfo cv v hint)) (h9 : r9 = x.env.eb + BitVec.ofNat 64 (8 * o)) :
    ∃ ob : BitVec 64, r9 = x.env.eb + ob * 8#64 ∧ RdOK x.env.eb (8 * x.env.ews.length) ∧ (ob * 8#64 + 20#64).toNat / 8 < x.env.ews.length ∧
      (BitVec.setWidth 64 (BitVec.setWidth 32 (x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat = v ∧ ob.toNat + 6 ≤ x.env.ews.length ∧
      x.env.eb.toNat + 8 * x.env.ews.length ≤ 2 ^ 64 := by
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep σ.store y.fe x.img x.env) hrep.2.2.1.rep
  have hole := hcr.1
  have hetl := henv.et_le
  have hcap := henv.ews_cap
  have hob : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; lia
  refine ⟨BitVec.ofNat 64 o, ?_, RdOK.of_wr hacc.2.2.1.1, ?_, ?_, by rw [hob]; lia, henv.eb_geom.2⟩
  · rw [h9]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
  · rw [BitVec.toNat_add, BitVec.toNat_mul, hob, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  · rw [hob, ConLecheX86.Prove.F7.UnfoldDef.hi32_fld]; exact hcr.2.2.2.2.2.1

omit [XHost] in
/-- The low half written: read back. -/
theorem putW_low (w : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (putW w 0 .W32 v) = v := by
  rw [putW_lo32]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi]

/-- **The value is entered as the file has it**: the table's word is written, the constant stands beside the head. -/
theorem Mid.raw {l : Lab} {g g' : G W} {run : RM Next} {q q' : MachineData} (h : Mid L K C wm n y t b l g run g' q) {x : Handle} {m : Nat} {wl : BitVec 64}
    (hWm : ∀ (k : (KView.withEnv W).Kept) ws, wm.gen (hs.setCnt k ws) = wm.gen k ∧ wm.walk (hs.setCnt k ws) = wm.walk k)
    (hrun : run g'.σ = .ok ((.ldisp, { g'.s with t := x, L := g'.s.t }), cntPut g'.σ g'.s.t m)) (hlx : LiveE g'.σ.store x)
    (hwl : BitVec.setWidth 32 wl = BitVec.ofNat 32 g'.s.t)
    (hr : q'.regs.rbp = q.regs.rbp ∧ q'.regs.rsp = q.regs.rsp ∧ q'.df = false ∧ q'.regs.r14 = q.regs.r14 ∧
      q'.regs.r15 = q.regs.r15 ∧ q'.regs.rbx.toBitVec = BitVec.ofNat 64 x ∧ q'.regs.r13 = q.regs.r13 ∧ q'.regs.r12 = q.regs.r12) :
    Did L K C wm n y t b l g .ldisp ⟨{ g'.s with t := x, L := g'.s.t }, cntPut g'.σ g'.s.t m,
      hs.setWords g'.x ((hs.words g'.x).set (cntIx g'.s.t) (cntW g'.s.t m)), g'.φ, { g'.w with l := wl }⟩ q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  obtain ⟨hcw, hlen⟩ := hs.krep_words h.rep
  have hrep := hs.krep_setWords (ws := (hs.words g'.x).set (cntIx g'.s.t) (cntW g'.s.t m)) h.rep (List.length_set ..)
  have e : ({ g'.σ with hm := { g'.σ.hm with counts := (hs.words g'.x).set (cntIx g'.s.t) (cntW g'.s.t m) } } : RState) = cntPut g'.σ g'.s.t m := by
    rw [cntPut, hcw]
  rw [e] at hrep
  refine
    { step := h.step.trans hrun
      live := hlx
      paid := fun hl => hl.elim (fun e => absurd e h.nr.1) (fun e => absurd e h.nr.2)
      round := fun hl => absurd hl h.nr.1
      rbp := by rw [h1]; exact h.rbp
      rsp := by rw [h2]; exact h.rsp
      df := h3
      r14 := by rw [h4]; exact h.r14
      r15 := by rw [h5]; exact h.r15
      head := ⟨h6, by rw [h7]; exact h.r13, by rw [h8]; exact h.r12, trivial⟩
      hw := ⟨h.hw.d, h.hw.want, h.hw.sn, h.hw.i, h.hw.mode, h.hw.rk, fun _ => h.hw.sb (by simp), fun _ => h.hw.nx (by simp),
        fun _ => (h.hw.c (by simp)).elim .inl fun h => absurd h.1 (by simp [Lab.looseC]),
        fun _ => (h.hw.u (by simp)).elim .inl fun h => absurd h.1 (by simp), fun _ => hwl⟩
      note := ?_
      rep := hrep
      geom := KGeom.trans h.geom ⟨Geom.refl _, W.tGeom_refl _, rfl, rfl, hs.geomC_set (List.length_set ..)⟩
      ext := h.ext
      fuel := h.fuel
      pads := h.pads }
  show NoteOK wm g'.s.sb g'.w.nt g'.s.A g'.σ.store (hs.setCnt g'.x.kept _)
  exact h.note.step (fun _ _ _ => rfl) (hWm _ _).1 (hWm _ _).2 h.rep.1.wf2 h.rep.1.wf2 (Store.Ext.refl _)

set_option maxHeartbeats 4000000 in
theorem r_dx {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat}
    (hRaw : ∀ (fe : EnvV) (e : Bool) (k : KnotH) (c : Handle), (C fe e k).askRaw c = askRawM c)
    (hWm : ∀ (k : (KView.withEnv W).Kept) ws, wm.gen (hs.setCnt k ws) = wm.gen k ∧ wm.walk (hs.setCnt k ws) = wm.walk k)
    {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (g' : G W)
    (cv : CValH) (x : Handle) (hint : ConLeche.ReducibilityHint) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.x g' cv x hint) := by
  xenter hk
  obtain ⟨hmid, hlx, o, h9, h8, hcr⟩ := hpre
  have hbp := hmid.rbp
  subst hbp
  have hacc := KAcc.of_geom h.acc hmid.geom
  have h15 : s.regs.r15.toBitVec = y.B := by rw [hmid.r15]; exact h.run.h15
  have hWA : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hlx
  have hok := hmid.rep.1
  obtain ⟨-, -, -, hend, hx32⟩ := live_facts2 hok hvx
  have hu := Node.units_pos (.e vx)
  have hB : RdOK s.regs.r15.toBitVec (4 * g'.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  obtain ⟨ob, hob9, hrdE, hidx, hval, ho6, hgeo⟩ := defn_val hacc hmid.rep hcr h9
  have hxl : (BitVec.setWidth 64 (BitVec.setWidth 32 (g'.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat < g'.x.img.us.length := by rw [hval]; lia
  clear hend hu
  refine wpS_r9_r8 hob9 h8 ?_
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl] at hmem ⊢
  simp only [ConLecheX86.Prove.Env.EnvCells] at hmem ⊢
  rw [← h15] at hmem ⊢
  have hlp := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok (ConLecheX86.Link.decodeE_isSome_of_view hok.wf hvx)
  have hvN : (BitVec.setWidth 64 (BitVec.setWidth 32 (g'.x.env.ews.getD (ob.toNat + 2) 0#64 >>> 32))).toNat = x := hval
  xstep 6
  ·
    rename_i af hz
    rw [hvN] at hz
    have h0 : g'.σ.store.hasLP x = false := by
      have := hlp; rw [hz] at this; simpa using this.symm
    refine exit_cut (DCut.c g') rfl ?_
    intro m' hm'
    refine ⟨hmid.next (dx_copy (by simp [h0])) ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, ?_, by show 1 < 2; decide⟩
    show m' ⊨ Mem y R ra t _ g'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    exact hm'
  ·
    rename_i af hz hr
    rw [hvN] at hz hr
    have h0 : g'.σ.store.lbr x ≠ 0 := ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hvx hr
    refine exit_cut (DCut.c g') rfl ?_
    intro m' hm'
    refine ⟨hmid.next (dx_copy (by simp [h0])) ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, ?_, by show 1 < 2; decide⟩
    show m' ⊨ Mem y R ra t _ g'
    simp only [Mem, HwC, KCells, StoreCells2]
    rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← h15]
    exact hm'
  ·
    rename_i af hz hr
    rw [hvN] at hz hr
    have h0 : g'.σ.store.hasLP x = true ∧ g'.σ.store.lbr x = 0 := by
      refine ⟨?_, ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvx hr⟩
      have := hlp; rw [hz] at this; simpa using this.symm
    have h14 : s.regs.r14.toBitVec = y.S := by rw [hmid.r14]; exact h.run.h14
    obtain ⟨nn, us, hcst⟩ := hmid.cst
    have ht32 := (live_facts2 hok hcst).2.2.2.2
    have hbxN : s.regs.rbx.toBitVec.toNat = g'.s.t := by
      rw [hmid.rbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))
    obtain ⟨hcw, hlen⟩ := hs.krep_words hmid.rep
    have hi : cntIx g'.s.t < (hs.words g'.x).length := by rw [hlen]; exact Nat.mod_lt _ (by decide)
    have hacw := hs.accC hacc.2.2.2.2
    have hla : y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785280#64 = cntAt y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) := by rw [cntAt_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hha : y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785284#64 = cntAt y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 4#64 := by rw [cntAt_eq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hw1 : WrOK (y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785280#64) 4 := by rw [hla]; exact hacw.sub _ _ (cell_lt hi)
    have hw2 : WrOK (y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785284#64) 4 := by
      rw [hha, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]
      exact hacw.sub _ _ (cell_lt' hi)
    refine wpS_conseq (M' := SepProp.Satisfies ((((y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785280#64) ↦₃₂ ((hs.words g'.x).getD (cntIx g'.s.t) 0#64).extractLsb' 0 32) ∗
      ((y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) + 2785284#64) ↦₃₂ ((hs.words g'.x).getD (cntIx g'.s.t) 0#64).extractLsb' 32 32)) ∗
      (HwC s.regs.rbp.toBitVec g'.w ∗ (cntRest (cntAt y.S) (hs.words g'.x) (cntIx g'.s.t) ∗ hs.kRestC y.S y.B g'.x ∗ KnotWords y.S y.lim g'.φ y.e ∗
        memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ AreaC s.regs.rbp.toBitVec g'.s.A ∗ (WFrame ra t ∗ R))))) ?_ ?_
    · intro m' hm'
      have hm2 : m' ⊨ Mem y R ra t s.regs.rbp.toBitVec g' := by
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [show (KView.withEnv W).envCells y.S y.B g'.x.env = ConLecheX86.Prove.Env.EnvCells y.S g'.x.env from rfl]
        simp only [ConLecheX86.Prove.Env.EnvCells]
        rw [← h15]
        exact hm'
      refine Satisfies.mono ?_ hm2
      rw [mem_eq, hs.kcells_cnt, cnt_open (cntAt y.S) (hs.words g'.x) (cntIx g'.s.t) hi, hla, hha]
      xent
    simp only [HwC]
    xstep 4
    refine wpS_rcx (a := y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t)) ?_ ?_
    · show s.regs.r14.toBitVec + ((s.regs.rbx.toBitVec * 18446744072069020081#64) >>> 13 &&& 65528#64) = _
      rw [cnt_place, h14, hbxN]
    have hvx' := fun (_ : Unit) => And.intro hval hx32
    have hh' := fun (_ : Unit) => And.intro hla (And.intro hha (And.intro hi hlen))
    clear hacw hrdE hidx ho6 hgeo hxl hvN hlp hz hr hval hx32 hla hha hi hlen
    have hbx32' := fun (_ : Unit) => show (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = g'.s.t by
      rw [BitVec.toNat_setWidth, hbxN]; exact Nat.mod_eq_of_lt ht32
    have hbN' := fun (_ : Unit) => And.intro hbxN ht32
    clear hbxN ht32
    generalize hA : y.S + BitVec.ofNat 64 (8 * cntIx g'.s.t) = A at hw1 hw2 ⊢
    xrun hk
    ·
      rename_i hlo hhi
      obtain ⟨hval, hx32⟩ := hvx' ()
      obtain ⟨hla, hha, hi, hlen⟩ := hh' ()
      obtain ⟨hbxN, ht32⟩ := hbN' ()
      have hbx32 := hbx32' ()
      rw [← hcw] at hlo hhi
      have ha : askRawM g'.s.t g'.σ = .ok (false, g'.σ) := by
        refine askRaw_copy (by rw [hlo]; exact hbx32) fun h3 => ?_
        rw [BitVec.ult] at hhi; exact absurd h3 (of_decide_eq_false hhi)
      refine exit_cut (DCut.c g') rfl ?_
      intro m' hm'
      refine ⟨hmid.next (dx_asked h0 ((congrFun (hRaw _ _ _ _) _).trans ha)) ⟨rfl, rfl, hmid.df, rfl, rfl, rfl, rfl, rfl⟩, ?_, by show 1 < 2; decide⟩
      show m' ⊨ Mem y R ra t _ g'
      refine Satisfies.mono ?_ hm'
      rw [mem_eq, hs.kcells_cnt, cnt_open (cntAt y.S) (hs.words g'.x) (cntIx g'.s.t) hi, ← hha, ← hla, hA]
      simp only [HwC]
      xent
    ·
      rename_i hlo
      obtain ⟨hval, hx32⟩ := hvx' ()
      obtain ⟨hla, hha, hi, hlen⟩ := hh' ()
      obtain ⟨hbxN, ht32⟩ := hbN' ()
      have hbx32 := hbx32' ()
      rw [← hcw] at hlo
      have ha : askRawM g'.s.t g'.σ = .ok (true, cntPut g'.σ g'.s.t 1) :=
        askRaw_new fun e => beq_eq_false_iff_ne.mp hlo (BitVec.eq_of_toNat_eq (e.trans hbx32.symm))
      refine exit_in (exit_lab hK hF h hm .ldisp rfl ?_)
      intro m' hm'
      refine ⟨_, hmid.raw (hs := hs) (m := 1) (wl := putW g'.w.l 0 .W32 (BitVec.setWidth 32 s.regs.rbx.toBitVec)) hWm
        (dx_raw h0 ((congrFun (hRaw _ _ _ _) _).trans ha)) hlx ?_ ⟨rfl, rfl, hmid.df, rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
      · rw [putW_low]
        exact BitVec.eq_of_toNat_eq (hbx32.trans (Nat.mod_eq_of_lt ht32).symm)
      · show BitVec.setWidth 64 (BitVec.setWidth 32 _) = _
        exact BitVec.eq_of_toNat_eq (hval.trans (Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))).symm)
      · show m' ⊨ Mem y R ra t _ _
        refine Satisfies.mono ?_ hm'
        rw [mem_eq]
        show _ ⊢ KCells (KView.withEnv W) y.S y.B (hs.setWords g'.x _) ∗ KnotWords y.S y.lim g'.φ y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
          (HwC s.regs.rbp.toBitVec { g'.w with l := putW g'.w.l 0 .W32 (BitVec.setWidth 32 s.regs.rbx.toBitVec) } ∗ AreaC s.regs.rbp.toBitVec g'.s.A) ∗
          (WFrame ra t ∗ R)
        rw [hs.kcells_cnt, hs.kRestC_setWords, hs.words_setWords, cnt_close (cntAt y.S) (hs.words g'.x) (cntIx g'.s.t) hi, ← hha, ← hla, hA,
          cntW_lo (Nat.lt_of_lt_of_le ht32 (by decide)) (by decide), cntW_hi (Nat.lt_of_lt_of_le ht32 (by decide)) (by decide)]
        have hlo32 : BitVec.ofNat 32 g'.s.t = BitVec.setWidth 32 s.regs.rbx.toBitVec := BitVec.eq_of_toNat_eq ((Nat.mod_eq_of_lt ht32).trans hbx32.symm)
        rw [hlo32]
        simp only [HwC]
        xent
    ·
      rename_i hlo hhi
      obtain ⟨hval, hx32⟩ := hvx' ()
      obtain ⟨hla, hha, hi, hlen⟩ := hh' ()
      obtain ⟨hbxN, ht32⟩ := hbN' ()
      have hbx32 := hbx32' ()
      rw [← hcw] at hlo hhi
      have h3 : ((g'.σ.hm.counts.getD (cntIx g'.s.t) 0#64).extractLsb' 32 32).toNat < 3 := by
        rw [BitVec.ult] at hhi; exact of_decide_eq_true hhi
      have h3' := fun (_ : Unit) => show ((g'.σ.hm.counts.getD (cntIx g'.s.t) 0#64).extractLsb' 32 32).toNat + 1 < 4294967296 from Nat.lt_of_lt_of_le (Nat.succ_lt_succ h3) (by decide)
      have ha := askRaw_more (σ := g'.σ) (c := g'.s.t) (by rw [hlo]; exact hbx32) h3
      refine exit_in (exit_lab hK hF h hm .ldisp rfl ?_)
      intro m' hm'
      refine ⟨_, hmid.raw (hs := hs) (m := ((g'.σ.hm.counts.getD (cntIx g'.s.t) 0#64).extractLsb' 32 32).toNat + 1) (wl := putW g'.w.l 0 .W32 (BitVec.setWidth 32 s.regs.rbx.toBitVec)) hWm
        (dx_raw h0 ((congrFun (hRaw _ _ _ _) _).trans ha)) hlx ?_ ⟨rfl, rfl, hmid.df, rfl, rfl, ?_, rfl, rfl⟩, ?_⟩
      · rw [putW_low]
        exact BitVec.eq_of_toNat_eq (hbx32.trans (Nat.mod_eq_of_lt ht32).symm)
      · show BitVec.setWidth 64 (BitVec.setWidth 32 _) = _
        exact BitVec.eq_of_toNat_eq (hval.trans (Nat.mod_eq_of_lt (Nat.lt_trans hx32 (by decide))).symm)
      · show m' ⊨ Mem y R ra t _ _
        refine Satisfies.mono ?_ hm'
        rw [mem_eq]
        show _ ⊢ KCells (KView.withEnv W) y.S y.B (hs.setWords g'.x _) ∗ KnotWords y.S y.lim g'.φ y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
          (HwC s.regs.rbp.toBitVec { g'.w with l := putW g'.w.l 0 .W32 (BitVec.setWidth 32 s.regs.rbx.toBitVec) } ∗ AreaC s.regs.rbp.toBitVec g'.s.A) ∗
          (WFrame ra t ∗ R)
        rw [hs.kcells_cnt, hs.kRestC_setWords, hs.words_setWords, cnt_close (cntAt y.S) (hs.words g'.x) (cntIx g'.s.t) hi, ← hha, ← hla, hA,
          cntW_lo (Nat.lt_of_lt_of_le ht32 (by decide)) (h3' ()), cntW_hi (Nat.lt_of_lt_of_le ht32 (by decide)) (h3' ())]
        have hlo32 : BitVec.ofNat 32 g'.s.t = BitVec.setWidth 32 s.regs.rbx.toBitVec := BitVec.eq_of_toNat_eq ((Nat.mod_eq_of_lt ht32).trans hbx32.symm)
        rw [hlo32]
        rw [← hlo, ← hcw, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simp only [HwC]
        xent

end

end ConLecheX86.F2.Prove.Head
