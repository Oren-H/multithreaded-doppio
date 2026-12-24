import ConLecheX86.F2.Prove.Head.Cuts
import ConLecheX86.F2.Prove.Head.KnotC
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.Head.RecMoves
import ConLecheX86.F2.Prove.Head.RegStated
import ConLecheX86.F2.Prove.F7.Infer.AppMem
import ConLecheX86.F2.Prove.Kept.CtValPut
import ConLecheX86.F2.Prove.F5.HasLooseBVarLemmas2
import ConLecheX86.F2.Prove.F7.IotaRecD
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Head.AskRun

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

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
  {wm : WMem (KView.withEnv W)}
  {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The number byte -/

omit [XHost] in
theorem num_lt8 : ∀ B : BitVec 8, (B &&& 24#8 == 0#8) = decide (B.toNat % 32 < 8) := by decide

omit [XHost] in
theorem num_le8 : ∀ B : BitVec 8, (8#32).ult (BitVec.setWidth 32 B &&& 31#32) = decide (8 < B.toNat % 32) := by decide

omit [XHost] in
theorem num_gt24 : ∀ B : BitVec 8, 8 < B.toNat % 32 →
    (16#32).ult ((BitVec.setWidth 32 B &&& 31#32) - 8#32) = decide (24 < B.toNat % 32) := by decide

/-! ## Exits that leave the reduction state as it is -/

/-- The header's words are the state's numbers at another label, when no counter has run out. -/
theorem HwOK.relabel {P : WmP} {l l' : Lab} {s : MS} {w : HW} (h : HwOK P b l s w) (h1 : l ≠ .round) (h2 : ¬ l.looseC) (h3 : l ≠ .lim) (h4 : l' ≠ .ldisp) :
    HwOK P b l' s w where
  d := h.d
  want := h.want
  sn := h.sn
  i := h.i
  mode := h.mode
  rk := h.rk
  sb := fun _ => h.sb h1
  nx := fun _ => h.nx h1
  c := fun _ => .inl ((h.c h1).resolve_right (fun x => h2 x.1))
  u := fun _ => .inl ((h.u h1).resolve_right (fun x => h3 x.1))
  l := fun e => absurd e h4

/-- What the registers hold in the region of the constant `c`. -/
structure RegsC (g : G W) (c : Handle) (t : MachineData) (b : BitVec 64) (q : MachineData) : Prop where
  rbp : q.regs.rbp.toBitVec = b
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : q.df = false
  r14 : q.regs.r14 = t.regs.r14
  r15 : q.regs.r15 = t.regs.r15
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t
  r13 : q.regs.r13.toBitVec = slotAt b g.s.a
  r12 : q.regs.r12.toBitVec = slotAt b g.s.e
  rdx : q.regs.rdx.toBitVec = BitVec.ofNat 64 c

/-- **The step has been taken and the reduction state is as it was.** -/
theorem did_same {l l' : Lab} {g : G W} {s' : MS} {w' : HW} {q : MachineData} (hl : l ≠ .round) (hl' : l ≠ .old)
    (hstep : wmStepF2 L (runP K C n y) l g.s g.σ = .ok ((l', s'), g.σ)) (hlive : LiveE g.σ.store s'.t)
    (h1 : q.regs.rbp.toBitVec = b) (h2 : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64) (h3 : q.df = false) (h4 : q.regs.r14 = t.regs.r14)
    (h5 : q.regs.r15 = t.regs.r15) (hh : HeadRegs b g.σ.store g.x.env (runP K C n y) l' s' q) (hw : HwOK (runP K C n y) b l' s' w')
    (hrep : KRep (KView.withEnv W) y.fe g.x g.σ) (hnote : NoteAt wm l' s' w' g.σ.store g.x.kept) :
    Did L K C wm n y t b l g l' { s := s', σ := g.σ, x := g.x, φ := g.φ, w := w' } q where
  step := hstep
  live := hlive
  paid := fun h => absurd h (by rintro (h | h) <;> contradiction)
  round := fun h => absurd h hl
  rbp := h1
  rsp := h2
  df := h3
  r14 := h4
  r15 := h5
  head := hh
  hw := hw
  rep := hrep
  geom := KGeom.refl _
  ext := Store.Ext.refl _
  fuel := Nat.le_refl _
  pads := KPadsKept.of_eq _ _ _
  note := hnote

/-- An exit into the big table is one of a table inside it. -/
theorem exit_lift {α : Type} {C' : Cuts α} {post : MachineState → Prop} {n₀ : Nat} {a : Int64} {q : MachineData} {A : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' post) a q A) : ExitS (fun a s' => Runs a s' (C'.Tgt post n₀)) a q A :=
  fun m hm => Runs.mono (h m hm) (fun _ hh => Or.inl hh)

/-! ## The step at a constant, in the model -/

section Steps

omit [XHost]

theorem cv_view {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v) : (Red.view h : RM NodeE) σ = .ok (v, σ) := by
  unfold Red.view Red.readS
  rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
  simp only [hv]
  rfl

theorem step_const {P : WmP} {s : MS} {σ : RState} {c us : Handle} (hv : σ.store.viewE? s.t = some (.const c us)) :
    wmStepF2 L P .disp s σ = rConstF2 P s c σ := by
  unfold wmStepF2
  show ((Red.view s.t : RM NodeE) >>= _) σ = _
  rw [runBind (cv_view hv)]

theorem const_low {P : WmP} {s : MS} {σ : RState} {c : Handle} (h8 : P.C.num c ≤ 8) : rConstF2 P s c σ = rCval P s c σ := by
  unfold rConstF2
  show (if P.C.num c ≤ 8 then rCval P s c else if P.C.num c > 24 then pure (Lab.clink, s) else rNatF2 P s (P.C.num c)) σ = _
  rw [ite_eq_left h8]

theorem cval_none {P : WmP} {s : MS} {σ : RState} {c : Handle} (h0 : σ.constVal.get? s.t = none) : rCval P s c σ = .ok ((.clink, s), σ) := by
  unfold rCval
  rw [runBind (show keptVal s.t σ = .ok (none, σ) from by unfold keptVal; rw [show probeConstVal s.t σ = .ok (σ.constVal.get? s.t, σ) from rfl, h0])]
  rfl

end Steps

/-! ## A name's link word -/

omit [XHost] in
/-- The link word of a name is 0 exactly when the table has no record of it. -/
theorem link_zero {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    {c : Handle} {v : NodeN} (hc : st.node? c = some (.n v)) : (img.us.getD (c + 4) 0#32 = 0#32) ↔ (V.base.findH st c).isNone = true := by
  obtain ⟨h1, h2⟩ := hr.word c v hc
  have e1 : ConLecheX86.F2.Prove.Env.nw img.us c = (img.us.getD (c + 4) 0#32).toNat := ConLecheX86.Prove.Store.fld_u64At_loU img.us (c + 4)
  have e2 : (img.us.getD (c + 4) 0#32 = 0#32) ↔ st.declOf c = 0 := by
    rw [h1, e1]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [e2]
  unfold EnvT.findH
  cases hd : st.declOf c with
  | zero => simp
  | succ k =>
    have h3 := h2 k hd
    have hk : k < V.base.consts.size := by rw [← hr.off_len]; exact (List.getElem?_eq_some_iff.mp h3).1
    simp [hk]

/-! ## The stored range, by `cmpw` -/

omit [XHost] in
theorem cvRng_toNat {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).toNat = st.lbr h := by
  have h1 := ConLecheX86.F2.Prove.F7.Infer.Body.App.rng_lbr hok hv
  rw [← h1, BitVec.toNat_setWidth (x := BitVec.setWidth 16 _)]
  have := (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)).isLt
  omega

omit [XHost] in
theorem cvRng_zero {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hz : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16) : st.lbr h = 0 := by rw [← cvRng_toNat hok hv, hz]; rfl

omit [XHost] in
theorem cvRng {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hz : st.lbr h = 0) : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) = 0#16 :=
  BitVec.eq_of_toNat_eq (by rw [cvRng_toNat hok hv, hz]; rfl)

/-! ## `wm_run__c_val` -/

/-- The region behind the number byte, as a table of one cut. -/
def cvT (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (c : Handle) : Cuts Unit where
  lab _ := "wm_run__c_val"
  pre _ := RegsC g c t b
  mem _ _ := SepProp.Satisfies (Mem y R ra t b g)
  meas _ _ := 1

set_option maxHeartbeats 4000000 in
theorem r_cval {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y))
    (hcal : Callees W K C lr wm n y) (hwA : AskFree hs wm)
    {post : MachineState → Prop} (hpost : EndsAt t R post) {n₀ : Nat} {c us : Handle} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀)
    (hv : g.σ.store.viewE? g.s.t = some (.const c us)) (h8 : (runP K C n y).C.num c ≤ 8) (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) :
    (cvT y R ra t b g c).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) () := by
  xenter hc
  have hr := hpre
  obtain rfl : b = s.regs.rbp.toBitVec := hr.rbp.symm
  obtain ⟨-, hF, h2, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hv
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hr15]; exact h.acc.1.2.1
  have hlen : g.s.t + 8 ≤ g.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  obtain ⟨-, -, -, hu32, hc32, ⟨nv, hcn⟩⟩ := ConLecheX86.F2.Prove.F7.IotaRecD.const_facts h.rep.1 hv
  have hcl := ConLecheX86.F2.Prove.Env.name_word_lt h.rep.1 hcn
  have hbx : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hr.rbx, BitVec.toNat_ofNat]; omega
  have hcx : s.regs.rdx.toBitVec.toNat = c := by rw [hr.rdx, BitVec.toNat_ofNat]; omega
  have hb8 : s.regs.rbx.toBitVec.toNat + 8 ≤ g.x.img.us.length := by rw [hbx]; exact hlen
  have hb5 : s.regs.rdx.toBitVec.toNat + 5 < g.x.img.us.length := by rw [hcx]; exact hcl
  have hb7 : s.regs.rbx.toBitVec.toNat + 7 < g.x.img.us.length := by omega
  have hb4 : s.regs.rdx.toBitVec.toNat + 4 < g.x.img.us.length := by omega
  obtain ⟨hkv, hkl⟩ := hcal.kept h.rep hv
  have hlnk := link_zero h.rep.2.2.1.1 hcn
  have hstep := (step_const (L := L) (P := runP K C n y) hv).trans (const_low h8)
  have hnt : NoteOK wm g.s.sb g.w.nt g.s.A g.σ.store g.x.kept := h.note
  have hnt0 := hnt.mono (Nat.zero_le _)
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  simp only [Mem, HwC, KCells, StoreCells2]
  rw [← hr15]
  xrun hc stops ["wm_run__c_link", "wm_run__hand", "wm_run__ask", "wm_run__asked"]
  ·
    have hz : g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32 = 0#32 := by assumption
    rw [hbx] at hz
    rw [hz] at hkv
    have hg : g.σ.constVal.get? g.s.t = none := hkv
    refine exit_lift (exit_lab hk hf h hm .clink rfl (fun m hmm => ⟨{ s := g.s, σ := g.σ, x := g.x, φ := g.φ, w := g.w }, ?_, ?_⟩))
    · exact did_same (by decide) (by decide) (hstep.trans (cval_none hg)) (by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl) hr.rbp hr.rsp hr.df hr.r14 hr.r15
        ⟨hr.rbx, hr.r13, hr.r12, c, us, hv, hr.rdx⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)) h.rep hnt
    · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g) m
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      exact hmm
  all_goals
    have hz : (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32 == 0#32) = false := by assumption
    obtain ⟨V, hV⟩ : ∃ V : Handle, V = (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32).toNat := ⟨_, rfl⟩
    have hV0 : V ≠ 0 := by
      intro h0
      rw [hV] at h0
      have : g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32 = 0#32 := BitVec.eq_of_toNat_eq h0
      rw [this] at hz; simp at hz
    have hg : g.σ.constVal.get? g.s.t = some V := by
      refine hkv.trans ?_
      rw [← hbx, ← hV]
      exact ite_eq_right hV0
    have hstep' := hstep.trans (cval_kept hg)
  ·
    have hl0 : g.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hcx] at hl0
    rw [ite_eq_left (show ((runP K C n y).fe.base.findH g.σ.store c).isNone = true from hlnk.mp hl0)] at hstep'
    refine exit_lift (exit_lab hk hf h hm .hand rfl (fun m hmm => ⟨{ s := g.s, σ := g.σ, x := g.x, φ := g.φ, w := g.w }, ?_, ?_⟩))
    · exact did_same (by decide) (by decide) hstep' (by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl) rfl hr.rsp hr.df hr.r14 hr.r15
        ⟨hr.rbx, hr.r13, hr.r12, trivial⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)) h.rep hnt0
    · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g) m
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      exact hmm
  · have hl1 : (g.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    have hls : ¬ ((runP K C n y).fe.base.findH g.σ.store c).isNone = true := by
      intro h0
      have := hlnk.mpr h0
      rw [← hcx] at this
      rw [this] at hl1; simp at hl1
    rw [ite_eq_right hls] at hstep'
    obtain ⟨vn, hvn⟩ := Option.isSome_iff_exists.mp (hkl V hg)
    obtain ⟨-, -, -, hVend, hV32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hvn
    have hax : BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32) = BitVec.ofNat 64 V := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hV]
    have hVn : (BitVec.ofNat 64 V).toNat = V := by
      rw [BitVec.toNat_ofNat, hV]; have := (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 7) 0#32).isLt; omega
    have hVl : (BitVec.ofNat 64 V).toNat < g.x.img.us.length := by
      rw [hVn]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hVend
    have hwu : g.w.u = BitVec.ofNat 64 g.s.u := (h.hw.u (by decide)).resolve_right (fun x => absurd x.1 (by decide))
    have hu := h.safe.u
    simp only [hax, hwu]
    xrun hc stops ["wm_run__hand", "wm_run__ask", "wm_run__asked"]
    ·
      have hr0 : (BitVec.setWidth 16 (g.x.img.us.getD (BitVec.ofNat 64 V).toNat 0#32 >>> 16) == 0#16) = false := by assumption
      have hlb : g.σ.store.lbr V ≠ 0 := by
        intro h0
        rw [hVn, cvRng h.rep.1 hvn h0] at hr0; simp at hr0
      rw [ite_eq_left hlb] at hstep'
      refine exit_lift (exit_lab hk hf h hm .hand rfl (fun m hmm => ⟨{ s := g.s, σ := g.σ, x := g.x, φ := g.φ, w := g.w }, ?_, ?_⟩))
      · exact did_same (by decide) (by decide) hstep' (by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl) rfl hr.rsp hr.df hr.r14 hr.r15
          ⟨hr.rbx, hr.r13, hr.r12, trivial⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)) h.rep hnt0
      · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g) m
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [← hr15, hwu]
        exact hmm
    all_goals
      have hr0 : BitVec.setWidth 16 (g.x.img.us.getD (BitVec.ofNat 64 V).toNat 0#32 >>> 16) = 0#16 := by assumption
      have hlb : g.σ.store.lbr V = 0 := by
        rw [hVn] at hr0; exact cvRng_zero h.rep.1 hvn hr0
      rw [ite_eq_right (by rw [hlb]; exact fun h => h rfl)] at hstep'
      have hRV : ∀ q : MachineData, q.regs.rax.toBitVec = BitVec.ofNat 64 V → q.regs.rbx = s.regs.rbx → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 →
          RegsV s.regs.rbp.toBitVec g.s V q := fun q e1 e2 e3 e4 => ⟨by rw [e2]; exact hr.rbx, by rw [e3]; exact hr.r13, by rw [e4]; exact hr.r12, e1⟩
      have hW : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
          Way wm y t s.regs.rbp.toBitVec g g q := fun q e1 e2 e3 e4 e5 =>
        ⟨by rw [e1], by rw [e2]; exact hr.rsp, e3, by rw [e4]; exact hr.r14, by rw [e5]; exact hr.r15, h.rep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _, hnt⟩
    ·
      have hc4 : g.s.c < 4089 := by
        have hz : g.w.c.ult 4089#64 = true := by assumption
        rw [(h.hw.c (by decide)).resolve_right (fun x => x.1)] at hz
        have h1 := h.safe.c
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hz; omega
      refine ExitS_mono (fun m hm' => ?_) (exit_lift (ask_first hc hk hf hcal hwA hpost h hm hv (hkl V hg) hc4 (fun hon => ⟨hv, h8, hg, hls, hlb, hon⟩) (fun hon => hstep'.trans (ite_eq_right (by rw [hon]; decide)))
        (hRV _ ?_ ?_ ?_ ?_) (hW _ ?_ ?_ ?_ ?_ ?_)))
      · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g) m
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [← hr15, hwu]
        exact hm'
      all_goals first | rfl | exact hr.df
    ·
      have hon : askOn (runP K C n y) g.s = false := by
        have hz : g.w.c.ult 4089#64 = false := by assumption
        rw [(h.hw.c (by decide)).resolve_right (fun x => x.1)] at hz
        have h1 := h.safe.c
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hz
        unfold askOn
        rw [show decide (g.s.c < 4089 ∧ 0 < g.s.sb - g.s.a ∧ g.s.sb - g.s.a ≤ 14 ∧ g.s.mode ≠ 1) = false from decide_eq_false (fun h => by have := h.1; omega), Bool.and_false]
      rw [hon, ite_eq_right (by decide), rKept_eq] at hstep'
      refine ExitS_mono (fun m hm' => ?_) (exit_lift (asked_runs hc hk hf h hm (hW _ ?_ ?_ ?_ ?_ ?_) h.hw h.safe.u hv (hkl V hg) hstep' (hRV _ ?_ ?_ ?_ ?_)))
      · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec g) m
        simp only [Mem, HwC, KCells, StoreCells2]
        rw [← hr15, hwu]
        exact hm'
      all_goals first | rfl | exact hr.df

end ConLecheX86.F2.Prove.Head
