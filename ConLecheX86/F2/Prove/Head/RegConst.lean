import ConLecheX86.F2.Prove.Head.RegConstVal
import ConLecheX86.F2.Prove.Head.NatArm
import ConLecheX86.F2.Prove.Head.Way
import ConLecheX86.F2.Prove.Head.Rounds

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
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
  {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {M : Except Stop ((Handle × Bool) × RState)}

/-! ## The model's step at a constant of the table of numbers -/

section Steps

omit [XHost]

theorem const_high {P : WmP} {s : MS} {σ : RState} {c : Handle} (h : 24 < P.C.num c) : rConstF2 P s c σ = .ok ((.clink, s), σ) := by
  unfold rConstF2
  show (if P.C.num c ≤ 8 then rCval P s c else if P.C.num c > 24 then pure (Lab.clink, s) else rNatF2 P s (P.C.num c)) σ = _
  rw [ite_eq_right (by omega), ite_eq_left h]; rfl

theorem const_nat {P : WmP} {s : MS} {σ : RState} {c : Handle} (h : 8 < P.C.num c) (h' : P.C.num c ≤ 24) :
    rConstF2 P s c σ = rNatF2 P s (P.C.num c) σ := by
  unfold rConstF2
  show (if P.C.num c ≤ 8 then rCval P s c else if P.C.num c > 24 then pure (Lab.clink, s) else rNatF2 P s (P.C.num c)) σ = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem nat_long {P : WmP} {s : MS} {σ : RState} {q : Nat} (h : 2 < s.sb - s.a) : rNatF2 P s q σ = .ok ((.clink, s), σ) := by
  unfold rNatF2
  rw [ite_eq_left h]; rfl

theorem nat_hand {P : WmP} {s : MS} {σ : RState} {q : Nat} (h : s.sb - s.a ≤ 2) (h' : s.sb - s.a < 2 ∨ 22 < q ∨ s.mode ≠ 0) :
    rNatF2 P s q σ = .ok ((.hand, s), σ) := by
  unfold rNatF2
  rw [ite_eq_right (by omega)]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · omega

theorem nat_run {P : WmP} {s : MS} {σ σ1 σ2 σ3 : RState} {q : Nat} {A1 A2 : Area} {x z : Handle} {r : Option Handle} (h : s.sb - s.a = 2) (hq : q ≤ 22) (hm : s.mode = 0)
    (h1 : P.C.force s.A s.a σ = .ok ((x, A1), σ1)) (h2 : P.C.force A1 (s.a + 1) σ1 = .ok ((z, A2), σ2))
    (h3 : natTwoHF2 P.k P.fe P.d s.t x z (gvS σ2) = .ok (r, σ3)) :
    rNatF2 P s q σ = (match r with
      | none => pure (Lab.clink, { s with A := s.twoArgs A2 x z })
      | some v => do if ← M3c.isLitH v then pure (Lab.ret false, { s with A := A2, t := v }) else pure (Lab.again, { s with A := A2, t := v }) : RM Next) (tkS σ3) := by
  unfold rNatF2
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [runBind h1]
  dsimp only
  rw [runBind h2]
  dsimp only
  rw [giveM_bind, runBind h3, takeM_bind]
  cases r <;> rfl

end Steps

/-! ## A literal by its tag -/

omit [XHost] in
theorem litH_run {σ : RState} {h : Nat} {e : NodeE} (hv : σ.store.viewE? h = some e) :
    M3c.isLitH h σ = .ok (match e with | .natLit _ | .strLit _ => true | _ => false, σ) := by
  unfold M3c.isLitH
  rw [runBind (show ConLecheX86.Model.viewE h σ = .ok (e, σ) from by unfold ConLecheX86.Model.viewE; rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]; simp only [hv]; rfl)]
  cases e <;> rfl

omit [XHost] in
theorem litH_tag {σ : RState} {us : List (BitVec 32)} (har : ArenaOK2 σ.store us) {h : Nat} {e : NodeE} (hv : σ.store.viewE? h = some e) {c : BitVec 32}
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = c) (hc : c = 9#32 ∨ c = 10#32) : M3c.isLitH h σ = .ok (true, σ) := by
  rw [litH_run hv]
  have h0 := ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val har hv
  change BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = _ at h0
  rw [h0] at ht
  subst ht
  cases e <;> simp [tagOf] at hc ⊢

omit [XHost] in
theorem notlitH_tag {σ : RState} {us : List (BitVec 32)} (har : ArenaOK2 σ.store us) {h : Nat} {e : NodeE} (hv : σ.store.viewE? h = some e)
    (h9 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 9#32) = false)
    (h10 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == 10#32) = false) : M3c.isLitH h σ = .ok (false, σ) := by
  rw [litH_run hv]
  have h0 := ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val har hv
  change BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = _ at h0
  rw [h0] at h9 h10
  cases e <;> simp [tagOf] at h9 h10 ⊢

/-! ## The words of the state -/

omit [XHost] in
/-- A frame's place is a small number. -/
private theorem mode_lt {fe : EnvV} {st : Store} {A : Area} {k m : Nat} (hA : A.Wf) (h : FrR fe st A k m) : m < 2 ^ 32 := by
  cases h with
  | none h => omega
  | frame _ h _ _ _ _ _ _ _ _ _ _ _ => have := h.hi; have := hA.hi; unfold Area.recHi at *; omega

omit [XHost] in
theorem num_ge {B : BitVec 8} {q : Nat} (h : B.toNat % 32 = q) :
    ((B &&& 24#8 = 0#8) → q < 8) ∧ ((B &&& 24#8 == 0#8) = false → 8 ≤ q) := by
  have := num_lt8 B
  constructor
  · intro h1; rw [h1] at this; have : decide (B.toNat % 32 < 8) = true := by rw [← this]; rfl
    simpa [h] using this
  · intro h1; rw [h1] at this; have : decide (B.toNat % 32 < 8) = false := this.symm
    have := of_decide_eq_false this
    omega

omit [XHost] in
theorem num_22 : ∀ B : BitVec 8, 8 < B.toNat % 32 → B.toNat % 32 ≤ 24 →
    (14#32).ult ((BitVec.setWidth 32 B &&& 31#32) - 8#32) = decide (22 < B.toNat % 32) := by decide

/-! ## The operation, its two arguments built -/

omit [XHost] in
theorem ne_zero_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  exact (dec_bounds hwf hX).1

/-- What the step is once `reduce_nat2` has answered. -/
def natOut (s : MS) (A2 : Area) (x1 x2 : Handle) : Option Handle → RM Next
  | none => pure (Lab.clink, { s with A := s.twoArgs A2 x1 x2 })
  | some v => do if ← M3c.isLitH v then pure (Lab.ret false, { s with A := A2, t := v }) else pure (Lab.again, { s with A := A2, t := v })

set_option maxHeartbeats 8000000 in
/-- From the return of the second `wm_force` to the step's end. -/
theorem r_nat2 {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y)
    {post : MachineState → Prop} (hpost : EndsAt t R post) {c us : Handle} {g g2 : G W} {q₀ s : MachineData} {n₀ : Nat}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hm0 : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1)
    (hv : g.σ.store.viewE? g.s.t = some (.const c us)) (w : Way wm y t b g g2 s) (e2 : g2.s = { g.s with A := g2.s.A }) (hwA : g2.s.A.Wf)
    (hw2 : HwOK (runP K C n y) b .disp g2.s g2.w) (hm0' : g.s.mode = 0) (htwo : g.s.sb = g.s.a + 2) (ha : g.s.a + 1 < 1024) {x1 x2 : Handle}
    (hx1 : g2.s.A.h g.s.a = x1) (hx2 : g2.s.A.h (g.s.a + 1) = x2) (hl1 : LiveE g2.σ.store x1) (hl2 : LiveE g2.σ.store x2)
    (hrun : ∀ r σ3, natTwoHF2 (K y.fe n y.e) y.fe y.a.d g.s.t x1 x2 (gvS g2.σ) = .ok (r, σ3) → wmStepF2 L (runP K C n y) .disp g.s g.σ = natOut g.s g2.s.A x1 x2 r (tkS σ3))
    (hop : (M3c.natBinOpOfH? y.fe c).isSome = true) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t) (h13 : s.regs.r13.toBitVec = slotAt b g.s.a) (h12 : s.regs.r12.toBitVec = slotAt b g.s.e)
    {Q : MachineData → Prop} :
    wpS (⸨prog|
        movl %ebx, %edi
        movl (%r13), %esi
        movl 4(%r13), %edx
        movl %esi, 80(%rbp)
        movl %edx, 84(%rbp)
        leaq 136(%rbp), %rax
        movq %rax, 680(%r14)
        movq (%rbp), %rcx
        movq $0, 56(%rbp)
        call reduce_nat2
        leaq 24880(%rbp), %rcx
        movq %rcx, 680(%r14)
        testq %rax, %rax
        jz wm_run__nat_no
        movl %eax, %ebx
        movzbl (%r15, %rbx, 4), %ecx
        cmpl $9, %ecx
        jz wm_run__answer
        cmpl $10, %ecx
        jz wm_run__answer
        jmp wm_run__again⸩) Q (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) s
      (SepProp.Satisfies (Mem y R ra t b g2)) := by
  have hbase := w.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have h14 : s.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ h.acc.1.1
  obtain ⟨htop, hlim⟩ := w.stk h
  obtain ⟨hsp, hwo, hdl⟩ := hp_at hwA (show g.s.a < 1024 by omega) h13 hacb
  have hro := RdOK.of_wr hwo
  have g0 : 0 < (g2.s.A.hp.drop g.s.a).length := by omega
  have g1 : 1 < (g2.s.A.hp.drop g.s.a).length := by omega
  have hv2 := viewE_grow w.ext hv
  obtain ⟨-, hF, h2, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w.rep.1 hv2
  have ed : ∀ i, (g2.s.A.hp.drop g.s.a).getD i 0#32 = g2.s.A.hp.getD (g.s.a + i) 0#32 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [Mem, HwC, AreaC]
  rw [hsp, hs.kcells_eq, XStk.cells, ← h14]
  xstep 9
  obtain ⟨Part80, h80x⟩ : ∃ Part80, Part80 = putW (putW g2.w.w80 0 .W32 ((g2.s.A.hp.drop g.s.a).getD 0 0#32)) 4 .W32 ((g2.s.A.hp.drop g.s.a).getD 1 0#32) := ⟨_, rfl⟩
  have hMT : ((hs.kRest y.S y.B g2.x ∗ ((y.S + 680#64) ↦₆₄ (s.regs.rbp.toBitVec + 136#64)) ∗ ((y.S + 688#64) ↦₆₄ (hs.stk g2.x).lim) ∗
      memRegion (hs.stk g2.x).top ((hs.stk g2.x).lim.toNat - (hs.stk g2.x).top.toNat)) ∗ KnotWords y.S y.lim g2.φ y.e ∗
      memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC s.regs.rbp.toBitVec { g2.w with nt := 0#64, w80 := Part80 } ∗ AreaC s.regs.rbp.toBitVec g2.s.A) ∗ (WFrame ra t ∗ R)) ⊢
      MemT hs (s.regs.rbp.toBitVec + 136#64) y R ra t s.regs.rbp.toBitVec { g2 with w := { g2.w with nt := 0#64, w80 := Part80 } } :=
    sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (area_bytes hwA.hp hwA.rc)))))
  rw [← h80x]
  refine wpS_knotR (hs := hs) (ra := ra) (R := R) (b := s.regs.rbp.toBitVec) (g' := { g2 with w := { g2.w with nt := 0#64, w80 := Part80 } })
    (sig := { regs := Loop.NatTwo.regs, res := ConLecheX86.Prove.F7.resOH })
    (m := fun x fe e => natTwoHF2 (K fe n e) fe x.d x.c x.a x.b)
    (pf := fun a : KArgs (KView.withEnv W) Loop.NatTwo => ∃ nm us, a.σ.store.viewE? a.a.c = some (.const nm us) ∧ (M3c.natBinOpOfH? a.fe nm).isSome) hcal.nat2
    ⟨g.s.t, x1, x2, y.a.d⟩ rfl trivial (by decide) (l := .disp) (by decide) h ⟨w.rbp, w.rsp, w.df, w.r14, w.r15, w.rep, w.geom, w.ext, w.fuel, w.pads, NoteOK.zero⟩
    (by xtgt) ?_ ?_ ⟨c, us, by show (gvS g2.σ).store.viewE? g.s.t = _; rw [gvS_store]; exact hv2, hop⟩ rfl hpost (fun _ _ h => Runs.done (Or.inl h)) ?_
  · refine entails_trans ?_ hMT
    simp only [HwC, AreaC]
    rw [hsp, ← h14]
    xent
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = g.s.t
      rw [hbx]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · show (BitVec.setWidth 64 ((g2.s.A.hp.drop g.s.a).getD 0 0#32)).toNat = x1
      rw [ed, ← hx1, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    · show (BitVec.setWidth 64 ((g2.s.A.hp.drop g.s.a).getD 1 0#32)).toNat = x2
      rw [ed, ← hx2, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
    · show g2.w.d.toNat = y.a.d
      rw [hw2.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
    · show ((gvS g2.σ).store.viewE? g.s.t).isSome
      rw [gvS_store, hv2]; rfl
    · show ((gvS g2.σ).store.viewE? x1).isSome
      rw [gvS_store]; exact hl1
    · show ((gvS g2.σ).store.viewE? x2).isSome
      rw [gvS_store]; exact hl2
  intro s3 r σ3 im3 φ3 h3 hres hext hφ w3
  have hst := hrun r σ3 h3
  refine wpS_conseq (fun _ hm => SepProp.Satisfies.mono (memT_area hs) hm) (wpS_exTop fun A3 => wpS_front fun hA3 => ?_)
  obtain ⟨l1, l2, l3⟩ := hA3
  have hA3w : A3.Wf := ⟨l1, l2, by rw [l3]; exact Nat.le_refl _, by rw [l3]; decide, by rw [l3]; rfl⟩
  have htop3 : (hs.stk im3).top = s.regs.rbp.toBitVec + 24880#64 := (w3.stk h).1
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * im3.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc w3.geom).1.2.1
  have hv3 : (tkS σ3).store.viewE? g.s.t = some (.const c us) := by rw [tkS_store]; exact viewE_grow hext hv2
  obtain ⟨-, -, -, hend3, -⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w3.rep.1 hv3
  have hlen3 : g.s.t + 8 ≤ im3.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend3
  obtain ⟨hcw, -, -, -, hc32, -⟩ := ConLecheX86.F2.Prove.F7.IotaRecD.const_facts w3.rep.1 hv3
  have hcw' : im3.img.us.getD (g.s.t + 2) 0#32 = BitVec.ofNat 32 c := hcw
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  have hb2 : s.regs.rbx.toBitVec.toNat + 2 < im3.img.us.length := by rw [hbn]; exact Nat.lt_of_lt_of_le (by omega) hlen3
  have hlt : LiveE (tkS σ3).store g.s.t := by unfold ConLecheX86.Prove.F7.LiveE; rw [hv3]; rfl
  have hw3 : ∀ (l' : Lab) (A' : Area) (t' : Handle) (nx' : BitVec 64), l' ≠ .ldisp → nx' = BitVec.ofNat 64 A'.nx →
      HwOK (runP K C n y) s.regs.rbp.toBitVec l' { g.s with A := A', t := t' } { g2.w with nt := 0#64, w80 := Part80, nx := nx' } := by
    intro l' A' t' nx' hl' hnx'
    have h0 := hw2
    rw [e2] at h0
    exact { d := h0.d, want := h0.want, sn := h0.sn, i := h0.i, mode := h0.mode, rk := h0.rk, sb := fun _ => h0.sb (by decide), nx := fun _ => hnx',
            c := fun _ => .inl ((h0.c (by decide)).resolve_right (fun x => x.1)), u := fun _ => .inl ((h0.u (by decide)).resolve_right (fun x => absurd x.1 (by decide))),
            l := fun e => absurd e hl' }
  have hnx2 : g2.w.nx = BitVec.ofNat 64 g2.s.A.nx := hw2.nx (by decide)
  have hdid : ∀ (l' : Lab) (A' : Area) (t' : Handle) (nx' : BitVec 64) (q : MachineData), q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false →
      q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → l' ≠ .ldisp → nx' = BitVec.ofNat 64 A'.nx →
      natOut g.s g2.s.A x1 x2 r (tkS σ3) = .ok ((l', { g.s with A := A', t := t' }), tkS σ3) → LiveE (tkS σ3).store t' →
      HeadRegs s.regs.rbp.toBitVec (tkS σ3).store im3.env (runP K C n y) l' { g.s with A := A', t := t' } q →
      Did L K C wm n y t s.regs.rbp.toBitVec .disp g l'
        { s := { g.s with A := A', t := t' }, σ := tkS σ3, x := im3, φ := φ3, w := { g2.w with nt := 0#64, w80 := Part80, nx := nx' } } q :=
    fun l' A' t' nx' q e1 e2 e3 e4 e5 hl' hnx' ho hlv hh =>
      Way.did (g' := { s := { g.s with A := A', t := t' }, σ := tkS σ3, x := im3, φ := φ3, w := { g2.w with nt := 0#64, w80 := Part80, nx := nx' } })
        ⟨by rw [e1], by rw [e2]; exact w.rsp, e3, by rw [e4]; exact w.r14, by rw [e5]; exact w.r15, w3.rep, w3.geom, w3.ext, w3.fuel, w3.pads, NoteOK.zero⟩
        (by decide) (by decide) (hst.trans ho) hlv hh (hw3 l' A' t' nx' hl' hnx')
  obtain ⟨-, -, -, -, h132⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts w.rep.1 hl1
  obtain ⟨-, -, -, -, h232⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts w.rep.1 hl2
  have hWv : Part80 = BitVec.ofNat 32 x2 ++ BitVec.ofNat 32 x1 := by
    rw [h80x, ed, ed, Nat.add_zero, ← ofNat_h, ← ofNat_h, hx1, hx2]
    rw [putW_hi32, putW_lo32]
    have hlo : ∀ u v : BitVec 32, BitVec.extractLsb' 0 32 (u ++ v) = v := fun u v => by
      apply BitVec.eq_of_toNat_eq
      have := v.isLt
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq, Nat.shiftRight_zero]
      omega
    exact congrArg (BitVec.ofNat 32 x2 ++ ·) (hlo _ _)
  have hsl : IsSlot s.regs.r13.toBitVec s.regs.rbp.toBitVec g.s.a := ⟨h13⟩
  have hwo8 : WrOK s.regs.r13.toBitVec 8 := fun j hj => hwo j (by omega)
  have hdead : ∀ (g4 : G W) (m : DataMem), g4.x = im3 → SepProp.Satisfies (MemTA hs (s.regs.rbp.toBitVec + 24880#64) A3 y R ra t s.regs.rbp.toBitVec g4) m →
      SepProp.Satisfies (MemD hs y R ra t s.regs.rbp.toBitVec g4) m := fun g4 m _ hm => SepProp.Satisfies.mono (entails_trans (memTA_memT hs l1 l2) (memT_memD hs)) hm
  simp only [MemTA, HwC, KView.Stk.kRest, StoreCells2]
  rw [← h14, ← hr15]
  xstep 4
  ·
    rename_i hz
    obtain rfl : r = none := by
      cases r with
      | none => rfl
      | some v =>
        have h1 : s3.regs.rax.toBitVec.toNat = v := hres.1
        have h2 := ne_zero_of_live (by have := w3.rep.1.wf; rw [tkS_store] at this; exact this) hres.2
        change s3.regs.rax.toBitVec = 0#64 at hz
        rw [hz] at h1
        exact absurd h1.symm h2
    xrun hc stops ["wm_run__c_link"]
    rw [show (BitVec.ofNat 32 x1).toNat = x1 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h132,
      show (BitVec.ofNat 32 x2).toNat = x2 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h232]
    obtain ⟨t1, t2, t3, t4⟩ := g.s.twoArgs_facts hwA (show g.s.a + 1 < Area.nSlots from ha) h132 h232
    have hx10 : x1 ≠ 0 := ne_zero_of_live w.rep.1.wf hl1
    have hx20 : x2 ≠ 0 := ne_zero_of_live w.rep.1.wf hl2
    have hA4 : ((A3.setH g.s.a x1).setH (g.s.a + 1) x2).h g.s.a = x1 ∧ ((A3.setH g.s.a x1).setH (g.s.a + 1) x2).h (g.s.a + 1) = x2 := by
      constructor
      · rw [Area.h_setH (hA3w.setH _ _) (show g.s.a + 1 < Area.nSlots from ha) h232, ite_eq_right (by omega), Area.h_setH hA3w (by show g.s.a < 1024; omega) h132, ite_eq_left rfl]
      · rw [Area.h_setH (hA3w.setH _ _) (show g.s.a + 1 < Area.nSlots from ha) h232, ite_eq_left rfl]
    refine exit_lost hk hf h hm0 (c := c) (us := us) fun m hm => ⟨_, (A3.setH g.s.a x1).setH (g.s.a + 1) x2, hdid .clink (g.s.twoArgs g2.s.A x1 x2) g.s.t 8320#64 _ rfl rfl rfl rfl rfl
      (by decide) (by rw [t2]; rfl) rfl hlt ⟨hbx, h13, h12, c, us, hv3, ?_⟩, t2, (hA3w.setH _ _).setH _ _, l3, fun i i1 i2 => ?_, hm0', rfl, hv3, ?_⟩
    · show BitVec.setWidth 64 (im3.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = _
      rw [hbn, hcw']; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · have i1' : g.s.a ≤ i := i1
      have i2' : i < g.s.sb := i2
      show ((A3.setH g.s.a x1).setH (g.s.a + 1) x2).h i = (g.s.twoArgs g2.s.A x1 x2).h i ∧ (g.s.twoArgs g2.s.A x1 x2).h i ≠ 0
      rcases (show i = g.s.a ∨ i = g.s.a + 1 by omega) with rfl | rfl
      · rw [hA4.1, t3]; exact ⟨rfl, hx10⟩
      · rw [hA4.2, t4]; exact ⟨rfl, hx20⟩
    · show SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec _) m
      rw [← memTA_mem hs (g := { s := { g.s with A := g.s.twoArgs g2.s.A x1 x2, t := g.s.t }, σ := tkS σ3, x := im3, φ := φ3, w := { g2.w with nt := 0#64, w80 := Part80, nx := 8320#64 } })]
      simp only [MemTA, HwC, KView.Stk.kRest, StoreCells2]
      rw [← h14, ← hr15, htop3]
      rw [htop3] at hm
      xsep hm
  ·
    rename_i hz
    obtain ⟨v, rfl⟩ : ∃ v, r = some v := by
      cases r with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have h1 : s3.regs.rax.toBitVec.toNat = 0 := hres
        change (s3.regs.rax.toBitVec == 0#64) = false at hz
        rw [show s3.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h1] at hz
        exact absurd hz (by decide)
    obtain ⟨hax, hlv⟩ : s3.regs.rax.toBitVec.toNat = v ∧ LiveE σ3.store v := hres
    have hlv : LiveE (tkS σ3).store v := by rw [tkS_store]; exact hlv
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hlv
    obtain ⟨-, -, -, hvend, hv32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w3.rep.1 hnd
    have hvn : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax]; omega
    have hvl : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat < im3.img.us.length := by
      rw [hvn]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hvend
    have hvw : BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec) = BitVec.ofNat 64 v := by
      apply BitVec.eq_of_toNat_eq; rw [hvn, BitVec.toNat_ofNat]; omega
    xrun hc
    ·
      rename_i h9 h10
      rw [hvn] at h9 h10
      refine exit_labD hk hf h hm0 .again rfl fun m hm => ⟨_, hdid .again g2.s.A v g2.w.nx _ rfl rfl rfl rfl rfl (by decide) hnx2
        (by unfold natOut; dsimp only; rw [runBind (notlitH_tag w3.rep.1.arena hnd h9 h10)]; rfl) hlv ?_, hdead _ m rfl ?_⟩
      · exact hvw
      · simp only [MemTA, HwC, KView.Stk.kRest, StoreCells2]
        rw [← h14, ← hr15]
        xsep hm
    ·
      rename_i h9 af
      rw [hvn] at h9
      refine exit_labD hk hf h hm0 (.ret false) rfl fun m hm => ⟨_, hdid (.ret false) g2.s.A v g2.w.nx _ rfl rfl rfl rfl rfl (by decide) hnx2
        (by unfold natOut; dsimp only; rw [runBind (litH_tag w3.rep.1.arena hnd h9 (.inl rfl))]; rfl) hlv ⟨?_, rfl⟩, hdead _ m rfl ?_⟩
      · exact hvw
      · simp only [MemTA, HwC, KView.Stk.kRest, StoreCells2]
        rw [← h14, ← hr15]
        xsep hm
    ·
      rename_i h9 h10 af
      rw [hvn] at h9 h10
      refine exit_labD hk hf h hm0 (.ret false) rfl fun m hm => ⟨_, hdid (.ret false) g2.s.A v g2.w.nx _ rfl rfl rfl rfl rfl (by decide) hnx2
        (by unfold natOut; dsimp only; rw [runBind (litH_tag w3.rep.1.arena hnd h10 (.inr rfl))]; rfl) hlv ⟨?_, rfl⟩, hdead _ m rfl ?_⟩
      · exact hvw
      · simp only [MemTA, HwC, KView.Stk.kRest, StoreCells2]
        rw [← h14, ← hr15]
        xsep hm

set_option maxHeartbeats 4000000 in
/-- **R4**. -/
theorem r_const {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y)
    (hwA : AskFree hs wm) (post : MachineState → Prop) (hpost : EndsAt t R post) (c us : Handle) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.arm false (.const c us) g) := by
  xenter hc
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨-, hF, h2, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hv
  have hrbx := h.head.1
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hr15]; exact h.acc.1.2.1
  have hlen : g.s.t + 8 ≤ g.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  obtain ⟨hw1, hH4, -, hu32, hc32, hcN⟩ := ConLecheX86.F2.Prove.F7.IotaRecD.const_facts h.rep.1 hv
  obtain ⟨nv, hcn⟩ := hcN
  have hbx : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hrbx, BitVec.toNat_ofNat]; omega
  have hcl : c + 6 ≤ g.x.img.us.length := ConLecheX86.F2.Prove.Env.name_word_lt h.rep.1 hcn
  have hw1' : g.x.img.us.getD (g.s.t + 2) 0#32 = BitVec.ofNat 32 c := hw1
  have hdx : BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 c := by
    rw [hbx, hw1']; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hcN : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have hcl' : (BitVec.ofNat 64 c).toNat + 5 < g.x.img.us.length := by rw [hcN]; exact hcl
  obtain ⟨B, hB⟩ : ∃ B, B = BitVec.setWidth 8 (g.x.img.us.getD ((BitVec.ofNat 64 c).toNat + 5) 0#32) := ⟨_, rfl⟩
  have hBn : numCls (B.toNat % 32) = (runP K C n y).C.num c := by
    rw [← hcal.num h.rep hcn, hB, hcN, BitVec.toNat_setWidth]; congr 1; omega
  have hge := num_ge (B := B) rfl
  have hs8 := num_le8 B
  have hs24 := num_gt24 B
  have hs22 := num_22 B
  have hn8 := numCls_le8 (B.toNat % 32)
  have hn24 := numCls_gt24 (B.toNat % 32)
  have hnm : 8 ≤ B.toNat % 32 → B.toNat % 32 ≤ 24 → numCls (B.toNat % 32) = B.toNat % 32 := numCls_mid
  rw [hBn] at hn8 hn24 hnm
  generalize hq : B.toNat % 32 = q at hge hs8 hs24 hs22 hn8 hn24 hnm
  rw [hB] at hge hs8 hs24 hs22
  have hbase := h.rbp
  subst hbase
  have hacb : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hab : g.w.sb - s.regs.r13.toBitVec = BitVec.ofNat 64 (4 * (g.s.sb - g.s.a)) := by
    rw [h.hw.sb (by decide), h.head.2.1]; exact args_bytes _ h.safe.a h.safe.sb
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have habn : (BitVec.ofNat 64 (4 * (g.s.sb - g.s.a))).toNat = 4 * (g.s.sb - g.s.a) := by rw [BitVec.toNat_ofNat]; omega
  have hstep0 := step_const (L := L) (P := runP K C n y) hv
  have hlive : LiveE g.σ.store g.s.t := by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
  have hm0 : wmMeas g.σ.store g.φ .disp g.s ≤ wmMeas g.σ.store g.φ (armL false) g.s - 1 + 1 := by show wmMeas _ _ .disp _ ≤ wmMeas _ _ .disp _ - 1 + 1; omega
  have hw := h.way h.note
  have hmN : g.w.mode = 0#64 ↔ g.s.mode = 0 := by
    have := mode_lt h.safe.wf h.safe.fr
    rw [h.hw.mode]
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    · intro e; rw [e]
  have hcv : ∀ (q : MachineData) (P : DataMem → Prop), RegsC g c t s.regs.rbp.toBitVec q → (runP K C n y).C.num c ≤ 8 →
      (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post (wmMeas g.σ.store g.φ (armL false) g.s - 1)))
        (Kraken.Labels.label! "wm_run__c_val") q P := by
    intro q P hr h8 hP m hm
    exact (cvT y R ra t s.regs.rbp.toBitVec g c).runs_label (fun _ => r_cval hc hk hf hcal hwA hpost h hv h8 hm0)
      () rfl ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15, hr.rbx, hr.r13, hr.r12, hr.rdx⟩ (hP m hm)
  have hlnk : ∀ (q : MachineData) (P : DataMem → Prop), RegsC g c t s.regs.rbp.toBitVec q →
      rConstF2 (runP K C n y) g.s c g.σ = .ok ((.clink, g.s), g.σ) → (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post (wmMeas g.σ.store g.φ (armL false) g.s - 1)))
        (Kraken.Labels.label! "wm_run__c_link") q P := fun q P hr hst hP =>
    exit_lab hk hf h hm0 .clink rfl fun m hm => ⟨g, did_same (by decide) (by decide) (hstep0.trans hst) hlive hr.rbp hr.rsp hr.df hr.r14 hr.r15
      ⟨hr.rbx, hr.r13, hr.r12, c, us, hv, hr.rdx⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)) h.rep h.note, hP m hm⟩
  have hhnd : ∀ (q : MachineData) (P : DataMem → Prop), RegsC g c t s.regs.rbp.toBitVec q →
      rConstF2 (runP K C n y) g.s c g.σ = .ok ((.hand, g.s), g.σ) → (∀ m, P m → m ⊨ Mem y R ra t s.regs.rbp.toBitVec g) →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t s.regs.rbp.toBitVec M).Tgt post (wmMeas g.σ.store g.φ (armL false) g.s - 1)))
        (Kraken.Labels.label! "wm_run__hand") q P := fun q P hr hst hP =>
    exit_lab hk hf h hm0 .hand rfl fun m hm => ⟨g, did_same (by decide) (by decide) (hstep0.trans hst) hlive hr.rbp hr.rsp hr.df hr.r14 hr.r15
      ⟨hr.rbx, hr.r13, hr.r12, trivial⟩ (h.hw.relabel (by decide) (fun x => x) (by decide) (by decide)) h.rep h.note.at, hP m hm⟩
  have hregs : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = s.df → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
      q.regs.rbx = s.regs.rbx → q.regs.r13 = s.regs.r13 → q.regs.r12 = s.regs.r12 → q.regs.rdx.toBitVec = BitVec.ofNat 64 c →
      RegsC g c t s.regs.rbp.toBitVec q := fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
    ⟨by rw [e1], by rw [e2]; exact h.rsp, by rw [e3]; exact h.df, by rw [e4]; exact h.r14, by rw [e5]; exact h.r15, by rw [e6]; exact h.head.1,
      by rw [e7]; exact h.head.2.1, by rw [e8]; exact h.head.2.2.1, e9⟩
  simp only [Mem, KCells, StoreCells2, HwC] at hmem hcv hlnk hhnd ⊢
  rw [← hr15] at hmem hcv hlnk hhnd ⊢
  xstep 2
  simp only [hdx]
  have U := fun (_ : Unit) => (⟨h, hv, hF, h2, hend, h32, hrbx, hlen, hw1, hH4, hu32, hcn, hbx, hcl, hw1', hB, hBn, hq, hs8, hs24, hs22, hn8, hn24, hnm, hge, hab, hsb, habn, hstep0, hlive, hm0, hw, hmN, hcv, hlnk, hhnd, hregs⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear h hv hF h2 hend h32 hrbx hlen hw1 hH4 hu32 hcn hbx hcl hw1' hB hBn hq hs8 hs24 hs22 hn8 hn24 hnm hge hab hsb habn hstep0 hlive hm0 hw hmN hcv hlnk hhnd hregs
  xrun hc stops ["wm_run__c_val"]
  · rename_i h1
    obtain ⟨h, hv, hF, h2', hend, h32, hrbx, hlen, hw1, hH4, hu32, hcn, hbx, hcl, hw1', hB, hBn, hq, hs8, hs24, hs22, hn8, hn24, hnm, hge, hab, hsb, habn, hstep0, hlive, hm0, hw, hmN, hcv, hlnk, hhnd, hregs⟩ := U ()
    exact hcv _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hn8.mpr (Nat.le_of_lt (hge.1 h1))) (fun _ h => h)
  · rename_i h1
    obtain ⟨h, hv, hF, h2', hend, h32, hrbx, hlen, hw1, hH4, hu32, hcn, hbx, hcl, hw1', hB, hBn, hq, hs8, hs24, hs22, hn8, hn24, hnm, hge, hab, hsb, habn, hstep0, hlive, hm0, hw, hmN, hcv, hlnk, hhnd, hregs⟩ := U ()
    rw [hs8] at h1
    exact hcv _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hn8.mpr (Nat.le_of_not_lt (of_decide_eq_false h1))) (fun _ h => h)
  ·
    rename_i h1 h2 h3
    obtain ⟨h, hv, hF, h2', hend, h32, hrbx, hlen, hw1, hH4, hu32, hcn, hbx, hcl, hw1', hB, hBn, hq, hs8, hs24, hs22, hn8, hn24, hnm, hge, hab, hsb, habn, hstep0, hlive, hm0, hw, hmN, hcv, hlnk, hhnd, hregs⟩ := U ()
    rw [hs8] at h2
    rw [hs24 (of_decide_eq_true h2)] at h3
    exact hlnk _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (const_high (hn24.mpr (of_decide_eq_true h3))) (fun _ h => h)
  all_goals refine match U () with | ⟨h, hv, hF, h2', hend, h32, hrbx, hlen, hw1, hH4, hu32, hcn, hbx, hcl, hw1', hB, hBn, hq, hs8, hs24, hs22, hn8, hn24, hnm, hge, hab, hsb, habn, hstep0, hlive, hm0, hw, hmN, hcv, hlnk, hhnd, hregs⟩ => ?_
  all_goals
    have hq1 : 8 < q := by
      have h2 : (8#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD ((BitVec.ofNat 64 c).toNat + 5) 0#32)) &&& 31#32) = true := by assumption
      rw [hs8] at h2; exact of_decide_eq_true h2
    have hq2 : q ≤ 24 := by
      have h3 : (16#32).ult ((BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD ((BitVec.ofNat 64 c).toNat + 5) 0#32)) &&& 31#32) - 8#32) = false := by assumption
      rw [hs24 hq1] at h3; exact Nat.le_of_not_lt (of_decide_eq_false h3)
    have hqn := hnm (Nat.le_of_lt hq1) hq2
    have hnat := const_nat (P := runP K C n y) (s := g.s) (σ := g.σ) (c := c) (by omega) (by omega)
  ·
    rename_i h4
    rw [hab, BitVec.ult, habn] at h4
    have h4 : 8 < 4 * (g.s.sb - g.s.a) := of_decide_eq_true h4
    exact hlnk _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hnat.trans (nat_long (by omega))) (fun _ h => h)
  all_goals
    have hle : g.s.sb - g.s.a ≤ 2 := by
      have h4 : (8#64).ult (g.w.sb - s.regs.r13.toBitVec) = false := by assumption
      rw [hab, BitVec.ult, habn] at h4
      have h4 : ¬ 8 < 4 * (g.s.sb - g.s.a) := of_decide_eq_false h4
      omega
  ·
    rename_i h5
    have hne : g.s.sb - g.s.a ≠ 2 := by
      intro e; rw [hab, e] at h5; exact absurd h5 (by decide)
    exact hhnd _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hnat.trans (nat_hand hle (.inl (by omega)))) (fun _ h => h)
  all_goals
    have htwo : g.s.sb - g.s.a = 2 := by
      have h5 : g.w.sb - s.regs.r13.toBitVec = 8#64 := by assumption
      rw [hab] at h5
      have h5 := congrArg BitVec.toNat h5
      rw [habn] at h5
      have : (8#64).toNat = 8 := rfl
      omega
  ·
    rename_i h6
    rw [hs22 hq1 hq2] at h6
    exact hhnd _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hnat.trans (nat_hand hle (.inr (.inl (by rw [hqn]; exact of_decide_eq_true h6))))) (fun _ h => h)
  ·
    rename_i h6 h7
    have hm : g.s.mode ≠ 0 := by
      intro e; rw [hmN.mpr e] at h7; exact absurd h7 (by decide)
    exact hhnd _ _ (hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hnat.trans (nat_hand hle (.inr (.inr hm)))) (fun _ h => h)
  rename_i h6 h7
  rw [hs22 hq1 hq2] at h6
  have hq3 : (runP K C n y).C.num c ≤ 22 := by rw [hqn]; exact Nat.le_of_not_lt (of_decide_eq_false h6)
  have hmode := hmN.mp h7
  obtain ⟨-, -, -, Xs, -, -, -, -, -, hargs⟩ := h.safe.at'
  obtain ⟨hXl, hXs⟩ := hargs.slots
  have hXl2 : Xs.length = 2 := by have := h.safe.a; omega
  have hR := relOK_safe y.fe
  refine wpS_force (ra := ra) (R := R) hcal h (g' := g) (hw.upd g.s g.w rfl rfl rfl rfl rfl h.note) h.safe.wf (by xtgt) ?_ (i := g.s.a) h.head.2.1 (hXs 0 (by omega)) hpost
    (fun _ _ h => Runs.done (Or.inl h)) ?_
  · simp only [Mem, KCells, StoreCells2, HwC]
    rw [← hr15]
    exact fun _ h => h
  intro s1 x1 A1 nt1 σ1 im1 φ1 hf1 hB1 hd1 hx1 hA1 hax1 w1 hφ1
  xrun hc
  refine wpS_force (ra := ra) (R := R) hcal h (w1.upd _ _ rfl rfl rfl rfl rfl w1.note) hB1.awf (by xtgt) (fun _ h => h) (i := g.s.a + 1) ?_
    ((hXs 1 (by omega)).keep hR.inst hR.ext (hB1.keep _) (.inr trivial)) hpost (fun _ _ h => Runs.done (Or.inl h)) ?_
  · show s.regs.r13.toBitVec + 4#64 = _
    rw [h.head.2.1]; unfold slotAt Area.off
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  intro s2 x2 A2 nt2 σ2 im2 φ2 hf2 hB2 hd2 hx2 hA2 hax2 w2 hφ2
  have hsl := (hXs 0 (by omega)).keep hR.inst hR.ext (hB1.keep _) (.inr trivial)
  have hA2a : A2.h g.s.a = x1 := by
    rcases (hB2.keep g.s.sb).h (.inr trivial) hsl with e | ⟨e, e'⟩
    · exact e.trans hA1
    · exact ConLecheX86.Link.decodeE_inj hB2.wf e' (ConLecheX86.Link.decodeE_ext (hB2.keep 0).ext hd1)
  exact r_nat2 hc hk hf hcal hpost h hm0 hv w2 rfl hB2.awf (((h.hw.area hB1.nx nt1).area hB2.nx nt2)) hmode (by have := h.safe.a; omega) (by omega) hA2a hA2
    (live_of_dec (by rw [ConLecheX86.Link.decodeE_ext (hB2.keep 0).ext hd1]; rfl)) (live_of_dec (by rw [hd2]; rfl))
    (fun r σ3 h3 => (hstep0.trans hnat).trans (by rw [nat_run htwo hq3 hmode hf1 hf2 h3]; cases r <;> rfl)) (hcal.numOp c (by omega) hq3) h.head.1 h.head.2.1 h.head.2.2.1

end ConLecheX86.F2.Prove.Head
