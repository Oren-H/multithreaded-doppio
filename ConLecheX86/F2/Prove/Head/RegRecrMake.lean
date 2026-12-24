import ConLecheX86.F2.Prove.Head.RegRecrMakeBase

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- The word that says whether a form is being made and the overlay's count, among the cells of the knot. -/
theorem kcells_on_ovl (hs : W.Stk) (S B : BitVec 64) (x : KImg (KView.withEnv W)) : ∃ Rest : SepProp,
    KCells (KView.withEnv W) S B x = ((S + 3848#64) ↦₆₄ (hs.sws x).headOn) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (envI x).n) ∗ Rest) := by
  obtain ⟨R1, h1⟩ := envCells_n S (envI x)
  have h1' : ConLecheX86.Prove.Env.EnvCells S x.env = _ := h1
  rw [hs.kcells_sw]
  simp only [KView.Stk.kRestSw, ConLecheX86.Hand.Kept.HmW.cells]
  rw [h1']
  refine ⟨StoreCells2 B S x.img ∗ W.T.cells S x.tv ∗ R1 ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ hs.restSw S B x.kept ∗
    (((S + 3744#64) ↦₃₂ (hs.sws x).mqPlace) ∗ ((S + 3748#64) ↦₃₂ (0#32 : BitVec 32))) ∗ ((S + 3760#64) ↦₆₄ (hs.sws x).deepOpen) ∗
    ((S + 3768#64) ↦₆₄ (hs.sws x).deepSeen) ∗ ((S + 3824#64) ↦₆₄ (hs.sws x).mqGate) ∗ ((S + 3832#64) ↦₆₄ (hs.sws x).mqCred) ∗ ((S + 3752#64) ↦₆₄ (hs.sws x).sumOff), ?_⟩
  ac_rfl

/-- The places inside the making. -/
inductive HmCut (W : KView)
  | s
  | c (j : Nat)
  | f (g1 : G W)
  | z (g1 : G W) (v : BitVec 64)

variable (L K C) in
/-- What holds from the region's start to the application's node. -/
structure XmS (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g : G W) (r : RcA) (g' : G W) (i : Nat)
    (q : MachineData) : Prop where
  rcs : RcS K C wm n y t b g r g' q
  r12 : q.regs.r12.toBitVec = slotAt b g.s.e
  rax : q.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1))
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t
  rcx : q.regs.rcx.toBitVec = y.S + BitVec.ofNat 64 (8 * i)

variable (L K C) in
/-- The table of the making. -/
def hmcuts (wm : WMem (KView.withEnv W)) (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)
    (r : RcA) (g' : G W) (i : Nat) : Cuts (HmCut W) where
  lab
    | .s => "wm_run__rec_xm"
    | .c .. => "wm_run__rec_xc"
    | .f .. => "wm_run__rec_xf"
    | .z .. => "wm_run__rec_xz"
  pre
    | .s => fun q => XmS K C wm n y t b g r g' i q ∧ wmStepF2 L (runP K C n y) .recr g.s g.σ = rcMake (runP K C n y) g'.s r i g'.σ
    | .c j => fun q => XmS K C wm n y t b g r g' i q ∧ q.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * j) ∧ 1 ≤ j ∧ j ≤ r.mI + 1 ∧ (∀ k, j ≤ k → k < r.mI + 1 → g'.s.A.h (g'.s.a + k) ≠ 0) ∧
        rHotMake (runP K C n y) g'.s (r.mI + 1) i g'.σ = hotLoop (runP K C n y) g'.s (r.mI + 1) i g'.σ ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcMake (runP K C n y) g'.s r i g'.σ
    | .f g1 => fun q => RcS K C wm n y t b g r g1 q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ g1.w.nt = 0#64 ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g1.s r (hotS g1.σ i g.s.t)
    | .z g1 _ => fun q => RcS K C wm n y t b g r g1 q ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧
        wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g1.s r g1.σ
  mem
    | .s => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .c _ => fun _ => SepProp.Satisfies (Mem y R ra t b g')
    | .f g1 => fun _ => SepProp.Satisfies (Mem y R ra t b { g1 with w := { g1.w with w80 := y.S + BitVec.ofNat 64 (8 * i) } })
    | .z g1 v => fun _ => SepProp.Satisfies (Mem y R ra t b { g1 with w := { g1.w with w80 := v } })
  meas
    | .s => fun _ => 5000
    | .c j => fun _ => 3000 + j
    | .f _ => fun _ => 2
    | .z .. => fun _ => 1

variable {k i : Nat} {post : MachineState → Prop} {g g' : G W} {r : RcA} {q0 : MachineData}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem m_z (hc : XInfixAt code_wm_run k) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r) {T : MachineState → Prop} (g1 : G W) (v : BitVec 64) :
    (hmcuts L K C wm n y R ra t b g r g' i).Region ((rcuts L K C wm n y R ra t b g r).Tgt T 9600) (.z g1 v) := by
  xenter hc
  obtain ⟨hS, h12, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have hv1 := viewE_grow hS.way.ext hx.view
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g1.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hS.way.geom).1.2.1
  obtain ⟨-, -, -, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv1
  have hlen : g.s.t + 8 ≤ g1.x.img.us.length := by simpa [Node.units, Node.small, Node.words] using hend
  obtain ⟨-, -, hc32, hu32, hpk⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hS.way.rep.1 hv1
  obtain ⟨-, hu3⟩ := u64At_pack hpk hc32 hu32
  have hbn : (BitVec.ofNat 64 g.s.t).toNat = g.s.t := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))
  have hb3 : (BitVec.ofNat 64 g.s.t).toNat + 3 < g1.x.img.us.length := by rw [hbn]; exact Nat.lt_of_lt_of_le (by omega) hlen
  have hedx : BitVec.setWidth 64 (g1.x.img.us.getD ((BitVec.ofNat 64 g.s.t).toNat + 3) 0#32) = BitVec.ofNat 64 r.us := by
    have h0 : g1.x.img.us.getD (g.s.t + 3) 0#32 = BitVec.ofNat 32 r.us := hu3
    rw [hbn, h0]; exact zx32_nat hu32
  simp only [Mem, HwC, KCells, StoreCells2] at hmem ⊢
  rw [← hr15, hS.w96] at hmem ⊢
  xrun hc stops ["wm_run__rec_y"]
  refine rc_exit (exit_cut (C := rcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r) (.y g1) rfl fun m hm => ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hS.w88, hst⟩, ?_, by show 9500 < 9600; decide⟩)
  show m ⊨ Mem y R ra t s.regs.rbp.toBitVec g1
  rw [hedx] at hm
  simp only [Mem, HwC, KCells, StoreCells2]
  rw [← hr15, hS.w96, hS.w80]
  xsep hm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`wm_run__rec_xf`**: no form; the place names the recursor's own node. -/
theorem m_f (hc : XInfixAt code_wm_run k) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r) (hi : i < 4096) {T : MachineState → Prop} (g1 : G W) :
    (hmcuts L K C wm n y R ra t b g r g' i).Region T (.f g1) := by
  xenter hc
  obtain ⟨hS, h12, hnt, hst⟩ := hpre
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have hlt := hx.live hS.way.ext
  obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hx.view
  have hlh : (hs.hots g1.x).length = 4096 := (hs.krep_hots hS.way.rep).1.2
  have hwh := (hs.kacc_setHots (ws := hs.hots g1.x) rfl (KAcc.of_geom h.acc hS.way.geom)).2
  rw [hlh] at hwh
  obtain ⟨p, hp⟩ : ∃ p, p = y.S + BitVec.ofNat 64 (8 * i) := ⟨_, rfl⟩
  obtain ⟨hih, hwi⟩ := hot_place hp hi hwh
  have hli : i < (hs.hots g1.x).length := by rw [hlh]; exact hi
  have hvn : (BitVec.setWidth 32 (BitVec.ofNat 64 g.s.t)).toNat = g.s.t := by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [← hp, mem_hots (hs := hs)] at hmem ⊢
  simp only [HwC] at hmem ⊢
  rw [hS.w96] at hmem ⊢
  xstep 3
  refine wpS_hot hih hwi hli ?_
  xrun hc stops ["wm_run__rec_xz"]
  refine exit_cut (C := hmcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r g' i) (.z (g1.hot hs i g.s.t) p) rfl fun m hm =>
    ⟨⟨(hS.hot hlt h32 (.inl hnt)).regs rfl rfl rfl rfl rfl rfl, h12, hst⟩, ?_, by show 1 < 2; decide⟩
  show m ⊨ Mem y R ra t s.regs.rbp.toBitVec (G.hot hs { g1 with w := { g1.w with w80 := p } } i g.s.t)
  rw [hvn] at hm
  rw [mem_hot (hs := hs)]
  simp only [HwC]
  rw [hS.w96]
  xsep hm

theorem to_y {T : MachineState → Prop} {g1 : G W} {q q' : MachineData} (hS : RcS K C wm n y t b g r g1 q) (h1 : q'.regs.rbp = q.regs.rbp := by rfl) (h2 : q'.regs.rsp = q.regs.rsp := by rfl)
    (h3 : q'.df = q.df := by rfl) (h4 : q'.regs.r14 = q.regs.r14 := by rfl) (h5 : q'.regs.r15 = q.regs.r15 := by rfl) (h6 : q'.regs.r13 = q.regs.r13 := by rfl) (h12 : q'.regs.r12.toBitVec = slotAt b g.s.e)
    (hax : q'.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (r.mI + 1))) (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g1.s r g1.σ)
    {P : SepProp} (hP : P = Mem y R ra t b g1) {ι : Type} {D : Cuts ι} {n₁ : Nat} :
    ExitS (fun a s' => Runs a s' (D.Tgt ((rcuts L K C wm n y R ra t b g r).Tgt T 9600) n₁)) (Kraken.Labels.label! "wm_run__rec_y") q' (SepProp.Satisfies P) :=
  rc_exit (exit_cut (C := rcuts L K C wm n y R ra t b g r) (.y g1) rfl fun m hm => ⟨⟨hS.regs h1 h2 h3 h4 h5 h6, h12, hax, hst⟩, by rw [hP] at hm; exact hm, by show 9500 < 9600; decide⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`wm_run__rec_xm`**: the four questions. -/
theorem m_s (hc : XInfixAt code_wm_run k) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r) {T : MachineState → Prop} :
    (hmcuts L K C wm n y R ra t b g r g' i).Region ((rcuts L K C wm n y R ra t b g r).Tgt T 9600) .s := by
  xenter hc
  obtain ⟨hX, hst⟩ := hpre
  have hS := hX.rcs
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have h14 : s.regs.r14.toBitVec = y.S := by rw [hS.way.r14]; exact h.run.h14
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ h.acc.1.1
  obtain ⟨Rest, hR⟩ := kcells_on_ovl hs y.S y.B g'.x
  have es := hS.s
  have hmode : g'.s.mode = g.s.mode := by rw [es]
  have hmw := hS.hw.mode
  have hm1 : g.s.mode < 2 ^ 32 := mode_small h.safe.wf h.safe.fr
  have hon : g'.σ.hm.w = hs.sws g'.x := hs.krep_sw hS.way.rep
  have hsame : Mem y R ra t s.regs.rbp.toBitVec g' = Mem y R ra t s.regs.rbp.toBitVec g' := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]
    rw [← h14]
  rw [← hsame]
  have hm0 : (g'.w.mode == 1#64) = false → g'.s.mode ≠ 1 := fun hz e => by rw [hmw, e] at hz; exact absurd hz (by decide)
  xrun hc stops ["wm_run__rec_y", "wm_run__rec_xc"]
  ·
    rename_i hz
    refine to_y hS (h12 := by exact hX.r12) (hax := by exact hX.rax) (hst := hst.trans (rcMake_run (make_mode ?_))) (hP := hsame)
    rw [hmw] at hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, hmode] at this
    rw [hmode]
    have h1 : (1#64).toNat = 1 := rfl
    omega
  ·
    rename_i hz1 hz2
    refine to_y hS (h12 := by exact hX.r12) (hax := by exact hX.rax) (hst := hst.trans (rcMake_run (make_on (hm0 hz1) ?_))) (hP := hsame)
    rw [hon]
    intro e; rw [e] at hz2; exact absurd hz2 (by decide)
  ·
    rename_i hz1 hz2 hz3
    refine to_y hS (h12 := by exact hX.r12) (hax := by exact hX.rax) (hst := hst.trans (rcMake_run (make_tower (hm0 hz1) (by rw [hon]; exact hz2) ?_))) (hP := hsame)
    show (y.e || !y.fe.ovl.isEmpty) = true
    cases he : y.e
    · rw [he] at hz3; exact absurd hz3 (by decide)
    · rfl
  ·
    rename_i hz1 hz2 _ hz4
    refine to_y hS (h12 := by exact hX.r12) (hax := by exact hX.rax) (hst := hst.trans (rcMake_run (make_tower (hm0 hz1) (by rw [hon]; exact hz2) ?_))) (hP := hsame)
    show (y.e || !y.fe.ovl.isEmpty) = true
    cases ho : y.fe.ovl.isEmpty
    · simp
    · rw [(ovl_zero hS.way.rep).2 ho] at hz4; exact absurd hz4 (by decide)
  ·
    rename_i hz1 hz2 hz3 hz4
    refine exit_cut (C := hmcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r g' i) (.c (r.mI + 1)) rfl fun m hm =>
      ⟨⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, hX.r12, hX.rax, hX.rbx, hX.rcx⟩, hX.rax, by omega, Nat.le_refl _, fun k h1 h2 => by omega, ?_, hst⟩, by rw [hsame] at hm; exact hm, ?_⟩
    · refine make_go (hm0 hz1) (by rw [hon]; exact hz2) ?_
      show (y.e || !y.fe.ovl.isEmpty) = false
      rw [(ovl_zero hS.way.rep).1 hz4]
      cases he : y.e
      · rfl
      · rw [he] at hz3; exact absurd hz3 (by decide)
    · have := hx.args; have := h.safe.sb
      simp only [Area.nSlots] at this
      show 3000 + (r.mI + 1) < 5000; omega

/-! ## The one block behind the look at the arguments, call by call -/

/-- The put of the head form. -/
def hmP4 : Program := ⸨prog|
  movl %ebx, 57671684(%rcx)
  movl %ebx, %edi
  movl $4, %esi
  movl %eax, %edx
  callq kr_x_put
  jmp wm_run__rec_xz⸩

/-- The answer of `wm_head`. -/
def hmP3 : Program := ⸨prog|
  movq 80(%rbp), %rcx
  testl %eax, %eax
  je wm_run__rec_xf⸩ ++ hmP4

/-- The question to `wm_head`. -/
def hmP2 : Program := ⸨prog|
  movl %eax, %edi
  movq 0(%rbp), %rsi
  movq 32(%rbp), %rdx
  subq %r13, %rdx
  subq 88(%rbp), %rdx
  shrq $2, %rdx
  callq wm_head⸩ ++ hmP3

/-- The application's node. -/
def hmP1 : Program := ⸨prog|
  movl %eax, %ebx
  movq $0, 56(%rbp)
  testl $-65280, (%r15,%rax,4)
  jne wm_run__rec_xf⸩ ++ hmP2

/-- The call that makes it. -/
def hmP0 : Program := ⸨prog|
  movq %rcx, 80(%rbp)
  movl %ebx, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  movq %rax, %rcx
  shrq $2, %rcx
  callq mk_app_n⸩ ++ hmP1

variable {n₀ n₁ : Nat} {Q : MachineData → Prop}

omit [XHost] in
theorem lo32_ofNat {v : Nat} (h : v < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem zx32_nat' {w : BitVec 64} {v : Nat} (h : w.toNat = v) (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; omega

omit [XHost] in
theorem toNat_ofNat32 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega

/-- The header with another word at 80. -/
def G.w80 (g : G W) (v : BitVec 64) : G W := { g with w := { g.w with w80 := v } }

theorem RcS.at80 {g1 : G W} {q : MachineData} (h : RcS K C wm n y t b g r g1 q) (v : BitVec 64) : Way wm y t b g (g1.w80 v) q :=
  h.way.upd g1.s _ rfl rfl rfl rfl rfl h.way.note

set_option maxHeartbeats 2000000 in
/-- **The put**: the place names the node, the form is kept at it. -/
theorem m_put (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0) (hi : i < 4096) (hn : 1 < n₁)
    {g1 : G W} {s : MachineData} {p u : Handle} (hS : RcS K C wm n y t b g r g1 s) (h12 : s.regs.r12.toBitVec = slotAt b g.s.e) (hnt : g1.w.nt = 0#64)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p) (hcx : s.regs.rcx.toBitVec = y.S + BitVec.ofNat 64 (8 * i)) (hax : s.regs.rax.toBitVec.toNat = u) (hlp : LiveE g1.σ.store p)
    (hlu : LiveE g1.σ.store u) (hL : (∃ ty e, g1.σ.store.viewE? u = some (.lam ty e)) ∧ g1.σ.store.lbr u = 0)
    (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = (do (runP K C n y).C.keepHead p u; rcBack (runP K C n y) g1.s r : RM Next) (hotS g1.σ i p)) :
    wpS hmP4 Q (fun a s' => Runs a s' ((hmcuts L K C wm n y R ra t b g r g' i).Tgt ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) n₁)) s
      (SepProp.Satisfies (Mem y R ra t b (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))))) := by
  obtain ⟨np, hnp, hput⟩ := hH.put
  have hp32 : p < 2 ^ 32 := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlp
    exact (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv).2.2.2.2
  have hu32 : u < 2 ^ 32 := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlu
    exact (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv).2.2.2.2
  have hlh : (hs.hots g1.x).length = 4096 := (hs.krep_hots hS.way.rep).1.2
  have hwh := (hs.kacc_setHots (ws := hs.hots g1.x) rfl (KAcc.of_geom h.acc hS.way.geom)).2
  rw [hlh] at hwh
  obtain ⟨hih, hwi⟩ := hot_place hcx hi hwh
  have hli : i < (hs.hots g1.x).length := by rw [hlh]; exact hi
  have hvn : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = p := by rw [hbx]; exact lo32_ofNat hp32
  have hH1 := hS.hot (hs := hs) (i := i) hlp hp32 (.inl hnt)
  unfold hmP4
  rw [mem_hots (hs := hs)]
  refine wpS_hot hih hwi hli ?_
  rw [hvn]
  have hm2 : ((hs.kRestH y.S y.B (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).x ∗ (hotAt y.S ↦₆₄* (hs.hots g1.x).set i (hotW ((hs.hots g1.x).getD i 0#64).toNat p))) ∗
      KnotWords y.S y.lim g1.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ (HwC b (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).w ∗ AreaC b g1.s.A) ∗ (WFrame ra t ∗ R)) =
      Mem y R ra t b ((g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).hot hs i p) := (mem_hot (hs := hs) (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))) i p).symm
  refine wpS_conseq (fun m hm => (show SepProp.Satisfies (Mem y R ra t b ((g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).hot hs i p)) m by rw [← hm2]; exact hm)) ?_
  xrun hc
  refine wpS_knotF (ra := ra) (R := R) hput ⟨p, u⟩ rfl trivial hnp (l := .recr) h (g' := (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).hot hs i p)
    ((hH1.at80 (y.S + BitVec.ofNat 64 (8 * i))).upd _ _ rfl rfl rfl rfl rfl hH1.way.note) (Nat.le_trans (Nat.le_trans hS.way.fuel h.fuel) h.run.top) (by xtgt) (entails_refl _) ?_ hnt hpost (fun _ _ h => Runs.done (Or.inl (Or.inl (Or.inl h)))) ?_
  · refine ⟨?_, rfl, ?_, hlp, hlu, fun _ _ _ => hL⟩
    · exact zx32_nat' (w := s.regs.rbx.toBitVec) (by rw [hbx]; exact toNat_ofNat32 hp32) hp32
    · exact zx32_nat' hax hu32
  · intro s1 v σ1 x1 φ1 h1 _ hext hφ w1
    have hk1 : (runP K C n y).C.keepHead p u (hotS g1.σ i p) = .ok (v, σ1) := by rw [hH.putF]; exact h1
    have hst1 : wmStepF2 L (runP K C n y) .recr g.s g.σ = rcBack (runP K C n y) g1.s r σ1 := by rw [hst, runBind hk1]
    have hS1 : ∀ q : MachineData, q.regs.rbp = s.regs.rbp → q.regs.rsp = s.regs.rsp → q.df = false → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 →
        q.regs.r13 = s.regs.r13 → RcS K C wm n y t b g r { g1 with σ := σ1, x := x1, φ := φ1 } q := fun q e1 e2 e3 e4 e5 e6 =>
      hH1.knot (nt' := g1.w.nt) hext (w1.upd g1.s g1.w e1 e2 (e3.trans w1.df.symm) e4 e5 w1.note) e6
    clear hst hih hwi hm2
    xrun hc stops ["wm_run__rec_xz"]
    exact exit_cut (C := hmcuts L K C wm n y R ra t b g r g' i) (.z { g1 with σ := σ1, x := x1, φ := φ1 } (y.S + BitVec.ofNat 64 (8 * i))) rfl fun m hm =>
      ⟨⟨hS1 _ rfl rfl rfl rfl rfl rfl, h12, hst1⟩, hm, hn⟩

/-- Way and RcS behind a call, seen at the header with its word at 80 back. -/
theorem RcS.back80 {g1 : G W} {q q' : MachineData} (h : RcS K C wm n y t b g r g1 q) {v : BitVec 64} {σ' : RState} {x' : KImg (KView.withEnv W)} {φ' : Nat}
    (hx : g1.σ.store.Ext σ'.store) {nt' : BitVec 64} (w : Way wm y t b g { g1.w80 v with σ := σ', x := x', φ := φ', w := { (g1.w80 v).w with nt := nt' } } q') (h13 : q'.regs.r13 = q.regs.r13) :
    RcS K C wm n y t b g r { g1 with σ := σ', x := x', φ := φ', w := { g1.w with nt := nt' } } q' :=
  h.knot hx (w.upd g1.s _ rfl rfl rfl rfl rfl w.note) h13

omit [XHost] in
theorem runBind_congr {α β : Type} {x x' : RM α} {f : α → RM β} {σ σ' : RState} (h : x σ = x' σ') : (x >>= f) σ = (x' >>= f) σ' := by
  show (x σ >>= fun q => f q.1 q.2) = (x' σ' >>= fun q => f q.1 q.2)
  rw [h]

/-- What is left behind the answer of `wm_head`. -/
def hotAns (P : WmP) (s : MS) (i : Nat) (p : Handle) : Option Handle → RM Unit
  | none => putHotV i s.t
  | some u => do
    putHotV i p
    P.C.keepHead p u

set_option maxHeartbeats 2000000 in
/-- **The answer of `wm_head`.** -/
theorem m_answer (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0) (hi : i < 4096) (hn : 2 < n₁)
    {g1 : G W} {s : MachineData} {p : Handle} {o : Option Handle} (hS : RcS K C wm n y t b g r g1 s) (h12 : s.regs.r12.toBitVec = slotAt b g.s.e) (hnt : g1.w.nt = 0#64)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p) (hax : resOH o g1.σ s) (hlp : LiveE g1.σ.store p)
    (hL : ∀ u, o = some u → (∃ ty e, g1.σ.store.viewE? u = some (.lam ty e)) ∧ g1.σ.store.lbr u = 0)
    (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = (do hotAns (runP K C n y) g1.s i p o; rcBack (runP K C n y) g1.s r : RM Next) g1.σ) :
    wpS hmP3 Q (fun a s' => Runs a s' ((hmcuts L K C wm n y R ra t b g r g' i).Tgt ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) n₁)) s
      (SepProp.Satisfies (Mem y R ra t b (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))))) := by
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = y.S + BitVec.ofNat 64 (8 * i) := ⟨_, rfl⟩
  have hsame : Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) = Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC]
  rw [← hp0, ← hsame]
  unfold hmP3
  show wpS (_ :: _ :: _ :: hmP4) Q _ s _
  xstep 3
  ·
    rename_i hz
    obtain rfl : o = none := by
      cases o with
      | none => rfl
      | some u =>
        obtain ⟨h1, h2⟩ := hax
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
        have hu32 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv).2.2.2.2
        have h0 := ne_zero_of_live hS.way.rep.1.wf h2
        exfalso
        have h3 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = u := by rw [BitVec.toNat_setWidth, h1]; exact Nat.mod_eq_of_lt hu32
        rw [hz] at h3
        exact h0 h3.symm
    have ht : g1.s.t = g.s.t := by rw [hS.s]
    exact exit_cut (C := hmcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r g' i) (.f g1) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hnt, by rw [← ht]; exact hst⟩, by
        show m ⊨ Mem y R ra t s.regs.rbp.toBitVec (g1.w80 (y.S + BitVec.ofNat 64 (8 * i)))
        rw [← hp0, ← hsame]; exact hm, hn⟩
  ·
    rename_i hz
    obtain ⟨u, rfl⟩ : ∃ u, o = some u := by
      cases o with
      | some u => exact ⟨u, rfl⟩
      | none =>
        have h1 : s.regs.rax.toBitVec.toNat = 0 := hax
        rw [show s.regs.rax.toBitVec = 0#64 from BitVec.eq_of_toNat_eq h1] at hz
        exact absurd hz (by decide)
    rw [hsame, hp0]
    exact m_put hc hH hpost h hi (Nat.lt_of_succ_lt hn) (hS.regs rfl rfl rfl rfl rfl rfl) h12 hnt hbx rfl hax.1 hlp hax.2 (hL u rfl) hst

set_option maxHeartbeats 4000000 in
/-- **The question to `wm_head`**, about the node `p`. -/
theorem m_question (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0)
    (hw : r.mI + 1 < g.s.sb - g.s.a) (hi : i < 4096) (hn : 2 < n₁)
    {g1 : G W} {s : MachineData} {p : Handle} (hS : RcS K C wm n y t b g r g1 s) (h12 : s.regs.r12.toBitVec = slotAt b g.s.e) (hnt : g1.w.nt = 0#64)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p) (hax : s.regs.rax.toBitVec.toNat = p) (hlp : LiveE g1.σ.store p)
    (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = (do hotForm (runP K C n y) g1.s (r.mI + 1) i p; rcBack (runP K C n y) g1.s r : RM Next) g1.σ) :
    wpS hmP2 Q (fun a s' => Runs a s' ((hmcuts L K C wm n y R ra t b g r g' i).Tgt ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) n₁)) s
      (SepProp.Satisfies (Mem y R ra t b (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))))) := by
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have hp32 : p < 2 ^ 32 := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlp
    exact (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hv).2.2.2.2
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = y.S + BitVec.ofNat 64 (8 * i) := ⟨_, rfl⟩
  rw [← hp0]
  have hsa := h.safe.a
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hab : g1.w.sb - s.regs.r13.toBitVec - g1.w.w88 = BitVec.ofNat 64 (4 * (g.s.sb - g.s.a - (r.mI + 1))) := by
    have e1 := hS.hw.sb (by decide)
    rw [hS.s] at e1
    rw [e1, hS.r13, args_bytes _ hsa hsb, hS.w88]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsame : Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) = Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC]
  rw [← hsame]
  unfold hmP2
  show wpS (_ :: _ :: _ :: _ :: _ :: _ :: _ :: hmP3) Q _ s _
  xstep 6
  rw [hsame]
  refine wpS_knotF (ra := ra) (R := R) hH.head ⟨p, y.a.d, g.s.sb - g.s.a - (r.mI + 1)⟩ rfl trivial (by decide) (l := .recr) h (g' := g1.w80 p0) ((hS.at80 p0).upd _ _ rfl rfl rfl rfl rfl hS.way.note)
    (Nat.le_trans hS.way.fuel (h.le_n (by decide))) (by xtgt) (entails_refl _) ?_ hnt hpost (fun _ _ h => Runs.done (Or.inl (Or.inl (Or.inl h)))) ?_
  · refine ⟨zx32_nat' hax hp32, ?_, ?_, by show 1 ≤ g.s.sb - g.s.a - (r.mI + 1); omega, hlp⟩
    · show g1.w.d.toNat = y.a.d
      rw [hS.hw.d, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.run.d
    · show ((g1.w.sb - s.regs.r13.toBitVec - g1.w.w88) >>> 2).toNat = g.s.sb - g.s.a - (r.mI + 1)
      rw [hab, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · intro s1 o σ1 x1 φ1 h1 hres hext hφ w1
    have es := hS.s
    have hk1 : (runP K C n y).C.head p (runP K C n y).d (g1.s.sb - (g1.s.a + (r.mI + 1))) g1.σ = .ok (o, σ1) := by
      rw [hH.headF, es]
      show wmHeadHF2 y.fe _ _ p y.a.d (g.s.sb - (g.s.a + (r.mI + 1))) g1.σ = _
      rw [show g.s.sb - (g.s.a + (r.mI + 1)) = g.s.sb - g.s.a - (r.mI + 1) by omega]
      exact h1
    have hst1 : wmStepF2 L (runP K C n y) .recr g.s g.σ = (do hotAns (runP K C n y) g1.s i p o; rcBack (runP K C n y) g1.s r : RM Next) σ1 := by
      rw [hst]
      cases o with
      | none => exact runBind_congr (form_none hk1)
      | some u => exact runBind_congr (form_some hk1)
    have hS1 : RcS K C wm n y t s.regs.rbp.toBitVec g r { g1 with σ := σ1, x := x1, φ := φ1 } (afterCall _ s1) := hS.back80 (v := p0) (nt' := g1.w.nt) hext w1 rfl
    have := m_answer (ra := ra) (Q := Q) (n₀ := n₀) (n₁ := n₁) (g' := g') hc hH hpost h hi hn hS1 (by exact h12) hnt (by exact hbx) hres (LiveE.ext hext hlp)
      (fun u hu => hH.headL (k := g1.s.sb - (g1.s.a + (r.mI + 1))) (by rw [es]; show 1 ≤ g.s.sb - (g.s.a + (r.mI + 1)); omega) hS.way.rep.1.wf (by rw [← hu]; exact hk1)) hst1
    rw [← hp0] at this
    exact this

set_option maxHeartbeats 4000000 in
/-- **The application's node**: does it hold a variable, or a loose one? -/
theorem m_node (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0)
    (hw : r.mI + 1 < g.s.sb - g.s.a) (hi : i < 4096) (hn : 2 < n₁)
    {g1 : G W} {nt1 : BitVec 64} {s : MachineData} {p : Handle} (hS : RcS K C wm n y t b g r g1 s) (h12 : s.regs.r12.toBitVec = slotAt b g.s.e) (hnt : g1.w.nt = 0#64)
    (hax : s.regs.rax.toBitVec.toNat = p) (hlp : LiveE g1.σ.store p)
    (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ =
      (do (if g1.σ.store.lbr p = 0 ∧ g1.σ.store.hasFV p = false then hotForm (runP K C n y) g1.s (r.mI + 1) i p else putHotV i g1.s.t); rcBack (runP K C n y) g1.s r : RM Next) g1.σ) :
    wpS hmP1 Q (fun a s' => Runs a s' ((hmcuts L K C wm n y R ra t b g r g' i).Tgt ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) n₁)) s
      (SepProp.Satisfies (Mem y R ra t b { g1.w80 (y.S + BitVec.ofNat 64 (8 * i)) with w := { (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))).w with nt := nt1 } })) := by
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hlp
  obtain ⟨-, -, -, hend, hp32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hS.way.rep.1 hvp
  have hp32 : p < 2 ^ 32 := hp32
  have hr15 : s.regs.r15.toBitVec = y.B := by rw [hS.way.r15]; exact h.run.h15
  have hrB : RdOK s.regs.r15.toBitVec (4 * g1.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc hS.way.geom).1.2.1
  have hpl : s.regs.rax.toBitVec.toNat < g1.x.img.us.length := by
    rw [hax]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hend
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = y.S + BitVec.ofNat 64 (8 * i) := ⟨_, rfl⟩
  rw [← hp0]
  have hq := WmHead.q_test hS.way.rep.1 hvp
  have hsame : Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) = Mem y R ra t s.regs.rbp.toBitVec (g1.w80 p0) := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC, KCells, StoreCells2, G.w80]
    rw [← hr15, hnt]
  simp only [Mem, HwC, KCells, StoreCells2, G.w80]
  rw [← hr15]
  have hbx1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)) = BitVec.ofNat 64 p := BitVec.eq_of_toNat_eq (by rw [zx32_nat' hax hp32, toNat_ofNat32 hp32])
  unfold hmP1
  show wpS (_ :: _ :: _ :: _ :: hmP2) Q _ s _
  xstep 4
  ·
    rename_i hz
    rw [hax] at hz
    have hno : ¬ (g1.σ.store.lbr p = 0 ∧ g1.σ.store.hasFV p = false) := fun e => by rw [hq.2 e] at hz; exact absurd hz (by decide)
    have ht : g1.s.t = g.s.t := by rw [hS.s]
    rw [ite_eq_right hno] at hst
    exact exit_cut (C := hmcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r g' i) (.f g1) rfl fun m hm =>
      ⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, h12, hnt, by rw [← ht]; exact hst⟩, by
        show m ⊨ Mem y R ra t s.regs.rbp.toBitVec (g1.w80 (y.S + BitVec.ofNat 64 (8 * i)))
        rw [← hp0, ← hsame]; xsep hm, hn⟩
  · rename_i hz
    rw [hax] at hz
    rw [ite_eq_left (hq.1 hz)] at hst
    refine wpS_conseq (M' := SepProp.Satisfies (Mem y R ra t s.regs.rbp.toBitVec (g1.w80 (y.S + BitVec.ofNat 64 (8 * i))))) (fun m hm => ?_) ?_
    · show m ⊨ Mem y R ra t s.regs.rbp.toBitVec (g1.w80 (y.S + BitVec.ofNat 64 (8 * i)))
      rw [← hp0, ← hsame]; xsep hm
    exact m_question hc hH hpost h hw hi hn (hS.regs rfl rfl rfl rfl rfl rfl) h12 hnt hbx1 hax hlp hst

set_option maxHeartbeats 4000000 in
/-- **All arguments are built: the application is made.** -/
theorem m_call (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r)
    (hw : r.mI + 1 < g.s.sb - g.s.a) (hi : i < 4096) (hn : 2 < n₁) {s : MachineData} (hX : XmS K C wm n y t b g r g' i s) (hall : ∀ k, k < r.mI + 1 → g'.s.A.h (g'.s.a + k) ≠ 0)
    (hst : wmStepF2 L (runP K C n y) .recr g.s g.σ = (do hotNode (runP K C n y) g'.s (r.mI + 1) i; rcBack (runP K C n y) g'.s r : RM Next) g'.σ) :
    wpS hmP0 Q (fun a s' => Runs a s' ((hmcuts L K C wm n y R ra t b g r g' i).Tgt ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) n₁)) s
      (SepProp.Satisfies (Mem y R ra t b g')) := by
  have hS := hX.rcs
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have es := hS.s
  have ea : g'.s.a = g.s.a := by rw [es]
  have hsa := h.safe.a
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hma := hx.args
  obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hx.view
  have h32 : g.s.t < 2 ^ 32 := h32
  have hcx := hX.rcx
  have hvs : ∀ k, k < r.mI + 1 → LiveE g'.σ.store (g'.s.A.h (g.s.a + k)) := fun k hk => by
    have h0 := hall k hk
    rw [ea] at h0
    obtain ⟨X, hXs⟩ := hS.slots (g.s.a + k) (by omega) (by omega)
    cases hXs with
    | node _ _ hd _ => exact live_of_dec (by rw [hd]; rfl)
    | rcd _ h1 _ _ _ => exact absurd h1 h0
  have hsame : Mem y R ra t s.regs.rbp.toBitVec (g'.w80 (y.S + BitVec.ofNat 64 (8 * i))) = Mem y R ra t s.regs.rbp.toBitVec (g'.w80 (y.S + BitVec.ofNat 64 (8 * i))) := rfl
  conv at hsame =>
    lhs
    simp only [Mem, HwC, G.w80]
    rw [← hcx]
  simp only [Mem, HwC]
  unfold hmP0
  show wpS (_ :: _ :: _ :: _ :: _ :: _ :: _ :: hmP1) Q _ s _
  xstep 6
  refine wpS_apps (ra := ra) (R := R) hH (l := .recr) (by decide) h (g' := g'.w80 (y.S + BitVec.ofNat 64 (8 * i))) ((hS.at80 _).upd _ _ rfl rfl rfl rfl rfl hS.way.note) hS.awf (f := g.s.t)
    (a := g.s.a) (m := r.mI + 1) (by omega) (by omega) (hx.live hS.way.ext) hvs (by xtgt) (by rw [← hsame]; xent) ?_ hS.r13 rfl ?_ hpost (fun _ _ h => Runs.done (Or.inl (Or.inl (Or.inl h)))) ?_
  · exact zx32_nat' (w := s.regs.rbx.toBitVec) (by rw [hX.rbx]; exact toNat_ofNat32 h32) h32
  · show (s.regs.rax.toBitVec >>> 2).toNat = _
    rw [hX.rax, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · intro s1 p σ1 x1 φ1 h1 hres hext w1
    have ha1 : (runP K C n y).C.apps g'.s.t (g'.s.A.nodesUp g'.s.a (r.mI + 1)) g'.σ = .ok (p, σ1) := by rw [es]; exact h1
    have hS1 : RcS K C wm n y t s.regs.rbp.toBitVec g r { g' with σ := σ1, x := x1, φ := φ1, w := { g'.w with nt := 0#64 } } (afterCall _ s1) :=
      hS.back80 (v := y.S + BitVec.ofNat 64 (8 * i)) hext w1 rfl
    refine m_node (g1 := { g' with σ := σ1, x := x1, φ := φ1, w := { g'.w with nt := 0#64 } }) (nt1 := g'.w.nt) hc hH hpost h hw hi hn hS1 (by exact hX.r12) rfl hres.1 hres.2 ?_
    rw [hst]
    refine runBind_congr ?_
    by_cases hp : σ1.store.lbr p = 0 ∧ σ1.store.hasFV p = false
    · rw [node_yes ha1 hp, ite_eq_left hp]
    · rw [node_no ha1 hp, ite_eq_right hp]

omit [XHost] in
theorem slot_ea {b r13 rsi : BitVec 64} {a j : Nat} (h13 : r13 = slotAt b a) (hsi : rsi = BitVec.ofNat 64 (4 * j)) (hj : 1 ≤ j) : r13 + rsi - 4#64 = slotAt b (a + (j - 1)) := by
  rw [h13, hsi, show 4 * j = 4 * (j - 1) + 4 by omega, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc, slotAt_add]
  exact BitVec.add_sub_cancel _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **`wm_run__rec_xc`**: is the argument `j - 1` built? -/
theorem m_c (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hwH : HotFree hs wm) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r)
    (hw : r.mI + 1 < g.s.sb - g.s.a) (hi : i < 4096) (j : Nat) :
    (hmcuts L K C wm n y R ra t b g r g' i).Region ((rcuts L K C wm n y R ra t b g r).Tgt ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) 9600) (.c j) := by
  xenter hc
  obtain ⟨hX, hsi, hj1, hjm, hnz, hmk, hst⟩ := hpre
  have hS := hX.rcs
  have hbase := hS.way.rbp
  subst hbase
  have hacb := h.run.acc.1
  have es := hS.s
  have ea : g'.s.a = g.s.a := by rw [es]
  have hsa := h.safe.a
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hma := hx.args
  have hwf := hS.awf
  have hea := slot_ea hS.r13 hsi hj1
  have hsl : IsSlot (s.regs.r13.toBitVec + s.regs.rsi.toBitVec - 4#64) s.regs.rbp.toBitVec (g.s.a + (j - 1)) := ⟨hea⟩
  have hlt1 : g.s.a + (j - 1) < 1024 := by omega
  have hh32 : g'.s.A.h (g.s.a + (j - 1)) < 2 ^ 32 := (g'.s.A.hp.getD (g.s.a + (j - 1)) 0#32).isLt
  obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hx.view
  have h32 : g.s.t < 2 ^ 32 := h32
  have hro : RdOK (s.regs.r13.toBitVec + s.regs.rsi.toBitVec - 4#64) 4 := by
    rw [hea]
    refine RdOK.of_wr (hacb.within ?_)
    rw [slotAt, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    unfold Area.off; omega
  have hlh : (hs.hots g'.x).length = 4096 := (hs.krep_hots hS.way.rep).1.2
  have hwh := (hs.kacc_setHots (ws := hs.hots g'.x) rfl (KAcc.of_geom h.acc hS.way.geom)).2
  rw [hlh] at hwh
  obtain ⟨hih, hwi⟩ := hot_place hX.rcx hi hwh
  have hli : i < (hs.hots g'.x).length := by rw [hlh]; exact hi
  have hsame := mem_hots (hs := hs) (y := y) (R := R) (ra := ra) (t := t) (b := s.regs.rbp.toBitVec) g'
  rw [hsame]
  xstep 3
  ·
    rename_i hz
    have hz0 : g'.s.A.h (g'.s.a + (j - 1)) = 0 := by
      rw [ea]
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh32] at this
      exact this
    have hrun := hmk.trans (loop_zero (P := runP K C n y) (s := g'.s) (i := i) (σ := g'.σ) (show j - 1 < r.mI + 1 by omega) hz0)
    have ht : g'.s.t = g.s.t := by rw [es]
    rw [ht] at hrun
    have hvn : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = g.s.t := by rw [hX.rbx]; exact lo32_ofNat h32
    have hS1 := hS.hot (hs := hs) (i := i) (hx.live hS.way.ext) h32 (.inr hwH)
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hc hm0
    xstep 1
    refine wpS_hot hih hwi hli ?_
    rw [hvn]
    xrun hc stops ["wm_run__rec_y"]
    exact to_y hS1 (h12 := by exact hX.r12) (hax := by exact hX.rax) (hst := hst.trans (rcMake_run hrun)) (hP := (mem_hot (hs := hs) g' i g.s.t).symm)
  · rename_i hz
    have hnz0 : g'.s.A.h (g'.s.a + (j - 1)) ≠ 0 := by
      rw [ea]
      intro e; rw [e] at hz; exact absurd hz (by decide)
    have hnz' : ∀ k, j - 1 ≤ k → k < r.mI + 1 → g'.s.A.h (g'.s.a + k) ≠ 0 := fun k h1 h2 => by
      by_cases hk : k = j - 1
      · rw [hk]; exact hnz0
      · exact hnz k (by omega) h2
    have hsi' : s.regs.rsi.toBitVec - 4#64 = BitVec.ofNat 64 (4 * (j - 1)) := by
      rw [hsi, show 4 * j = 4 * (j - 1) + 4 by omega, ← BitVec.ofNat_add_ofNat]; exact BitVec.add_sub_cancel _ _
    rw [← hsame]
    xstep 2
    ·
      rename_i hne
      have hj2 : 1 ≤ j - 1 := by
        rcases Nat.eq_zero_or_pos (j - 1) with e | e
        · rw [hsi, show j = 1 by omega] at hne; exact absurd hne (by decide)
        · exact e
      exact exit_cut (C := hmcuts L K C wm n y R ra t s.regs.rbp.toBitVec g r g' i) (.c (j - 1)) rfl fun m hm =>
        ⟨⟨⟨hS.regs rfl rfl rfl rfl rfl rfl, hX.r12, hX.rax, hX.rbx, hX.rcx⟩, hsi', hj2, by omega, hnz', hmk, hst⟩, hm, by show 3000 + (j - 1) < 3000 + j; omega⟩
    ·
      rename_i heq
      have hj0 : j - 1 = 0 := by
        rw [hsi] at heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat] at this
        have h0 : (4#64).toNat = 4 := rfl
        omega
      refine m_call hc hH hpost h hx hw hi (by omega) ⟨hS.regs rfl rfl rfl rfl rfl rfl, hX.r12, hX.rax, hX.rbx, hX.rcx⟩ (fun k hk => hnz' k (by omega) hk) ?_
      rw [hst]
      refine runBind_congr ?_
      rw [hmk]
      exact loop_all fun k hk => hnz' k (by omega) hk

theorem r_xm (hc : XInfixAt code_wm_run k) (hH : HotCallees W K C n y) (hwH : HotFree hs wm) (hpost : EndsAt t R post) (h : Facts L hs K C wm n y t b M .recr g q0) (hx : RcFix y g r)
    (g' : G W) (i : Nat) :
    (rcuts L K C wm n y R ra t b g r).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.xm g' i) := by
  intro s hpre m hmem
  obtain ⟨h1, h2, h3, h4, h5, hi, hw, hst⟩ := hpre
  exact (hmcuts L K C wm n y R ra t b g r g' i).runs_label (fun c => match c with
    | .s => m_s hc h hx
    | .c j => m_c hc hH hwH hpost h hx hw hi j
    | .f g1 => m_f hc h hx hi g1
    | .z g1 v => m_z hc h hx g1 v) .s rfl ⟨⟨h1.regs rfl rfl rfl rfl rfl rfl, h2, h3, h4, h5⟩, hst⟩ hmem

end

end ConLecheX86.F2.Prove.Head
