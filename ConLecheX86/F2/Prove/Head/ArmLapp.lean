import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.Lconv

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmLapp

open WmCode

/-- The text of the arm. -/
def code : Program := r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96

/-- The blocks in front. -/
def upTo : Program := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++
    r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++
    r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++
    r62 ++ r63 ++ r63q ++ r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++
    r82 ++ r83 ++ r84 ++ r85 ++ r86 ++ r87 ++ r88 ++ r89 ++ r90

set_option maxRecDepth 20000 in
theorem code_split : code_wm_run =
    upTo ++ (code ++ (
    r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++ r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109 ++ r110 ++ r111 ++ r112 ++ r113 ++ r114 ++
    r115 ++ r116 ++ r117 ++ r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
  unfold code_wm_run
  rw [← upTo]
  simp only [code, ← List.append_assoc]

/-- The arm stands in the machine's text. -/
theorem infix_code [XHost] {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt code k' := by
  rw [code_split] at hk
  exact ⟨_, hk.append_right.append_left⟩

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (wm : WMem (KView.withEnv W))
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64)
variable (M : Except Stop ((Handle × Bool) × RState)) (n₀ : Nat)

/-- The arm's own cuts. `f`, `x`: the head's function and argument. -/
inductive LCut (W : KView)
  | app (g : G W) (f x : Handle)
  | appL (g : G W) (f x : Handle)
  /-- the argument has variables, no level names -/
  | opn (g : G W) (f x : Handle)
  /-- it is to wait as a record with the levels' constant `L'` -/
  | rcd (g : G W) (f x L' : Handle)
  /-- the same without levels: the constant is still to be set to 0 -/
  | rec0 (g : G W) (f x : Handle)
  /-- the argument is pushed: `A'`, `w'` the new area and header; the new head has not been read -/
  | next (g : G W) (f x : Handle) (A' : Area) (w' : HW)

/-- In the middle of a push: the registers still hold the head. -/
def Push (g : G W) (f x : Handle) (q : MachineData) : Prop :=
  (∃ q₀, Facts L hs K C wm n y t b M .ldisp g q₀) ∧ wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x) ∧ Rg t b q ∧
    q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r12.toBitVec = slotAt b g.s.e ∧ q.regs.r8.toBitVec = b + 128#64 ∧ g.s.a ≠ 0

/-- The step of a push. -/
def Stepped (g : G W) (f : Handle) (A' : Area) (w' : HW) : Prop :=
  wmStepF2 L (runP K C n y) .ldisp g.s g.σ = .ok ((.ldisp, { g.s with A := A', a := g.s.a - 1, t := f }), g.σ) ∧
    HwOK (runP K C n y) b .ldisp { g.s with A := A', a := g.s.a - 1, t := f } w' ∧ (∀ i, g.s.sb ≤ i → i < 1024 → A'.h i = g.s.A.h i) ∧ w'.nt = g.w.nt

/-- The arm's cut table. -/
def cuts : Cuts (LCut W) where
  lab
    | .app .. => "wm_run__lapp"
    | .appL .. => "wm_run__lapp_l"
    | .opn .. => "wm_run__lapp_open"
    | .rcd .. => "wm_run__lapp_rec"
    | .rec0 .. => "wm_run__lapp_o"
    | .next .. => "wm_run__lapp_n"
  pre
    | .app g f x => fun q => Facts L hs K C wm n y t b M .ldisp g q ∧ wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x)
    | .appL g f x => fun q => Facts L hs K C wm n y t b M .ldisp g q ∧ wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1 ∧ g.σ.store.viewE? g.s.t = some (.app f x) ∧
        q.regs.r8.toBitVec = b + 128#64
    | .opn g f x => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        g.σ.store.hasLP x = false ∧ g.σ.store.lbr x ≠ 0
    | .rcd g f x L' => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        BitVec.setWidth 32 q.regs.r9.toBitVec = BitVec.ofNat 32 L' ∧ L' < 2 ^ 32 ∧
        (g.s.A.room = true → wmStepF2 L (runP K C n y) .ldisp g.s g.σ =
          .ok ((.ldisp, { g.s with A := (g.s.A.newRec x g.s.e L').setRec (g.s.a - 1) g.s.A.nx, a := g.s.a - 1, t := f }), g.σ)) ∧
        (g.s.A.room = false → wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) g.s g.σ)
    | .rec0 g f x => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ q.regs.rcx.toBitVec = BitVec.ofNat 64 x ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧
        (g.s.A.room = true → wmStepF2 L (runP K C n y) .ldisp g.s g.σ =
          .ok ((.ldisp, { g.s with A := (g.s.A.newRec x g.s.e 0).setRec (g.s.a - 1) g.s.A.nx, a := g.s.a - 1, t := f }), g.σ)) ∧
        (g.s.A.room = false → wmStepF2 L (runP K C n y) .ldisp g.s g.σ = rLconv (runP K C n y) g.s g.σ)
    | .next g f x A' w' => fun q => Push L hs K C wm n y t b M n₀ g f x q ∧ q.regs.r13.toBitVec = slotAt b (g.s.a - 1) ∧ Stepped L K C n y b g f A' w'
  mem
    | .app g .. | .appL g .. | .opn g .. | .rcd g .. | .rec0 g .. => fun _ => SepProp.Satisfies (Mem y R ra t b g)
    | .next g _ _ A' w' => fun _ => SepProp.Satisfies (Mem y R ra t b (g.put A' w'))
  meas
    | .app g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 7
    | .appL g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 6
    | .opn g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 5
    | .rec0 g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 4
    | .rcd g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 3
    | .next g .. => fun _ => 8 * wmMeas g.σ.store g.φ .ldisp g.s + 2

variable {L hs K C wm n y R ra t b M n₀}
variable {post : MachineState → Prop} {i : Nat}

set_option maxHeartbeats 4000000 in
theorem r_app (hk : XInfixAt code i) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.app g f x) := by
  xenter hk
  obtain ⟨h, hms, hv⟩ := hpre
  xrun hk
  xcut (.appL g f x)
  · exact ⟨h.regs (.inr rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, hms, hv, by show s.regs.rbp.toBitVec + 128#64 = _; rw [h.rbp]⟩
  · exact hm
  all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_rec0 (hk : XInfixAt code i) {T : MachineState → Prop} (g : G W) (f x : Handle) :
    (cuts L hs K C wm n y R ra t b M n₀).Region T (.rec0 g f x) := by
  xenter hk
  obtain ⟨⟨h, hms, hv, hr, hbx, h12, h8, ha0⟩, hcx, h13, h1, h2⟩ := hpre
  xrun hk
  xcut (.rcd g f x 0)
  · exact ⟨⟨h, hms, hv, ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩, hbx, h12, h8, ha0⟩, hcx, h13, by first | trivial | rfl, by decide, h1, h2⟩
  · exact hm
  all_goals omega

set_option maxHeartbeats 8000000 in
/-- The new head is read: another application, or the dispatch. -/
theorem r_next (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (g : G W) (f x : Handle) (A' : Area) (w' : HW) :
    (cuts L hs K C wm n y R ra t b M n₀).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) (.next g f x A' w') := by
  xenter hk
  obtain ⟨⟨⟨q₀, h⟩, hms, hv, hr, hbx, h12, h8, ha0⟩, h13, hst, hhw, hA, hnt⟩ := hpre
  have hok := h.rep.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hf1, -, hlf, -, -⟩ := nodeApp hok hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htf, hspf, hf32⟩ := nodeTag hok hvf
  have hf64 := ofNat64_toNat hf32
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact h.acc.1.2.1
  have hd : ∀ q, Rg t b q → q.regs.rbx.toBitVec = BitVec.ofNat 64 f → q.regs.r13.toBitVec = slotAt b (g.s.a - 1) → q.regs.r12.toBitVec = slotAt b g.s.e →
      Did L K C wm n y t b .ldisp g .ldisp ⟨{ g.s with A := A', a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, w'⟩ q := fun q hq h1 h2 h3 =>
    Did.same (.inr rfl) h hq hst ⟨h1, h2, h3, trivial⟩ hhw hlf hA (Nat.le_refl _) hnt
  simp only [Mem, G.put, KCells, StoreCells2] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 2
  refine wpS_rbx (v := BitVec.ofNat 64 f) ?_ ?_
  · rw [hbx']; exact zext hf1
  xrun hk
  ·
    rename_i htag
    rw [hf64, tag8 (by decide), htf] at htag
    obtain ⟨f', x', rfl⟩ := isApp htag
    have hmm := (Did.out keeps falls h (hd { s with regs := { s.regs with rbx := ⟨BitVec.ofNat 64 f⟩ } } ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩ rfl h13 h12)).2
    dsimp only at hmm
    xcut (.appL ⟨{ g.s with A := A', a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, w'⟩ f' x')
    · refine ⟨(Did.out keeps falls h (hd _ ?_ ?_ ?_ ?_)).1, by omega, hvf, h8⟩
      · exact ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩
      · rfl
      · exact h13
      · exact h12
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm
    all_goals omega
  ·
    refine exit_out (exit_lab keeps falls h hms .ldisp rfl (fun m' hm' => ?_))
    refine ⟨⟨{ g.s with A := A', a := g.s.a - 1, t := f }, g.σ, g.x, g.φ, w'⟩, hd _ ?_ ?_ ?_ ?_, ?_⟩
    · exact ⟨hr.rbp, hr.rsp, hr.df, hr.r14, hr.r15⟩
    · rfl
    · exact h13
    · exact h12
    · simp only [Mem, KCells, StoreCells2]
      rw [← h15s]
      xsep hm'

end

end ConLecheX86.F2.Prove.Head.ArmLapp
