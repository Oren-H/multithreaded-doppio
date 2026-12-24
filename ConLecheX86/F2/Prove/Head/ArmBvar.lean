import ConLecheX86.F2.Prove.Head.ArmCuts
import ConLecheX86.F2.Prove.Head.Ends

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmBvar

open WmCode

/-- The text of the arm. -/
def code : Program := r11 ++ r12

/-- The blocks in front. -/
def upTo : Program := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10

set_option maxRecDepth 20000 in
/-- The arm stands in the machine's text. -/
theorem code_split : code_wm_run =
    upTo ++ (code ++ (
    r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++
    r33 ++ r34 ++ r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++ r52 ++
    r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++ r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ r71 ++ r72 ++
    r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++ r85 ++ r86 ++ r87 ++ r88 ++ r89 ++ r90 ++ r91 ++ r92 ++
    r93 ++ r94 ++ r95 ++ r96 ++ r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++ r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109 ++ r110 ++ r111 ++
    r112 ++ r113 ++ r114 ++ r115 ++ r116 ++ r117 ++ r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
  unfold code_wm_run
  rw [← upTo]
  simp only [code, ← List.append_assoc]

theorem infix_code [XHost] {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt code k' := by
  rw [code_split] at hk
  exact ⟨_, hk.append_right.append_left⟩

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
variable {M : Except Stop ((Handle × Bool) × RState)} {n₀ : Nat}
variable {post : MachineState → Prop} {i : Nat}

/-- What the variable's slot is, behind either dispatch. -/
theorem slot_of {P : WmP} {st : Store} (hwf : st.WF) {l : Lab} (hl : l = .disp ∨ l = .ldisp) {s : MS} (h : Safe P st l s) {j : Nat}
    (hv : st.viewE? s.t = some (.bvar j)) : j + 1 ≤ s.e ∧ s.e - 1 - j < 1024 ∧
      ∃ X, SlotR GdS (LvS P.fe) st s.A s.sb (placeLo s.mode) s.A.nx (s.e - 1 - j) X := by
  have key : ∀ L, HeadR P.fe st s.sb L s → j + 1 ≤ s.e ∧ s.e - 1 - j < 1024 ∧
      ∃ X, SlotR GdS (LvS P.fe) st s.A s.sb (placeLo s.mode) s.A.nx (s.e - 1 - j) X := by
    rintro L ⟨T, T', V, X, h1, h2, h3, h4, h5, -⟩
    have hb : T.bvarBound ≤ V.length := by
      rw [← (relOK_safe P.fe).range h3]; exact bounded_iff.mp ((relOK_safe P.fe).bound h4)
    have hr : st.lbr s.t = min (j + 1) satLbr := by simp only [Store.lbr, ConLecheX86.Link.hdrD_of_viewE hwf hv, hdrOf, lbrSucc]
    have hr2 : st.lbr s.t = T.bvarBound := (ConLecheX86.Link.lbr_spec hwf h1).2 h2
    have hj : j < V.length := by omega
    obtain ⟨g1, g2, g3⟩ := EnvR.get h5 (List.getElem?_eq_getElem hj)
    refine ⟨by omega, ?_, _, g3⟩
    cases g3 <;> assumption
  rcases hl with rfl | rfl
  · exact key _ h.at'
  · exact key _ h.at'.1

/-- The arm's one cut. -/
def cuts (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) : Cuts Unit where
  lab | () => "wm_run__bvar"
  pre | () => fun q => Rg t b q ∧ q.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ q.regs.r13.toBitVec = slotAt b g.s.a ∧ q.regs.r12.toBitVec = slotAt b g.s.e
  mem | () => fun _ => SepProp.Satisfies (Mem y R ra t b g)
  meas | () => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_bvar (hk : XInfixAt code i) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) {l : Lab} (hl : l = .disp ∨ l = .ldisp) {g : G W}
    {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀) (hms : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) {j : Nat} (hv : g.σ.store.viewE? g.s.t = some (.bvar j)) :
    (cuts y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) () := by
  xenter hk
  obtain ⟨hr, hbx, h13, h12⟩ := hpre
  obtain rfl := hr.rbp
  have hlr : l ≠ .round := by rcases hl with rfl | rfl <;> decide
  have hac := h.run.acc
  have hok := h.rep.1
  have hWr := hac.1
  have hRd := RdOK.of_wr hWr
  have hwA := h.safe.wf
  have h15s : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h.run.h15
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15s]; exact h.acc.1.2.1
  obtain ⟨htg, hsp3, ht32⟩ := nodeTag hok hv
  obtain ⟨hj, hspj⟩ := nodeBvar hok hv
  have hbx' : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, ofNat64_toNat ht32]
  obtain ⟨hje, hi24, X, hslot⟩ := slot_of hok.wf hl h.safe hv
  have hstep : wmStepF2 L (runP K C n y) l g.s g.σ = rBvar g.s j g.σ := by
    rcases hl with rfl | rfl
    · exact step_disp hv
    · exact step_ldisp hv
  have hp1 := ptrIdx_var h12 hje
  have ha1 := RdOK.of_wr (slot_wr hac hi24 (IsSlot.idx hp1))
  have ha2 := RdOK.of_wr (slot2_wr hac hi24 (IsSlot2.idx hp1))
  have hhv : ∀ {v : Nat}, v < 2 ^ 32 → BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := fun hv => zext (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv)
  simp only [Mem, KCells, StoreCells2, HwC] at hmem ⊢
  rw [← h15s] at hmem ⊢
  xstep 3
  refine wpS_rcx (v := -BitVec.ofNat 64 j) ?_ ?_
  · rw [hbx']; exact congrArg (fun z => -z) hj
  xstep 3
  ·
    rename_i hz
    have hh0 : g.s.A.h (g.s.e - 1 - j) ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have hst := hstep.trans (rBvar_h hh0)
    have hlv : LiveE g.σ.store (g.s.A.h (g.s.e - 1 - j)) := by
      cases hslot with
      | node _ _ h1 _ => exact live_of_dec (by rw [h1]; rfl)
      | rcd _ h1 _ _ _ => exact absurd h1 hh0
    refine exit_out (exit_lab keeps falls h hms .disp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same hl h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hhv (Area.h_lt _ _), h13, h12, trivial⟩
      (h.hw.next hl rfl (h.hw.sb hlr) (h.hw.nx hlr) rfl (.inl (h.hw.c_eq hl)) (by intro h; cases h)) hlv (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  rename_i hz
  have hh0 : g.s.A.h (g.s.e - 1 - j) = 0 := by
    have := congrArg BitVec.toNat hz; rw [Area.h_val] at this; exact this
  obtain ⟨o, ho⟩ : ∃ o, o = g.s.A.p (g.s.e - 1 - j) := ⟨_, rfl⟩
  have hrec : RecR GdS (LvS (runP K C n y).fe) g.σ.store g.s.A g.s.sb (placeLo g.s.mode) o X := by
    rw [ho]
    cases hslot with
    | node _ h1 _ _ => exact absurd hh0 h1
    | rcd _ _ _ _ h1 => exact h1
  obtain ⟨e', hmade, hlt, htop, hlrh⟩ : ∃ e', g.s.A.Made o ∧ LiveE g.σ.store (g.s.A.rt o) ∧ g.s.A.rtop o = Area.off e' ∧
      (g.s.A.rh o ≠ 0 → LiveE g.σ.store (g.s.A.rh o)) := by
    cases hrec with
    | @mk _ e' T T' V h1 h2 _ _ h5 _ _ h8 =>
      exact ⟨e', h1, live_of_dec (by rw [h2]; rfl), h5, fun h0 => live_of_dec (by rw [h8 h0]; rfl)⟩
  have hrI := RecIn.of_made hwA hmade
  have ho32 : o < 2 ^ 32 := by have := hrI.hi; omega
  have hp2 : PtrRec s.regs.rbp.toBitVec (BitVec.ofNat 64 o) s.regs.rbp.toBitVec o := ⟨rfl⟩
  have ha3 := RdOK.of_wr (rec_wr (m := 4) hac hrI (by omega) (IsRec.w0 hp2))
  have ha4 := RdOK.of_wr (rec_wr (m := 4) hac hrI (by omega) (IsRec.w1 hp2))
  have ha5 := RdOK.of_wr (rec_wr (m := 8) hac hrI (by omega) (IsRec.w2 hp2))
  have hrh := Area.r_lt g.s.A o 2
  have hrl := Area.r_lt g.s.A o 3
  have htop' : (BitVec.setWidth 64 (BitVec.ofNat 32 (g.s.A.r o 1))) = BitVec.ofNat 64 (Area.off e') := by
    rw [hhv (Area.r_lt _ _ _)]; exact congrArg _ htop
  have h12n : BitVec.setWidth 64 (BitVec.ofNat 32 (g.s.A.r o 1)) + s.regs.rbp.toBitVec = slotAt s.regs.rbp.toBitVec e' := by
    rw [htop', BitVec.add_comm]; rfl
  have h12n' : s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (g.s.A.r o 1)) = slotAt s.regs.rbp.toBitVec e' := by rw [BitVec.add_comm]; exact h12n
  xstep 1
  refine wpS_rcx (v := BitVec.ofNat 64 o) ?_ ?_
  · rw [ho]; exact hhv (Area.p_lt _ _)
  xrun hk
  ·
    rename_i hz1
    have hz1' := congrArg BitVec.toNat hz1
    simp only [BitVec.toNat_ofNat] at hz1'
    have h2 : g.s.A.rh (g.s.A.p (g.s.e - 1 - j)) = 0 := by rw [← ho]; show g.s.A.r o 2 = 0; omega
    have h3 : g.s.A.rl (g.s.A.p (g.s.e - 1 - j)) = 0 := by rw [← ho]; show g.s.A.r o 3 = 0; omega
    have hst := hstep.trans (rBvar_rec hh0 h2 h3)
    rw [← ho, htop, Area.ix_off] at hst
    refine exit_out (exit_lab keeps falls h hms .disp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same hl h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hhv (Area.r_lt _ _ _), h13, h12n', trivial⟩
      (h.hw.next hl rfl (h.hw.sb hlr) (h.hw.nx hlr) rfl (.inl (h.hw.c_eq hl)) (by intro h; cases h)) hlt (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  ·
    rename_i hz1 _ hz2
    have hrh0 : g.s.A.r o 2 ≠ 0 := by
      intro h0
      rw [h0] at hz2
      have : BitVec.setWidth 32 (BitVec.ofNat 64 (0 + 4294967296 * g.s.A.r o 3)) = 0#32 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [this] at hz2; simp at hz2
    have hst := hstep.trans (rBvar_rh hh0 (by rw [← ho]; exact hrh0))
    rw [← ho] at hst
    have hebx : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (g.s.A.r o 2 + 4294967296 * g.s.A.r o 3))) = BitVec.ofNat 64 (g.s.A.r o 2) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    refine exit_out (exit_lab keeps falls h hms .disp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, g.w⟩, Did.same hl h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hebx, h13, h12, trivial⟩
      (h.hw.next hl rfl (h.hw.sb hlr) (h.hw.nx hlr) rfl (.inl (h.hw.c_eq hl)) (by intro h; cases h)) (hlrh hrh0) (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'
  ·
    rename_i hz1 _ hz2 _ _
    have hz2' := congrArg BitVec.toNat hz2
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hz2'
    have h2 : g.s.A.r o 2 = 0 := by omega
    have h3 : g.s.A.r o 3 ≠ 0 := by
      intro h0
      rw [h2, h0] at hz1; simp at hz1
    have hst := hstep.trans (rBvar_recL hh0 (by rw [← ho]; exact h2) (by rw [← ho]; exact h3))
    rw [← ho, htop, Area.ix_off] at hst
    have hL : BitVec.ofNat 64 (g.s.A.r o 2 + 4294967296 * g.s.A.r o 3) >>> 32 = BitVec.ofNat 64 (g.s.A.r o 3) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    refine exit_out (exit_lab keeps falls h hms .ldisp rfl (fun m' hm' => ?_))
    refine ⟨⟨_, g.σ, g.x, g.φ, { g.w with l := BitVec.ofNat 64 (g.s.A.r o 2 + 4294967296 * g.s.A.r o 3) >>> 32 }⟩, Did.same hl h ⟨rfl, hr.rsp, hr.df, hr.r14, hr.r15⟩ hst ⟨hhv (Area.r_lt _ _ _), h13, h12n', trivial⟩
      (h.hw.next hl rfl (h.hw.sb hlr) (h.hw.nx hlr) rfl (.inl (h.hw.c_eq hl)) (fun _ => by rw [hL]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; show g.s.A.r o 3 % 2 ^ 64 % 2 ^ 32 = g.s.A.r o 3 % 2 ^ 32; omega)) hlt (fun _ _ _ => rfl) (Nat.le_refl _) rfl, ?_⟩
    simp only [Mem, KCells, StoreCells2, HwC]
    rw [← h15s]
    xsep hm'

/-- **The variable's arm**, behind either dispatch. -/
theorem arm_bvar {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (lv : Bool) (j : Nat) (g : G W) :
    (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Region post (.arm lv (.bvar j) g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨k', hk'⟩ := infix_code hk
  have hl : armL lv = .disp ∨ armL lv = .ldisp := by cases lv <;> simp [armL]
  have hh : s.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t ∧ s.regs.r13.toBitVec = slotAt b g.s.a ∧ s.regs.r12.toBitVec = slotAt b g.s.e := by
    have h1 := h.head
    cases lv <;> exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  have hr := (cuts y R ra t b g).runs_label (post := (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post (wmMeas g.σ.store g.φ (armL lv) g.s - 1))
    (fun _ => r_bvar hk' keeps falls hl h (by omega) hv) () (l := "wm_run__bvar") rfl (s := { s with dmem := m })
    ⟨⟨h.rbp, h.rsp, h.df, h.r14, h.r15⟩, hh.1, hh.2.1, hh.2.2⟩ hmem
  cases lv <;> exact hr

end

end ConLecheX86.F2.Prove.Head.ArmBvar
