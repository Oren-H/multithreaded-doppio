import ConLecheX86.F2.Prove.Head.ArmAskRun
import ConLecheX86.F2.Prove.Head.Rounds
import ConLecheX86.F2.Prove.Head.RegStated
import ConLecheX86.F2.Prove.Head.FrBase
import ConLecheX86.F2.Prove.Head.RPkHead
import ConLecheX86.F2.Prove.Head.Way
import ConLecheX86.F2.Prove.Head.AskStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode

/-- The blocks in front. -/
def upToAsk : Program := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r14a

set_option maxRecDepth 20000 in
/-- The question stands in the machine's text. -/
theorem infix_ask [XHost] {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt Ask.code k' := by
  have h : code_wm_run = upToAsk ++ (Ask.code ++ (r15 ++ r16 ++ r17 ++
    r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++
    r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++
    r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++ r64 ++ r65 ++ r66 ++ r67 ++ r68 ++
    r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++ r85 ++
    r86 ++ r87 ++ r88 ++ r89 ++ r90 ++ r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96 ++ r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++
    r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109 ++ r110 ++ r111 ++ r112 ++ r113 ++ r114 ++ r115 ++ r116 ++ r117 ++
    r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
    unfold code_wm_run
    rw [← upToAsk]
    simp only [← List.append_assoc]
  rw [h] at hk
  exact ⟨_, hk.append_right.append_left⟩

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {wm : WMem (KView.withEnv W)}
  {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {M : Except Stop ((Handle × Bool) × RState)}

/-- What the registers hold behind the look at the kept value `V`. -/
structure RegsV (b : BitVec 64) (s : MS) (V : Handle) (q : MachineData) : Prop where
  rbx : q.regs.rbx.toBitVec = BitVec.ofNat 64 s.t
  r13 : q.regs.r13.toBitVec = slotAt b s.a
  r12 : q.regs.r12.toBitVec = slotAt b s.e
  rax : q.regs.rax.toBitVec = BitVec.ofNat 64 V

/-! ## `wm_run__asked` -/

omit [XHost] in
/-- A node with the tag 6 is a lambda. -/
theorem lam_tag6 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 6#8) : ∃ ty bd, v = .lam ty bd := by
  have h2 := (tag8_of hok hv).symm.trans ht
  cases v <;> first | exact ⟨_, _, rfl⟩ | (exfalso; revert h2; simp [tagOf])

set_option maxHeartbeats 4000000 in
/-- **From `wm_run__asked`.** -/
theorem asked_runs {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y))
    {post : MachineState → Prop} {n₀ : Nat} {c us V : Handle} {g g1 : G W} {q₀ q : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀)
    (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (w : Way wm y t b g g1 q) (hh : HwOK (runP K C n y) b .disp g1.s g1.w) (hu : g1.s.u ≤ 4096)
    (hvt : g1.σ.store.viewE? g1.s.t = some (.const c us)) (hlv : LiveE g1.σ.store V)
    (hstep : wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok (if g1.s.u = 0 then (.lim, g1.s) else (.disp, { g1.s with t := V, u := g1.s.u - 1 }), g1.σ))
    (hr : RegsV b g1.s V q) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__asked") q (SepProp.Satisfies (Mem y R ra t b g1)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  obtain ⟨vn, hvn⟩ := Option.isSome_iff_exists.mp hlv
  obtain ⟨-, -, -, hVend, hV32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 w.rep.1 hvn
  have hr15 : q.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  have hrB : RdOK q.regs.r15.toBitVec (4 * g1.x.img.us.length) := by rw [hr15]; exact (KAcc.of_geom h.acc w.geom).1.2.1
  obtain rfl := w.rbp
  have hacb : WrOK q.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hVn : (BitVec.ofNat 64 V).toNat = V := by rw [BitVec.toNat_ofNat]; lia
  have eV : BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec) = BitVec.ofNat 64 V := by
    rw [hr.rax]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hVn]; lia
  have hVl : (BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec)).toNat < g1.x.img.us.length := by
    rw [eV, hVn]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Node.units_pos _)) hVend
  have hwu : g1.w.u = BitVec.ofNat 64 g1.s.u := (hh.u (by decide)).resolve_right (fun x => absurd x.1 (by decide))
  have hun : (BitVec.ofNat 64 g1.s.u).toNat = g1.s.u := by rw [BitVec.toNat_ofNat]; lia
  have hlt : LiveE g1.σ.store g1.s.t := by unfold ConLecheX86.Prove.F7.LiveE; rw [hvt]; rfl
  have hdid : ∀ (l' : Lab) (s' : MS) (w' : HW) (q' : MachineData), q'.regs.rbp = q.regs.rbp → q'.regs.rsp = q.regs.rsp → q'.df = q.df → q'.regs.r14 = q.regs.r14 →
      q'.regs.r15 = q.regs.r15 → wmStepF2 L (runP K C n y) .disp g.s g.σ = .ok ((l', s'), g1.σ) → LiveE g1.σ.store s'.t →
      HeadRegs q.regs.rbp.toBitVec g1.σ.store g1.x.env (runP K C n y) l' s' q' → HwOK (runP K C n y) q.regs.rbp.toBitVec l' s' w' →
      s'.A = g1.s.A → s'.sb = g1.s.sb → w'.nt = g1.w.nt → Did L K C wm n y t q.regs.rbp.toBitVec .disp g l' { g1 with s := s', w := w' } q' :=
    fun l' s' w' q' e1 e2 e3 e4 e5 g1' g2 g3 g4 e6 e7 e8 =>
      Way.did (g' := { g1 with s := s', w := w' }) (w.upd s' w' e1 e2 e3 e4 e5 (by rw [e6, e7, e8]; exact w.note)) (by decide) (by decide) g1' g2 g3 g4
  simp only [Mem, HwC, KCells, StoreCells2] at hm0
  rw [← hr15] at hm0
  xgoto hc hm0
  xrun hc stops ["wm_run__c_lim", "wm_run__lam", "wm_run__disp"]
  ·
    rename_i hz
    rw [hwu] at hz
    have hu1 : g1.s.u = 0 := by
      simp only [BitVec.ult, decide_eq_true_eq, hun] at hz
      have e1 : (1#64).toNat = 1 := rfl
      lia
    rw [ite_eq_left hu1] at hstep
    refine exit_lab hk hf h hm .lim rfl (fun m hmm => ⟨{ g1 with s := g1.s, w := { g1.w with u := -1#64 } }, ?_, ?_⟩)
    · refine hdid .lim _ _ _ rfl rfl rfl rfl rfl hstep hlt ⟨hr.rbx, hr.r13, hr.r12, trivial⟩ ?_ rfl rfl rfl
      exact { d := hh.d, want := hh.want, sn := hh.sn, i := hh.i, mode := hh.mode, rk := hh.rk, sb := fun _ => hh.sb (by decide),
              nx := fun _ => hh.nx (by decide), c := fun _ => .inl ((hh.c (by decide)).resolve_right (fun x => x.1)),
              u := fun _ => .inr ⟨rfl, hu1, rfl⟩, l := fun e => absurd e (by decide) }
    · show SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec _) m
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      rw [hwu, hu1, show BitVec.ofNat 64 0 - 1#64 = -1#64 from by decide] at hmm
      xsep hmm
  all_goals
    have hu1 : 1 ≤ g1.s.u := by
      have hz : g1.w.u.ult 1#64 = false := by assumption
      rw [hwu] at hz
      simp only [BitVec.ult, decide_eq_false_iff_not, hun, Nat.not_lt] at hz
      have e1 : (1#64).toNat = 1 := rfl
      lia
    rw [ite_eq_right (by lia)] at hstep
    have eu : g1.w.u - 1#64 = BitVec.ofNat 64 (g1.s.u - 1) := by
      rw [hwu]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hun]; simp only [BitVec.toNat_ofNat]; lia
    have hhw : HwOK (runP K C n y) q.regs.rbp.toBitVec .disp { g1.s with t := V, u := g1.s.u - 1 } { g1.w with u := BitVec.ofNat 64 (g1.s.u - 1) } :=
      { d := hh.d, want := hh.want, sn := hh.sn, i := hh.i, mode := hh.mode, rk := hh.rk, sb := hh.sb, nx := hh.nx,
        c := hh.c, u := fun _ => .inl rfl, l := fun e => absurd e (by decide) }
  ·
    have ht6 : BitVec.setWidth 8 (g1.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rax.toBitVec)).toNat 0#32) = 6#8 := by assumption
    rw [eV, hVn] at ht6
    obtain ⟨ty, bd, rfl⟩ := lam_tag6 w.rep.1 hvn ht6
    refine exit_arm hk hf h hm false (.lam ty bd) rfl rfl
      (fun m hmm => ⟨{ g1 with s := { g1.s with t := V, u := g1.s.u - 1 }, w := { g1.w with u := BitVec.ofNat 64 (g1.s.u - 1) } }, ?_, hvn, ?_⟩)
    · exact hdid .disp _ _ _ rfl rfl rfl rfl rfl hstep hlv ⟨eV, hr.r13, hr.r12, trivial⟩ hhw rfl rfl rfl
    · show SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec _) m
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      rw [eu] at hmm
      xsep hmm
  ·
    refine exit_lab hk hf h hm .disp rfl
      (fun m hmm => ⟨{ g1 with s := { g1.s with t := V, u := g1.s.u - 1 }, w := { g1.w with u := BitVec.ofNat 64 (g1.s.u - 1) } }, ?_, ?_⟩)
    · exact hdid .disp _ _ _ rfl rfl rfl rfl rfl hstep hlv ⟨eV, hr.r13, hr.r12, trivial⟩ hhw rfl rfl rfl
    · show SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec _) m
      simp only [Mem, HwC, KCells, StoreCells2]
      rw [← hr15]
      rw [eu] at hmm
      xsep hmm

omit [XHost] in
/-- The arguments' bytes. -/
theorem args_bytes (b : BitVec 64) {a sb : Nat} (h : a ≤ sb) (hb : sb ≤ 1024) : slotAt b sb - slotAt b a = BitVec.ofNat 64 (4 * (sb - a)) := by
  unfold slotAt Area.off
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-! ## What the loops want -/

omit [XHost] in
/-- The arguments' slots: a record in the area, its node a live one where it has been built. -/
theorem slots_of {fe : EnvV} {st : Store} {A : Area} {lo bt a sb : Nat} {Xs : List ConLeche.Expr} (hA : A.Wf)
    (h : ArgsR GdS (LvS fe) st A lo bt A.nx sb a Xs) : Ask.Slots st A a (sb - a) := by
  obtain ⟨h1, h2⟩ := h.slots
  have key : ∀ i, i < sb - a → ∃ X, SlotR GdS (LvS fe) st A lo bt A.nx (a + i) X := fun i hi => ⟨_, h2 i (by lia)⟩
  constructor
  · intro i hi h0
    obtain ⟨X, hX⟩ := key i hi
    cases hX with
    | node _ g _ _ => exact absurd h0 g
    | rcd _ _ _ _ g => obtain @⟨_, _, _, _, _, gm, _⟩ := g; exact RecIn.of_made hA gm
  · intro i hi hn
    obtain ⟨X, hX⟩ := key i hi
    unfold Area.nodeOf at hn ⊢
    cases hX with
    | node _ g gd _ => rw [ite_eq_right g]; exact live_of_dec (by rw [gd]; rfl)
    | rcd _ g _ _ gr =>
      rw [ite_eq_left g] at hn ⊢
      obtain @⟨_, _, _, _, _, _, _, _, _, _, _, _, gb⟩ := gr
      exact live_of_dec (by rw [gb hn]; rfl)

/-- The term under way: its handle, and where the text finds it. -/
theorem term_at {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M .disp g q₀) (hm1 : g.s.mode ≠ 1) :
    ∃ e, askTerm g.s g.σ = .ok (e, g.σ) ∧ Ask.TermAt g.s.A g.x.img g.w e ∧ (e ≠ 0 → LiveE g.σ.store e) := by
  have hmw := h.hw.mode
  have hrk := h.hw.rk.2 hm1
  by_cases h0 : g.s.mode = 0
  · refine ⟨g.s.e0, by unfold askTerm; rw [ite_eq_left h0]; rfl, ⟨fun _ => ?_, fun hn => absurd (by rw [hmw, h0]) hn⟩, h.safe.run0⟩
    rw [hrk, BitVec.toNat_ofNat]
    by_cases he : g.s.e0 = 0
    · rw [he]
    · obtain ⟨-, -, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 (h.safe.run0 he)
      exact Nat.mod_eq_of_lt h32
  · obtain ⟨k1, -, ⟨S, i, x, hv⟩, -⟩ := h.safe.fr.inv (show 1 < g.s.mode by lia)
    obtain ⟨h8, -, hu3, -, -, hx32, -⟩ := proj_words h.rep.1 hv
    obtain ⟨-, -, hxl⟩ := ConLecheX86.Prove.F7.WhnfCore.proj_kids h.rep.1.wf hv
    have hlt : g.s.mode < 2 ^ 64 := by have := k1.hi; have := h.safe.wf.hi; simp only [Area.recHi] at this; lia
    refine ⟨x, ?_, ⟨fun hz => ?_, fun _ => ⟨g.s.mode, hmw, RecIn.of_made h.safe.wf k1, ?_, ?_⟩⟩, fun _ => hxl⟩
    · have hK : frameK g.s g.σ = .ok ((S, i, x), g.σ) := by unfold frameK; rw [runBind (ConLecheX86.Link.Red.view_ok.2 ⟨hv, rfl⟩)]; rfl
      unfold askTerm
      rw [ite_eq_right h0, runBind hK]; rfl
    · rw [hmw] at hz
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact absurd this h0
    · exact Nat.lt_of_lt_of_le (show g.s.A.fK g.s.mode + 3 < g.s.A.fK g.s.mode + 8 from Nat.add_lt_add_left (by decide) _) h8
    · show (g.x.img.us.getD (g.s.A.fK g.s.mode + 3) 0#32).toNat = x
      rw [hu3, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx32

/-- What the text has done does not read the memory. -/
theorem Did.mem {l l' : Lab} {g g' : G W} {q : MachineData} (h : Did L K C wm n y t b l g l' g' q) (m : DataMem) : Did L K C wm n y t b l g l' g' { q with dmem := m } :=
  ⟨h.step, h.live, h.paid, h.round, h.rbp, h.rsp, h.df, h.r14, h.r15, by have := h.head; cases l' <;> exact this, h.hw, h.note, h.rep, h.geom, h.ext, h.fuel, h.pads⟩

/-! ## `wm_run__ask` -/

omit [XHost] in
/-- A frame's place is a small number. -/
theorem mode_small {fe : EnvV} {st : Store} {A : Area} {k m : Nat} (hA : A.Wf) (h : FrR fe st A k m) : m < 2 ^ 32 := by
  cases h with
  | none h => lia
  | frame _ h _ _ _ _ _ _ _ _ _ _ _ => have := h.hi; have := hA.hi; unfold Area.recHi at *; lia

set_option maxHeartbeats 16000000 in
/-- **From `wm_run__ask`**, the value `V` kept at the constant at the head in `rax`. -/
theorem ask_first {k : Nat} (hc : XInfixAt code_wm_run k) (hk : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y)) (hcal : Callees W K C lr wm n y)
    (hwA : AskFree hs wm) {post : MachineState → Prop} (hpost : EndsAt t R post) {n₀ : Nat} {c us V : Handle} {g : G W} {q₀ q : MachineData}
    (h : Facts L hs K C wm n y t b M .disp g q₀) (hm : wmMeas g.σ.store g.φ .disp g.s ≤ n₀ + 1) (hv : g.σ.store.viewE? g.s.t = some (.const c us))
    (hlv : LiveE g.σ.store V) (hc4 : g.s.c < 4089) (hA : askOn (runP K C n y) g.s = true → AskAt (runP K C n y) g.s g.σ c us V)
    (hoff : askOn (runP K C n y) g.s = false → wmStepF2 L (runP K C n y) .disp g.s g.σ = rKept g.s V g.σ)
    (hr : RegsV b g.s V q) (w : Way wm y t b g g q) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__ask") q (SepProp.Satisfies (Mem y R ra t b g)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have h14 : q.regs.r14.toBitVec = y.S := by rw [w.r14]; exact h.run.h14
  have h15 : q.regs.r15.toBitVec = y.B := by rw [w.r15]; exact h.run.h15
  obtain ⟨Rest, hR⟩ := kcells_ovl (W := W) y.S y.B g.x
  obtain rfl := w.rbp
  have hacb : WrOK q.regs.rbp.toBitVec 24880 := h.run.acc.1
  have hwS : WrOK q.regs.r14.toBitVec 4096 := h14 ▸ h.acc.1.1
  have hsa := h.safe.a
  have hsb : g.s.sb ≤ 1024 := h.safe.sb
  have hab : g.w.sb - q.regs.r13.toBitVec = BitVec.ofNat 64 (4 * (g.s.sb - g.s.a)) := by
    rw [h.hw.sb (by decide), hr.r13]; exact args_bytes _ hsa hsb
  have habn : (BitVec.ofNat 64 (4 * (g.s.sb - g.s.a))).toNat = 4 * (g.s.sb - g.s.a) := by rw [BitVec.toNat_ofNat]; lia
  have hmw := h.hw.mode
  have hm1 := hm0
  simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR] at hm1
  rw [← h15, ← h14] at hm1
  have hno : ∀ q' : MachineData, q'.regs.rbp = q.regs.rbp → q'.regs.rsp = q.regs.rsp → q'.df = q.df → q'.regs.r14 = q.regs.r14 → q'.regs.r15 = q.regs.r15 →
      q'.regs.rbx = q.regs.rbx → q'.regs.r13 = q.regs.r13 → q'.regs.r12 = q.regs.r12 → q'.regs.rax = q.regs.rax → askOn (runP K C n y) g.s = false →
      ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀)) (Kraken.Labels.label! "wm_run__asked") q'
        (SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g)) := fun q' e1 e2 e3 e4 e5 e6 e7 e8 e9 hon =>
    asked_runs hc hk hf h hm (w.upd g.s g.w e1 e2 e3 e4 e5 w.note) h.hw h.safe.u hv hlv ((hoff hon).trans (rKept_eq _ _ _))
      ⟨by rw [e6]; exact hr.rbx, by rw [e7]; exact hr.r13, by rw [e8]; exact hr.r12, by rw [e9]; exact hr.rax⟩
  have hback : ∀ m, SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g) m → SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec g) m := fun _ h => h
  have hoff' : ¬ (y.e = false ∧ y.fe.ovl.isEmpty = true ∧ 0 < g.s.sb - g.s.a ∧ g.s.sb - g.s.a ≤ 14 ∧ g.s.mode ≠ 1) → askOn (runP K C n y) g.s = false := fun hn => by
    cases hb : askOn (runP K C n y) g.s with
    | false => rfl
    | true =>
      unfold askOn at hb
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      exact absurd ⟨hb.1.1, hb.1.2, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩ hn
  obtain ⟨_, hka⟩ := infix_ask hc
  xgoto hka hm1
  xrun hka stops ["wm_run__asked", "wm_run__ask_h"]
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hno _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (hoff' fun hn => ?_))
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [hn.1] at hz; exact absurd hz (by decide)
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hno _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (hoff' fun hn => ?_))
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [(ovl_zero h.rep).2 hn.2.1] at hz; exact absurd hz (by decide)
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hno _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (hoff' fun hn => ?_))
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [hz, BitVec.sub_self] at hab
      have := congrArg BitVec.toNat hab
      rw [habn] at this
      have h0 : (0#64).toNat = 0 := rfl
      have := hn.2.2.1
      lia
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hno _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (hoff' fun hn => ?_))
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [hab, BitVec.ult, habn] at hz
      have hz : 56 < 4 * (g.s.sb - g.s.a) := of_decide_eq_true hz
      have := hn.2.2.2.1
      lia
  case ht =>
    rename_i hz
    refine ExitS_mono (fun m hm' => ?_) (hno _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (hoff' fun hn => ?_))
    · simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
    · rw [hmw] at hz
      have h1 := mode_small h.safe.wf h.safe.fr
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))] at this
      exact hn.2.2.2.2 this
  rename_i hz1 hz2 hz3 hz4 hz5
  have hk1 : 0 < g.s.sb - g.s.a := by
    rcases Nat.eq_zero_or_pos (g.s.sb - g.s.a) with h0 | h0
    · rw [h0] at hab
      have e : g.w.sb = q.regs.r13.toBitVec := by
        have e1 : g.w.sb - q.regs.r13.toBitVec = 0#64 := hab
        have e2 := BitVec.sub_add_cancel g.w.sb q.regs.r13.toBitVec
        rw [e1, BitVec.zero_add] at e2; exact e2.symm
      rw [e] at hz3; simp at hz3
    · exact h0
  have hk14 : g.s.sb - g.s.a ≤ 14 := by
    rw [hab, BitVec.ult, habn] at hz4
    have hz : ¬ 56 < 4 * (g.s.sb - g.s.a) := of_decide_eq_false hz4
    lia
  have hmne : g.s.mode ≠ 1 := fun e => by rw [hmw, e] at hz5; exact absurd hz5 (by decide)
  have hye : y.e = false := by
    cases he : y.e
    · rfl
    · rw [he] at hz1; exact absurd hz1 (by decide)
  have hon : askOn (runP K C n y) g.s = true := by
    unfold askOn
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨⟨hye, (ovl_zero h.rep).1 hz2⟩, hc4, hk1, hk14, hmne⟩
  have hAt := hA hon
  have hst : wmStepF2 L (runP K C n y) .disp g.s g.σ = rAsk (runP K C n y) g.s V g.σ := hAt.step
  obtain ⟨e, het, hT, hel⟩ := term_at h hmne
  obtain ⟨Xs, hargs⟩ := (h.safe.at'.hd h.rep.1.wf).2.argsR rfl
  have hcw : g.w.c = BitVec.ofNat 64 g.s.c := (h.hw.c (by decide)).resolve_right (fun x => x.1)
  have harea := fun (A' : Area) (o : Option (BitVec 64)) (hh : askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', o)) => by
    have := askHash_area g.σ.store g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) h.safe.wf (by show _ ≤ 1024; lia)
    rw [hh] at this; exact this
  have het' : ∀ A' o, askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', o) → askTerm { g.s with A := A' } g.σ = .ok (e, g.σ) :=
    fun A' o hh => (askTerm_area (harea A' o hh).2.1 g.σ).trans het
  have hgo : ∀ (A' : Area) (o : Option (BitVec 64)) (σ' : RState) (x' : KImg (KView.withEnv W)),
      askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', o) → σ'.store = g.σ.store → KRep (KView.withEnv W) y.fe x' σ' →
      KGeom (KView.withEnv W) g.x x' → KPadsKept g.σ.store g.σ.store g.x.img x'.img → wm.gen x'.kept = wm.gen g.x.kept → wm.walk x'.kept = wm.walk g.x.kept →
      rAsk (runP K C n y) g.s V g.σ = rKept { g.s with A := A' } V σ' → ∀ q' : MachineData, Ask.KpA q q' →
      (q'.dmem ⊨ Mem y R ra t q.regs.rbp.toBitVec { s := { g.s with A := A' }, σ := σ', x := x', φ := g.φ, w := g.w }) →
      Runs (Kraken.Labels.label! "wm_run__asked") q' ((cuts L hs K C wm n y R ra t q.regs.rbp.toBitVec M).Tgt post n₀) := by
    intro A' o σ' x' hh e1 e2 e3 e4 e5 e6 e7 q' hq hm'
    have hw := ask_way (φ' := g.φ) (q := q') h hh e1 (by rw [hq.rbp]) (by rw [hq.rsp]; exact w.rsp) (hq.df.trans w.df) (hq.r14.trans w.r14) (hq.r15.trans w.r15) e2 e3
      (Nat.le_refl _) e4 e5 e6
    exact asked_runs hc hk hf h hm hw (h.hw.area (harea A' o hh).2.2.1 g.w.nt) h.safe.u (by rw [e1]; exact hv) (by rw [e1]; exact hlv)
      (hst.trans (e7.trans (rKept_eq _ _ _))) ⟨by rw [hq.rbx]; exact hr.rbx, by rw [hq.r13]; exact hr.r13, by rw [hq.r12]; exact hr.r12, by rw [hq.rax]; exact hr.rax⟩
      q'.dmem hm'
  refine fun m hm' => ?_
  have hm2 : m ⊨ Mem y R ra t q.regs.rbp.toBitVec g := by
    simp only [Mem, HwC, KnotWords, ConLecheX86.Prove.F7.TowerCell, hR]; rw [← h15, ← h14]; exact hm'
  obtain ⟨-, -, -, -, ht32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 h.rep.1 hv
  have hbz : BitVec.setWidth 64 (BitVec.setWidth 32 q.regs.rbx.toBitVec) = BitVec.ofNat 64 g.s.t := by
    rw [hr.rbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hlt : LiveE g.σ.store g.s.t := by unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
  refine Ask.ask_runs (g := g) (hs := hs) (ng := 88) hka (by decide) hcal.get (fun a s h1 h2 => Or.inl (hpost a s h1 h2))
    ⟨h.run, rfl, w.rsp, w.df, w.r14, w.r15, h.rep, h.acc, h.fuel⟩
    ⟨h.safe.wf, h.run.acc, hk1, hk14, by lia, slots_of h.safe.wf hargs, hr.r13, hab, hab, hbz, rfl, rfl⟩ hT hcw h.safe.c hr.rbx hlt hel
    (fun A' o hh ho q' hq hmm => ?_) (fun A' x hh hf0 h0 hrb hg q' hq hmm => ?_) (fun A' x e₀ r x' hh hf0 h0 hrb hg hne hp hlr hcn' q' hq h1 h2 hmm => ?_)
    (fun A' x us hh hf0 h0 hrb hg hl hrep q' hq hmm => ?_) hm2
  ·
    exact hgo A' o g.σ g.x hh rfl h.rep (KGeom.refl _) (KPadsKept.refl _ _) rfl rfl (rAsk_no hh (het' A' o hh) ho) q'
      ⟨⟨hq.rbp, hq.rsp, hq.r12, hq.r14, hq.r15, hq.df⟩, hq.rax, hq.rbx, hq.r13⟩ hmm
  ·
    exact hgo A' (some x) g.σ g.x hh rfl h.rep (KGeom.refl _) (KPadsKept.refl _ _) rfl rfl (rAsk_self hh (het' A' _ hh) hf0 h0 hrb hg) q'
      ⟨⟨hq.rbp, hq.rsp, hq.r12, hq.r14, hq.r15, hq.df⟩, hq.rax, hq.rbx, hq.r13⟩ hmm
  ·
    have hw := ask_way (φ' := g.φ) (σ' := g.σ.asked) (x' := x') (q := q') h hh rfl (by rw [hq.rbp]) (by rw [hq.rsp]; exact w.rsp) (hq.df.trans w.df) (hq.r14.trans w.r14)
      (hq.r15.trans w.r15) hcn'.rep hcn'.geom (Nat.le_refl _) hcn'.pads hcn'.gen hcn'.walk
    have hd := hit_did h hAt hh (het' A' _ hh) hf0 h0 hrb hg hne hp hlr hw h1 h2 (by rw [hq.r12]; exact hr.r12)
    exact exit_lab hk hf h hm .stopT rfl (q := q') (A := SepProp.Satisfies (Mem y R ra t q.regs.rbp.toBitVec { Ask.withA g A' with x := x', σ := g.σ.asked })) 
      (fun m hmm => ⟨{ s := { g.s with A := A', t := r, a := g.s.sb }, σ := g.σ.asked, x := x', φ := g.φ, w := g.w }, hd.mem m, hmm⟩) q'.dmem hmm
  ·
    exact hgo A' (some x) (Ask.putA g.σ (askPlace x) ⟨g.s.t, e, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩) (hs.setAsks g.x us) hh rfl hrep ⟨Geom.refl _, W.tGeom_refl _, rfl, rfl, hs.geomA_set hl⟩ (KPadsKept.refl _ _) (hwA _ _).1 (hwA _ _).2
      (rAsk_new hh (het' A' _ hh) hf0 h0 hrb hg) q' ⟨⟨hq.rbp, hq.rsp, hq.r12, hq.r14, hq.r15, hq.df⟩, hq.rax, hq.rbx, hq.r13⟩ hmm

end ConLecheX86.F2.Prove.Head
