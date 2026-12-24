import ConLecheX86.F2.Prove.Head.ArmAskS

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords cStackSlack fuelTop)
open ConLecheX86.Hand.Kept.FrAsk (AskTab SlotAt PLACES PLACES_eq live_insert get_insert)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts)

namespace ConLecheX86.F2.Prove.Head.Ask

section
variable [XHost] {W : KView} {hs : W.Stk} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {g : G W} {q₀ : MachineData}
  {post : MachineState → Prop} {e ng : Nat}

/-- The ghost with another area. -/
def withA (g : G W) (A : Area) : G W := { g with s := { g.s with A := A } }

/-- The ghost with another area and the place `p` saying `a`; `us` are the table's words. -/
def putG (hs : W.Stk) (g : G W) (A : Area) (us : List (BitVec 32)) (p : Nat) (a : AskSlot) : G W := { g with s := { g.s with A := A }, x := hs.setAsks g.x us, σ := putA g.σ p a }

/-- **The two forms of the memory**: the head machine's at its cuts, and the question's, with one rest `F` for every area and all words of the table. -/
theorem mem_tab (hs : W.Stk) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) :
    ∃ F, (∀ A, Mem y R ra t b (withA g A) = TabMem (hs.askBase g.x) b A (hs.askWs g.x) (AskF y.S y.B b (hs.askBase g.x) g.x.img g.w F)) ∧
      ∀ A us p a, us.length = (hs.askWs g.x).length →
        Mem y R ra t b (putG hs g A us p a) = TabMem (hs.askBase g.x) b A us (AskF y.S y.B b (hs.askBase g.x) g.x.img g.w F) := by
  have e1 : ∃ F0, hs.kRestA y.S y.B g.x = (X86WP.Heap.pointsToWords32 y.B g.x.img.us ∗ F0) := by
    unfold KView.Stk.kRestA StoreCells2
    simp only [sepConj_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨F0, e1⟩ := e1
  refine ⟨F0 ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗ WFrame ra t ∗ R, fun A => ?_, fun A us p a hl => ?_⟩
  · show (KCells (KView.withEnv W) y.S y.B g.x ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC b g.w ∗ AreaC b A) ∗ (WFrame ra t ∗ R)) = _
    rw [hs.kcells_ask, e1]
    simp only [TabMem, AskF]
    ac_rfl
  · show (KCells (KView.withEnv W) y.S y.B (hs.setAsks g.x us) ∗ KnotWords y.S y.lim g.φ y.e ∗ memRegion y.lo ((t.regs.rsp.toBitVec - 40#64).toNat - y.lo.toNat) ∗
      (HwC b g.w ∗ AreaC b A) ∗ (WFrame ra t ∗ R)) = _
    rw [hs.kcells_setAsks hl, e1]
    simp only [TabMem, AskF]
    ac_rfl

omit [XHost] in
theorem KpH.kpA {s q : MachineData} (h : KpH s q) : KpA s q := ⟨⟨h.rbp, h.rsp, h.r12, h.r14, h.r15, h.df⟩, h.rax, h.rbx, h.r13⟩

omit [XHost] in
theorem KpE.trans {s r q : MachineData} (h1 : KpE s r) (h2 : KpE r q) : KpE s q :=
  ⟨h2.rbp.trans h1.rbp, h2.rsp.trans h1.rsp, h2.r12.trans h1.r12, h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.df.trans h1.df⟩

omit [XHost] in
theorem KpA.trans {s r q : MachineData} (h1 : KpA s r) (h2 : KpA r q) : KpA s q :=
  ⟨h1.toKpE.trans h2.toKpE, h2.rax.trans h1.rax, h2.rbx.trans h1.rbx, h2.r13.trans h1.r13⟩

/-- What holds at the cut holds at the question's labels, over any area. -/
theorem AtAsk.next {q : MachineData} (h : AtAsk hs y t b g q₀) (hk : KpE q₀ q) (A : Area) : AtAsk hs y t b (withA g A) q :=
  ⟨h.run, by rw [hk.rbp]; exact h.rbp, by rw [hk.rsp]; exact h.rsp, hk.df.trans h.df, hk.r14.trans h.r14, hk.r15.trans h.r15, h.rep, h.acc, h.fuel⟩

/-- **The question whole.** `e` is the term under way; the state is the constant `g.s.t` with the slots from `g.s.a` to `g.s.sb`. -/
theorem ask_runs {wm : WMem (KView.withEnv W)} {i : Nat} (hk : XInfixAt code i) (hng : ng + 80 ≤ cStackSlack)
    (hget : (asksGetK (KView.withEnv W) wm ng).Meets 0 (Kraken.Labels.label! "asks_get")) (hend : EndsAt t R post)
    (h : AtAsk hs y t b g q₀) (hR : ReadyH b g.s.A g.σ.store g.s.a (g.s.sb - g.s.a) g.w q₀ (BitVec.ofNat 64 g.s.t)) (hT : TermAt g.s.A g.x.img g.w e)
    (hcn : g.w.c = BitVec.ofNat 64 g.s.c) (hc1 : g.s.c ≤ 4096) (hbx : q₀.regs.rbx.toBitVec = BitVec.ofNat 64 g.s.t) (hlt : LiveE g.σ.store g.s.t)
    (hel : e ≠ 0 → LiveE g.σ.store e)
    (hno : ∀ A' o, askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', o) →
      (o = none ∨ ∃ x, o = some x ∧ (askFar x g.s.c = true ∨ e = 0 ∨ g.σ.store.resBit e = false)) →
      ∀ q, KpA q₀ q → (q.dmem ⊨ Mem y R ra t b (withA g A')) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hself : ∀ A' x, askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', some x) → askFar x g.s.c = false → e ≠ 0 → g.σ.store.resBit e = true →
      g.σ.hm.ask[askPlace x]? = some ⟨g.s.t, e, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩ →
      ∀ q, KpA q₀ q → (q.dmem ⊨ Mem y R ra t b (withA g A')) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hhit : ∀ A' x e₀ r x', askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', some x) → askFar x g.s.c = false → e ≠ 0 → g.σ.store.resBit e = true →
      g.σ.hm.ask[askPlace x]? = some ⟨g.s.t, e₀, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩ → e₀ ≠ e → probeU y.fe y.e .whnf e₀ g.σ = .ok (some r, g.σ) → LiveE g.σ.store r →
      Counted wm y.fe g.x x' g.σ → ∀ q, KpE q₀ q → q.regs.rbx.toBitVec = BitVec.ofNat 64 r → q.regs.r13.toBitVec = g.w.sb →
      (q.dmem ⊨ Mem y R ra t b { withA g A' with x := x', σ := g.σ.asked }) →
      Runs (Kraken.Labels.label! "wm_run__stop_t") q post)
    (hput : ∀ A' x us, askHash g.σ.store g.s.A g.s.a (g.s.sb - g.s.a) (BitVec.ofNat 64 g.s.t) = (A', some x) → askFar x g.s.c = false → e ≠ 0 → g.σ.store.resBit e = true →
      (∀ e₀, g.σ.hm.ask[askPlace x]? = some ⟨g.s.t, e₀, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩ → e₀ ≠ e ∧ probeU y.fe y.e .whnf e₀ g.σ = .ok (none, g.σ)) →
      us.length = (hs.askWs g.x).length → KRep (KView.withEnv W) y.fe (hs.setAsks g.x us) (putA g.σ (askPlace x) ⟨g.s.t, e, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩) →
      ∀ q, KpA q₀ q → (q.dmem ⊨ Mem y R ra t b (putG hs g A' us (askPlace x) ⟨g.s.t, e, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩)) →
      Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hm : q₀.dmem ⊨ Mem y R ra t b g) : Runs (Kraken.Labels.label! "wm_run__ask_h") q₀ post := by
  obtain ⟨F, hF, hF'⟩ := mem_tab hs y R ra t b g
  have h14 : q₀.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15 : q₀.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  obtain ⟨ht0, -, -, -, ht32⟩ := live_facts h.rep.1 hlt
  have htab := (hs.krep_asks h.rep).1
  have htw := (hs.kacc_asks h.acc).1
  have hbn : q₀.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; lia
  have hD : Dock y.S b g.σ.store g.x.img q₀ :=
    ⟨h14, h.rbp, h.rep.1, by rw [h15]; exact h.acc.1.2.1, RdOK.of_wr h.acc.1.1, (RdOK.of_wr h.run.acc.1).within (by simp)⟩
  have hp : ∀ x, askPlace x < PLACES := fun x => by rw [PLACES_eq]; exact askPlace_lt x
  refine ask_loops (S := y.S) (F := F) (g := fun p => g.σ.hm.ask[p]?) hk hR hD hT hcn hc1 hbn ht32 ht0 hel htab htw
    (fun A' o h1 h2 _ q h3 h4 => hno A' o h1 h2 q h3.kpA (by rw [hF]; rw [h15] at h4; exact h4))
    (fun A' x e₀ h1 h2 h3 h4 h5 h6 q h7 h8 h9 h10 => ?_)
    (fun A' x us' h1 h2 h3 h4 h5 h6 h7 h8 q h9 h10 => ?_)
    (by rw [h15]; have := hF g.s.A; rw [← this]; exact hm)
  ·
    rw [h15, ← hF] at h10
    refine ask_same_runs (g := withA g A') hk hng hget hend (h.next h7.kpA.toKpE A') (hp x) h5 h8 h9 (hel h3)
      (fun g1 q' g2 g3 => ?_) (fun r x' g1 g2 g3 g0 q' g4 g5 g6 g7 => hhit A' x e₀ r x' h1 h2 h3 h4 h5 g1 g2 g3 g0 q' (h7.kpA.toKpE.trans g4) g5 g6 g7)
      (fun us g1 g2 g3 g4 q' g5 g6 => ?_) h10
    · subst g1; exact hself A' x h1 h2 h3 h4 h5 q' (h7.kpA.trans g2) g3
    · refine hput A' x us h1 h2 h3 h4 (fun e₁ g7 => ?_) g1 g4 q' (h7.kpA.trans g5) g6
      rw [show g.σ.hm.ask[askPlace x]? = some ⟨g.s.t, e₀, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩ from h5] at g7
      cases g7; exact ⟨g2, g3⟩
  ·
    rw [h15, ← hF' A' us' (askPlace x) ⟨g.s.t, e, A'.nodesUp g.s.a (g.s.sb - g.s.a)⟩ h7] at h10
    refine hput A' x us' h1 h2 h3 h4 (fun e₀ g1 => absurd g1 (h5 e₀)) h7 ?_ q h9.kpA h10
    exact hs.krep_setAsks h.rep h7 (h8.congr fun q _ => get_insert g.σ.hm.ask _ _ q) (live_insert (fun q a ha => hs.krep_askLive h.rep ha) (hel h3))

end

end ConLecheX86.F2.Prove.Head.Ask
