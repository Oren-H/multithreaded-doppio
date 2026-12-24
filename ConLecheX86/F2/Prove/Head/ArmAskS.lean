import ConLecheX86.F2.Prove.Head.ArmAskH
import ConLecheX86.F2.Prove.Head.AsksK
import ConLecheX86.F2.Prove.F7.Infer.AppMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords cStackSlack fuelTop resOH)
open ConLecheX86.Hand.Kept.FrAsk (AskTab SlotAt PLACES PLACES_eq live_insert get_insert)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts end_any)

namespace ConLecheX86.F2.Prove.Head.Ask

attribute [local xside] rdT wrT

/-- What holds at the head machine's cut and at every label of the question. -/
structure AtAsk [XHost] {W : KView} (hs : W.Stk) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (g : G W) (s : MachineData) : Prop where
  run : RunOK hs y t b
  rbp : s.regs.rbp.toBitVec = b
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64
  df : s.df = false
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rep : KRep (KView.withEnv W) y.fe g.x g.σ
  acc : KAcc (KView.withEnv W) y.S y.B g.x
  fuel : g.φ ≤ y.φ

/-- The registers that the question keeps to its ends, the answer's two apart. -/
structure KpE (s q : MachineData) : Prop where
  rbp : q.regs.rbp = s.regs.rbp
  rsp : q.regs.rsp = s.regs.rsp
  r12 : q.regs.r12 = s.regs.r12
  r14 : q.regs.r14 = s.regs.r14
  r15 : q.regs.r15 = s.regs.r15
  df : q.df = s.df

structure KpA (s q : MachineData) : Prop extends KpE s q where
  rax : q.regs.rax = s.regs.rax
  rbx : q.regs.rbx = s.regs.rbx
  r13 : q.regs.r13 = s.regs.r13

structure Counted [XHost] {W : KView} (wm : WMem (KView.withEnv W)) (fe : EnvV) (x x' : KImg (KView.withEnv W)) (σ : RState) : Prop where
  rep : KRep (KView.withEnv W) fe x' σ.asked
  geom : KGeom (KView.withEnv W) x x'
  pads : KPadsKept σ.store σ.store x.img x'.img
  gen : wm.gen x'.kept = wm.gen x.kept
  walk : wm.walk x'.kept = wm.walk x.kept

/-- The state with the place `p` saying `a`. -/
def putA (σ : RState) (p : Nat) (a : AskSlot) : RState := { σ with hm := { σ.hm with ask := σ.hm.ask.insert p a } }

section
variable [XHost] {W : KView} {hs : W.Stk} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {g : G W} {q₀ : MachineData}
  {post : MachineState → Prop} {p c e e₀ ng : Nat} {args : List Handle}

inductive SCut where
  | s

def scuts (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W) (q₀ : MachineData) : Cuts SCut where
  lab _ := "wm_run__ask_same"
  pre _ := fun q => q.regs = q₀.regs ∧ q.df = q₀.df
  mem _ := fun _ => Satisfies (Mem y R ra t b g)
  meas _ := fun _ => 0

omit [XHost] in
theorem slack_eq : cStackSlack = 331776 := rfl

omit [XHost] in
/-- The four words that the question pushes. -/
theorem region32 (r : BitVec 64) : memRegion (r - 32#64) 32 =
    (memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have h1 := memRegion_split (r - 32#64) 8 24 (by decide)
  have h2 := memRegion_split (r - 24#64) 8 16 (by decide)
  have h3 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  rw [← h3, ← h2, ← h1]

set_option maxHeartbeats 16000000 in
theorem r_same {wm : WMem (KView.withEnv W)} {i : Nat} (hk : XInfixAt code i) (hng : ng + 80 ≤ cStackSlack)
    (hget : (asksGetK (KView.withEnv W) wm ng).Meets 0 (Kraken.Labels.label! "asks_get")) (hend : EndsAt t R post)
    (h : AtAsk hs y t b g q₀) (hp : p < PLACES) (hq : g.σ.hm.ask[p]? = some ⟨c, e₀, args⟩) (hcx : q₀.regs.rcx.toBitVec = hs.askBase g.x + BitVec.ofNat 64 (64 * p))
    (hr10 : q₀.regs.r10.toBitVec.toNat = e) (hle : LiveE g.σ.store e)
    (heq : e₀ = e → ∀ q, KpA q₀ q → (q.dmem ⊨ Mem y R ra t b g) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hhit : ∀ w x', e₀ ≠ e → probeU y.fe y.e .whnf e₀ g.σ = .ok (some w, g.σ) → LiveE g.σ.store w → Counted wm y.fe g.x x' g.σ → ∀ q, KpE q₀ q →
      q.regs.rbx.toBitVec = BitVec.ofNat 64 w → q.regs.r13.toBitVec = g.w.sb → (q.dmem ⊨ Mem y R ra t b { g with x := x', σ := g.σ.asked }) → Runs (Kraken.Labels.label! "wm_run__stop_t") q post)
    (hput : ∀ us, us.length = (hs.askWs g.x).length → e₀ ≠ e → probeU y.fe y.e .whnf e₀ g.σ = .ok (none, g.σ) →
      KRep (KView.withEnv W) y.fe (hs.setAsks g.x us) (putA g.σ p ⟨c, e, args⟩) → ∀ q, KpA q₀ q →
      (q.dmem ⊨ Mem y R ra t b { g with x := hs.setAsks g.x us, σ := putA g.σ p ⟨c, e, args⟩ }) → Runs (Kraken.Labels.label! "wm_run__asked") q post) :
    (scuts y R ra t b g q₀).Region post .s := by
  xenter hk
  obtain ⟨hreg, hdf0⟩ := hpre
  have hKE : ∀ q, KpE s q → KpE q₀ q := fun q k => ⟨k.rbp.trans (by rw [hreg]), k.rsp.trans (by rw [hreg]), k.r12.trans (by rw [hreg]), k.r14.trans (by rw [hreg]), k.r15.trans (by rw [hreg]), k.df.trans hdf0⟩
  have hKA : ∀ q, KpA s q → KpA q₀ q := fun q k => ⟨hKE q k.toKpE, k.rax.trans (by rw [hreg]), k.rbx.trans (by rw [hreg]), k.r13.trans (by rw [hreg])⟩
  replace h : AtAsk hs y t b g s := ⟨h.run, by rw [hreg]; exact h.rbp, by rw [hreg]; exact h.rsp, hdf0.trans h.df, by rw [hreg]; exact h.r14, by rw [hreg]; exact h.r15, h.rep, h.acc, h.fuel⟩
  rw [← hreg] at hcx hr10
  replace heq := fun e1 q k => heq e1 q (hKA q k)
  replace hhit := fun w x' k1 k2 k3 k4 q k => hhit w x' k1 k2 k3 k4 q (hKE q k)
  replace hput := fun us k0 k1 k2 k3 q k => hput us k0 k1 k2 k3 q (hKA q k)
  clear hKE hKA hreg hdf0
  have hN := t.regs.rsp.toBitVec.isLt
  have hal0 := h.run.al
  have hlim := h.run.lim
  have hslack := h.run.slack
  rw [slack_eq] at hng hslack
  have hrN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [h.rsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea0 : StackArea y.lo s.regs.rsp.toBitVec := by
    have := h.run.area.below (n := 40) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec from h.rsp.symm] at this
  obtain ⟨hsr, hsw⟩ := harea0.guard (slack := 32) (by lia)
  have hsub : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 32#64 - 8#64) := by
    have := harea0.below (n := 40) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 32#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have h14 : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15 : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hW : RdOK s.regs.rbp.toBitVec 24880 := RdOK.of_wr h.run.acc.1
  have hpP := hp
  rw [PLACES_eq] at hpP
  have htab := (hs.krep_asks h.rep).1
  have htw := (hs.kacc_asks h.acc).1
  have hlen := htab.len
  have hsl := htab.slot p hp
  rw [hq] at hsl
  have he0 : ((hs.askWs g.x).getD (16 * p + 1) 0#32).toNat = e₀ := hsl.2.2.1
  have hle0 : LiveE g.σ.store e₀ := hs.krep_askLive h.rep hq
  have t0 : AtT (hs.askBase g.x) (s.regs.rcx.toBitVec + 4#64) (16 * p + 1) := AtT.place (i := 1) hcx rfl
  have a0 := t0.rd htw (by lia) (by lia)
  have b0 : 16 * p + 1 < (hs.askWs g.x).length := by lia
  obtain ⟨-, -, -, -, he32⟩ := live_facts h.rep.1 hle
  have hcond : ((hs.askWs g.x).getD (16 * p + 1) 0#32 == BitVec.setWidth 32 s.regs.r10.toBitVec) = true ↔ e₀ = e := by
    rw [beq_iff_eq]
    constructor
    · intro h1
      have h2 := congrArg BitVec.toNat h1
      rw [he0, BitVec.toNat_setWidth, hr10] at h2
      lia
    · intro h1
      apply BitVec.eq_of_toNat_eq
      rw [he0, BitVec.toNat_setWidth, hr10]; lia
  simp only [Mem, HwC, hs.kcells_ask]
  rw [← h.rsp, memRegion_split_below (n := 32) (by lia)]
  xrun hk
  ·
    rename_i hc
    refine exit_runs fun m hm => runs_trans (heq (hcond.mp (beq_iff_eq.mpr hc)) _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
    simp only [Mem, HwC, hs.kcells_ask]
    rw [← h.rsp, memRegion_split_below (n := 32) (by lia)]
    xsep hm
  rename_i hc
  have hne : e₀ ≠ e := fun h1 => by rw [hcond.mpr h1] at hc; exact Bool.noConfusion hc
  refine wpS_callQ (KView.withEnv W) (F := ?F1) (by xtgt) hget (⟨y.S, y.B, y.fe, g.x, g.σ, g.φ, y.e, y.lo, y.lim, e₀⟩ : KArgs (KView.withEnv W) Handle)
    ?hmem ?h14 ?h15 ?hregs trivial ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem => simp only [KAt, hs.kcells_ask]; rw [hsub]; xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, hle0⟩
    show (BitVec.setWidth 64 ((hs.askWs g.x).getD (16 * p + 1) 0#32)).toNat = e₀
    rw [BitVec.toNat_setWidth, he0]; have := ((hs.askWs g.x).getD (16 * p + 1) 0#32).isLt; lia
  case hrep => exact h.rep
  case hn => exact Nat.le_trans h.fuel h.run.top
  case htop => exact Nat.le_trans h.fuel h.run.top
  case hlo => exact h.run.slack
  case hneed => show y.lo.toNat + ng + 8 ≤ (s.regs.rsp.toBitVec - 32#64).toNat; lia
  case hacc => exact h.acc
  case hxacc => trivial
  case harea => exact harea8
  case hal => show (s.regs.rsp.toBitVec - 32#64).toNat % 16 = 0; lia
  case hdf => exact h.df
  case hend =>
    intro ra' a' s1 hg' hm'
    exact Runs.done (Or.inl (hend _ _ (ConLecheX86.Prove.Exit.GiveUpAt.trans hg' h.r14 h.r15 Kept.intro) (end_any hm' (by xent))))
  case hret =>
    rintro s1 v σ1 x1 φ1 hrun1 hres1 hrep1 hgeo1 - - hpk1 ⟨hq0, hq1, rfl⟩
    replace hrun1 : probeU y.fe y.e .whnf e₀ g.σ = .ok (v, g.σ) := askGot_probe hrun1
    have a1 := t0.wr htw (by lia) (by lia)
    cases v with
    | none =>
      obtain ⟨rfl, rfl⟩ := hq0 rfl
      simp only [KAt, hs.kcells_ask]
      have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (Eq.trans (show s1.regs.rax.toBitVec.toNat = 0 from hres1) rfl)
      xrun hk
      ·
        have hl2 : ((hs.askWs g.x).set (16 * p + 1) (BitVec.setWidth 32 s.regs.r10.toBitVec)).length = (hs.askWs g.x).length := List.length_set ..
        have hq1 : (fun p => g.σ.hm.ask[p]?) p = some ⟨c, e₀, args⟩ := hq
        have hen : (BitVec.setWidth 32 s.regs.r10.toBitVec).toNat = e := by rw [BitVec.toNat_setWidth, hr10]; lia
        have ht2 := (htab.putE hp hq1 (BitVec.setWidth 32 s.regs.r10.toBitVec)).congr fun q _ => get_insert g.σ.hm.ask p _ q
        rw [hen] at ht2
        have hrep2 := hs.krep_setAsks h.rep hl2 ht2 (live_insert (fun q a ha => hs.krep_askLive h.rep ha) hle)
        refine exit_runs fun m hm => runs_trans (hput _ hl2 hne hrun1 hrep2 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, h.df.symm⟩, rfl, rfl, rfl⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
        simp only [Mem, HwC, hs.kcells_setAsks hl2]
        rw [← h.rsp, memRegion_split_below (n := 32) (by lia), ← hsub, region32]
        xsep hm
      · rename_i hz
        rw [h0] at hz; exact absurd hz (by decide)
    | some w =>
      obtain ⟨rfl, hg1, hw1⟩ := hq1 (by simp)
      obtain ⟨hr1, hlw⟩ : s1.regs.rax.toBitVec.toNat = w ∧ LiveE g.σ.store w := hres1
      obtain ⟨hw0, -, -, -, hw32⟩ := live_facts h.rep.1 hlw
      simp only [KAt]
      xrun hk
      · rename_i hz
        have h3 := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hr1] at h3
        exact absurd (by lia) hw0
      ·
        refine exit_runs fun m hm => runs_trans (hhit w x1 hne hrun1 hlw ⟨hrep1, hgeo1, hpk1, hg1, hw1⟩ _ ⟨rfl, rfl, rfl, rfl, rfl, h.df.symm⟩ ?_ rfl ?_) (fun st hst => Runs.done (Or.inl hst))
        · apply BitVec.eq_of_toNat_eq
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hr1, BitVec.toNat_ofNat]; lia
        · simp only [Mem, HwC]
          rw [← h.rsp, memRegion_split_below (n := 32) (by lia), ← hsub, region32]
          xsep hm

theorem ask_same_runs {wm : WMem (KView.withEnv W)} {i : Nat} (hk : XInfixAt code i) (hng : ng + 80 ≤ cStackSlack)
    (hget : (asksGetK (KView.withEnv W) wm ng).Meets 0 (Kraken.Labels.label! "asks_get")) (hend : EndsAt t R post)
    (h : AtAsk hs y t b g q₀) (hp : p < PLACES) (hq : g.σ.hm.ask[p]? = some ⟨c, e₀, args⟩) (hcx : q₀.regs.rcx.toBitVec = hs.askBase g.x + BitVec.ofNat 64 (64 * p))
    (hr10 : q₀.regs.r10.toBitVec.toNat = e) (hle : LiveE g.σ.store e)
    (heq : e₀ = e → ∀ q, KpA q₀ q → (q.dmem ⊨ Mem y R ra t b g) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hhit : ∀ w x', e₀ ≠ e → probeU y.fe y.e .whnf e₀ g.σ = .ok (some w, g.σ) → LiveE g.σ.store w → Counted wm y.fe g.x x' g.σ → ∀ q, KpE q₀ q →
      q.regs.rbx.toBitVec = BitVec.ofNat 64 w → q.regs.r13.toBitVec = g.w.sb → (q.dmem ⊨ Mem y R ra t b { g with x := x', σ := g.σ.asked }) → Runs (Kraken.Labels.label! "wm_run__stop_t") q post)
    (hput : ∀ us, us.length = (hs.askWs g.x).length → e₀ ≠ e → probeU y.fe y.e .whnf e₀ g.σ = .ok (none, g.σ) →
      KRep (KView.withEnv W) y.fe (hs.setAsks g.x us) (putA g.σ p ⟨c, e, args⟩) → ∀ q, KpA q₀ q →
      (q.dmem ⊨ Mem y R ra t b { g with x := hs.setAsks g.x us, σ := putA g.σ p ⟨c, e, args⟩ }) → Runs (Kraken.Labels.label! "wm_run__asked") q post)
    (hm : q₀.dmem ⊨ Mem y R ra t b g) : Runs (Kraken.Labels.label! "wm_run__ask_same") q₀ post :=
  (scuts y R ra t b g q₀).runs_label (fun | .s => r_same hk hng hget hend h hp hq hcx hr10 hle heq hhit hput) .s rfl ⟨rfl, rfl⟩ hm

end

end ConLecheX86.F2.Prove.Head.Ask
