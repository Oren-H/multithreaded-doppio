import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.Prove.Rules.Prefetch
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## The cut table -/

inductive _root_.ConLecheX86.Hand.Prove.F7.InferNio.NioCut (V : KView) where
  | entry
  /-- `infer_nio__probe`: the walk in T1M stands at the place `d` (ghost `a`, frame `Fr`) -/
  | probe (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (d : Nat)
  | miss (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp)
  | slow
  /-- a cut of `infer`'s table -/
  | inf (c : ConLecheX86.F2.Prove.F7.Infer.Entry.Cut V)

/-- A region of one cut table is a region of another whose cuts at `f i` are `i`'s (label, facts, memory,
measure). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.region_map [XHost] {ι κ : Type} (C : Cuts ι) (D : Cuts κ) (f : ι → κ)
    (hlab : ∀ i, D.lab (f i) = C.lab i) (hpre : ∀ i, D.pre (f i) = C.pre i)
    (hmem : ∀ i, D.mem (f i) = C.mem i) (hmeas : ∀ i, D.meas (f i) = C.meas i)
    {post : MachineState → Prop} {i : ι} (h : C.Region post i) : D.Region post (f i) := by
  intro s hp m hm
  rw [hpre] at hp
  rw [hmem] at hm
  have ha : D.addr (f i) = C.addr i := by simp only [Cuts.addr, hlab]
  rw [ha, hmeas]
  refine Runs.mono (h s hp m hm) fun st hst => ?_
  simp only [Cuts.Tgt, CutPost, Cuts.P] at hst ⊢
  rcases hst with hq | ⟨j, hpc, ⟨hpj, hmj⟩, hμ⟩
  · exact Or.inl hq
  · refine Or.inr ⟨f j, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hpc]; simp only [Cuts.addr, hlab]
    · rw [hpre]; exact hpj
    · rw [hmem]; exact hmj
    · rw [hmeas]; exact hμ

open ConLecheX86.Hand.Prove.F7.InferNio
open ConLecheX86.F2.Prove.Kept.TypeBit

variable [XHost] {L : Lim2} (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- What holds after the fuel step of `infer_nio` (`FuelPre` with `nioRegs` for `HFD.regs`: `rsi` not read; the
stack guard is not run yet, so `y.lim ≤ rsp` is not among the facts). -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNio.FuelPreN (n : Nat) (y : KArgs V HFD) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.r14.toBitVec = y.S ∧ s.regs.r15.toBitVec = y.B ∧
  nioRegs y.σ y.a s ∧ KRep V y.fe y.x y.σ ∧ 2 ≤ y.φ ∧ y.φ ≤ n ∧ y.φ ≤ fuelTop ∧
  y.lo.toNat + cStackSlack ≤ y.lim.toNat ∧
  KAcc V y.S y.B y.x ∧ StackArea y.lo s.regs.rsp.toBitVec

/-- What holds at `infer_nio__probe` where the walk stands at the place `p` (`ProbePre` with `FuelPreN`). -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNio.ProbePreN (n : Nat) (probeT : EnvV → Bool → Handle → RM (Option Handle)) (y : KArgs V HFD) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (p : Nat) (s : MachineData) : Prop :=
  FuelPreN V n y t s ∧ T1Facts V probeT y t a Fr ∧
  ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i = true ∧ s.regs.rcx.toBitVec = a.t1.base ∧
  s.regs.rax.toBitVec.toNat = 8 * p ∧ ConLecheX86.Prove.Kept.XImg.At (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p ∧
  ∃ F0 : SepProp, Fr = (F0 ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat))

/-- What holds at `infer_nio__miss`: T1's plain read is `0` (`MissPre` with `FuelPreN`). -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNio.MissPreN (n : Nat) (probeT : EnvV → Bool → Handle → RM (Option Handle)) (y : KArgs V HFD) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (s : MachineData) : Prop :=
  FuelPreN V n y t s ∧ T1Facts V probeT y t a Fr ∧ ConLecheX86.F2.Prove.Kept.TypeGet.plain a = 0

/-- `infer_nio`'s cut table: its entry, its probe head and its two exits into `infer`, and `infer`'s cuts as
`Infer.Entry.cuts` has them. -/
def _root_.ConLecheX86.Hand.Prove.F7.InferNio.nioCuts (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat) (y : KArgs V HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (NioCut V) where
  lab
    | .entry => "infer_nio" | .probe .. => "infer_nio__probe"
    | .miss .. => "infer_nio__miss" | .slow => "infer_nio__slow"
    | .inf .entry => "infer" | .inf .io => "infer__io" | .inf (.out ..) => "infer__out"
    | .inf .slow => "infer__slow" | .inf (.miss ..) => "infer__miss" | .inf (.probe ..) => "infer__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (inferNioC V K n).args y s ∧ (inferNioC V K n).acc y s
    | .probe a Fr d => ProbePreN V n probeT y t a Fr d
    | .miss a Fr => MissPreN V n probeT y t a Fr
    | .slow => FuelPreN V n y t
    | .inf .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (inferC V K n).args y s ∧ (inferC V K n).acc y s
    | .inf .io => IoPre V n y t
    | .inf (.out σp xp φp v) => OutPre V K n y t σp xp φp v
    | .inf .slow => FuelPre V n y t
    | .inf (.miss a Fr) => MissPre V n probeT y t a Fr
    | .inf (.probe a Fr d) => ProbePre V n probeT y t a Fr d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .probe a Fr _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
    | .miss a Fr => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
    | .slow => fun _ => SepProp.Satisfies (FuelMem V y R ra t)
    | .inf .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
    | .inf .io => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim (y.φ - 1) y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .inf (.out _ xp φp _) => fun _ => SepProp.Satisfies (FrameCells3 ra t ∗
        ((KCells V y.S y.B xp ∗ KnotWords y.S y.lim φp y.e ∗
          memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat)) ∗ R))
    | .inf .slow => fun _ => SepProp.Satisfies (FuelMem V y R ra t)
    | .inf (.miss a Fr) => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
    | .inf (.probe a Fr _) => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells y.S y.B a ∗ Fr) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe a _ d => fun _ => 5 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i d
    | .miss .. => fun _ => 4
    | .slow => fun _ => 3
    | .inf .entry => fun _ => 2 ^ 64
    | .inf .io => fun _ => 1
    | .inf (.out ..) => fun _ => 0
    | .inf .slow => fun _ => 2
    | .inf (.miss ..) => fun _ => 3
    | .inf (.probe a _ d) => fun _ => 4 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i d

/-- **A region of `infer`'s table is a region of `infer_nio`'s** at the same cut. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.region_inf (probeT : EnvV → Bool → Handle → RM (Option Handle)) (n : Nat) (y : KArgs V HFD)
    (R : SepProp) (ra : Int64) (t : MachineData) {post : MachineState → Prop}
    (c : ConLecheX86.F2.Prove.F7.Infer.Entry.Cut V)
    (h : (ConLecheX86.F2.Prove.F7.Infer.Entry.cuts V K probeT n y R ra t).Region post c) :
    (nioCuts V K probeT n y R ra t).Region post (.inf c) :=
  region_map _ _ NioCut.inf (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) h

/-! ## The regions of `infer_nio`'s own cuts -/

set_option maxHeartbeats 8000000 in
/-- `infer_nio`'s entry: the fuel step (a give-up), the eager tower to `infer_nio__slow`, else the plain read of T1:
unit `h + 4` for a node that is not 12 bytes (nonzero: the answer; zero: `infer_nio__miss`), the probe of T1M for a
12-byte node (`infer_nio__probe`). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.r_nio_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hT1 : T1Inline V probeT)
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (nioCuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hn, htop, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have htop' : y.φ < 2 ^ 64 := by unfold fuelTop at htop; lia
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by
    have := (harea.guard (slack := 0) (by have := harea.1; lia)).1
    simpa using this
  rw [← h14]
  xrun hk
  all_goals try
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  all_goals have hf : (1#64).ult (BitVec.ofNat 64 y.φ) = true := by assumption
  all_goals have hφ1 := fuel_two hf htop'
  all_goals try rw [fuel_sub1 (Nat.le_of_succ_le hφ1) htop']
  all_goals try
    xcut .slow
    · exact ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo,
        hacc, harea⟩
    · simp only [FuelMem, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [hrt, ← h14]
      xsep hm
    all_goals decide
  have he : y.e = false := ConLecheX86.Prove.Kept.XGet.XB.e_false (by assumption)
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  obtain ⟨a, F0, heq0, hah, hae, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ :=
    hT1 y.S y.B y.lim (y.φ - 1) y.fe y.x y.σ y.a.i emp hrep hlive hacc
  have heq := ConLecheX86.F2.Prove.Kept.with_area (M := memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) heq0
  obtain ⟨Fr, hFr⟩ : ∃ Fr : SepProp, Fr = (F0 ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) := ⟨_, rfl⟩
  rw [← hFr] at heq
  have hT : T1Facts V probeT y t a Fr :=
    ⟨heq, hah, hae, hio, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((ConLecheX86.F2.Prove.Kept.TypeGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr) ∗ R)) ?_ ?_
  · rw [h14, h15, ← hrt, he, ← heq]
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    xent
  simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
  have hB : RdOK s.regs.r15.toBitVec (4 * a.us.length) := by rw [h15]; exact hBr
  have hj0 : s.regs.rdi.toBitVec.toNat < a.us.length := by lia
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  rcases Bool.eq_false_or_eq_true (ConLecheX86.F2.Prove.Kept.smallU a.us y.a.i) with hs0 | hs0
  · have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0]; rfl
    obtain ⟨-, hbb, hBt⟩ := hTr
    rw [← h15] at hbb
    rw [hbb] at hBt
    have hh : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
    obtain ⟨H, hH, -⟩ := bit_cell (B := s.regs.r15.toBitVec) hdi hh hsok.bitLen
    have hbr := bit_rd hdi hh hBt
    rw [hbb, hH]
    xrun hk
    ·
      simp only [htag, Bool.false_eq_true] at *
    ·
      have hr0 := ConLecheX86.F2.Prove.Kept.side_rax0 a.t1 (D := 5120#64) hsok.ord rfl (by decide) hdi hh hsok.lg_pos hsok.lg_le
      obtain ⟨w, hw⟩ : ∃ w, s.regs.rdi.toBitVec * 4#64 + 5120#64 &&& BitVec.ofNat 64 ((a.t1.n - 1) * 8) = w := ⟨_, rfl⟩
      rw [hw] at hr0 ⊢
      xcut (.probe a Fr ((ConLecheX86.F2.Prove.Kept.SX a.t1).place y.a.i 0))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo,
          hacc, harea⟩, hT, hs0, rfl, hr0, ConLecheX86.Prove.Kept.XImg.at_home _ _, F0, hFr⟩
      · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
        rw [hrt, ← h14, ← h15, hbb, hH]
        xsep hm
      · show 5 + ConLecheX86.Prove.Kept.XImg.left _ _ _ < 2 ^ 64
        have := ConLecheX86.Prove.Kept.XImg.left_le (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i ((ConLecheX86.F2.Prove.Kept.SX a.t1).place y.a.i 0)
        lia
    ·
      have hclr := bit_clear hdi hh (by assumption)
      have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find y.a.i = none := hsok.miss hclr
      have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = true := by rw [hah]; exact hs0
      obtain ⟨w, hw⟩ : ∃ w, s.regs.rdi.toBitVec * 4#64 + 5120#64 &&& BitVec.ofNat 64 ((a.t1.n - 1) * 8) = w := ⟨_, rfl⟩
      rw [hw]
      clear hw
      xrun hk
      xcut (.miss a Fr)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
          harea⟩, hT, ?_⟩
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
          ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
      · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
        rw [hrt, ← h14, ← h15, hbb, hH]
        xsep hm
      all_goals decide
  have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = false := by rw [hah]; exact hs0
  have hj4 : s.regs.rdi.toBitVec.toNat + 4 < a.us.length := by have := hbig hs0; lia
  xrun hk
  ·
    have hz : a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, ?_⟩
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah, hz]; rfl
    · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← h15]
      xsep hm
    all_goals decide

  ·
    have hnz : (a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]; intro h0
      have : a.us.getD (y.a.i + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
    have hm1 : probeT y.fe y.e y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) := by
      rw [he]; exact (hhit hne).1
    xend
    refine rmC.out_ret V (ConLecheX86.F2.Prove.Kept.TypeGet.plain a) y.σ y.x (y.φ - 1)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_hit hm1, ⟨?_, (hhit hne).2⟩, hrep,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.sub_le _ _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show (BitVec.setWidth 64 (a.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32)).toNat = _
      rw [hdi, BitVec.toNat_setWidth, ConLecheX86.F2.Prove.Kept.TypeGet.plain_big hs', hah]
      have := (a.us.getD (y.a.i + 4) 0#32).isLt
      lia
    · refine t1_ret_mem V (ra := ra.toBitVec) heq he ?_
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← h15]
      xsep hm
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (a.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = false := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0] at hu
    exact absurd hu (by decide)

set_option maxHeartbeats 8000000 in
/-- `infer_nio__probe`: one probe of T1M (`kr_type_get`'s `r_probe` with `r8` for the slot word, the key test
first): a slot whose low half is not `h`'s, nonzero (the next slot) or empty (`infer_nio__miss`), or a slot whose
low half is `h`'s with memo `0` (`infer_nio__miss`; an empty slot when `h`'s low half is `0`) or with its answer
(the return). -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.r_nio_probe {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) (p : Nat) :
    (nioCuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) (.probe a Fr p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio', hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
    harea⟩, hT, hs, hrcx, hrax, hat, F0, hFr⟩ := hpre
  obtain ⟨heq, hah, hae, hio, he, hlen, hbig, hcap, hsok, hnb, hBr, hTr, hhit, hnone⟩ := id hT
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by lia⟩
  have hh : y.a.i < 2 ^ 32 := (live_facts hrep.1 hlive).2.2.2.2
  have hrs : RdOK s.regs.rsp.toBitVec 8 := by
    have := (harea.guard (slack := 0) (by have := harea.1; lia)).1
    simpa using this
  have hs' : ConLecheX86.F2.Prove.Kept.smallU a.us a.h = true := by rw [hah]; exact hs
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [← h14, ← hrcx, hrt]
  have hTb : RdOK a.t1.base (8 * a.t1.slots.length) := hTr.1
  replace hTr := hTr.1
  rw [← hrcx] at hTr
  have hfree : ConLecheX86.Prove.Kept.XImg.Free (ConLecheX86.F2.Prove.Kept.SX a.t1) := ConLecheX86.F2.Prove.Kept.SP.free hsok.toSideOK
  have hwl' : p < (ConLecheX86.F2.Prove.Kept.SX a.t1).n := hat.lt
  have hwl : p < a.t1.slots.length := by rw [hsok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hsl : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (ConLecheX86.F2.Prove.Kept.SX a.t1).slot p := by
    rw [hi]; rfl
  have hpow : (ConLecheX86.F2.Prove.Kept.SX a.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk
  ·
    have hz : (ConLecheX86.F2.Prove.Kept.SX a.t1).slot p = 0#64 := by rw [← hsl]; assumption
    have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find y.a.i = none := ConLecheX86.Prove.Kept.XImg.find_empty hfree hat hz
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio', hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, ?_⟩
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
        ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
    · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm
    · show 4 < 5 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p
      lia
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0 (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : ConLecheX86.Prove.Kept.XImg.Other (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p := ⟨hnz, hne⟩
    have hra := ConLecheX86.Prove.Kept.XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := ConLecheX86.F2.Prove.Kept.grp_ne hra (by assumption)
    xcut (.probe a Fr (p + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio', hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, hs, hrcx, hra, ConLecheX86.Prove.Kept.XImg.at_next hfree hsok.ord hsok.lg_pos hat ho hg, F0, hFr⟩
    · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm
    · exact Nat.add_lt_add_left (ConLecheX86.Prove.Kept.XImg.left_next hfree ho hg) 5
  ·
    have hnz := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0 (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have ho : ConLecheX86.Prove.Kept.XImg.Other (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p := ⟨hnz, hne⟩
    have hg := ConLecheX86.F2.Prove.Kept.grp_eq (ConLecheX86.Prove.Kept.XImg.next_bytes hrax (Nat.lt_of_lt_of_le hwl' hpow)) (by assumption)
    refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
    · rw [← hrt, heq]
      simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xent
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [← h14]
    xstep 2
    · xend
      exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
        (end_any hm (by xent))
    have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
    have hroom : y.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have heq2 := heq
    rw [hFr, hrt, ConLecheX86.F2.Prove.F7.Infer.far_room hroom] at heq2
    xstep 1
    refine ConLecheX86.F2.Prove.Kept.wpS_far hfar (X := ConLecheX86.F2.Prove.Kept.SX a.t1) (h := y.a.i)
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ConLecheX86.F2.Prove.F7.Infer.T1Side y.S y.B a ∗ F0 ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - 72 - y.lo.toNat)) ∗ R) ?_ hdi hh hsok.far
      (ConLecheX86.Prove.Kept.XImg.at_end hfree hsok.ord hsok.lg_pos hat ho hg) hdf (by show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; lia)
      ((StackArea.guard (slack := 56) (lo := y.lo) (r := s.regs.rsp.toBitVec - 8#64 - 8#64) (ConLecheX86.F2.Prove.F7.Infer.area_below harea (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))) hSr hTb ?_
    · refine entails_trans (Q := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
        KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
      · simp only [KnotWords, LimitCell, FuelCell, TowerCell]
        rw [← h14]
        xent
      · rw [heq2, h14]
        xent
    intro s1 hax1
    simp only [ConLecheX86.F2.Prove.Kept.farAfter]
    xrun hk
    xcut (.probe a Fr ((ConLecheX86.F2.Prove.Kept.SX a.t1).stop y.a.i))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio', hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, hs, hrcx, hax1, ConLecheX86.Prove.Kept.XImg.at_far _ _, F0, hFr⟩
    · rw [hFr, hrt, ConLecheX86.F2.Prove.F7.Infer.far_room hroom, ← h14, show s.regs.rsp.toBitVec - 8#64 - 64#64 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      rw [← h14] at hm
      xsep hm
    · exact Nat.add_lt_add_left (ConLecheX86.Prove.Kept.XImg.left_far hfree ho) 5
  ·
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    have hz0 : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32 = 0#64 := by assumption
    xcut (.miss a Fr)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio', hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
        harea⟩, hT, ?_⟩
      by_cases hz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64
      · rw [hsl] at hz
        have hnone' : (ConLecheX86.F2.Prove.Kept.SX a.t1).find y.a.i = none := ConLecheX86.Prove.Kept.XImg.find_empty hfree hat hz
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah,
          ConLecheX86.F2.Prove.Kept.SideGet.get_none hnone']
      · have hnz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 ≠ 0#64 := hz
        rw [hsl] at hnz hl
        have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some (ConLecheX86.Prove.Kept.XImg.find_here hfree hat hnz hl)
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
          ← hsl]
        have := congrArg BitVec.toNat hz0
        rw [BitVec.toNat_ushiftRight] at this
        simpa [Nat.shiftRight_eq_div_pow] using this
    · simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
      rw [hrt, ← h14, ← hrcx]
      xsep hm
    · show 4 < 5 + ConLecheX86.Prove.Kept.XImg.left (ConLecheX86.F2.Prove.Kept.SX a.t1) y.a.i p
      lia
  ·
    have hl := ConLecheX86.Prove.Kept.XGet.XB.lo32_of_eq hdi hh (by assumption)
    have hnz0 := ConLecheX86.Prove.Kept.XGet.XB.ne_of_beq0
      (v := a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) (by assumption)
    have hnz : a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 ≠ 0#64 := by
      intro h0; apply hnz0; rw [h0]; rfl
    rw [hsl] at hnz hl
    have hv := ConLecheX86.F2.Prove.Kept.SideGet.get_some (ConLecheX86.Prove.Kept.XImg.find_here hfree hat hnz hl)
    have hval : (a.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat =
        ConLecheX86.F2.Prove.Kept.TypeGet.plain a := by
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.plain_small hs', hah, hv, ← ConLecheX86.F2.Prove.Kept.SideGet.hi32_val,
        ← hsl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hne : ConLecheX86.F2.Prove.Kept.TypeGet.plain a ≠ 0 := by
      rw [← hval]; intro h0; exact hnz0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hm1 : probeT y.fe y.e y.a.i y.σ = .ok (some (ConLecheX86.F2.Prove.Kept.TypeGet.plain a), y.σ) := by
      rw [he]; exact (hhit hne).1
    xend
    refine rmC.out_ret V (ConLecheX86.F2.Prove.Kept.TypeGet.plain a) y.σ y.x (y.φ - 1)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨by show inferM K (f + 1) y.a y.fe y.e y.σ = _; rw [inferM_false K hio, hK]; exact slotI_hit hm1, ⟨hval, (hhit hne).2⟩, hrep,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.sub_le _ _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    refine t1_ret_mem V (ra := ra.toBitVec) heq he ?_
    simp only [ConLecheX86.F2.Prove.Kept.TypeGet.Cells, TowerCell, T1MCells, SideCells]
    rw [hrt, ← h14, ← hrcx]
    xsep hm

set_option maxHeartbeats 8000000 in
/-- `infer_nio__miss`: the stack guard (a give-up), then `rsi` cleared and the jump to `infer__miss`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.r_nio_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (a : ConLecheX86.F2.Prove.Kept.TypeGet.Args) (Fr : SepProp) :
    (nioCuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) (.miss a Fr) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
    harea⟩, hT, hz⟩ := hpre
  have heq := hT.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
      KnotWords y.S y.lim (y.φ - 1) false ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · rw [← heq, hrt]
    exact SepProp.entails_refl _
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  all_goals try
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
  xcut (.inf (.miss a Fr))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, (by first | (rw [hio]; first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | simp [hio] | (simp only [hio]; rfl)), hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge, hacc,
      harea⟩, hT, hz⟩
  · rw [← heq]
    simp only [KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hrt, ← h14]
    xsep hm
  all_goals decide

set_option maxHeartbeats 8000000 in
/-- `infer_nio__slow`: the stack guard (a give-up), then `rsi` cleared and the jump to `infer__slow`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.r_nio_slow {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k)
    (probeT : EnvV → Bool → Handle → RM (Option Handle))
    (n : Nat) (y : KArgs V HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (nioCuts V K probeT n y R ra t).Region ((inferC V K n).Outcome 0 y R ra t) .slow := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, hio, hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hacc,
    harea⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  refine t1_wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V y.S y.B y.x ∗
      KnotWords y.S y.lim (y.φ - 1) y.e ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)) ?_ ?_
  · try simp only [FuelMem]
    rw [hrt]
    exact SepProp.entails_refl _
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  all_goals try
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (end_any hm (by xent))
  have hge := t1_ge_of_ult (a := s.regs.rsp.toBitVec) (b := y.lim) (by assumption)
  xcut (.inf .slow)
  · exact ⟨hsp, hsaved, hdf, hkept, hal, h14, h15, ⟨hdi, (by first | (rw [hio]; first | rfl | simp | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | simp [hio] | (simp only [hio]; rfl)), hdx, hlive⟩, hrep, hφ1, hn, htop, hlo, hge,
      hacc, harea⟩
  · simp only [FuelMem, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hrt, ← h14]
    xsep hm
  all_goals decide

/-! ## The routine theorems -/

/-- **`infer_nio` meets its knot contract at rank `n`** on every host that holds its code and `infer`'s, at every
placement, from the same facts as `infer` (`Infer.Entry.infer_meets_code_any`): the family below `n`,
`infer_body` at every rank below, the four kept-table callees, the knot view's read of T1 and the knot's two infer
slots. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_code_any {k k' : Nat} (hk : XInfixAt InferE.code k)
    (hk' : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k')
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK V probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline V probeT)
    (htp : (typePutK V putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put")) (hPI : T1PutInline V putT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hxg : (xGetK V probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK V putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow V K (f + 1) → (bodyR V K L f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow V K n) :
    (inferNioC V K n).Meets 0 (Kraken.Labels.label! "infer_nio") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [inferNioC, rmC, KnotWords, LimitCell, FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (nioCuts V K probeT n y R ra t).runs_label (post := (inferC V K n).Outcome 0 y R ra t)
    (fun
      | .entry => r_nio_entry V K hk' probeT putT hK hT1 n y R ra t
      | .probe a Fr d => r_nio_probe V K hk' probeT putT hK n y R ra t hfar a Fr d
      | .miss a Fr => r_nio_miss V K hk' probeT n y R ra t a Fr
      | .slow => r_nio_slow V K hk' probeT n y R ra t
      | .inf c => region_inf V K probeT n y R ra t c
          (match c with
            | .entry => r_entry V K hk probeT putT hK hT1 n y R ra t
            | .io => r_io V K hk probeT probeX putX hKio hngx hnpx hxg hxp n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t
            | .out σp xp φp v => r_out V K hk probeT n y R ra t σp xp φp v
            | .slow => r_slow V K hk probeT putT hK hngt hnpt htg htp n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t
            | .miss a Fr => r_miss V K hk probeT putT hK hnpt htp hPI hfar n (fun f h1 _ hb => hbody f h1 hb) hbelow y R ra t a Fr
            | .probe a Fr d => r_probe V K hk probeT putT hK n y R ra t hfar a Fr d))
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`infer_nio` meets its knot contract at rank `n`** at the view `KView.withEnv W` (any `W`), from
`infer_body`'s contract `bodyC L W K f` at every rank `f` below `n` and the facts of `nio_meets_code_any`. -/
theorem _root_.ConLecheX86.Hand.Prove.F7.InferNio.nio_meets_code {k k' : Nat} (hk : XInfixAt InferE.code k)
    (hk' : XInfixAt ConLecheX86.F2.Prove.F7.InferNio.code k') (W : KView)
    (probeT : EnvV → Bool → Handle → RM (Option Handle)) (putT : EnvV → Bool → Handle → Handle → RM Unit)
    (probeX : EnvV → Bool → Nat → Handle → RM (Option Handle))
    (putX : EnvV → Bool → Nat → Handle → Handle → RM Unit)
    (hK : ∀ fe f e d i, (K fe (f + 1) e).infer d i =
      slotI (probeT fe e) (putT fe e) (fun i => inferBodyRHF2 L ConLecheX86.F2.Prove.Head.rawF e (K fe f e) fe d i) i)
    (hKio : ∀ fe f e d i, (K fe (f + 1) e).inferIO d i =
      slotI (probeX fe e 1) (putX fe e 1) (fun i => inferBodyIOHF2 (K fe f e) fe d i) i)
    {ngt npt ngx npx : Nat} (hngt : ngt + 512 ≤ cStackSlack) (hnpt : npt + 512 ≤ cStackSlack)
    (hngx : ngx + 512 ≤ cStackSlack) (hnpx : npx + 512 ≤ cStackSlack)
    (htg : (typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (hT1 : T1Inline (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT)
    (htp : (typePutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT npt).Meets 0 (Kraken.Labels.label! "kr_type_put"))
    (hPI : T1PutInline (ConLecheX86.F2.Prove.F7.KView.withEnv W) putT)
    (hfar : (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hxg : (xGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeX ngx).Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hxp : (xPutK (ConLecheX86.F2.Prove.F7.KView.withEnv W) putX npx).Meets 0 (Kraken.Labels.label! "kr_x_put"))
    (hbody : ∀ f, 1 ≤ f → KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K (f + 1) →
      (bodyC L W K f).Meets 0 (Kraken.Labels.label! "infer_body"))
    (n : Nat) (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) :
    (inferNioC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "infer_nio") :=
  nio_meets_code_any (ConLecheX86.F2.Prove.F7.KView.withEnv W) K hk hk' probeT putT probeX putX hK hKio hngt hnpt
    hngx hnpx htg hT1 htp hPI hfar hxg hxp (fun f h1 hb => bodyC_eq K L W f ▸ hbody f h1 hb) n hbelow

end ConLecheX86.F2.Prove.F7.Infer.Entry
