import ConLecheX86.Plain.F2.Prove.F1.PsLines2Loop
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Head

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The frame of the first form while the loops' words and tables stand in it. -/
abbrev LpFr (S : BitVec 64) (R : SepProp) : SepProp := LpInv S ∗ KtCells S ∗ R

section
variable {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
  (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
  (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
  (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hA : RdLoopAcc t.regs.r14.toBitVec)
include hk hloop hLG hV hmka hmkl hmkp hA

/-- What a line gives: the ways of the first form at it, and into the loops. -/
structure LineRuns (T : MachineState → Prop) (j : Nat) : Prop where
  on : ∀ p q, OnH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j p q T
  re : ∀ p q, ReH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j p q T
  six : ∀ n, 6 ≤ n → n ≤ 8 → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kLamW "ps_plain__kl" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∧
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kPiW "ps_plain__kp" n (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)
  nine : ∀ w v, LpSet w v → LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kLamW "ps_plain__ql" 9 w v ∧
    LpH LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t j T kPiW "ps_plain__qp" 9 w v

/-- **The lines from `k0` on**: by induction on the lines left. -/
theorem lines_runs {T : MachineState → Prop} (k0 : Nat)
    (hgen : ∀ j p q, k0 ≤ j → j < x.ls.length → GenH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j p q T)
    (hE : GiveH (LpFr t.regs.r14.toBitVec R) t T)
    (hmade : ∀ j p q, k0 ≤ j → j < x.ls.length → MadeH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j p q T)
    (hcarry : ∀ j p q, k0 < j → CarryH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j p q T)
    (hstep : ∀ j p q, k0 < j → StepH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j T p q)
    (hnext : ∀ j p q, k0 < j → NxtH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j T p q) :
    ∀ (m j : Nat), k0 ≤ j → x.ls.length - j ≤ m → LineRuns LG room dc x R ra t T j := by
  intro m
  induction m with
  | zero =>
    intro j _ h
    exact ⟨fun p q g s hF _ => absurd hF.lt (by omega), fun p q g s hF _ _ => absurd hF.lt (by omega),
      fun n _ _ => ⟨fun p q g c0 t0 s hF _ => absurd hF.lt (by omega), fun p q g c0 t0 s hF _ => absurd hF.lt (by omega)⟩,
      fun w v _ => ⟨fun p q g c0 t0 s hF _ => absurd hF.lt (by omega), fun p q g c0 t0 s hF _ => absurd hF.lt (by omega)⟩⟩
  | succ m ih =>
    intro j hj h
    have hline : ∀ j' p q, j ≤ j' → j' < x.ls.length → OnH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j' p q T ∧
        FnreadH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j' T p q ∧ IeH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j' p q T ∧
        AppMkH LG room dc x (LpFr t.regs.r14.toBitVec R) ra t j' p q T :=
      fun j' p q h1 h2 => appLine_runs hk LG hLG room dc hV hmka x (LpFr t.regs.r14.toBitVec R) ra t j' p q (hgen j' p q (by omega) h2) hE
        (hmade j' p q (by omega) h2) (fun p' q' => hcarry (j' + 1) p' q' (by omega)) (fun p' q' => (ih (j' + 1) (by omega) (by omega)).re p' q')
    have hO : Outs LG room dc x ra t T j (LpFr t.regs.r14.toBitVec R) :=
      { gen := fun j' p q h1 h2 => hgen j' p q (by omega) h2
        on := fun j' p q h1 h2 => (hline j' p q h1 h2).1
        fnread := fun j' p q h1 h2 => (hline j' p q h1 h2).2.1
        ie := fun j' p q h1 h2 => (hline j' p q h1 h2).2.2.1
        appmk := fun j' p q h1 h2 => (hline j' p q h1 h2).2.2.2
        lam := fun j' p q h1 h2 g s hF hm => lam_runs hk LG hLG room dc hV hmkl x 0 (by decide) _ ra t j' p q g (hgen j' p q (by omega) h2) hE (hmade j' p q (by omega) h2) hF hm
        pi := fun j' p q h1 h2 g s hF hm => pi_runs hk LG hLG room dc hV hmkp x 0 (by decide) _ ra t j' p q g (hgen j' p q (by omega) h2) hE (hmade j' p q (by omega) h2) hF hm
        carry := fun j' p q h1 _ => hcarry j' p q (by omega)
        step := fun j' p q h1 _ => hstep j' p q (by omega)
        next := fun j' p q h1 _ => hnext j' p q (by omega)
        give := hE }
    obtain ⟨h1, h2, h3⟩ := hloop LG hLG hV room dc x R ra t T j hA hO
    refine ⟨fun p q g s hF hm => (hline j p q (Nat.le_refl _) hF.lt).1 g s hF hm, h1, h2, h3⟩

end

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64}
  {t : MachineData}

/-- `LineRuns` at the line `j` of a cut `app`, `lam` or `pi`, the loop's cut table as the target. -/
theorem lines_at {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (hLG : LGKeep LG) (hV : TablesKeep2 V)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi")) (hA : RdLoopAcc t.regs.r14.toBitVec) (j : Nat) :
    LineRuns LG room dc x R ra t ((cuts LG room dc x (LpFr t.regs.r14.toBitVec R) ra t).Tgt
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) (10 * (x.ls.length - j) + 1008)) j := by
  refine lines_runs hk hloop LG hLG room dc hV hmka hmkl hmkp x R ra t hA j ?_ (give_at _ _ _) ?_ ?_ ?_ ?_ (x.ls.length - j) j (Nat.le_refl _) (Nat.le_refl _)
  · intro j' p' q' hj' hlt g' s' hL' hm'
    exact Runs.done (Or.inr ⟨.gen j' p' q' g', rfl, ⟨⟨hL'.norm, hlt⟩, hm'⟩, by
      show 10 * (x.ls.length - j') + 1006 < 10 * (x.ls.length - j) + 1008; omega⟩)
  · intro j' p' q' hj' hlt g' e h p2 q2 s' h1 h2 h3 h4 h5 h6 hm'
    exact Runs.done (Or.inr ⟨.made j' p' q' g' e h p2 q2, rfl, ⟨⟨h1, h2, h3, h4, h5, h6⟩, hm'⟩, by
      show 10 * (x.ls.length - j') + 1005 < 10 * (x.ls.length - j) + 1008; omega⟩)
  · intro j' p' q' hj' g' s' h1 h2 h3 h4 hm'
    have hl : j' ≤ x.ls.length := h1.1.2.2.2.2.2.2.2.1
    exact Runs.done (Or.inr ⟨.carry j' p' q' g', rfl, ⟨⟨h1, h2, h3, h4⟩, hm'⟩, by
      show 10 * (x.ls.length - j') + 1010 < 10 * (x.ls.length - j) + 1008; omega⟩)
  · intro j' p' q' hj' g' s' h1 h2 hm'
    have hl : j' ≤ x.ls.length := h1.1.2.2.2.2.2.2.2.1
    exact Runs.done (Or.inr ⟨.step j' p' q' g', rfl, ⟨⟨h1, h2⟩, hm'⟩, by
      show 10 * (x.ls.length - j') + 1011 < 10 * (x.ls.length - j) + 1008; omega⟩)
  · intro j' p' q' hj' g' s' h1 h2 hm'
    have hl : j' ≤ x.ls.length := h1.1.2.2.2.2.2.2.2.1
    exact Runs.done (Or.inr ⟨.next j' p' q' g', rfl, ⟨⟨h1, h2⟩, hm'⟩, by
      show 10 * (x.ls.length - j') + 1009 < 10 * (x.ls.length - j) + 1008; omega⟩)

end

section
variable {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
  (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
  (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
  (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hA : RdLoopAcc t.regs.r14.toBitVec)
  (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
include hk hloop hLG hV hmka hmkl hmkp hA

set_option maxHeartbeats 1000000 in
/-- **The cut `app`**: an application line, and all lines of the three kinds that follow it in one run. -/
theorem r_app : (cuts LG room dc x (LpFr t.regs.r14.toBitVec R) ra t).Region
    ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) (.app j p q g) := by
  xenter hk
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  have hboth := lines_at (LG := LG) (room := room) (dc := dc) (x := x) (R := R) (ra := ra) (t := t) hk hloop hLG hV hmka hmkl hmkp hA j
  have h6 : Win (bytesU x.L) (off x.ls j) kApp6 := by
    have h6 := congrArg (List.take 6) hh
    rw [List.take_take, show min 6 8 = 6 from rfl] at h6
    unfold Win
    rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop]
    exact h6
  obtain ⟨hsp, -, -, -, -, -, hbp, -, -, -, -, -, -, -, -, -, -, hstk, -, -⟩ := id hL.1
  have hlive : s.regs.rbp.toBitVec.msb = false → ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s.regs.r13.toBitVec g := by
    intro hs
    rw [hbp] at hs
    have h255 : (ieW 255#8).msb = true := by decide
    have hP := hL.2.2.2
    generalize s.regs.r13.toBitVec = r13 at hP ⊢
    cases hP with
    | none h1 h2 h3 h4 h5 => rw [h4, h255] at hs; exact Bool.noConfusion hs
    | live n d1 d2 h3 h9 ho hi hf hd h1 hN hl h1' =>
      refine ⟨n, h3, h9, d1, d2, ho, hi, hf, fun e => ?_, fun h4 => ?_, hd, h1⟩
      · rw [hi, e, h255] at hs; exact Bool.noConfusion hs
      · cases hd with
        | img pre hpre a1 a2 a3 => exact a1
        | dead a1 => omega
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem]
  xrun hk stops ["ps_plain__app_on", "ps_plain__app_re"]
  ·
    rename_i hns
    refine exit_runs fun m hm => hboth.re p q g _ ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, h6, by decide, rfl, hcn⟩ ?_
      (by simp only [LoopMem]; exact hm)
    exact hlive hns
  · refine exit_runs fun m hm => hboth.on p q g _ ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, h6, by decide, rfl, hcn⟩
      (by simp only [LoopMem]; exact hm)

/-- **The cut `lam`.** -/
theorem r_lam : (cuts LG room dc x (LpFr t.regs.r14.toBitVec R) ra t).Region
    ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) (.lam j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  have hB := lines_at (LG := LG) (room := room) (dc := dc) (x := x) (R := R) (ra := ra) (t := t) hk hloop hLG hV hmka hmkl hmkp hA j
  exact lamhead_runs hk LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t hA.1 j p q g (gen_at hj _)
    (fun g' s' h1 h2 h3 h4 h5 hm' => lam_runs hk LG hLG room dc hV hmkl x 20 (by decide) _ ra t j p q g' (gen_at hj _) (give_at _ _ _) (made_at _)
      ⟨h1, h3, h4, by decide, h5, h2⟩ hm') (fun n h6 h8 => (hB.six n h6 h8).1) (fun w v hwv => (hB.nine w v hwv).1)
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm

/-- **The cut `pi`.** -/
theorem r_pi : (cuts LG room dc x (LpFr t.regs.r14.toBitVec R) ra t).Region
    ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) (.pi j p q g) := by
  intro s hpre m hm
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  have hB := lines_at (LG := LG) (room := room) (dc := dc) (x := x) (R := R) (ra := ra) (t := t) hk hloop hLG hV hmka hmkl hmkp hA j
  exact pihead_runs hk LG room dc x (KtCells t.regs.r14.toBitVec ∗ R) ra t hA.1 j p q g
    (fun g' s' h1 h2 h3 h4 h5 hm' => pi_runs hk LG hLG room dc hV hmkp x 20 (by decide) _ ra t j p q g' (gen_at hj _) (give_at _ _ _) (made_at _)
      ⟨h1, h3, h4, by decide, h5, h2⟩ hm') (fun n h6 h8 => (hB.six n h6 h8).2) (fun w v hwv => (hB.nine w v hwv).2)
    (LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) hj hh hcn hm

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
