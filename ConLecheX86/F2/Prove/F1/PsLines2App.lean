import ConLecheX86.F2.Prove.F1.PsLines2AppIe
import ConLecheX86.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.F2.Prove.F1.PsLines2AppRd
import ConLecheX86.F2.Prove.F1.PsLines2AppLearn
import ConLecheX86.F2.Prove.F1.PsLines2AppEnd
import ConLecheX86.F2.Prove.F1.PsLines2AppOld
import ConLecheX86.F2.Prove.F1.PsLines2AppArg
import ConLecheX86.F2.Prove.F1.PsLines2AppFn
import ConLecheX86.F2.Prove.F1.PsLines2RunMade

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem appIe_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hmk : AppMkH LG room dc x R ra t j p q T)
    (hold : OldH LG room dc x R ra t j p q T) (hrun : RunMadeH LG room dc x R ra t j p q T) : IeH LG room dc x R ra t j p q T := by
  intro g P a f s hF hP ha hf hsi hdi hdx hm
  have hR : ∀ i, (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i := fun
    | .ie g P a f => ai_ie hk LG room dc x R ra t j p q hold hrun hV hLG g P a f
    | .cnt g c P a f n => ai_cnt hk LG room dc x R ra t j p q g c P a f n
    | .fin g P a f n => ai_fin hk LG room dc x R ra t j p q hgen hmk g P a f n
    | .ieread g P a f => ai_ieread hk LG room dc x R ra t j p q hgen g P a f
    | .ierdv g P a f => ai_ierdv hk LG room dc x R ra t j p q hgen g P a f
    | .dead g a f => ai_dead hk LG room dc x R ra t j p q g a f
    | .learnt g a f => ai_learnt hk LG room dc x R ra t j p q hmk g a f
  exact runs_trans ((aicuts LG room dc x R ra t j p q).runs_label hR (.ie g P a f) rfl ⟨hF, hP, ha, hf, hsi, hdi, hdx⟩ hm) fun _ h => h

/-- The first form at `ps_lines__fnread`, as the loop enters it. -/
theorem fnread_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hie : IeH LG room dc x R ra t j p q T)
    (hredo : RedoH LG room dc x R ra t j p q T) : FnreadH LG room dc x R ra t j p q T := by
  intro g P a s hF hax hm
  have hR : ∀ i, (afcuts false LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) i := fun
    | .fn P a => af_fn hk false LG room dc x R ra t j p q g hie P a
    | .fnread P a => af_fnread hk false LG room dc x R ra t j p q g (fun _ => hredo) P a
    | .fnnum P a => af_fnnum hk false LG room dc x R ra t j p q g hgen P a
    | .frdv P a => af_frdv hk false LG room dc x R ra t j p q g hgen hie P a
  exact runs_trans ((afcuts false LG room dc x R ra t j p q g).runs_label hR (.fnread P a) rfl ⟨hF, hax⟩ hm) fun _ h => h

/-- **One application line by the first form**: from its head, from behind its argument, from behind its function; a line made in place hands the next one
to the loop (`ReH`). -/
theorem appLine_runs {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W))
    (hg : GenH LG room dc x R ra t j p q T) (hE : GiveH R t T) (hmade : MadeH LG room dc x R ra t j p q T)
    (hcarry : ∀ p' q', CarryH LG room dc x R ra t (j + 1) p' q' T) (hre : ∀ p' q', ReH LG room dc x R ra t (j + 1) p' q' T) :
    OnH LG room dc x R ra t j p q T ∧ FnreadH LG room dc x R ra t j p q T ∧ IeH LG room dc x R ra t j p q T ∧ AppMkH LG room dc x R ra t j p q T := by
  have hrun := runMade_runs hk LG room dc x R ra t j p q hre hcarry
  have hold := old_runs hk LG hLG room dc hV x R ra t j p q hrun
  have hend := appMk_runs hk LG hLG room dc hV hmk x R ra t j p q hE hmade
  have hie := appIe_runs hk LG hLG room dc hV x R ra t j p q hg hend hold hrun
  have hfn1 := fn_runs_k hk LG room dc x R ra t j p q hg hie
  have hredo := redo_runs hk LG room dc x R ra t j p q hg hfn1
  exact ⟨arg_runs hk LG room dc x R ra t j p q hg (fn_runs hk LG room dc x R ra t j p q hg hie hredo) hfn1,
    fnread_runs hk LG room dc x R ra t j p q hg hie hredo, hie, hend⟩

/-- **The run of application lines, both forms**: by induction on the lines left. `hloop` is the second loop's theorem. -/
theorem appRun_runs {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (k0 : Nat)
    (hgen : ∀ j p q, k0 ≤ j → j < x.ls.length → GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hE : GiveH (LpInv t.regs.r14.toBitVec ∗ R) t T)
    (hmade : ∀ j p q, k0 ≤ j → j < x.ls.length → MadeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T)
    (hcarry : ∀ j p q, k0 < j → CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    ∀ (m j : Nat), k0 ≤ j → x.ls.length - j ≤ m → ∀ (p : PState) (q : PImg V (withTab W)),
      OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T ∧ ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T := by
  intro m
  induction m with
  | zero =>
    intro j _ h p q
    exact ⟨fun g s hF _ => absurd hF.lt (by omega), fun g s hF _ _ => absurd hF.lt (by omega)⟩
  | succ m ih =>
    intro j hj h p q
    have hline : ∀ j' p q, j ≤ j' → j' < x.ls.length → OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j' p q T ∧
        FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j' p q T ∧ IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j' p q T ∧
        AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j' p q T :=
      fun j' p q h1 h2 => appLine_runs hk LG hLG room dc hV hmk x (LpInv t.regs.r14.toBitVec ∗ R) ra t j' p q (hgen j' p q (by omega) h2) hE
        (hmade j' p q (by omega) h2) (fun p' q' => hcarry (j' + 1) p' q' (by omega)) (fun p' q' => (ih (j' + 1) (by omega) (by omega) p' q').2)
    refine ⟨fun g s hF hm => (hline j p q (Nat.le_refl _) hF.lt).1 g s hF hm, ?_⟩
    exact hloop LG hLG hV room dc x R ra t T j hLP (fun j' p q h1 h2 => hgen j' p q (by omega) h2) (fun j' p q h1 h2 => (hline j' p q h1 h2).1)
      (fun j' p q h1 h2 => (hline j' p q h1 h2).2.1) (fun j' p q h1 h2 => (hline j' p q h1 h2).2.2.1) (fun j' p q h1 h2 => (hline j' p q h1 h2).2.2.2)
      (fun j' p q h1 h2 => hcarry j' p q (by omega)) hE p q

set_option maxHeartbeats 1000000 in
/-- **The cut `app`**: an application line, and all that follow it in one run, by both forms. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (hLG : LGKeep LG)
    (room : Room) (dc : Nat) (hV : TablesKeep2 V) (hmk : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) :
    (cuts LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t).Region
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpInv t.regs.r14.toBitVec ∗ R) ra t) (.app j p q g) := by
  xenter hk
  obtain ⟨hL, hj, hh, hcn⟩ := hpre
  have hboth : OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q ((cuts LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t).Tgt
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpInv t.regs.r14.toBitVec ∗ R) ra t) (10 * (x.ls.length - j) + 1008)) ∧
      ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q ((cuts LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t).Tgt
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpInv t.regs.r14.toBitVec ∗ R) ra t) (10 * (x.ls.length - j) + 1008)) := by
    refine appRun_runs hk hloop LG hLG room dc hV hmk x R ra t hLP j ?_ ?_ ?_ ?_ (x.ls.length - j) j (Nat.le_refl _) (Nat.le_refl _) p q
    · intro j' p' q' hj' hlt g' s' hL' hm'
      exact Runs.done (Or.inr ⟨.gen j' p' q' g', rfl, ⟨⟨hL'.norm, hlt⟩, hm'⟩, by
        show 10 * (x.ls.length - j') + 1006 < 10 * (x.ls.length - j) + 1008; omega⟩)
    · intro a s' hg hm'
      exact Runs.done (Or.inl (ps_end2 (s := t) rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hg hm'))
    · intro j' p' q' hj' hlt g' e h p2 q2 s' h1 h2 h3 h4 h5 h6 hm'
      exact Runs.done (Or.inr ⟨.made j' p' q' g' e h p2 q2, rfl, ⟨⟨h1, h2, h3, h4, h5, h6⟩, hm'⟩, by
        show 10 * (x.ls.length - j') + 1005 < 10 * (x.ls.length - j) + 1008; omega⟩)
    · intro j' p' q' hj' g' s' h1 h2 h3 h4 hm'
      exact Runs.done (Or.inr ⟨.carry j' p' q' g', rfl, ⟨⟨h1, h2, h3, h4⟩, hm'⟩, by
        show 10 * (x.ls.length - j') + 1010 < 10 * (x.ls.length - j) + 1008; omega⟩)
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
  xrun hk stops ["ps_lines__app_on", "ps_lines__app_re"]
  ·
    rename_i hns
    refine exit_runs fun m hm => hboth.2 g _ ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, h6, by decide, rfl, hcn⟩ ?_
      (by simp only [LoopMem]; exact hm)
    exact hlive hns
  · refine exit_runs fun m hm => hboth.1 g _ ⟨LoopRegs.same hL rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hj, h6, by decide, rfl, hcn⟩
      (by simp only [LoopMem]; exact hm)

end ConLecheX86.F2.Prove.F1.PsLines2
