import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGaps
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsEntry
import ConLecheX86.F2.Prove.F1.Gap.PsStep
import ConLecheX86.Plain.F2.Prove.F1.Gap.PsGen
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Loop
import ConLecheX86.Plain.F2.Prove.F1.PsLines6All

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.Prove.F1.PsLines (off off_zero)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2 _root_.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost] {V : Tables2} {W : RestView}

/-! ## The cells -/

/-- The parse state's cells over the view with the word `S_GAPS` and the list, the input's pieces beside them: those over `W`. -/
theorem cells_tab (B S : BitVec 64) (cs : Chunks) (k : FarS) (hk : k.cs = cs) (q : PImg V (withTab W)) :
    PCells V (withTab (farView (gapWord k.g) cs W)) B S (gapImg k.F q) ∗ chunkCells cs = PCellsG V (withTab W) B S q k := by
  rw [PCells_withTab, cells_gap]
  unfold PCellsG
  rw [PCells_withTab, hk]
  ac_rfl

/-- The same with the words of the second loop. -/
theorem cells_loopG (B S : BitVec 64) (k : FarS) (q : PImg V (withTab (withLoop W))) :
    PCellsG V (withTab (withLoop W)) B S q k = (PCellsG V (withTab W) B S (dnLoop q) k ∗ RdLoop S) := by
  unfold PCellsG
  rw [PCells_loop]
  ac_rfl

/-! ## The outcomes -/

/-- **What the fast ways hand back** is an outcome over the law, the mark 0. -/
theorem outcome_gap {room : Room} {d : Nat} {x : LsArgsG V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (hx : DenseAt x.p x.k.m) (hcR : ∀ c ∈ x.k.cs, RdOK c.1 c.2.length)
    (h : (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab (farView (gapWord false) x.k.cs W)) room).Outcome d (gapArgs false x) R ra t st) :
    (psLinesG V (withTab W) room).Outcome d x R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (sepConj_mono_left ?_) h) h) hmem⟩, hk, trivial⟩
    simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, psLinesG]
    refine sepExists_elim fun p' => sepExists_elim fun q' => ?_
    obtain ⟨img', vi', ids', wi', F'⟩ := q'
    refine pure_elim fun hp => ?_
    obtain ⟨p1, ⟨o1, o2, o3, hF⟩, ⟨c1, c2, c3, ⟨c4, hFa⟩, c5⟩, p4, ⟨p5, hFb, hFl⟩, p6⟩ := hp
    obtain ⟨m', hm', hd⟩ := ConLecheX86.F2.Prove.F1.RenumLines.linesR_of_linesM (room := room) hx p1
    have hg : GapOK p' m' img' ids' false := by rw [hd.1]; exact GapOK.ofImg o1
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro (⟨m', m', false, x.k.cs, F', turnFars ids'⟩ : FarS))
    refine entails_trans ?_ (sepExists_intro (⟨img', vi', ids', wi'⟩ : PImg V (withTab W)))
    refine entails_trans ?_ (pure_intro ⟨hm', ⟨hg, o2, o3, hF.ok hg _⟩, ⟨⟨c1, c2, c3, c4, c5⟩, hcR, hFa⟩, p4, p5, p6, rfl, hFb, hFl⟩)
    rw [← cells_tab _ _ x.k.cs ⟨m', m', false, x.k.cs, F', turnFars ids'⟩ rfl]
    show (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗
        PCells V (withTab (farView (gapWord false) x.k.cs W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (gapImg F' (⟨img', vi', ids', wi'⟩ : PImg V (withTab W))) ⊢
      (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
        PCells V (withTab (farView (gapWord false) x.k.cs W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (gapImg F' (⟨img', vi', ids', wi'⟩ : PImg V (withTab W))) ∗ chunkCells x.k.cs
    xent
  · exact Or.inr ⟨he, hany⟩

/-- The lines of a call over the view with the loop's words, over the view without. -/
def dnArgsG (y : LsArgsG V (withTab (withLoop W))) : LsArgsG V (withTab W) := ⟨y.p, y.k, dnLoop y.q, y.base, y.ls, y.L, y.x0⟩

/-- **The loop's words, framed inside, go back into the view.** -/
theorem outcome_loopG {room : Room} {d : Nat} {y : LsArgsG V (withTab (withLoop W))} {R : SepProp} {ra : Int64} {t : MachineData}
    {st : MachineState} (hPart14 : RdLoopAcc t.regs.r14.toBitVec)
    (h : (psLinesG V (withTab W) room).Outcome d (dnArgsG y) (LpFr t.regs.r14.toBitVec R) ra t st) :
    (psLinesG V (withTab (withLoop W)) room).Outcome d y R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, trivial⟩
    unfold LpFr
    rw [← sepConj_assoc (LpInv _), ← sepConj_assoc]
    refine sepConj_mono_left (entails_trans (sepConj_mono_right (lpFr_raw _)) ?_)
    simp only [psLinesG, sepExists_sepConj, sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨⟨m1, m2, m3, m4⟩, hc⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro k')
    refine entails_trans ?_ (sepExists_intro (upLoop q'))
    refine entails_trans ?_ (pure_intro ⟨p1, p2, ⟨⟨m1, m2, m3, ⟨m4.1, hPart14⟩, m4.2⟩, hc⟩, p4, p5, p6⟩)
    rw [cells_loopG]
    exact entails_refl _
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    unfold LpFr
    rw [← sepConj_assoc (LpInv _), ← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- A region with a weaker end. -/
theorem region_mono {ι : Type} {C : Cuts ι} {post post' : MachineState → Prop} {i : ι} (h : C.Region post i) (hp : ∀ st, post st → post' st) : C.Region post' i :=
  fun s hs m hm => runs_trans (h s hs m hm) fun _ hst => Runs.done (hst.imp (hp _) id)

/-! ## The composition -/

/-- The entry's cut inside the loop's table: it is not entered again. -/
theorem entry_in {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgsG V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData)
    (hPart14 : RdLoopAcc t.regs.r14.toBitVec) (hx0 : x.q.ids.xl ≤ x.p.exprs.size) :
    (cuts lgList room dc (gapArgs false x) (LpFr t.regs.r14.toBitVec R) ra t).Region
      ((psLinesG V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) .entry := by
  intro s hpre m hm
  obtain ⟨e1, e2, e3, e4, e5, ⟨a1, a2, a3, a4⟩, e7, e8, e9⟩ := hpre
  have h := r_entryG (V := V) (W := W) (z := gapWord false) (cs := x.k.cs) hk lgList room dc (gapArgs false x) R ra t hPart14
    (T := (cuts lgList room dc (gapArgs false x) (LpFr t.regs.r14.toBitVec R) ra t).Tgt
      ((psLinesG V (withTab W) room).Outcome (dc + 80) x (LpFr t.regs.r14.toBitVec R) ra t) (10 * x.ls.length + 1020)) (fun _ => a4) (fun _ => hx0)
    (fun _ g s' h1 h2 hm' => Runs.done (Or.inr ⟨.next 0 x.p (gapImg x.k.F x.q) g, rfl, ⟨⟨h1, h2⟩, hm'⟩, by
      show 10 * (x.ls.length - 0) + 1009 < 10 * x.ls.length + 1020; lia⟩)) (fun h => absurd rfl h)
  exact runs_trans ((encutsG room dc (gapArgs false x) (RdKt t.regs.r14.toBitVec ∗ R) ra t).runs_label (fun | .entry => h) .entry rfl ⟨e1, e2, e3, e4, e5, ⟨a1, a2, a3⟩, e7, e8, e9⟩
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (lpInv_raw _) (sepConj_mono_left (kt_raw _)))))) hm)) fun _ h => h

/-- **`ps_plain` meets the line loop's contract over the law**, on every host that holds its code, with reservation `dc + 80`, whenever its callees meet their contracts with
reservation `dc`. -/
theorem psLinesG_meets_code {k k' : Nat} (hk : XInfixAt code k) (hloop : ∀ cs, LoopStatement V (farView (gapWord false) cs W)) (hg : XInfixAt gcode k') (room : Room) {dc : Nat}
    (hdc : dc + 88 < 2 ^ 64) (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : TablesKeep2 V) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (hWN : NameKeep W)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hns : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hnn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const")) :
    (psLinesG V (withTab (withLoop W)) room).Meets (dc + 80) (Kraken.Labels.label! "ps_plain") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hLG : LGKeep lgList := fun hp hs => lgList_keep hp hs
  have hWN' : ∀ cs, NameKeep (farView (gapWord false) cs W) := fun _ _ _ _ _ _ h1 h2 => ⟨hWN h1.1 h2, h1.2⟩
  obtain ⟨g1, g2, ⟨m1, m2, m3, ⟨m4, hPart14⟩, m5⟩, hcR, hFa⟩ := hacc
  obtain ⟨a1, a2, a3, a4, hli⟩ := hargs
  let x : LsArgsG V (withTab W) := dnArgsG y
  let R' : SepProp := LpFr t.regs.r14.toBitVec R
  have hacc' : PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q := ⟨m1, m2, m3, m4, m5⟩
  have hok' : POKG V (withTab W) x.p x.k x.q := a4
  have hen := r_entryG (V := V) (W := W) (z := gapWord x.k.g) (cs := x.k.cs) hk lgList room dc (gapArgs x.k.g x) R ra t hPart14
    (T := (psLinesG V (withTab W) room).Outcome (dc + 80) x R' ra t)
    (fun hz => by
      have hb : x.k.g = false := by cases hb : x.k.g with | false => rfl | true => rw [hb] at hz; exact absurd hz (by decide)
      have h0 := hok'.1
      have h1 := hok'.2.2.2
      rw [hb] at h0 h1
      exact ⟨h0.dense.1, hok'.2.1, hok'.2.2.1, (FarOK.free h1).2.2⟩)
    (fun hz => by
      have hb : x.k.g = false := by cases hb : x.k.g with | false => rfl | true => rw [hb] at hz; exact absurd hz (by decide)
      exact x.x0 hb)
    (fun hz => by
      have hb : x.k.g = false := by cases hb : x.k.g with | false => rfl | true => rw [hb] at hz; exact absurd hz (by decide)
      have h0 := hok'.1
      have h1 := hok'.2.2.2
      rw [hb] at h0 h1 ⊢
      have hx : DenseAt x.p x.k.m := by rw [(FarOK.free h1).1]; exact h0.denseAt
      have hreg : ∀ i, (cuts lgList room dc (gapArgs false x) R' ra t).Region ((psLinesG V (withTab W) room).Outcome (dc + 80) x R' ra t) i := fun
          | .entry => entry_in hk room dc x R ra t hPart14 (x.x0 hb)
          | .next j p q g => region_mono (r_next hk room dc _ R' ra t j p q g) fun _ h => outcome_gap hx hcR h
          | .gen j p q g => r_genG hk room dc hLG hpg x hx hcR hli R' ra t (gaps_stands hk hg) j p q g
          | .app j p q g => region_mono (r_app hk (hloop _) lgList hLG room dc hV hmka hmkl hmkp _ R ra t hPart14 j p q g) fun _ h => outcome_gap hx hcR h
          | .lam j p q g => region_mono (r_lam hk (hloop _) lgList hLG room dc hV hmka hmkl hmkp _ R ra t hPart14 j p q g) fun _ h => outcome_gap hx hcR h
          | .pi j p q g => region_mono (r_pi hk (hloop _) lgList hLG room dc hV hmka hmkl hmkp _ R ra t hPart14 j p q g) fun _ h => outcome_gap hx hcR h
          | .nm j p q g => region_mono (r_nm hk lgList hLG (hWN' _) room dc hin hns hnn _ R' ra t j p q g) fun _ h => outcome_gap hx hcR h
          | .cst j p q g => region_mono (r_cst hk room dc hD hll hmc _ R' ra t j p q g) fun _ h => outcome_gap hx hcR h
          | .made j p q g e h p' q' => region_mono (r_made hk lgList room dc _ R' ra t j p q g e h p' q') fun _ h => outcome_gap hx hcR h
          | .genn j p q g N => region_mono (r_genn hk room dc _ R' ra t j p q g N) fun _ h => outcome_gap hx hcR h
          | .step j p q g => region_mono (r_step hk room dc _ R' ra t j p q g) fun _ h => outcome_gap hx hcR h
          | .carry j p q g => region_mono (r_carry hk room dc _ R' ra t j p q g) fun _ h => outcome_gap hx hcR h
          | .wipe .num j p q g rest => region_mono (r_wipe0 hk room dc _ R' ra t j p q g rest) fun _ h => outcome_gap hx hcR h
          | .wipe .nam j p q g rest => region_mono (r_wipe1 hk room dc _ R' ra t j p q g rest) fun _ h => outcome_gap hx hcR h
          | .wipe .lst j p q g rest => region_mono (r_wipe2 hk room dc _ R' ra t j p q g rest) fun _ h => outcome_gap hx hcR h
      exact fun g s' h1 h2 hm' => (cuts lgList room dc (gapArgs false x) R' ra t).runs_label hreg (.next 0 x.p (gapImg x.k.F x.q) g) rfl ⟨h1, h2⟩ hm')
    (fun _ g s' h1 h2 hm' => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h1
      refine gaps_stands (V := V) (W := W) hk hg room dc hpg x R' ra t 0 (x.p, x.k) x.q g s' ⟨b1, b2, b3, b4, b5, b6, ?_, Nat.zero_le _, rfl, hok', ⟨hacc', hcR, hFa⟩, Grow2.refl _,
        W.keep_refl _, ConLecheX86.Prove.Twin.IdKeepW.refl' _, .refl _, a3, g1, hstk, hdc, h2, hli⟩ hm'
      rw [b7, off_zero]; exact (BitVec.add_zero _).symm)
  refine runs_trans ((encutsG room dc (gapArgs x.k.g x) (RdKt t.regs.r14.toBitVec ∗ R) ra t).runs_label (fun | .entry => hen) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, ⟨a1, a2, a3⟩, ⟨g1, g2, m1, m2, m3, ⟨m4, hFa⟩, m5⟩, hstk, hdc⟩ ?_)
    fun _ h => runs_trans h fun _ h' => Runs.done (outcome_loopG hPart14 h')
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right ?_)) hmem
  have e : ∀ A B C D : SepProp, (A ∗ (C ∗ B)) ∗ D = A ∗ (B ∗ (C ∗ D)) := by intro A B C D; ac_rfl
  rw [← e]
  refine sepConj_mono_left ?_
  show (y.base ↦ᵣ y.L) ∗ _ ∗ W.ro ∗ PCellsG V (withTab (withLoop W)) _ _ y.q y.k ⊢
    ((y.base ↦ᵣ y.L) ∗ _ ∗ (W.ro ∗ chunkCells y.k.cs) ∗ PCells V (withTab (farView (gapWord y.k.g) y.k.cs W)) _ _ (gapImg y.k.F (dnLoop y.q))) ∗ RdLoop _
  rw [cells_loopG, ← cells_tab _ _ y.k.cs _ rfl]
  xent

end ConLecheX86.F2.Prove.F1.Gap

end ConLecheX86.Plain
