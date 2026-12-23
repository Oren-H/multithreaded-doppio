import ConLecheX86.F2.Prove.F1.PsLines2Loop
import ConLecheX86.F2.Prove.F1.PsLines3Entry
import ConLecheX86.F2.Prove.F1.PsLines3View

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The loop's words forgotten: 152 bytes of anything. -/
theorem lpInv_raw (S : BitVec 64) : LpInv S ⊢ memRegion (S + 2425088#64) 152 := by
  refine sepExists_elim fun w => sepExists_elim fun v => pure_elim fun _ => ?_
  unfold LpWords
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
  rw [lpRaw_split]
  exact (sepConj_mono (pts4 _ _) (sepConj_mono (entails_refl _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))))))))))))))

/-- An image over the view with the loop's words read over the view without. -/
def dnLoop {W : RestView} (q : PImg V (withTab (withLoop W))) : PImg V (withTab W) := ⟨q.img, q.vi, q.ids, q.wi⟩

/-- The other way. -/
def upLoop {W : RestView} (q : PImg V (withTab W)) : PImg V (withTab (withLoop W)) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem PCells_loop {W : RestView} (B S : BitVec 64) (q : PImg V (withTab (withLoop W))) :
    PCells V (withTab (withLoop W)) B S q = (PCells V (withTab W) B S (dnLoop q) ∗ memRegion (S + 2425088#64) 152) := by
  rw [PCells_withMem, PCells_withTab, sepConj_assoc]; rfl

/-- The lines of a call over the view with the loop's words, over the view without. -/
def dnArgs {W : RestView} (y : LsArgs V (withTab (withLoop W))) : LsArgs V (withTab W) := ⟨y.p, dnLoop y.q, y.base, y.ls, y.L⟩

/-- **An outcome of the loop's table is an outcome of the call**: the loop's words, framed there, go back into the view. -/
theorem outcome_loop {W : RestView} {room : Room} {d : Nat} {y : LsArgs V (withTab (withLoop W))} {R : SepProp} {ra : Int64} {t : MachineData}
    {st : MachineState} (hPart14 : RdLoopAcc t.regs.r14.toBitVec)
    (h : (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome d (dnArgs y) (LpInv t.regs.r14.toBitVec ∗ R) ra t st) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab (withLoop W)) room).Outcome d y R ra t st := by
  rcases h with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, trivial⟩
    rw [← sepConj_assoc]
    refine sepConj_mono_left (entails_trans (sepConj_mono_right (lpInv_raw _)) ?_)
    simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, sepExists_sepConj, sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun q' => pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨m1, m2, m3, m4⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro (upLoop q'))
    refine entails_trans ?_ (pure_intro ⟨p1, p2, ⟨m1, m2, m3, ⟨m4.1, hPart14⟩, m4.2⟩, p4, p5, p6⟩)
    rw [PCells_loop]
    exact entails_refl _
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

/-- The entry's cut inside the loop's table: it is not entered again. -/
theorem r_entry_in {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (hPart14 : RdLoopAcc t.regs.r14.toBitVec) :
    (cuts LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t).Region
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpInv t.regs.r14.toBitVec ∗ R) ra t) .entry := by
  intro s hpre m hm
  have h := r_entry (V := V) (W := W) hk LG room dc x R ra t hPart14
    (T := (cuts LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t).Tgt
      ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x (LpInv t.regs.r14.toBitVec ∗ R) ra t) (10 * x.ls.length + 1020))
    (fun g s' h1 h2 hm' => Runs.done (Or.inr ⟨.next 0 x.p x.q g, rfl, ⟨⟨h1, h2⟩, hm'⟩, by
      show 10 * (x.ls.length - 0) + 1009 < 10 * x.ls.length + 1020; omega⟩))
  exact runs_trans ((encuts room dc x R ra t).runs_label (fun | .entry => h) .entry rfl hpre
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (lpInv_raw _))))) hm)) fun _ h => h

/-- **`ps_lines` meets the line loop's twin contract** over the view with its own memory, on every host that holds its code, with reservation
`dc + 80`, whenever its callees meet their contracts with reservation `dc`. -/
theorem psLines3_meets_code {k : Nat} (hk : XInfixAt code k) (hloop : LoopStatement V W) (room : Room) {dc : Nat} (hdc : dc + 88 < 2 ^ 64)
    (hpg : (ConLecheX86.F2.Prove.Twin.pgLineCT V W room).Meets dc (Kraken.Labels.label! "pg_line"))
    (hV : TablesKeep2 V) (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us) (hWN : NameKeep W)
    (hmka : ConLecheX86.F2.Prove.Store.MkApp.mkAppRC.Meets dc (Kraken.Labels.label! "st_mk_app"))
    (hmkl : ConLecheX86.F2.Prove.Store.mkLamRC.Meets dc (Kraken.Labels.label! "st_mk_lam"))
    (hmkp : ConLecheX86.F2.Prove.Store.mkPiRC.Meets dc (Kraken.Labels.label! "st_mk_pi"))
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hns : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (hnn : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (hll : ∀ hs, (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets dc (Kraken.Labels.label! "st_mk_llist"))
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const")) :
    (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab (withLoop W)) room).Meets (dc + 80) (Kraken.Labels.label! "ps_lines") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hLG : LGKeep lgList := fun hp hs => lgList_keep hp hs
  obtain ⟨g1, g2, m1, m2, m3, ⟨m4, hPart14⟩, m5⟩ := hacc
  let x : LsArgs V (withTab W) := dnArgs y
  let R' : SepProp := LpInv t.regs.r14.toBitVec ∗ R
  have hreg : ∀ i, (cuts lgList room dc x R' ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R' ra t) i := fun
      | .entry => r_entry_in hk lgList room dc x R ra t hPart14
      | .next j p q g => r_next hk room dc x R' ra t j p q g
      | .gen j p q g => r_gen hk room dc hLG hpg x R' ra t j p q g
      | .app j p q g => r_app hk hloop lgList hLG room dc hV hmka x R ra t hPart14 j p q g
      | .lam j p q g => r_lam hk lgList hLG room dc hV hmkl x R' ra t j p q g
      | .pi j p q g => r_pi hk lgList hLG room dc hV hmkp x R' ra t j p q g
      | .nm j p q g => r_nm hk lgList hLG hWN room dc hin hns hnn x R' ra t j p q g
      | .cst j p q g => r_cst hk room dc hD hll hmc x R' ra t j p q g
      | .made j p q g e h p' q' => r_made hk lgList room dc x R' ra t j p q g e h p' q'
      | .genn j p q g N => r_genn hk room dc x R' ra t j p q g N
      | .step j p q g => r_step hk room dc x R' ra t j p q g
      | .carry j p q g => r_carry hk room dc x R' ra t j p q g
      | .wipe .num j p q g rest => r_wipe0 hk room dc x R' ra t j p q g rest
      | .wipe .nam j p q g rest => r_wipe1 hk room dc x R' ra t j p q g rest
      | .wipe .lst j p q g rest => r_wipe2 hk room dc x R' ra t j p q g rest
  have hen := r_entry (V := V) (W := W) hk lgList room dc x R ra t hPart14
    (T := (ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R' ra t)
    (fun g s' h1 h2 hm' => (cuts lgList room dc x R' ra t).runs_label hreg (.next 0 x.p x.q g) rfl ⟨h1, h2⟩ hm')
  refine runs_trans ((encuts room dc x R ra t).runs_label (fun | .entry => hen) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, ⟨g1, g2, m1, m2, m3, m4, m5⟩, hstk, hdc⟩ ?_)
    fun _ h => runs_trans h fun _ h' => Runs.done (outcome_loop hPart14 h')
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right ?_)) hmem
  rw [← sepConj_assoc]
  refine sepConj_mono_left ?_
  simp only [ConLecheX86.F2.Prove.Twin.psLinesCT, PCells_loop, sepConj_assoc]
  exact entails_refl _

end ConLecheX86.F2.Prove.F1.PsLines2
