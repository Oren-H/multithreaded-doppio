import ConLecheX86.F2.Prove.F1.Gap.View
import ConLecheX86.F2.Prove.F1.PsLines3View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open ConLecheX86.Prove.Twin (IdKeepW)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.Apply (MaskScr)
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

/-- The parse state's cells, the word `S_GAPS`, the list of far numbers, the input's pieces: without the two words of the line. -/
def PCellsN (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : SepProp :=
  PCells V W B S q ∗ ((S + 3696#64) ↦₃₂ gapWord k.g) ∗ FarCells S k.F ∗ chunkCells k.cs

theorem pcellsG_eq (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : PCellsG V W B S q k = (PCellsN V W B S q k ∗ MaskScr S) := by
  unfold PCellsG PCellsN
  ac_rfl

variable [XHost]

/-- The contract of `pg_line` without the two words. -/
def pgLineN (V : Tables2) (W : RestView) (room : Room) : Contract (PgArgsG V W) :=
  { pgLineG V W room with
    pre := fun x t => (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsN V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
    post := fun x t _ => ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
      ⌜stepG room x.first (x.p, x.k.m) (line x.L) = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
        PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
      ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsN V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k') }

/-- The contract of `ps_lines` without the two words. -/
def psLinesN (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) :=
  { psLinesG V W room with
    pre := fun x t => (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsN V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
    post := fun x t _ => ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
      ⌜linesR (applyLineMF2 room) (x.p, x.k.m) x.ls = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
        PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
      ((x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsN V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k') }

/-- **A contract with the two words of the line that is read lent**: `pg_line` writes them; what they hold before
and behind the call says nothing. -/
def withScr {α : Type} (c : Contract α) : Contract α where
  pre x t := c.pre x t ∗ MaskScr t.regs.r14.toBitVec
  args x t := c.args x t
  post x t s := c.post x t s ∗ MaskScr t.regs.r14.toBitVec
  res x t s := c.res x t s
  ends x t a s := c.ends x t a s
  acc x t := c.acc x t

/-- **`pg_line` with the two words lent.** -/
theorem pgLineN_of {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (pgLineG V W room).Meets d e) : (withScr (pgLineN V W room)).Meets d e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ⟨y, emp, ?_, hargs, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]
    simp only [withScr, pgLineN, pgLineG, pcellsG_eq]
    exact Entails.of_eq (by ac_rfl)
  · rw [sepConj_emp]
    simp only [withScr, pgLineN, pgLineG, pcellsG_eq, sepExists_sepConj]
    refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => ?_
    refine Entails.sepExists_right p' (Entails.sepExists_right k' (Entails.sepExists_right q' (Entails.of_eq (by ac_rfl))))

attribute [local irreducible] RdMem RdTab RdLoop MaskScr

omit [XHost] in
/-- (variables only) -/
theorem ac_mem (P A G M F C : SepProp) : ((P ∗ A) ∗ (G ∗ M ∗ F ∗ C)) = ((P ∗ (A ∗ M)) ∗ (G ∗ F ∗ C)) := by ac_rfl

/-- An image over the view that the parse sees, over the view inside, and back: by way of the view `W` (two views compared at once make the kernel count from one address to another). -/
def inMem {V : Tables2} {W : RestView} (q : PImg V (withMem W)) : PImg V (withTab (withLoop W)) := ofW (onLoop (unMem q))
def outMem {V : Tables2} {W : RestView} (q : PImg V (withTab (withLoop W))) : PImg V (withMem W) := onMem (unLoop (toW q))

theorem inMem_un {V : Tables2} {W : RestView} (q : PImg V (withMem W)) : unLoop (toW (inMem q)) = unMem q := by
  obtain ⟨a, b, c, d⟩ := q
  rfl

theorem inMem_out {V : Tables2} {W : RestView} (q : PImg V (withTab (withLoop W))) : inMem (outMem q) = q := by
  obtain ⟨a, b, c, d⟩ := q
  rfl

theorem ro_mem (W : RestView) : (withMem W).ro = W.ro := rfl
theorem ro_tab (W : RestView) : (withTab W).ro = W.ro := rfl
theorem ro_loop (W : RestView) : (withLoop W).ro = W.ro := rfl

/-- The parse state's cells over the view inside: those over the view that the parse sees, and the two words. -/
theorem pcells_mem {V : Tables2} {W : RestView} (B S : BitVec 64) (q : PImg V (withMem W)) (k : FarS) :
    PCellsG V (withMem W) B S q k = PCellsN V (withTab (withLoop W)) B S (inMem q) k := by
  have e1 := PCells_withMem B S q
  have e2 := PCells_tabLoop B S (inMem q)
  rw [inMem_un] at e2
  unfold PCellsG PCellsN
  generalize PCells V (withMem W) B S q = X1 at e1 ⊢
  generalize PCells V (withTab (withLoop W)) B S (inMem q) = X2 at e2 ⊢
  subst e1
  subst e2
  exact ac_mem _ _ _ _ _ _

theorem pok_in {V : Tables2} {W : RestView} {p : PState} {k : FarS} {q : PImg V (withMem W)} (h : POKG V (withMem W) p k q) : POKG V (withTab (withLoop W)) p k (inMem q) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨o1, o2, o3, o4⟩ := h
  have o3' : W.ok p d := o3
  exact ⟨o1, o2, o3', o4⟩

theorem pok_out {V : Tables2} {W : RestView} {p : PState} {k : FarS} {q : PImg V (withTab (withLoop W))} (h : POKG V (withTab (withLoop W)) p k q) : POKG V (withMem W) p k (outMem q) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨o1, o2, o3, o4⟩ := h
  have o3' : W.ok p d := o3
  exact ⟨o1, o2, o3', o4⟩

theorem pacc_in {V : Tables2} {W : RestView} {B S : BitVec 64} {q : PImg V (withMem W)} (h : PAcc V (withMem W) B S q)
    (hN : ConLecheX86.Prove.F1.Apply.NamAcc S) : PAcc V (withTab (withLoop W)) B S (inMem q) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨m1, m2, m3, m4, m5⟩ := h
  have m4' : W.acc S d := m4
  exact ⟨m1, m2, m3, ⟨m4', m5.2⟩, m5.1, hN⟩

theorem pacc_out {V : Tables2} {W : RestView} {B S : BitVec 64} {q : PImg V (withTab (withLoop W))} (h : PAcc V (withTab (withLoop W)) B S q) : PAcc V (withMem W) B S (outMem q) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨m1, m2, m3, ⟨m4, m6⟩, m5⟩ := h
  have m4' : W.acc S d := m4
  exact ⟨m1, m2, m3, m4', m5.1, m6⟩

theorem keep_out {V : Tables2} {W : RestView} {q : PImg V (withMem W)} {q' : PImg V (withTab (withLoop W))} (h : (withTab (withLoop W)).keep (inMem q).wi q'.wi) :
    (withMem W).keep q.wi (outMem q').wi := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  have h' : W.keep d d' := h
  exact h'

theorem ro_in (W : RestView) : (withMem W).ro = (withTab (withLoop W)).ro := by rw [ro_mem, ro_tab, ro_loop]

theorem pre_in {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withMem W)) (base : BitVec 64) (ls : List (List UInt8)) (L : List (BitVec 8)) (t : MachineData) :
    (psLinesG V (withMem W) room).pre ⟨p0, k0, q0, base, ls, L⟩ t ⊢ (psLinesN V (withTab (withLoop W)) room).pre ⟨p0, k0, inMem q0, base, ls, L⟩ t := by
  show (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (withMem W).ro ∗ PCellsG V (withMem W) t.regs.r15.toBitVec t.regs.r14.toBitVec q0 k0 ⊢
    (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (withTab (withLoop W)).ro ∗ PCellsN V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (inMem q0) k0
  rw [pcells_mem, ro_in]
  exact entails_refl _

/-- What `ps_lines` hands back, at one image. -/
theorem post_one {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withMem W)) (base : BitVec 64) (ls : List (List UInt8)) (L : List (BitVec 8))
    (t : MachineData) (p' : PState) (k' : FarS) (q' : PImg V (withTab (withLoop W)))
    (hp : linesR (applyLineMF2 room) (p0, k0.m) ls = .ok (p', k'.m) ∧ POKG V (withTab (withLoop W)) p' k' q' ∧
      PAccG V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 (inMem q0).img q'.img ∧ (withTab (withLoop W)).keep (inMem q0).wi q'.wi ∧ IdKeepW (inMem q0).ids q'.ids ∧ k0.keep k') :
    linesR (applyLineMF2 room) (p0, k0.m) ls = .ok (p', k'.m) ∧ POKG V (withMem W) p' k' (outMem q') ∧
      PAccG V (withMem W) t.regs.r15.toBitVec t.regs.r14.toBitVec (outMem q') k' ∧ Grow2 q0.img (outMem q').img ∧ (withMem W).keep q0.wi (outMem q').wi ∧ IdKeepW q0.ids (outMem q').ids ∧ k0.keep k' := by
  obtain ⟨p1, p2, ⟨m1, hc⟩, p4, p5, p6, p7⟩ := hp
  refine ⟨p1, pok_out p2, ⟨pacc_out m1, hc⟩, ?_, keep_out p5, ?_, p7⟩
  · obtain ⟨a, b, c, d⟩ := q0
    obtain ⟨a', b', c', d'⟩ := q'
    exact p4
  · obtain ⟨a, b, c, d⟩ := q0
    obtain ⟨a', b', c', d'⟩ := q'
    exact p6

theorem post_out {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withMem W)) (base : BitVec 64) (ls : List (List UInt8)) (L : List (BitVec 8))
    (t s : MachineData) : (psLinesN V (withTab (withLoop W)) room).post ⟨p0, k0, inMem q0, base, ls, L⟩ t s ⊢ (psLinesG V (withMem W) room).post ⟨p0, k0, q0, base, ls, L⟩ t s := by
  unfold psLinesN psLinesG
  dsimp only
  refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
  refine entails_trans ?_ (sepExists_intro p')
  refine entails_trans ?_ (sepExists_intro k')
  refine entails_trans ?_ (sepExists_intro (outMem q'))
  rw [pcells_mem, inMem_out, ro_in]
  exact pure_intro (post_one room p0 k0 q0 base ls L t p' k' q' hp)

/-- **From `ps_lines` inside to the contract that the parse calls.** -/
theorem psLinesG_of {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (psLinesN V (withTab (withLoop W)) room).Meets d e) :
    (psLinesG V (withMem W) room).Meets d e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨p0, k0, q0, base, ls, L⟩ := y
  obtain ⟨a1, a2, a3, a4, a5⟩ := hargs
  obtain ⟨g1, g2, g3, g4⟩ := hacc
  refine ⟨⟨p0, k0, inMem q0, base, ls, L⟩, emp, ?_, ⟨a1, a2, a3, pok_in a4, a5⟩, ⟨g1, g2, pacc_in g3 g4.2.2, g4⟩, fun s => ?_, fun _ _ => trivial,
    fun a s h => (show ConLecheX86.Prove.Exit.GiveUpAt t.noMem a s from h)⟩
  · rw [sepConj_emp]; exact pre_in room p0 k0 q0 base ls L t.noMem
  · rw [sepConj_emp]; exact post_out room p0 k0 q0 base ls L t.noMem s

end ConLecheX86.F2.Prove.F1.Gap
