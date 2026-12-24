import ConLecheX86.Plain.F2.Prove.F1.PsLines3View
import ConLecheX86.F2.Prove.F1.Gap.PsInner
import ConLecheX86.F2.Prove.F1.Gap.PsPick

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PsView (nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.Apply (MaskScr NamAcc)
open ConLecheX86.F2.Prove.F1.PsLines2 (MkRest MkRest_noRO RdMem RdKeys RdLoop withMem unMem onMem PCells_withMem)
open ConLecheX86.F2.Prove.F1.Gap (FarS POKG PgArgsG PCellsG PAccG pgLineG psLinesG stepG gapWord atNone)

namespace ConLecheX86.F2.Prove.F1.PlainBridge

abbrev tabV [XHost] (W : RestView) : RestView := ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.withTab W
abbrev loopV [XHost] (W : RestView) : RestView := ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.withLoop W
abbrev cellsP (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : SepProp := ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.PCellsG V W B S q k
abbrev pgP [XHost] (V : Tables2) (W : RestView) (room : Room) := ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.pgLineG V W room
abbrev psP [XHost] (V : Tables2) (W : RestView) (room : Room) := ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.psLinesG V W room

variable [XHost] {V : Tables2} {W : RestView}

/-- **The view `W` with what the reader keeps of the masks** beside its cells. -/
def mkView (W : RestView) : RestView where
  Img := W.Img
  cells S wi := W.cells S wi ∗ MkRest S
  ok := W.ok
  acc S wi := W.acc S wi ∧ (WrOK (S + 3112960#64) 20480 ∧ NamAcc S)
  keepE := W.keepE
  ro := W.ro
  roPlain := W.roPlain
  noRO S wi := .sepConj (W.noRO S wi) (MkRest_noRO S)
  keep := W.keep
  keep_refl := W.keep_refl
  keep_trans := W.keep_trans

/-- An image over `mkView W` read over `W`, and back. -/
def unMk (q : PImg V (mkView W)) : PImg V W := ⟨q.img, q.vi, q.ids, q.wi⟩
def onMk (q : PImg V W) : PImg V (mkView W) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem pcells_mk (B S : BitVec 64) (q : PImg V (mkView W)) : PCells V (mkView W) B S q = (PCells V W B S (unMk q) ∗ MkRest S) := by
  show ((StoreCells2 B S q.img ∗ (V.cells S q.vi ∗ _)) ∗ (W.cells S q.wi ∗ MkRest S)) = _
  rw [← SepProp.sepConj_assoc]; rfl

/-- The cells of the loops' contract over it: those of the parse's contract over `W`, and the masks beside the tables' places. -/
theorem cellsP_mk (B S : BitVec 64) (q : PImg V (mkView W)) (k : FarS) :
    cellsP V (mkView W) B S q k = (PCellsG V W B S (unMk q) k ∗ memRegion (S + 3112960#64) 20480) := by
  unfold cellsP ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.PCellsG PCellsG
  rw [pcells_mk, MkRest]
  ac_rfl

/-- **`pg_line` as the loops call it.** -/
theorem pgLine_plain {room : Room} {d : Nat} {e : Int64} (h : (pgLineG V W room).Meets d e) : (pgP V (mkView W) room).Meets d e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hargs
  obtain ⟨g1, ⟨k1, k2, k3, k4, k5⟩, g3, g4⟩ := hacc
  refine ⟨⟨y.p, y.k, unMk y.q, y.base, y.L, y.first⟩, memRegion (t.noMem.regs.r14.toBitVec + 3112960#64) 20480, ?_, ⟨h1, h2, h3, h4, h5⟩, ⟨g1, ⟨k1, k2, k3, k4⟩, g3, g4, k5.2⟩, fun s => ?_,
    fun s hs => hs, fun a s hs => hs⟩
  · show (y.base ↦ᵣ y.L) ∗ W.ro ∗ cellsP V (mkView W) _ _ y.q y.k ⊢ ((y.base ↦ᵣ y.L) ∗ W.ro ∗ PCellsG V W _ _ (unMk y.q) y.k) ∗ _
    rw [cellsP_mk]
    exact Entails.of_eq (by ac_rfl)
  · simp only [pgLineG, sepExists_sepConj, sepConj_assoc]
    refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨⟨m1, m2, m3, m4⟩, mc, mf, mn⟩, p4, p5, p6⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro k')
    refine entails_trans ?_ (sepExists_intro (onMk q'))
    refine entails_trans (Entails.of_eq ?_) (pure_intro ⟨p1, p2, ⟨⟨m1, m2, m3, m4, k5⟩, mc, mf⟩, p4, p5, p6⟩)
    show _ = (y.base ↦ᵣ y.L) ∗ W.ro ∗ cellsP V (mkView W) _ _ (onMk q') k'
    rw [cellsP_mk]
    show _ = (y.base ↦ᵣ y.L) ∗ W.ro ∗ PCellsG V W _ _ q' k' ∗ _
    ac_rfl

/-! ## The loops' own contract and the parse's -/

/-- The reader's own memory, in the loops' files and in the parse's: the same words. -/
theorem rdTab_eq (S : BitVec 64) : ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.RdTab S = RdKeys S := by
  unfold ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.RdTab RdKeys; rfl

/-- The table of names' numbers says the same of the same words. -/
theorem knTab_eq (ks : List (BitVec 64)) (ns : List (BitVec 32)) :
    ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.KnTab ks ns = ConLecheX86.F2.Prove.F1.PsLines2.KnTab ks ns :=
  propext ⟨fun h => ⟨h.lk, h.ln, fun p t n h1 h2 h3 h4 => by
      obtain ⟨d, i, l, e1, e2, e3, e4, e5⟩ := h.good p t n h1 h2 h3 h4
      exact ⟨d, i, l, e1, e2, e3, e4, ⟨e5.pos, e5.bytes, e5.lt, e5.lead⟩⟩⟩,
    fun h => ⟨h.lk, h.ln, fun p t n h1 h2 h3 h4 => by
      obtain ⟨d, i, l, e1, e2, e3, e4, e5⟩ := h.good p t n h1 h2 h3 h4
      exact ⟨d, i, l, e1, e2, e3, e4, ⟨e5.pos, e5.bytes, e5.lt, e5.lead⟩⟩⟩⟩

theorem rdLoop_eq (S : BitVec 64) : ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.RdLoop S = RdLoop S := by
  unfold ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.RdLoop RdLoop ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.RdKt ConLecheX86.F2.Prove.F1.PsLines2.RdKt
    ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2.KnRest ConLecheX86.F2.Prove.F1.PsLines2.KnRest
  simp only [knTab_eq]

/-- An image over the view that the parse sees, over the view of the loops, and back: by way of `W`. -/
def inP (q : PImg V (withMem W)) : PImg V (tabV (loopV (mkView W))) := ⟨q.img, q.vi, q.ids, q.wi⟩
def outP (q : PImg V (tabV (loopV (mkView W)))) : PImg V (withMem W) := ⟨q.img, q.vi, q.ids, q.wi⟩

theorem inP_out (q : PImg V (tabV (loopV (mkView W)))) : inP (outP q) = q := by obtain ⟨a, b, c, d⟩ := q; rfl

/-- The loops' cells over their view are the parse's over its own. -/
theorem cells_in (B S : BitVec 64) (q : PImg V (withMem W)) (k : FarS) : PCellsG V (withMem W) B S q k = cellsP V (tabV (loopV (mkView W))) B S (inP q) k := by
  obtain ⟨a, b, c, d⟩ := q
  have e : PCells V (tabV (loopV (mkView W))) B S (inP ⟨a, b, c, d⟩) =
      ((StoreCells2 B S a ∗ (V.cells S b ∗ ConLecheX86.Prove.F1.Apply.IdCells S c)) ∗ (((W.cells S d ∗ MkRest S) ∗ RdLoop S) ∗ RdKeys S)) := by
    rw [← rdTab_eq, ← rdLoop_eq]; rfl
  have e' : PCells V (withMem W) B S ⟨a, b, c, d⟩ = ((StoreCells2 B S a ∗ (V.cells S b ∗ ConLecheX86.Prove.F1.Apply.IdCells S c)) ∗ (W.cells S d ∗ RdMem S)) := rfl
  unfold cellsP ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.PCellsG PCellsG
  rw [e, e', RdMem, MkRest]
  ac_rfl

theorem psPlain_of {room : Room} {d : Nat} {e : Int64} (h : (psP V (tabV (loopV (mkView W))) room).Meets d e) : (atNone V (withMem W) room).Meets d e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨p0, k0, q0, base, ls, L⟩ := y
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, hx⟩ := hargs
  obtain ⟨g1, g2, ⟨m1, m2, m3, m4, m5, m6⟩, g4, g5, g6⟩ := hacc
  obtain ⟨m7, m8⟩ := m5
  have hx0 : k0.g = false → (inP q0).ids.xl ≤ p0.exprs.size := by
    intro hg
    have h0 := a4.1.ex
    dsimp only at h0
    rw [hg] at h0
    have h1 := (h0.dense rfl).2
    show q0.ids.xl ≤ _
    rw [← h1]; exact hx
  refine ⟨⟨p0, k0, inP q0, base, ls, L, hx0⟩, emp, ?_, ⟨a1, a2, a3, a4, a5⟩, ⟨g1, g2, ⟨m1, m2, m3, ⟨⟨m4, m8, g6⟩, m6⟩, m7⟩, g4, g5⟩, fun s => ?_, fun _ _ => trivial,
    fun a s h => (show ConLecheX86.Prove.Exit.GiveUpAt t.noMem a s from h)⟩
  · rw [sepConj_emp]
    show (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsG V (withMem W) _ _ q0 k0 ⊢
      (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ cellsP V (tabV (loopV (mkView W))) _ _ (inP q0) k0
    rw [cells_in]
    exact entails_refl _
  · rw [sepConj_emp]
    unfold psP ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap.psLinesG atNone psLinesG
    dsimp only
    refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
    obtain ⟨p1, p2, ⟨⟨n1, n2, n3, ⟨⟨n4, n8, n9⟩, n6⟩, n7⟩, c1, c2⟩, p4, p5, p6, p7⟩ := hp
    refine entails_trans ?_ (sepExists_intro p')
    refine entails_trans ?_ (sepExists_intro k')
    refine entails_trans ?_ (sepExists_intro (outP q'))
    refine entails_trans ?_ (pure_intro ⟨p1, p2, ⟨⟨n1, n2, n3, n4, ⟨n7, n8⟩, n6⟩, c1, c2, n9⟩, p4, p5, p6, p7⟩)
    rw [cells_in, inP_out]
    exact entails_refl _

end ConLecheX86.F2.Prove.F1.PlainBridge
