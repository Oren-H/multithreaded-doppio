import ConLecheX86.F2.Prove.F1.Gap.PsDefs
import ConLecheX86.F2.Prove.F1.Gap.PsPick
import ConLecheX86.F2.Prove.F1.PsLines3Loop
import ConLecheX86.Prove.F1.PsLinesFast

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F1.Lines (enc enc_append)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_le off_lt lend_split)
open ConLecheX86.Prove.F1.RenumLines (linesR linesR_append)
open ConLecheX86.Prove.Twin (IdKeepW)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.F2.Prove.F1.Gap

variable [XHost]

def atNoneN (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) :=
  { psLinesN V W room with args := fun x t => (psLinesN V W room).args x t ∧ x.q.ids.xl ≤ x.q.ids.ne }

section
attribute [local irreducible] RdMem RdTab RdLoop ConLecheX86.Prove.F1.Apply.MaskScr

theorem keep_in {V : Tables2} {W : RestView} {q : PImg V (withTab (withLoop W))} {q' : PImg V (withMem W)} (h : (withMem W).keep (outMem q).wi q'.wi) :
    (withTab (withLoop W)).keep q.wi (inMem q').wi := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  have h' : W.keep d d' := h
  exact h'

theorem pre_none {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withTab (withLoop W))) (base : BitVec 64) (ls : List (List UInt8)) (L : List (BitVec 8))
    (t : MachineData) : (atNoneN V (withTab (withLoop W)) room).pre ⟨p0, k0, q0, base, ls, L⟩ t ⊢ (atNone V (withMem W) room).pre ⟨p0, k0, outMem q0, base, ls, L⟩ t := by
  show (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (withTab (withLoop W)).ro ∗ PCellsN V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec q0 k0 ⊢
    (base ↦ᵣ L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (withMem W).ro ∗ PCellsG V (withMem W) t.regs.r15.toBitVec t.regs.r14.toBitVec (outMem q0) k0
  rw [pcells_mem, inMem_out, ro_in]
  exact entails_refl _

theorem post_none_one {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withTab (withLoop W))) (ls : List (List UInt8))
    (t : MachineData) (p' : PState) (k' : FarS) (q' : PImg V (withMem W))
    (hp : linesR (applyLineMF2 room) (p0, k0.m) ls = .ok (p', k'.m) ∧ POKG V (withMem W) p' k' q' ∧
      PAccG V (withMem W) t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 (outMem q0).img q'.img ∧ (withMem W).keep (outMem q0).wi q'.wi ∧ IdKeepW (outMem q0).ids q'.ids ∧ k0.keep k') :
    linesR (applyLineMF2 room) (p0, k0.m) ls = .ok (p', k'.m) ∧ POKG V (withTab (withLoop W)) p' k' (inMem q') ∧
      PAccG V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (inMem q') k' ∧ Grow2 q0.img (inMem q').img ∧ (withTab (withLoop W)).keep q0.wi (inMem q').wi ∧
      IdKeepW q0.ids (inMem q').ids ∧ k0.keep k' := by
  obtain ⟨p1, p2, ⟨m1, hc⟩, p4, p5, p6, p7⟩ := hp
  refine ⟨p1, pok_in p2, ⟨pacc_in m1 hc.2.2, hc⟩, ?_, keep_in p5, ?_, p7⟩
  · obtain ⟨a, b, c, d⟩ := q0
    obtain ⟨a', b', c', d'⟩ := q'
    exact p4
  · obtain ⟨a, b, c, d⟩ := q0
    obtain ⟨a', b', c', d'⟩ := q'
    exact p6

theorem post_none {V : Tables2} {W : RestView} (room : Room) (p0 : PState) (k0 : FarS) (q0 : PImg V (withTab (withLoop W))) (base : BitVec 64) (ls : List (List UInt8)) (L : List (BitVec 8))
    (t s : MachineData) : (atNone V (withMem W) room).post ⟨p0, k0, outMem q0, base, ls, L⟩ t s ⊢ (atNoneN V (withTab (withLoop W)) room).post ⟨p0, k0, q0, base, ls, L⟩ t s := by
  unfold atNone atNoneN psLinesN psLinesG
  dsimp only
  refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
  refine entails_trans ?_ (sepExists_intro p')
  refine entails_trans ?_ (sepExists_intro k')
  refine entails_trans ?_ (sepExists_intro (inMem q'))
  rw [pcells_mem, ro_in]
  exact pure_intro (post_none_one room p0 k0 q0 ls t p' k' q' hp)

theorem atNoneN_of {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64} (h : (atNone V (withMem W) room).Meets d e) :
    (atNoneN V (withTab (withLoop W)) room).Meets d e := by
  refine Contract.Meets.refine h fun y t m R hargs hacc _ => ?_
  obtain ⟨p0, k0, q0, base, ls, L⟩ := y
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, hx⟩ := hargs
  obtain ⟨g1, g2, g3, g4⟩ := hacc
  refine ⟨⟨p0, k0, outMem q0, base, ls, L⟩, emp, ?_, ⟨⟨a1, a2, a3, pok_out a4, a5⟩, ?_⟩, ⟨g1, g2, pacc_out g3, g4⟩, fun s => ?_, fun _ _ => trivial,
    fun a s h => (show ConLecheX86.Prove.Exit.GiveUpAt t.noMem a s from h)⟩
  · rw [sepConj_emp]; exact pre_none room p0 k0 q0 base ls L t.noMem
  · obtain ⟨a, b, c, d⟩ := q0
    exact hx
  · rw [sepConj_emp]; exact post_none room p0 k0 q0 base ls L t.noMem s

end

variable {V : Tables2} {W : RestView}

/-- The lines of a call over the view with the loop's words, over the view without. -/
def dnArgsG (y : LsArgsG V (withTab (withLoop W))) : LsArgsG V (withTab W) := ⟨y.p, y.k, dnLoop y.q, y.base, y.ls, y.L⟩

theorem cells_loopG (B S : BitVec 64) (k : FarS) (q : PImg V (withTab (withLoop W))) :
    PCellsN V (withTab (withLoop W)) B S q k = (PCellsN V (withTab W) B S (dnLoop q) k ∗ RdLoop S) := by
  unfold PCellsN
  rw [PCells_loop]
  ac_rfl

omit [XHost] in
theorem enc_off (ls : List (List UInt8)) (i : Nat) : (enc ls).length = off ls i + (enc (ls.drop i)).length := by
  unfold off
  rw [← List.length_append, ← enc_append, List.take_append_drop]

omit [XHost] in
theorem linesAt_drop {ls : List (List UInt8)} {L : List (BitVec 8)} (h : LinesAt ls L) (i : Nat) : LinesAt (ls.drop i) (L.drop (off ls i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e := enc_off ls i
  refine ⟨fun l hl => h1 l (List.mem_of_mem_drop hl), ?_, by rw [List.length_drop]; lia, by rw [List.length_drop]; lia⟩
  have hs : enc ls = enc (ls.take i) ++ enc (ls.drop i) := by rw [← enc_append, List.take_append_drop]
  have hb : bytesU (L.drop (off ls i)) = (bytesU L).drop (off ls i) := by unfold ConLecheX86.Prove.F1.bytesU; rw [List.map_drop]
  rw [hb, show (enc (ls.drop i)).length = (enc ls).length - off ls i by lia, ← List.drop_take, h2, hs]
  exact List.drop_left' rfl

theorem hand_mem {dc : Nat} (hdc : dc + 80 < 2 ^ 64) {x : LsArgsG V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {r : BitVec 64} (k : FarS) (q : PImg V (withTab W))
    {g : Rd} (hg : RdClean g) (hk : k.cs = x.k.cs) {o : Nat} (ho : o ≤ x.L.length) :
    LoopMem dc (gapArgs k.g x) (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec ∗ R) ra t (gapImg k.F q) g r ⊢
      ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ memRegion (r + 72#64 - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
        (((x.base + BitVec.ofNat 64 o) ↦ᵣ x.L.drop o) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
          PCellsN V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (upLoop q) k) ∗ ((x.base ↦ᵣ x.L.take o) ∗ R) := by
  have hq : dnLoop (upLoop q) = q := by obtain ⟨a, b, c, d⟩ := q; rfl
  have hc : PCells V (farView (gapWord k.g) x.k.cs W) t.regs.r15.toBitVec t.regs.r14.toBitVec (toW (gapImg k.F q)) =
      (PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k.g) ∗ FarCells t.regs.r14.toBitVec k.F) := PCells_gap _ _ _
  rw [grant_frame2 r dc hdc, cells_loopG, hq]
  unfold LoopMem PCellsN
  rw [PCells_withTab, hk, hc]
  refine sepConj_mono_right ?_
  simp only [sepConj_assoc]
  refine sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pts4 _ _) (sepConj_mono (pts4 _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right ?_)))))))))))
  have h1 := lpFr_raw t.regs.r14.toBitVec
  have h2 := rdCells_tab (S := t.regs.r14.toBitVec) hg
  have h3 := lend_split x.base x.L ho
  show (x.base ↦ᵣ x.L) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ (W.ro ∗ chunkCells x.k.cs) ∗ _ ⊢ _
  rw [h3]
  refine entails_trans (Entails.of_eq (show _ = (RdCells t.regs.r14.toBitVec g ∗ (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec)) ∗
      ((x.base ↦ᵣ x.L.take o) ∗ ((x.base + BitVec.ofNat 64 o) ↦ᵣ x.L.drop o) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ chunkCells x.k.cs ∗
        PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec (toW q) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ gapWord k.g) ∗ FarCells t.regs.r14.toBitVec k.F ∗ R) by ac_rfl))
    (entails_trans (sepConj_mono_left (sepConj_mono h2 h1)) (Entails.of_eq (by ac_rfl)))

theorem hand_post {room : Room} {y : LsArgsG V (withTab (withLoop W))} {t s u : MachineData} {i : Nat} {pm : PState × FarS} {q : PImg V (withTab W)}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hres : Res room (dnArgsG y) t i pm q) (ho : off y.ls i ≤ y.L.length) :
    ((atNoneN V (withTab (withLoop W)) room).post ⟨pm.1, pm.2, upLoop q, y.base + BitVec.ofNat 64 (off y.ls i), y.ls.drop i, y.L.drop (off y.ls i)⟩ s.noMem u ∗
      (y.base ↦ᵣ y.L.take (off y.ls i))) ⊢ (psLinesN V (withTab (withLoop W)) room).post y t.noMem u := by
  simp only [atNoneN, psLinesN, sepExists_sepConj, sepConj_assoc]
  refine sepExists_elim fun p' => sepExists_elim fun k' => sepExists_elim fun q' => pure_elim fun hp => ?_
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp
  refine entails_trans ?_ (sepExists_intro p')
  refine entails_trans ?_ (sepExists_intro k')
  refine entails_trans ?_ (sepExists_intro q')
  have hl : linesR (applyLineMF2 room) (y.p, y.k.m) y.ls = .ok (p', k'.m) := by
    have h := hres.lines
    rw [← List.take_append_drop i y.ls, linesR_append, show linesR (applyLineMF2 room) (y.p, y.k.m) (y.ls.take i) = .ok (pm.1, pm.2.m) from h]
    exact p1
  have h14' : s.noMem.regs.r14 = t.noMem.regs.r14 := h14
  have h15' : s.noMem.regs.r15 = t.noMem.regs.r15 := h15
  rw [h14', h15'] at p3 ⊢
  refine entails_trans ?_ (pure_intro ⟨hl, p2, p3, Grow2.trans' hres.grow p4, W.keep_trans hres.keep p5, IdKeepW.trans' hres.ids p6, FarS.keep.trans hres.far p7⟩)
  rw [lend_split y.base y.L ho]
  exact Entails.of_eq (by ac_rfl)

theorem hand_of {room : Room} {dc : Nat} (hpl : (atNoneN V (withTab (withLoop W)) room).Meets (dc + 80) (Kraken.Labels.label! "ps_plain"))
    (y : LsArgsG V (withTab (withLoop W))) (R : SepProp) (ra : Int64) (t : MachineData) (hPart14 : RdLoopAcc t.regs.r14.toBitVec) :
    HandH room dc (dnArgsG y) (LpInv t.regs.r14.toBitVec ∗ KtCells t.regs.r14.toBitVec ∗ R) ra t ((psLinesN V (withTab (withLoop W)) room).Outcome (dc + 80) y R ra t) := by
  intro i pm q g s hi hres hg hstk hdc hsp hsaved hdf hkept hrdi hrsi hm
  have hi' : i < y.ls.length := hi
  have hLA : LinesAt y.ls y.L := hres.at_
  have e := enc_off y.ls i
  have ho : off y.ls i ≤ y.L.length := by have := hLA.2.2.1; lia
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hrest := hres.rest hi
  refine ConLecheX86.F2.Prove.Walk.jmp_tail hpl (C := psLinesN V (withTab (withLoop W)) room) (x := y)
    (y := ⟨pm.1, pm.2, upLoop q, y.base + BitVec.ofNat 64 (off y.ls i), y.ls.drop i, y.L.drop (off y.ls i)⟩) (F := y.base ↦ᵣ y.L.take (off y.ls i)) (R := R) (ra := ra) (t := t)
    hsp hsaved hkept hdf (by rw [hsp]; exact hres.al) (by lia) ?_ ⟨⟨hrdi, ?_, linesAt_drop hLA i, ?_, ?_⟩, hrest.1⟩ ⟨?_, hrest.2, ?_⟩ ?_
    (fun u => hand_post h14 h15 hres ho) (fun _ _ => trivial) (fun a u he => ?_) (fun _ h => h)
  ·
    obtain ⟨r, hr⟩ : ∃ r, t.regs.rsp.toBitVec = r + 72#64 := ⟨t.regs.rsp.toBitVec - 72#64, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    rw [hr, show r + 72#64 - 72#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
    have h := Satisfies.mono (hand_mem (x := dnArgsG y) (by lia) pm.2 q hg hres.far.1 ho) hm
    have hp : (atNoneN V (withTab (withLoop W)) room).pre ⟨pm.1, pm.2, upLoop q, y.base + BitVec.ofNat 64 (off y.ls i), y.ls.drop i, y.L.drop (off y.ls i)⟩ s.noMem =
        (((y.base + BitVec.ofNat 64 (off y.ls i)) ↦ᵣ y.L.drop (off y.ls i)) ∗ (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
          PCellsN V (withTab (withLoop W)) t.regs.r15.toBitVec t.regs.r14.toBitVec (upLoop q) pm.2) := by
      unfold atNoneN psLinesN
      dsimp only
      rw [show s.noMem.regs.r14 = t.regs.r14 from h14, show s.noMem.regs.r15 = t.regs.r15 from h15, ro_tab, ro_loop]
    rw [hsp, hr, hp]
    exact h
  ·
    show s.regs.rsi.toBitVec = _
    rw [hrsi, BitVec.add_assoc, ← BitVec.ofNat_add, ← e]; rfl
  ·
    exact hres.ok
  ·
    rw [hres.far.1]
    exact hres.inp.drop ho
  ·
    have hL : y.L.length < 2 ^ 64 := hLA.2.2.2
    show RdOK (y.base + BitVec.ofNat 64 (off y.ls i)) (y.L.drop (off y.ls i)).length
    exact ConLecheX86.Prove.F1.PsLines.rd_at_off (show RdOK y.base y.L.length from hres.rd) (by rw [List.length_drop]; lia) hL rfl
  ·
    obtain ⟨⟨m1, m2, m3, m4⟩, hc⟩ := hres.acc
    show PAccG V (withTab (withLoop W)) s.regs.r15.toBitVec s.regs.r14.toBitVec (upLoop q) pm.2
    rw [h14, h15]
    exact ⟨⟨m1, m2, m3, ⟨m4.1, hPart14⟩, m4.2⟩, hc⟩
  ·
    show StackAt (dc + 80) s.regs.rsp.toBitVec
    rw [hsp]; exact hstk
  ·
    obtain ⟨h1, h2, h3, h4, h5⟩ := he
    exact ⟨h1, h2.trans h14, h3.trans h15, h4, h5.1.trans hkept.1, h5.2.1.trans hkept.2.1, h5.2.2.1.trans hkept.2.2.1, h5.2.2.2.trans hkept.2.2.2⟩

end ConLecheX86.F2.Prove.F1.Gap
