import ConLecheX86.F2.Prove.F1.PsLines2Keep
import ConLecheX86.F2.Prove.F1.PsLines2Cnt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : LGT}

/-- The 28 bytes behind the kept handles: the word in which the count of names is kept over the call. -/
theorem region28 (S : BitVec 64) : memRegion (S + 2424860#64) 28 =
    (memRegion (S + 2424860#64) 4 ∗ memRegion (S + 2424864#64) 8 ∗ memRegion (S + 2424872#64) 16) := by
  have h (a : BitVec 64) (i j n : Nat) (hn : n = i + j) (hj : n ≤ 1000) : memRegion a n = memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j := by
    subst hn; exact memRegion_split a i j (by omega)
  rw [h _ 4 24 28 rfl (by decide), h _ 8 16 24 rfl (by decide)]
  simp only [BitVec.add_assoc]
  rfl

/-- The reader's memory that the general way leaves alone. -/
def RdT (S : BitVec 64) (g : Rd) : SepProp :=
  ((S + 2097152#64) ↦₆₄* g.kn) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗
    ((S + 2162688#64) ↦₆₄* g.km) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗
    ((S + 2424888#64) ↦₆₄ g.lim) ∗ memRegion (S + 2424896#64) 128 ∗ memRegion (S + 2424860#64) 4 ∗ memRegion (S + 2424872#64) 16 ∗
    (X86WP.Heap.pointsToWords32 (S + 3112960#64) g.mn) ∗ (X86WP.Heap.pointsToWords32 (S + 3129344#64) g.ml)

theorem rdCells_gen (S : BitVec 64) (g : Rd) : RdCells S g = (((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗
    ((S + 2424848#64) ↦₃₂ g.noff) ∗ memRegion (S + 2424864#64) 8 ∗ (((S + 4032#64) ↦₃₂ g.macc) ∗ memRegion (S + 4040#64) 8) ∗ RdT S g) := by
  unfold RdCells RdT MkCells
  rw [region28]
  ac_rfl

/-- The two words of the line, as a callee borrows them. -/
theorem scr_out (S : BitVec 64) (a : BitVec 32) : ((S + 4032#64) ↦₃₂ a) ∗ memRegion (S + 4040#64) 8 ⊢ ConLecheX86.Prove.F1.Apply.MaskScr S := sepConj_mono_left (pts4 _ _)

omit [XHost] in
/-- A stronger memory assertion in the place of the one that is held. -/
theorem wpS_weak {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} [XHost] (h : P ⊢ P')
    (hw : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) := fun m hm => hw m (Satisfies.mono h hm)

/-- What the call of `pg_line` gives back, in the terms of the loop. -/
structure GenOK (room : Room) (x : LsArgs V (withTab W)) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (p' : PState)
    (q' : PImg V (withTab W)) : Prop where
  lt : j < x.ls.length
  step : lineStep room p x.ls[j] = .ok p'
  ok : POK V (withTab W) p' q'
  acc : PAcc V (withTab W) t.regs.r15.toBitVec t.regs.r14.toBitVec q'
  grow : Grow2 q.img q'.img
  keep : W.keep q.wi q'.wi
  ids : ConLecheX86.Prove.Twin.IdKeepW q.ids q'.ids

/-- The state behind the general reader's line, for each of the two ways the names' images may stand. -/
theorem GenOK.core (hLG : LGKeep LG) {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p p' : PState}
    {q q' : PImg V (withTab W)} {g : Rd} {s s' : MachineData} (hC : LoopCore LG room dc x t j p q (gNorm g) s)
    (hG : GenOK room x t j p q p' q') (n1 n2 : BitVec 64) (n3 w : BitVec 32)
    (a : BitVec 32) (hn : (n1 = 0#64 ∧ n2 = 0#64 ∧ n3 = BitVec.ofInt 32 (-6)) ∨ (q'.ids.nn = q.ids.nn ∧ g.pimg ≠ 0#64 ∧ n1 = g.nimg ∧ n2 = g.pimg ∧ n3 = g.noff))
    (hrsp : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false)
    (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) :
    LoopCore LG room dc x t (j + 1) p' q' { g with w20 := w, cnt := 0#64, nimg := n1, pimg := n2, noff := n3, macc := a } s' := by
  have e : (gNorm g).ie = g.ie ∧ (gNorm g).kn = g.kn ∧ (gNorm g).km = g.km ∧ (gNorm g).kl = g.kl := by
    unfold gNorm; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14', h15', h16, h17, h18, h19, h20⟩ := hC
  have hs := hG.step
  obtain ⟨t1, t2, t3⟩ := RdSt.tabs hLG hs h10 hG.ok hG.ids h20
  have hext := (lineStep_ext hs).1
  have t1' : MTab (NumMk p' q'.ids) 12 g.kn g.vn g.mn := by unfold gNorm at t1; split at t1 <;> exact t1
  have t2' : Tab (NumGood p'.names.size (nmAt q'.ids)) 10 g.km g.vm := by unfold gNorm at t2; split at t2 <;> exact t2
  have t3' : MTab (LG p' q'.ids.tab) 10 g.kl g.vl g.ml := by unfold gNorm at t3; split at t3 <;> exact t3
  have hlim : g.lim = 0#64 ∨ g.lim = 8#64 := by have := h20.lim; unfold gNorm at this; split at this <;> exact this
  have hbare := h20.bare
  rw [e.2.1, e.2.2.1, e.2.2.2, show (gNorm g).lim = g.lim by unfold gNorm; split <;> rfl] at hbare
  refine ⟨by rw [hrsp]; exact h1, by rw [hrsp]; exact h2, h14.trans h3, h15.trans h4, hdf, Kept.trans' h6 hk, by rw [hbp, h7]; exact e.1,
    hG.lt, ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hG.lt h9 hs, hG.ok, hG.acc, Grow2.trans' h12 hG.grow, W.keep_trans h13 hG.keep,
    ConLecheX86.Prove.Twin.IdKeepW.trans' h14' hG.ids, h15', h16, h17, h18, h19, ?_, ?_, t1', t2', t3', hlim, hbare⟩
  · rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨hnn, h0, rfl, rfl, rfl⟩
    · exact NameSt.reset _
    · have hsz : p'.names.size = p.names.size := by rw [← hG.ok.1.nm.size, ← h10.1.nm.size, hnn]
      have := h20.name
      unfold gNorm at this
      rw [ite_eq_right h0] at this
      show NameSt p'.names.size _ _ _
      rw [hsz]; exact this
  · rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨hnn, h0, rfl, rfl, rfl⟩
    · exact fun h => absurd rfl h
    · intro _
      have hsz : p'.names.size = p.names.size := by rw [← hG.ok.1.nm.size, ← h10.1.nm.size, hnn]
      have := h20.pnam
      unfold gNorm at this
      rw [ite_eq_right h0] at this
      obtain ⟨a1, a2⟩ := this h0
      show 0 < p'.names.size ∧ g.pnam = nmAt q'.ids (p'.names.size - 1)
      rw [hsz]
      exact ⟨a1, a2.trans (MapOK.keep h10.1.nm hG.ok.1.nm hext (by omega)).symm⟩

end ConLecheX86.F2.Prove.F1.PsLines2
