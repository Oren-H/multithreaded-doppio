import ConLecheX86.F2.Prove.Walk.LrBase
import ConLecheX86.F2.Prove.Walk.LrCuts
import ConLecheX86.F2.Prove.Walk.LrLeft
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.WholeCall

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (frame3 frame5 fold3 fold5)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide}

theorem left_mem {j dd : Nat} {r r' : BitVec 64} {ra : Int64} {C C' K F : SepProp} {m : DataMem} (hj : j + 8 ≤ dd) (hdd : dd < 2 ^ 64) (hr : r' = r - 8) (hC : C ∗ K = C')
    (hm : m ⊨ (r' ↦₆₄ ra.toBitVec) ∗ (memRegion (r' - BitVec.ofNat 64 (dd - j - 8)) (dd - j - 8) ∗ (C ∗ (memRegion (r - BitVec.ofNat 64 (dd - j)) (dd - j - 8 - (dd - j - 8)) ∗ (K ∗ F))))) :
    m ⊨ memRegion (r - BitVec.ofNat 64 (dd - j)) (dd - j) ∗ (C' ∗ F) := by
  subst hr hC
  have hcarve := room_carve r (d := dd - j - 8) (D := dd - j) (by lia) (by lia)
  refine Satisfies.mono (entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_) hm
  rw [hcarve]
  generalize memRegion (r - 8) 8 = A1
  generalize memRegion (r - 8 - BitVec.ofNat 64 (dd - j - 8)) (dd - j - 8) = A2
  generalize memRegion (r - BitVec.ofNat 64 (dd - j)) (dd - j - 8 - (dd - j - 8)) = A3
  exact Entails.of_eq (by ac_rfl)

theorem rev_left {x : LrArgs V Λ} {c : LSt V Λ} {κ : Kd} {B S : BitVec 64} {c1 : GoN.St V} (hc : LOK x B S c) (hc1 : GoN.StOK (revArgs x c κ) S c1)
    (hl : Left x.args x.vs.length x.k κ.c κ.d c.st c1.st) (hdec : c.st.decodeE κ.c = some κ.E) (hlp : c.st.hasLP κ.c = false) (hcut : lbrCut c.st κ.c κ.d = false) :
    LOK x B S ⟨c1.st, c1.img, c1.vi, c1.ws, c.li⟩ ∧ kidF x κ.c κ.d c1.st = kidF x κ.c κ.d c.st :=
  ⟨⟨hc1.ok, hc1.vok, hc1.vacc, ConLecheX86.F2.Prove.Walk.GoM.grow_trans hc.grow hc1.grow, hc1.wlen, hc1.memo, hc1.stamps, Ext.trans hc.ext hc1.ext, hc1.args,
    Λ.grow hc.lok hc.ok hc1.ok hc1.ext hc1.grow, hc.lacc⟩, kid_same_free hdec hlp hc1.ext (by unfold revEnter; rw [hl.enter hcut hdec])⟩

theorem rev_cells (x : LrArgs V Λ) (c : LSt V Λ) (κ : Kd) (B S : BitVec 64) (c1 : GoN.St V) :
    GoN.cellsAt (revArgs x c κ) B S c1 ∗ Λ.cells B S c.li = lrCells x B S ⟨c1.st, c1.img, c1.vi, c1.ws, c.li⟩ := by
  show (StoreCells2 B S c1.img ∗ V.cells S c1.vi ∗ GoN.WalkCellsM S x.toGoMArgs x.gen c1.ws) ∗ Λ.cells B S c.li = StoreCells2 B S c1.img ∗ V.cells S c1.vi ∗ GoN.WalkCellsM S x.toGoMArgs x.gen c1.ws ∗ Λ.cells B S c.li
  rw [sepConj_assoc, sepConj_assoc]

theorem kid_left {x : LrArgs V Λ} {κ : Kd} {st st' : Store} (hd : st.decodeE κ.c = some κ.E) (hlp : st.hasLP κ.c = true) (hcut : lbrCut st κ.c κ.d = false) (hx : Ext st st')
    (h : go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d st' = go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d st) : kidF x κ.c κ.d st' = kidF x κ.c κ.d st :=
  kid_same_open hd hlp hcut hx h

theorem own_callW [XHost] {j : Nat} {co : Contract (LrArgs V Λ)} {e : Int64} {κ : Kd} {x : LrArgs V Λ} {c : LSt V Λ} {dd : Nat}
    (hm : Whole.MeetsW co (fun x => LrBackX x (dd - j - 8)) (dd - j - 8) e)
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {F : SepProp}
    (hcopre : co.pre (ownArgs x c κ) (callEntry s 0).noMem = lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c)
    (hcopost : ∀ s' : MachineData, co.post (ownArgs x c κ) (callEntry s 0).noMem (afterCall s s').noMem = LPost (ownArgs x c κ) (go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d) s s')
    (hcoend : ∀ (ra a : Int64) (s' : MachineData), co.ends (ownArgs x c κ) (callEntry s ra).noMem a s'.noMem →
      ConLecheX86.Prove.Exit.GiveUp a ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.df = false)
    (hcoargs : co.args (ownArgs x c κ) (callEntry s 0).noMem) (hcoacc : co.acc (ownArgs x c κ) (callEntry s 0).noMem)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hj : j + 8 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗ (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hc : LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec c)
    (hdi : s.regs.rdi.toBitVec.toNat = κ.c) (hbp : s.regs.rbp.toBitVec.toNat = κ.d)
    (hdec : c.st.decodeE κ.c = some κ.E) (hlp : c.st.hasLP κ.c = true) (hcut : lbrCut c.st κ.c κ.d = false)
    (hkid : ∀ r st', go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d c.st = some (r, st') → kidF x κ.c κ.d c.st = some (r, st'))
    (hfix : ∀ r st', Ext c.st st' → Fix (go Λ.ks Λ.us x.args x.vs.length x.k κ.c κ.d) st' r → Fix (kidF x κ.c κ.d) st' r)
    (hstk : StackAt (dd - j - 8) (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUp a' →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hback : ∀ (st : MachineState) (c' : LSt V Λ), st.pc = Kraken.Labels.label! "wk_back" → st.data.regs.r14 = s.regs.r14 → st.data.regs.r15 = s.regs.r15 → st.data.df = false →
      LOK x s.regs.r15.toBitVec s.regs.r14.toBitVec c' → Ext c.st c'.st → kidF x κ.c κ.d c'.st = kidF x κ.c κ.d c.st →
      (st.data.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗ (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)) → Ex st.pc st.data)
    (hret : ∀ (s' : MachineData) (c' : LSt V Λ), Ans x s.regs.r15.toBitVec s.regs.r14.toBitVec κ c.st c' s'.regs.rax.toBitVec.toNat →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - j)) (dd - j) ∗ (lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  have hroom : 8 + (dd - j - 8) ≤ dd - j := by lia
  have hD : dd - j < 2 ^ 64 := by lia
  refine Whole.wpS_callW (x := ownArgs x c κ) (D := dd - j) (F := F) htgt hm hroom hD ?_ hal hdf hcoargs ?_ ?_ ?_ hcoacc hstk
  · rw [hcopre]; exact hmem
  · intro s' _
    rw [hcopost]
    simp only [LPost]
    refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun c' => ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hf, hdr, hc1⟩ := hφ
    exact hret s' c' ⟨hc.ok.wf2, hkid _ _ hrun, hfix _ _ hc1.ext hf, hdr, hc1.ext, hc.own hc1⟩
  · intro ra a' s' hends hm'
    obtain ⟨h1, h2, h3, h4⟩ := hcoend ra a' s' hends
    exact hend ra a' s' h1 h2 h3 h4 hm'
  · rintro m ra st ⟨hpc, h14, h15, hdf', c', hc', hrun, hmm⟩
    have hrun' : go Λ.ks Λ.us x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c'.st =
        go Λ.ks Λ.us x.args x.vs.length x.k s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat c.st := hrun
    rw [hdi, hbp] at hrun'
    refine hback st c' hpc h14 h15 hdf' (hc.own hc') hc'.ext (kid_left hdec hlp hcut hc'.ext hrun') ?_
    refine left_mem (j := j) (ra := ra) (r := s.regs.rsp.toBitVec) (r' := (callEntry { s with dmem := m } ra).regs.rsp.toBitVec) (C := lrCells x s.regs.r15.toBitVec s.regs.r14.toBitVec c') (K := emp) hj hdd (by rw [callEntry_rsp]; rfl) (sepConj_emp _) ?_
    rw [emp_sepConj]; exact hmm

theorem frameL_bytes (x : LrArgs V Λ) (t : MachineData) (ra : Int64) {dd : Nat} (κ : Kd) (σ : Site) (hdd : dd < 2 ^ 64) (h : 40 ≤ dd) :
    frameL x t ra dd κ σ.depth ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd := by
  have h3 : frameL x t ra dd κ 24 ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd := by
    simp only [frameL, ite_true, frame3]
    exact sepConj_mono_right (fold3 (by lia) hdd)
  have h5 : frameL x t ra dd κ 40 ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd := by
    simp only [frameL, show ¬ (40 = 24) by decide, ite_false, frame5]
    exact sepConj_mono_right (fold5 h hdd)
  cases σ <;> first | exact h3 | exact h5

theorem back_kid [XHost] {dd : Nat} {x : LrArgs V Λ} {R : SepProp} {ra : Int64} {t : MachineData} {σ : Site} {κ : Kd} {c c' : LSt V Λ} {st : MachineState}
    (hdd : dd < 2 ^ 64) (h40 : 40 ≤ dd) (hE : (x.st.decodeE (hOf t)).isSome) (hD : Done x t c.st κ σ) (hc : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c)
    (hpc : st.pc = Kraken.Labels.label! "wk_back") (h14 : st.data.regs.r14 = t.regs.r14) (h15 : st.data.regs.r15 = t.regs.r15) (hdf : st.data.df = false)
    (hc' : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c') (hx : Ext c.st c'.st) (hk : kidF x κ.c κ.d c'.st = kidF x κ.c κ.d c.st)
    (hm : st.data.dmem ⊨ frameL x t ra dd κ σ.depth ∗ (lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c' ∗ R)) : LrBackX x dd R ra t st := by
  refine ⟨hpc, h14, h15, hdf, c', hc', left_site hE hD hc.ext ⟨hc.ok.wf2, hc'.ok.wf2, hx⟩ hk, ?_⟩
  have h := Satisfies.mono (sepConj_mono_left (frameL_bytes x t ra κ σ hdd h40)) hm
  rwa [sepConj_assoc] at h

end ConLecheX86.F2.Prove.Walk.Lr
