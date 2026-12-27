import ConLecheX86.F2.Prove.F9.ArmsWholeStatedM
import DoppioParAsm.Kind

/-!
# The view of the release holds what the recording needs

`RecView` (`Kind.lean`) asks two things of the arms' view. Both are facts of the release's view of memory (`armsWhole`),
at every memory map:

* the lower half of a name's word is 0 exactly where the name is not declared (`EnvRep.word`, `EnvRep.own_decl`), and its
  upper half holds the flag number (`EnvOKW.flags`);
* the cursor is a number of the model alone: no cell of the view stands for it, so it may go on.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.WholeM
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (VW RestW)
open ConLecheX86.Prove.F9.IfaceWholeM (AccW)
open ConLecheX86.Prove.Store (StoreCells2 StoreImgOK2)
open ConLecheX86.F2.Prove.View (wT wEnvCells)

namespace Doppio.Par

variable [XHost]

/-- What a new cursor asks of the areas outside the reduction state (the release's `OuterKeepCore`): they may be laid out
anew, in the same cells, for a state with the same pins and a grown store. -/
def OuterKeep {L2 : Lim2} (O : Outer L2) : Prop :=
  ∀ (S B : BitVec 64) (σ σ' : St L2) (o : O.O),
    (σ.rs.store.Ext σ'.rs.store ∧ σ'.pst = σ.pst ∧ σ'.pins = σ.pins ∧ σ'.inl = σ.inl) →
    ∃ o', O.grows σ o σ' o' ∧ (O.cells S B σ o ⊢ O.cells S B σ' o')

section
variable (M : LMap) {L2 : Lim2} (O : Outer L2)

/-- The lower half of a name's word: 0 exactly where the name is not declared. -/
theorem declared_word {σ : St L2} {g : DG O} {n : Handle} {v : NodeN}
    (h : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs) (hv : σ.rs.store.node? n = some (.n v)) :
    σ.env.declared σ.rs.store n = false ↔
      (ConLecheX86.Prove.Store.u64At g.w.img.us (n + 4)).toNat % 2 ^ 32 = 0 := by
  have hr := h.2.2.1.rep
  obtain ⟨h1, h2⟩ := hr.word n v hv
  have hnw : ConLecheX86.F2.Prove.Env.nw g.w.img.us n =
      (ConLecheX86.Prove.Store.u64At g.w.img.us (n + 4)).toNat % 2 ^ 32 := by
    simp [ConLecheX86.F2.Prove.Env.nw, ConLecheX86.Prove.Store.fld]
  rw [← hnw, ← h1]
  unfold EnvT.declared EnvT.findH
  cases hd : σ.rs.store.declOf n with
  | zero => simp
  | succ k =>
    have hk := h2 k hd
    have hlt : k < g.w.env.off.length := (List.getElem?_eq_some_iff.mp hk).1
    have hlen : g.w.env.off.length = σ.env.consts.size := hr.off_len
    rw [hlen] at hlt
    simp [Array.getElem?_eq_getElem hlt]

/-- The view is a pure part, the cells of the image and the outer cells. -/
theorem vw_pure (S B : BitVec 64) (σ : St L2) (g : DG O) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g =
      (⌜ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝ ∗
        (ConLecheX86.F2.Prove.View.WholeM.WholeCells M S B g.w ∗
          (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o))) := by
  rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
  simp only [ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW]
  ac_rfl

/-- **Another cursor, in the same memory.** -/
theorem vw_cur (hO : OuterKeep O) (S B : BitVec 64) (σ : St L2) (g : DG O) (c : Handle) :
    ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B σ g ⊢
      ∃∗ g' : DG O, ⌜GrowsW O σ g ({ σ with cur := c } : St L2) g'⌝ ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW O M S B ({ σ with cur := c } : St L2) g' := by
  obtain ⟨o', hg, hc⟩ := hO S B σ ({ σ with cur := c } : St L2) g.o ⟨Store.Ext.refl _, rfl, rfl, rfl⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, -, c16, c17, c18⟩ :=
    ConLecheX86.F2.Prove.F9.Arms.Whole.growsW_refl O O.grows_refl σ g
  have hG : GrowsW O σ g ({ σ with cur := c } : St L2) { g with o := o' } :=
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, hg, c16, c17, c18⟩
  rw [vw_pure]
  refine pure_elim fun hP => ?_
  refine entails_trans ?_ (sepExists_intro ({ g with o := o' } : DG O))
  refine entails_trans ?_ (pure_intro hG)
  rw [vw_pure]
  have hP' : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M S B ({ σ with cur := c } : St L2) { g with o := o' } := hP
  refine entails_trans ?_ (pure_intro hP')
  exact sepConj_mono_right (sepConj_mono_right hc)

/-- The view holds word 2 of a live name node (the release's `nflag_of`, with the word named). -/
theorem nword_of (S B : BitVec 64) (σ : St L2) (g : DG O) (n : Handle)
    (hI : StoreImgOK2 σ.rs.store g.w.img) (hn : ∃ v, σ.rs.store.node? n = some (.n v)) (hn32 : n < 2 ^ 32)
    (hacc : AccW M.toLMap S B → ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w) :
    ∃ F : SepProp, VW O M S B σ g =
        (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ ConLecheX86.Prove.Store.u64At g.w.img.us (n + 4)) ∗ F) ∧
      (AccW M.toLMap S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8) := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨ent, hent, hnode⟩ : ∃ ent, σ.rs.store.nodes[n]? = some ent ∧ ent.node = .n v := by
    cases hm : σ.rs.store.nodes[n]? with
    | none => simp [Store.node?, hm] at hv
    | some ent => simp [Store.node?, hm] at hv; exact ⟨ent, rfl, hv⟩
  obtain ⟨_, hsp⟩ := hI.wf2.span n ent hent
  have hw6 : 6 ≤ ent.node.units := by
    rw [hnode]; cases v <;> simp [Node.units, Node.small, Node.words]
  have htl := hI.wf2.top_le
  have hlen : n + 4 + 1 < g.w.img.us.length := by
    rw [hI.arena.len]
    exact (fun (a b c d : Nat) (h1 : a + b ≤ c) (h2 : c ≤ d) (h3 : 6 ≤ b) => (by lia : a + 4 + 1 < d)) _ _ _ _ hsp htl hw6
  have e4 : 4 * (n + 4) = 4 * n + 16 := (fun (x : Nat) => (by lia : 4 * (x + 4) = 4 * x + 16)) n
  refine ⟨(((B ↦₃₂* g.w.img.us.take (n + 4)) ∗
        ((B + BitVec.ofNat 64 (4 * n + 16) + 8#64) ↦₃₂* g.w.img.us.drop (n + 4 + 2))) ∗
      ((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.w.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.w.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (g.w.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi) ∗
      wT.cells S g.w.tv ∗ wEnvCells S B g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗ RestW O M S B σ g, ?_, ?_⟩
  · rw [ConLecheX86.F2.Prove.F9.IfaceWholeM.v_whole]
    simp only [ConLecheX86.F2.Prove.View.WholeM.WholeCells, StoreCells2]
    rw [ConLecheX86.Prove.Store.WordsU.words32_pair B g.w.img.us (n + 4) hlen, e4]
    ac_rfl
  · intro hA
    exact ((hacc hA).1.2.1).sub (4 * n + 16) 8
      ((fun (x y : Nat) (hx : x + 4 + 1 < y) => (by lia : 4 * x + 16 + 8 ≤ 4 * y)) n g.w.img.us.length hlen)

variable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **What the recording needs of the view, at the release's view.** -/
theorem recView_whole (hO : OuterKeep O) : RecView (armsWhole M O L) where
  word S B σ g n hl hm := by
    have hP := ConLecheX86.F2.Prove.F9.Arms.WholeReadM.pureW_of_sat O M hm
    obtain ⟨v, hv⟩ := hl.2
    obtain ⟨F, hF, hrd⟩ := nword_of M O S B σ g n hP.1.1 hl.2 hl.1.2 hP.2.1
    exact ⟨_, F, hF, ConLecheX86.F2.Prove.F9.Arms.WholeReadM.flags_of_rep hP.1 n v hv, declared_word M O hP.1 hv, hrd⟩
  mark S B σ g cv v _ _ _ := vw_cur M O hO S B σ g _

end

end Doppio.Par
