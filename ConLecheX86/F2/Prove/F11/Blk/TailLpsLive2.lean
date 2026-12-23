import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts cvTs lps0)

section Live

variable [XHost] {T : TierI} {nd : Nat}

/-- **Every TYPE former of the split is the common data of a record of the block.** From the decomposition of a
decoded BLOCK entry: the first component of `parts` is `A.map Prod.fst` and the block's first stretch is
`A.map tI`, with `tI p = .indInfo p.1 p.2` and `CInfoH.cv (.indInfo v caps) = v`. -/
theorem cv_mem_block {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (h : F1.Decl.BlockAt bw top o block) {cv : CValH} (hcv : cv ∈ (parts block).1) :
    ∃ c ∈ block, c.cv = cv := by
  obtain ⟨A, B, C, rfl, -⟩ := RbCut.RbmAux.decomp h
  rw [RbCut.RbmAux.parts_eq] at hcv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcv
  exact ⟨RbCut.RbmAux.tI p,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩

/-- **The block's level parameters are live names**, at any store the block's handles are live in. `lps0` is
member 0's `levelParams`, and `Fx.nT0` is what makes member 0 exist. -/
theorem lps0_live_of {a : IArgs T RbA} {st : Store}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hlive : RbLive st a.a) (hnT : a.a.nT ≠ 0) :
    ∀ n ∈ lps0 a, Leaf.LiveNm st n := by
  have hlen : (cvTs a).length = a.a.nT := (split_facts hblk).2.1
  cases hc : cvTs a with
  | nil =>
    exfalso
    rw [hc, List.length_nil] at hlen
    exact hnT hlen.symm
  | cons cv rest =>
    have hl0 : lps0 a = cv.lps := by
      show (((cvTs a).head?).map (·.levelParams)).getD [] = cv.lps
      rw [hc]; rfl
    have hmem : cv ∈ cvTs a := by rw [hc]; exact List.Mem.head _
    obtain ⟨c, hcb, hceq⟩ := cv_mem_block hblk hmem
    have hcl : G2.CVLiveN st cv := by rw [← hceq]; exact hlive.cv c hcb
    intro n hn
    rw [hl0] at hn
    exact hcl.2.2 n hn

/-- The same at a state the tail reached: `Leaf.LiveNm` is monotone under `Store.Ext`. -/
theorem lps0_live_ext {a : IArgs T RbA} {st st' : Store}
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hlive : RbLive st a.a) (hnT : a.a.nT ≠ 0) (hx : st.Ext st') :
    ∀ n ∈ lps0 a, Leaf.LiveNm st' n :=
  fun n hn => Leaf.LiveNm.ext hx (lps0_live_of hblk hlive hnT n hn)

/-- **The form every tail cut uses**: `ib_param_levels`' `?hregs` third conjunct, from `TFx` alone. -/
theorem lps0_live {a : IArgs T RbA} {t s : MachineData} {g : G T} (h : TFx T nd a t s g) :
    ∀ n ∈ lps0 a, Leaf.LiveNm g.σ.store n :=
  lps0_live_ext h.ent.1.2.2.1.1.2.2.2.2.1 h.ent.1.2.2.1.1.2.2.2.2.2.2.2 h.nT0 h.ext

end Live

end ConLecheX86.F2.Prove.F11.Blk.RbTail
