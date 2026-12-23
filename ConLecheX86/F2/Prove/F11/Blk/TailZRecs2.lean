import ConLecheX86.F2.Prove.F11.Blk.ReadBlockRsF2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts cvTs ctors recs names lps0 W Fx RsW RsUpTo mRecs)

variable [XHost] (T : TierI) (nd : Nat)

theorem zRecTgt {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hlive : RbLive a.σ.store a.a) :
    ∀ j (hj : j < (recs a).length),
      @recTargetOf RState T.I (names a) (recs a)[j].2.1 (recs a)[j].1.type g.σ
        = .ok ((lo32 g.rw (6 * j + 2)).toNat, g.σ) := by
  letI : IndCtx RState := T.I
  have hwfA : (@IndCtx.store RState T.I a.σ).WF := by rw [T.store_eq]; exact hfx.rep.1.wf
  have hwfG : (@IndCtx.store RState T.I g.σ).WF := by rw [T.store_eq]; exact hfx.repG.1.wf
  have hext : (@IndCtx.store RState T.I a.σ).Ext (@IndCtx.store RState T.I g.σ) := by
    rw [T.store_eq, T.store_eq]; exact hfx.ext
  intro j hj
  have hj' : j < a.a.nR := by rw [← hfx.rlen]; exact hj
  have hrsw : RsW T a g.rw j (recs a)[j] := hfx.rs.2 j _ hj' (List.getElem?_eq_getElem hj)
  obtain ⟨d, hd, hcv, -⟩ := RbCut.mem_rec hblk (List.getElem_mem hj)
  have hty : ((@IndCtx.store RState T.I a.σ).viewE? (recs a)[j].1.type).isSome := by
    rw [T.store_eq]
    exact hcv ▸ (hlive.cv d hd).1.2
  exact RbCut.recTargetOf_ext hwfA hwfG hext hty hrsw.tgt

/-- **`mRecs` answers at the state the tail reached, and keeps it.** -/
theorem zRecsOk {a : IArgs T RbA} {t s : MachineData} {g : G T} (hfx : TFx T nd a t s g)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hlive : RbLive a.σ.store a.a) :
    ∃ recsL : List RecShape, (@mRecs RState T.I (names a) (recs a)) g.σ = .ok (recsL, g.σ) := by
  letI : IndCtx RState := T.I
  refine ⟨(recs a).mapIdx fun j r =>
    (⟨r.1, r.2.2.1, r.2.1, (lo32 g.rw (6 * j + 2)).toNat, r.2.2.2.2, r.2.2.2.1⟩ : RecShape), ?_⟩
  rw [RbCut.mRecs_eq]
  exact RbCut.mRecs_run (names a) g.σ (recs a) (fun j => (lo32 g.rw (6 * j + 2)).toNat)
    (zRecTgt T nd hfx hblk hlive)

end ConLecheX86.F2.Prove.F11.Blk.RbTail
