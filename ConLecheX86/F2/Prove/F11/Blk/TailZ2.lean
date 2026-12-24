import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.TailFlags2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.TailLpsBridge2
import ConLecheX86.F2.Prove.F11.Blk.TailLpsLive2
import ConLecheX86.F2.Prove.F11.Blk.TailSmall2
import ConLecheX86.F2.Prove.F11.Blk.TailZRun2
import ConLecheX86.F2.Prove.F11.Blk.TailZTail2
import ConLecheX86.F2.Prove.F11.Blk.TailZFxG2
import ConLecheX86.F2.Prove.F11.Blk.TailZRecs2
import ConLecheX86.Prove.F11.Leaf.FieldSortsModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE zx32)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC RO InRO
  shRecs RcLive RsTgt)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F11.Blk.RbCut (parts presUpTo cvTs ctors recs names lps0 hA msA csA rsA nmA rt5 W Fx
  Frm Core presW HdrL MsUpTo NmUpTo MsNIdx RsUpTo CountsOK TlUpTo CpUpTo ClUpTo ipOf mSort mElim mRecs)

/-- `movl %eax, 28(%rbx)` keeps every word `HdrN` reads: it touches word 3 only, and `HdrN` reads words 0, 1,
4, 5, 6, 7, 8. -/
theorem zHdrN_set3 {T : TierI} {a : IArgs T RbA} {hdr : List (BitVec 64)} {nc : Nat} (v : BitVec 32)
    (h : HdrN a hdr nc) : HdrN a (hdr.set 3 (putW (hdr.getD 3 0#64) 4 .W32 v)) nc := by
  have e : ∀ j, j ≠ 3 → (hdr.set 3 (putW (hdr.getD 3 0#64) 4 .W32 v)).getD j 0#64 = hdr.getD j 0#64 :=
    fun _ hj => getD_set_ne hj.symm
  exact ⟨by rw [List.length_set]; exact h.len,
    by simp only [lo32, e 0 (by omega)]; exact h.k,
    by simp only [hi32, e 0 (by omega)]; exact h.nc,
    by simp only [lo32, e 1 (by omega)]; exact h.nr,
    by simp only [hi32, e 1 (by omega)]; exact h.np,
    by rw [e 5 (by omega)]; exact h.blk,
    by rw [e 6 (by omega)]; exact h.ms,
    by rw [e 7 (by omega)]; exact h.cs,
    by rw [e 8 (by omega)]; exact h.rs,
    by rw [e 4 (by omega)]; exact h.lps⟩

/-! ## What `ib_ctor_groups` asks (`CGOK`), from the tail cut's facts -/

/-- `ib_ctor_groups`' own reading of the block's constructors, through `TFx.split`. -/
theorem zCgCtors {T : TierI} {a : IArgs T RbA}
    (h : blockSplit a.a.block = some (cvTs a, ctors a, recs a)) :
    cgCtors a.a.block = (ctors a).map (fun c => (c.1, c.2.2)) := by
  simp only [cgCtors, h]

/-- **The eleven facts `ib_ctor_groups` asks of its ghosts**, from the header's reading (`HdrN`), the entry's
`RbA.regs` and the room's invariant. The header, MS words, names, state, image and room top are free, so the
caller gives the ones its cut has. -/
theorem zCGOK {T : TierI} {a : IArgs T RbA} {hdr mw : List (BitVec 64)} {nw : List (BitVec 32)}
    {nc : Nat} {st : RState} {img : StoreImg2} {rt : BitVec 64}
    (hh : HdrN a hdr nc) (hnT0 : a.a.nT ≠ 0) (harena : StoreImgOK2 st.store img)
    (hnm : nw.length = a.a.nT) (hms : mw.length = 5 * a.a.nT)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (htopw : a.a.b.top ≤ a.a.b.bw.length)
    (htypes : ∀ c ∈ cgCtors a.a.block, (st.store.viewE? c.1.type).isSome)
    (hroom : IbRoomOK a.rb rt a.rl) :
    @CGOK RState T.I ⟨st, img, hA a, hdr, mw, nmA a, nw, a.a.b.bb, a.a.b.bw, a.a.b.top, a.a.o,
      a.a.block, a.rb, rt, a.rl, a.lo⟩ := by
  refine @CGOK.mk RState T.I _ ?_ hh.len ?_ ?_ ?_ hblk htopw ?_ hh.blk ?_ hroom
  · rw [T.store_eq]; exact ⟨harena.wf2, harena.arena⟩
  · show 1 ≤ (lo32 hdr 0).toNat
    rw [hh.k]; omega
  · show nw.length = (lo32 hdr 0).toNat
    rw [hnm, hh.k]
  · show mw.length = 5 * (lo32 hdr 0).toNat
    rw [hms, hh.k]
  · show (a.a.b.bw.getD a.a.o 0).toNat % 2 ^ 16 = (lo32 hdr 0).toNat
    rw [hh.k]; rfl
  · rw [T.store_eq]; exact htypes

/-- The one cut: the label `ib_read_block__z`. -/
inductive ZCut | z

section Lemma

variable [XHost] (T : TierI)

/-- The cut table of `rb23` .. `rb29`: one cut, at `ib_read_block__z`, with `Pz` and the tail's memory. -/
def zcuts (nd : Nat) (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sv : Handle) :
    Cuts ZCut where
  lab | .z => "ib_read_block__z"
  pre | .z => fun s => Pz T nd a t s g sv
  mem | .z => fun s => SepProp.Satisfies (TMem T nd a t ra R s.regs.rsp.toBitVec
      (memRegion (s.regs.rsp.toBitVec + 32#64) 8) g)
  meas | .z => fun _ => 0

end Lemma

end ConLecheX86.F2.Prove.F11.Blk.RbTail
