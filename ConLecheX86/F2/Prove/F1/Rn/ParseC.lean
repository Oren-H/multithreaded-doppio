import ConLecheX86.F2.Prove.F10.TwinC
import ConLecheX86.F2.Prove.F1.PgViewCB
import ConLecheX86.F2.Prove.F1.RenumLines
import ConLecheX86.Prove.F1.Rn.RecView
import X86WP.Mech.Conseq

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLeche.Frontend
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.Lines (splitLines)
open ConLecheX86.Prove.F1.PgView (LImg)
open ConLecheX86.Prove.F1.PgLine (recOf plCode)
open ConLecheX86.Prove.F1.PsView (LineAt)
open ConLecheX86.Prove.F1.RenumLines (streamR)
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.Link.Renum (DenseAt)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.F2.Prove.F1.FrViewC16 (FrArgs)
open ConLecheX86.F2.Prove.Twin (frParseCT)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn

/-- Three tables of zeros: nothing is bound. -/
@[irreducible] def zeroTabs : TabImg := ⟨zeroTab, zeroTab, zeroTab⟩

variable [XHost]

/-! ## The whole stream -/

/-- **The contract of the parse of the input**: `fr_parse`'s contract with the three tables of zeros before, and with the
lines applied under the renumbering. -/
def rnFrontCT (V : Tables2) (W : RestView) (room : Room) : Contract (FrArgs V W) where
  pre x t := (frParseCT V W room).pre x t ∗ TabCells t.regs.r14.toBitVec zeroTabs
  args x t := (frParseCT V W room).args x t ∧ DenseAt x.p .start
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W, ∃∗ m' : RenMap, ∃∗ T' : TabImg,
    ⌜streamR (applyLineMF2 room) (x.p, .start) (splitLines (bytesU x.B)) = .ok (p', m') ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      IdKeep x.q.ids q'.ids⌝ ∗
    (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
      ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ memRegion x.tb x.pb ∗
      (ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
      PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q') ∗ TabCells t.regs.r14.toBitVec T')
  ends _ t a s := GiveUpAt t a s
  acc x t := (frParseCT V W room).acc x t ∧ TabAcc t.regs.r14.toBitVec

/-- **The contract of `rn_parse`**: the same for a stream of at least one byte and at most 16 MiB. -/
def rnParseCT (V : Tables2) (W : RestView) (room : Room) : Contract (FrArgs V W) where
  pre := (rnFrontCT V W room).pre
  args x t := (rnFrontCT V W room).args x t ∧ 0 < x.B.length ∧ x.B.length ≤ 16777216
  post := (rnFrontCT V W room).post
  ends := (rnFrontCT V W room).ends
  acc := (rnFrontCT V W room).acc

/-- **`fr_parse` meets the contract**: a stream without gaps is read alike with and without the renumbering, and the
tables are not touched. -/
theorem frParse_meets_rnFront {V : Tables2} {W : RestView} {room : Room} {d : Nat} {e : Int64}
    (h : (frParseCT V W room).Meets d e) : (rnFrontCT V W room).Meets d e := by
  refine Contract.Meets.refine h (fun x t m R hargs hacc _ => ?_)
  refine ⟨x, TabCells t.noMem.regs.r14.toBitVec zeroTabs, Entails.refl _, hargs.1, hacc.1, fun s => ?_, fun _ h => h,
    fun _ _ h => h⟩
  simp only [rnFrontCT, frParseCT]
  rw [sepExists_sepConj]
  refine sepExists_elim fun p' => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun q' => ?_
  rw [sepConj_assoc]
  refine SepProp.pure_elim fun hφ => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
  obtain ⟨m', h7, -⟩ := RenumLines.streamR_of_streamM hargs.2 h1
  exact Entails.sepExists_right p' (Entails.sepExists_right q' (Entails.sepExists_right m'
    (Entails.sepExists_right zeroTabs (SepProp.pure_intro ⟨h7, h2, h3, h4, h5, h6⟩))))

/-! ## One line -/

section Line
variable (V : Tables2) (cap : Nat) (pre : Array DeclH)

/-- The parse state's image with the reader's cells `wi`. -/
def withWi {W : RestView} (q : PImg V W) (wi : W.Img) : PImg V W := ⟨q.img, q.vi, q.ids, wi⟩

/-- **The contract of `pg_line` that only reads** (`esi = first + 2`): the line's record stands in LREC. -/
def pgReadCT : Contract (PgArgs V ((lineFcB cap).view pre)) where
  pre x t := (x.base ↦ᵣ x.L) ∗ ((lineFcB cap).view pre).ro ∗
    PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 (x.first.toNat + 2) ∧ LineAt x.L ∧
    POK V ((lineFcB cap).view pre) x.p x.q
  post x t _ := ∃∗ wi' : LImg, ∃∗ pl : LinePayload, ∃∗ idx : Option (IdxKey × Nat),
    ⌜lineRecord (line x.L) = some (recOf pl idx) ∧ (recOf pl idx).placed x.first = true ∧
      RecAt x.base x.L wi' pl idx ∧ POK V ((lineFcB cap).view pre) x.p (withWi V x.q wi') ∧
      PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V x.q wi') ∧
      LKeepCB x.q.wi wi'⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ ((lineFcB cap).view pre).ro ∗
      PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (withWi V x.q wi'))
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧
    PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

structure ApArgs where
  p : PState
  q : PImg V ((lineFcB cap).view pre)
  base : BitVec 64
  L : List (BitVec 8)
  pl : LinePayload
  idx : Option (IdxKey × Nat)

def pgApplyCT (room : Room) : Contract (ApArgs V cap pre) where
  pre x t := (x.base ↦ᵣ x.L) ∗ PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 1280#64 ∧ RecAt x.base x.L x.q.wi x.pl x.idx ∧
    plCode x.pl ≠ 23 ∧ POK V ((lineFcB cap).view pre) x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V ((lineFcB cap).view pre),
    ⌜applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok p' ∧ POK V ((lineFcB cap).view pre) p' q' ∧
      PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧
      LKeepCB x.q.wi q'.wi ∧ IdKeep x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ PCells V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧
    PAcc V ((lineFcB cap).view pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

end Line

end ConLecheX86.F2.Prove.F1.Rn
