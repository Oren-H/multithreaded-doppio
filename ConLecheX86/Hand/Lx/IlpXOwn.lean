import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.F2.Prove.F5c.CtFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (StackCells WalkCells)
open ConLecheX86.F2.Prove.F5c
open ConLecheX86.Hand.Lx

namespace ConLecheX86.Hand.Lx.IlpXOwn

variable [XHost]

/-- What the caller owns and lends: the word `S_OVL_N`, the extra word list and the lists' own cells. -/
def ilpXOwn {V : Tables2} (x : LXArgs V) (t : MachineData) : SepProp :=
  ((t.regs.r14.toBitVec + oOvlN) ↦₆₄ x.ovl) ∗ ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpOwn x.toLPArgs

/-- What the caller passes besides the lent cells: LX's cells and `ilpQ`. -/
def ilpXQ {V : Tables2} (x : LXArgs V) (t : MachineData) : SepProp :=
  LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗ ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpQ x.toLPArgs t

/-- What the caller keeps of `ilpXC`'s post: the post without the lent cells. -/
def ilpXQ' {V : Tables2} (x : LXArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ∃∗ lxws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws'⌝ ∗
    (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗
        (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
          StackCells x.lo t.regs.rsp.toBitVec)))))

/-- **`inst_lparams_x` with the lists and `S_OVL_N` owned by the caller** and lent read-only. -/
def ilpXOwnC (V : Tables2) : Contract (LXArgs V) :=
  lendC (ilpXC V) ilpXOwn ilpXQ ilpXQ'

theorem ilpXOwn_pre (V : Tables2) (x : LXArgs V) (t : MachineData) :
    (ilpXOwnC V).pre x t = (ilpXOwn x t ∗ ilpXQ x t) := rfl

theorem ilpXOwn_post (V : Tables2) (x : LXArgs V) (t s : MachineData) :
    (ilpXOwnC V).post x t s = (ilpXOwn x t ∗ ilpXQ' x t s) := rfl

omit [XHost] in
theorem ilpXQ'_noRO {V : Tables2} (x : LXArgs V) (t s : MachineData) : SepProp.NoRO (ilpXQ' x t s) := by
  simp only [ilpXQ', LxCells, StoreCells2, HotCells, LimitCell, WalkCells, StackCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32_noRO _ _
    | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32s_noRO _ _ | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.pure _ | exact V.noro _ _
    | refine SepProp.NoRO.sepConj ?_ ?_ | refine SepProp.NoRO.sepExists fun _ => ?_)

/-- `inst_lparams_x`'s contract with the lists and `S_OVL_N` lent (`meets_lend`). -/
theorem ilpXOwn_meets {V : Tables2} {d : Nat} {e : Int64} (h : (ilpXC V).Meets d e) :
    (ilpXOwnC V).Meets d e := by
  unfold ilpXOwnC
  refine meets_lend h _ (fun x t => ((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ x.L.cells) ilpXQ ilpXQ'
    (fun x t => Lends.sepConj (Lends.pointsTo64 _ _) (ConLecheX86.Prove.F5c.LPLend.lends_lists x.L))
    (fun x t => ?_) (fun x t s => ?_) ilpXQ'_noRO
  · simp only [ilpXC, ilpXQ, ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpQ, LPMem]
    exact Entails.of_eq (by ac_rfl)
  · simp only [ilpXC, ilpXQ', LPMem, sepExists_sepConj]
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine entails_trans (Entails.of_eq ?_)
      (sepConj_mono_right (entails_anyHeap (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ x.L.cells)))
    ac_rfl

end ConLecheX86.Hand.Lx.IlpXOwn
