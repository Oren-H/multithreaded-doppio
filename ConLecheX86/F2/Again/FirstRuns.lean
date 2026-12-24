import ConLecheX86.F2.Again.FirstWGives

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt viewImg Placed firstW)
open ConLecheX86.F2.Compose.FrPost.AreasZero (AreasZ)

namespace ConLecheX86.F2.Again

variable [XHost]

/-- **What the first fold may write.** -/
noncomputable abbrev FirstMay (a : CallArgs) (q : FrontGhost (MMi a).I) : Nat → Prop := firstW a q (imgAt a q).top (storeAt a q)

variable {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {hF : Heap} {m0 mg : DataMem}

/-- **The image behind the reading stands for the store behind the reading.** -/
theorem front_img {b pb : ByteArray} {S B lo r : BitVec 64} (h : m0 ⊨ FrontAt (MMi a).I E b pb S B lo r q ∗ anyHeap) : StoreImgOK2 (storeAt a q) (imgAt a q) :=
  (view_facts (ConLecheX86.F2.Compose.Bridge.CcvArmsAM.pureW_of_sat _ (Satisfies.mono (drop_right front_view) h))).1.1

theorem first_inside : ∀ x : BitVec 64, FirstMay a q x.toNat → InRegion a.work a.wlen x := firstW_inside

theorem first_may {b pb : ByteArray} {S B lo r : BitVec 64} (h : m0 ⊨ FrontAt (MMi a).I E b pb S B lo r q ∗ anyHeap) :
    MayWrite (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (storeAt a q) (FirstMay a q) := firstW_may (front_img h)

/-- **From the give-up of the first fold to the comparison with its start.** -/
theorem first_since {t : MachineData} {ra : BitVec 64} (h : GaveUp a E q ws w v (FirstMay a q) hF m0 mg) (hE : AtEntry a q.g0) (hA : AtReadingQ a q)
    {nus : Nat} (hpl : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length nus (viewImg a q.g0).hs.length) (hz : m0 ⊨ AreasZ a ∗ anyHeap)
    (hwr : WrOK (Wof a) (Lof a)) (hre : RdOK w.ersp 8) (h14 : t.regs.r14.toBitVec = Wof a) (h15 : t.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (hdf : t.df = false)
    (hcell : mg ⊨ (w.ersp ↦₆₄ ra) ∗ anyHeap) (hout : ∀ x, InRegion w.ersp 8 x → ¬ InRegion a.work a.wlen x) :
    ∃ (f : Found) (Rst : SepProp) (hR : Heap), (headOf a q ws w v f Rst).OK t ∧ Since (headOf a q ws w v f Rst) (placesOf a q) m0 mg hR ∧
      mg ⊨ (headOf a q ws w v f Rst).mem ∗ ((w.ersp ↦₆₄ ra) ∗ exactly hR) ∧ ∀ y, MemOwn (headOf a q ws w v f Rst) y → InRegion a.work a.wlen y :=
  giveUp_since h hE hA hwr hre h14 h15 hdf hz hpl firstW_kept hcell hout

end ConLecheX86.F2.Again
