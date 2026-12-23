import ConLecheX86.Hand.Prove.F5.InlineLoops
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.UnfoldDefBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KAt KCells KRep KGeom KAcc KPadsKept StoreStep2)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Prove.F5.InlineLoops

namespace ConLecheX86.Hand.Prove.F7.InlineKnot

local notation:70 a " ↦w* " l => ConLecheX86.Prove.Store.pointsToWords32 a l

theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

variable [XHost] (V : KView)

/-! ## A. The loop of `spine_fill` -/

/-- **The fill loop at a caller in the knot form.** -/
theorem fill_exit_knot {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (fillBlk L ++ rest) k) (he : k + (fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (r : BitVec 64)
    (ee : Handle) (buf : BitVec 64) (kk : Nat) (old : List (BitVec 32))
    (hmem : ∀ m, M m → m ⊨ KAt V y x φ xc r ((buf ↦w* old) ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = ee) (hrsi : s.regs.rsi.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hnum : Red.numArgsS σ.store ee 0 = some kk)
    (hold : old.length = kk) (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store ee [] = some args →
      args.length = kk →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc r ((buf ↦w* args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  let fa : FillArgs := { st := σ.store, img := x.img, e := ee, buf := buf, k := kk, old := old }
  refine fill_exit hb he fa
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ((y.S + 8192#64) ↦w* x.hs) ∗ V.keptCells y.S y.B x.kept ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F)
    hrdi hrdx hrsi hk1 hnum hrep.1 hold hbuf ?_ hwr ?_ ?_
  · show RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
    rw [h15]
    exact RdOK.of_wr hacc.1.2.1
  · intro m hm
    refine Satisfies.mono ?_ (hmem m hm)
    simp only [fa, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    rw [h15]
    xent
  · intro s' args hargs hlen
    refine wpS_conseq (M' := SepProp.Satisfies (KAt V y x φ xc r ((buf ↦w* args.map (BitVec.ofNat 32)) ∗ F)))
      (fun m hm => SepProp.Satisfies.mono ?_ hm) (hret s' args hargs hlen)
    simp only [fa, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    rw [h15]
    xent

/-- **The fill loop at a caller in the knot form, the buffer a region** (`memRegion buf (4 k)`, any contents). -/
theorem fill_exit_knotR {β : Type} {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (fillBlk L ++ rest) k) (he : k + (fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F : SepProp) (r : BitVec 64)
    (ee : Handle) (buf : BitVec 64) (kk : Nat)
    (hmem : ∀ m, M m → m ⊨ KAt V y x φ xc r (memRegion buf (4 * kk) ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = ee) (hrsi : s.regs.rsi.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hnum : Red.numArgsS σ.store ee 0 = some kk)
    (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store ee [] = some args →
      args.length = kk →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc r ((buf ↦w* args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  intro m hm
  have hm1 := hmem m hm
  simp only [KAt] at hm1
  rw [ConLecheX86.F2.Prove.F7.UnfoldDef.memRegion_words32 buf kk (by omega)] at hm1
  obtain ⟨h, hh, hk⟩ := hm1
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨old, hh⟩ := hh
  have hm2 : m ⊨ (⌜old.length = kk⌝ ∗ KAt V y x φ xc r ((buf ↦w* old) ∗ F)) := by
    refine Satisfies.mono ?_ ⟨h, hh, hk⟩
    simp only [KAt]
    xent
  rw [pure_sepConj] at hm2
  obtain ⟨h2, ⟨hl, hh2⟩, hk2⟩ := hm2
  exact fill_exit_knot V hb he y x σ φ xc F r ee buf kk old (M := fun m' => m' = m)
    (fun _ e => e ▸ ⟨h2, hh2, hk2⟩) h15 hrdi hrsi hrdx hk1 hnum hl hbuf hwr hrep hacc hret m rfl

end ConLecheX86.Hand.Prove.F7.InlineKnot
