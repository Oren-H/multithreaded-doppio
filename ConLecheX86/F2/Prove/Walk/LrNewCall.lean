import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoMCuts
import ConLecheX86.F2.Prove.Walk.GoMApp
import ConLecheX86.F2.Prove.Store.MkApp2C

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.GoM (wpS_open2')

namespace ConLecheX86.F2.Prove.Walk.Lr

variable [XHost]

/-- The call of `st_mk_app_new` from the app arm's three-word frame. -/
theorem new_call3 {e : Int64} (hc : MkApp.mkAppNewC2.Meets 0 e) {dd : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {Ex : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {st : Store} {img : StoreImg2} {f a : Nat} {F : SepProp}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (h32 : 32 ≤ dd) (hdd : dd < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : MkApp.NewRegs { st := st, img := img, f := f, a := a } s)
    (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8))
    (hend : ∀ (_ra a' : Int64) (s' : MachineData), a' = Kraken.Labels.label! "cl_exhausted" →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept s s' →
      (s'.dmem ⊨ anyHeap ∗ F) → Ex a' s')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2),
      st.mkApp2 f a = some (s'.regs.rax.toBitVec.toNat, st') → StoreImgOK2 st' img' → Grow2 img img' →
      wpS rest Q Ex (afterCall s s') (Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q Ex s (Satisfies P) := by
  refine wpS_callR' (x := ({ st := st, img := img, f := f, a := a } : ConLecheX86.F2.Prove.Store.MkApp.Args)) (D := dd - 24)
    (F := F) htgt hc (by omega) (by omega) hmem hal hdf hargs ?_ ?_ hacc hstk
  · intro s' _
    refine wpS_open2' (fun st' img' hφ => ?_)
    obtain ⟨hrun, hok', hgr⟩ := hφ
    exact hret s' st' img' hrun hok' hgr
  · intro ra a' s' hends hm'
    obtain ⟨h1, -, h2, h3, h4, h5⟩ := hends
    exact hend ra a' s' h1 h2 h3 h4 h5 hm'

end ConLecheX86.F2.Prove.Walk.Lr
