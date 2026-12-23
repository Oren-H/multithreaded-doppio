import ConLecheX86.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoHFacts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.AbsSelf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGoH
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- **A give-up of `abs_goh`**: the contract's end. -/
theorem go_end {V : Tables2} {mk dd : Nat} {x : AbsArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (absGoHC V mk dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post of `abs_goh`** from the ghost values, the facts and the cells. -/
theorem post_of {V : Tables2} {mk dd : Nat} {x : AbsArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64))
    (hp : awrE x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws') ⊢ (absGoHC V mk dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (SepProp.pure_intro hp))))

/-- **The post of `abs_goh`** from a run of the memo-free walk `awr` (`awrE_go_of`), the facts and the cells. -/
theorem post_of_awr {V : Tables2} {mk dd : Nat} {x : AbsArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64)) (hwf : x.st.WF) (hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome)
    (hp : awr x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (AbsP x.d x.k st') absWalkKind x.gen ws' ∧ StampsLe x.gen ws' ∧
      ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws') ⊢ (absGoHC V mk dd).post x t.noMem st.noMem :=
  post_of st' img' vi' ws' ⟨ConLecheX86.F2.Prove.Walk.awrE_go_of hwf hd hp.1, hp.2⟩

/-- **A return of `abs_goh`**: the return cell and the reservation back, the post beside `R`. -/
theorem go_ret {V : Tables2} {mk dd : Nat} {x : AbsArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((absGoHC V mk dd).post x t.noMem st.noMem ∗ R))) :
    (absGoHC V mk dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

end ConLecheX86.F2.Prove.Walk.AbsGoH
