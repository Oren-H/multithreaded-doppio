import ConLecheX86.F2.Prove.Walk.AbsGnHCuts
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoFacts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi awrE_tcut proj_tcut)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

open ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem go_end {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    OutW V mk dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

theorem go_full {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {ls : LS V} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hls : LS.OK x t.regs.r14.toBitVec ls) (hl : AbsLeft x.d x.k (hOf t) (cOf t) x.st ls.st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t ls ∗ R)) :
    OutW V mk dd x R ra t ⟨st, Kraken.Labels.label! "wk_own_full"⟩ := Or.inr ⟨rfl, h14, h15, hdf, ls, hls, hl, hm⟩

theorem post_of {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64)) (nst' : Wn.NumSt)
    (hp : awrE x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ AbnMemo x.d x.k st' x.gen ws' nst' ∧ StampsLe x.gen ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') ∧ fixN nst' = fixN x.nst) :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst') ⊢ (absGnHC V mk dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ws' (Entails.sepExists_right nst' (SepProp.pure_intro hp)))))

theorem post_of_awr {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (ws' : List (BitVec 64)) (nst' : Wn.NumSt) (hwf : x.st.WF)
    (hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome)
    (hp : awr x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ AbnMemo x.d x.k st' x.gen ws' nst' ∧ StampsLe x.gen ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') ∧ fixN nst' = fixN x.nst) :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst') ⊢ (absGnHC V mk dd).post x t.noMem st.noMem :=
  post_of st' img' vi' ws' nst' ⟨ConLecheX86.F2.Prove.Walk.awrE_go_of hwf hd hp.1, hp.2⟩

theorem go_ret {V : Tables2} {mk dd : Nat} {x : AbnArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((absGnHC V mk dd).post x t.noMem st.noMem ∗ R))) :
    OutW V mk dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

end ConLecheX86.F2.Prove.Walk.AbsGnH
