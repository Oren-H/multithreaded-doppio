import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.BinLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Store.MkApp (Args)

variable [XHost]

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem bin_exh {mk : Store → Handle → Handle → Option (Handle × Store)} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    (binC mk).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨rfl, hsp, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of the maker: what the contract's outcome asks, from the result and the memory. -/
theorem bin_ret {mk : Store → Handle → Handle → Option (Handle × Store)} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : mk x.st x.f x.a = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ R)) :
    (binC mk).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [binC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (SepProp.pure_intro hres))

omit [XHost] in
/-- An occupied slot of the kind's table names a node whose units 0, 1, 2 lie inside the arena; an empty slot
(handle 0) too, once the arena holds 3 units. -/
theorem bin_slot_facts (bk : Bin) {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    (hlen : 3 ≤ img.us.length) :
    ∀ i, i < (bk.tbl2 img).n → (bk.tbl2 img).slot i + 3 ≤ img.us.length := by
  intro i hi
  by_cases hs : (bk.tbl2 img).slot i = 0
  · rw [hs]; omega
  obtain ⟨v, hv, hk⟩ := bk.tblSound2 hok i hi hs
  obtain ⟨x, y, rfl⟩ := bk.key_isSome ((Bin.keyHome_isSome bk _ _).symm.trans hk)
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have h1 := hok.wf2.span _ ent hent
  have h2 := hok.wf2.top_le
  have h4 := hok.arena.len
  have hu : ent.node.units = 3 := by rw [hnode]; exact bk.units x y
  simp only [Handle] at h1
  omega

end ConLecheX86.F2.Prove.Store
