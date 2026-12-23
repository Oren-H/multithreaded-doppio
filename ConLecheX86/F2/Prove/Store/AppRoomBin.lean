import ConLecheX86.F2.Prove.Store.BinRet
import ConLecheX86.F2.Prove.Store.AppKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Store.MkApp (Args)

variable [XHost]

/-- `binC mk` with one fact more in its post: T_APP's limit and count are as before. -/
def binRC (mk : Store → Handle → Handle → Option (Handle × Store)) : Contract Args where
  pre := (binC mk).pre
  args := (binC mk).args
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2,
    ⌜mk x.st x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img' ∧
      AppKeep x.img img'⌝ ∗ StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends := (binC mk).ends
  acc := (binC mk).acc

/-- The contract of `st_mk_lam`, T_APP's room kept. -/
abbrev mkLamRC : Contract Args := binRC Store.mkLam2
/-- The contract of `st_mk_pi`, T_APP's room kept. -/
abbrev mkPiRC : Contract Args := binRC Store.mkForallE2

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem bin_exhR {mk : Store → Handle → Handle → Option (Handle × Store)} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    (binRC mk).Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨rfl, hsp, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of the maker: what the contract's outcome asks, from the result and the memory. -/
theorem bin_retR {mk : Store → Handle → Handle → Option (Handle × Store)} {x : Args} {R : SepProp} {ra : Int64}
    {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : mk x.st x.f x.a = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img' ∧
      AppKeep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ R)) :
    (binRC mk).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [binRC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (SepProp.pure_intro hres))

/-- **The old contract follows.** -/
theorem binRC.weaken {mk : Store → Handle → Handle → Option (Handle × Store)} {L : Int64} (h : (binRC mk).Meets 0 L) :
    (binC mk).Meets 0 L := by
  intro x R ra t hcall hargs hacc hstk
  refine Runs.mono (h x R ra t hcall hargs hacc hstk) (fun st hst => ?_)
  rcases hst with ⟨hr, ⟨h1, h2, h3, hm⟩, h4, h5⟩ | hst
  · refine Or.inl ⟨hr, ⟨h1, h2, h3, ?_⟩, h4, h5⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (SepProp.sepConj_mono_left ?_) h) h) hm
    refine SepProp.sepExists_elim fun st' => SepProp.sepExists_elim fun img' => SepProp.pure_elim fun hp => ?_
    exact Entails.sepExists_right st' (Entails.sepExists_right img'
      (SepProp.pure_intro ⟨hp.1, hp.2.1, hp.2.2.1⟩))
  · exact Or.inr hst

end ConLecheX86.F2.Prove.Store
