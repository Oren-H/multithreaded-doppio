import ConLecheX86.Prove.F5.InstLiftGoREntry
import ConLecheX86.F2.Prove.F5.InstLiftGoBack
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.HotLemmas2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F5.InstLift.Go

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

/-- **A give-up of `inst_lift_go`**: the contract's end. -/
theorem il_go_end {V : Tables2} {m dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    OutW V m dd x R ra t ⟨st, a⟩ :=
  Or.inl (Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩)

/-- **The post of `inst_lift_go`** from the ghost values, the facts and the cells. -/
theorem il_post_of {V : Tables2} {m dd : Nat} {x : GoArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (gen' : Gens) (ws' : List (BitVec 64))
    (hp : ilw x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ ILMemo x.vs st' x.gen.nst gen' ∧ StampsLe gen'.walk ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen.walk x.ws gen'.walk ws') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      ILCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ ILRange t.regs.r14.toBitVec x.top x.cs) ⊢
      (instLiftGoC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hp)))))

/-- **A return of `inst_lift_go`**: the return cell and the reservation back, the post beside `R`. -/
theorem il_go_ret {V : Tables2} {m dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((instLiftGoC V m dd).post x t.noMem st.noMem ∗ R))) :
    OutW V m dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩)
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
theorem il_tag8u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = fld (hdrAt us j) 0 8 := by
  rw [← tag32u]
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- A tag byte 1 is a bound variable. -/
theorem il_tag1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8) : ∃ j, v = .bvar j := by
  obtain ⟨⟨res, hh⟩, -⟩ := Walk.LiftGo.node_words hok hv
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    (il_tag8u img.us h).trans hh.tag
  rw [ht] at h1
  cases v <;> simp [tagOf] at h1 ⊢

omit [XHost] in
/-- A tag byte other than 1 is not a bound variable. -/
theorem il_tag_ne1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 1#8) = false) :
    tagOf (.e v) ≠ 1 := by
  obtain ⟨⟨res, hh⟩, -⟩ := Walk.LiftGo.node_words hok hv
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    (il_tag8u img.us h).trans hh.tag
  intro h2
  rw [h2] at h1
  have : BitVec.setWidth 8 (img.us.getD h 0#32) = 1#8 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  rw [this] at ht
  exact absurd ht (by decide)

/-- **The frame at a cut with `n` bytes pushed**, from the entry's facts. -/
theorem il_frame {V : Tables2} {P : Prop} {mk dd n : Nat} {x : GoArgs V} {t s : MachineData} (hP : P)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n)
    (h13 : s.regs.r13 = t.regs.r13) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hk : Kept t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hle : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) (hargs : (instLiftGoC V mk dd).args x t)
    (hacc : (instLiftGoC V mk dd).acc x t) (hstk : StackOK dd t) (hdd : dd < 2 ^ 64) :
    FrameAt P mk dd x t n s := by
  obtain ⟨hok, hvok, hrdi, hdec, hrsi, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := hargs
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := hacc
  exact ⟨hsp, h13, h14, h15, hdf, hk, hal, hle, hlimr hle, hlim48, hrdi, hP, hdec, hcut, hacc, hwacc, hwb, hstk, hok, hdd, htop, hcs, hracc,
    ⟨hok, hvok, hrdi, hdec, hrsi, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩⟩

end ConLecheX86.F2.Prove.F5.InstLift.Go
