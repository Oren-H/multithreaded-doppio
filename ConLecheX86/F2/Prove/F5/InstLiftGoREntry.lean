import ConLecheX86.Prove.F5.InstLiftGoREntry
import ConLecheX86.F2.Prove.F5.InstLiftGoCuts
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
    (instLiftGoC V m dd).Outcome dd x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post of `inst_lift_go`** from the ghost values, the facts and the cells. -/
theorem il_post_of {V : Tables2} {m dd : Nat} {x : GoArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (gen' : Gens) (ws' : List (BitVec 64))
    (hp : ilw x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoOK (ILiftP x.vs st') ilKind gen'.own ws' ∧ ILStamps gen' ws' ∧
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
    (instLiftGoC V m dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- The text's slot address without kind 4's offset (`((key * HC) >> 44) & -16` plus the area's address): with
the offset it is the area's byte `16 j`, `j = kslot 4 (slotOf key)`, with no wrap. -/
theorem slot_addr4z (wbase key : BitVec 64) (hw : wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (wbase + ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64)).toNat + 4194304 =
      wbase.toNat + 16 * kslot ilKind (slotOf key) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [LiftGo.and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  have hw' := wbase.isLt
  unfold kslot ilKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, e1]
  omega

omit [XHost] in
theorem il_slot_toNat {V : Tables2} (x : GoArgs V) (t : MachineData)
    (hw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    (slotAddr x t).toNat + 4194304 = x.wbase.toNat + 16 * slotIx t := by
  have := il_slot_lt t
  unfold slotAddr
  have hw' := x.wbase.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold slotIx kslot ilKind at *
  simp only [kSlots, aWords, kWords] at *
  omega

omit [XHost] in
/-- The text's slot address (without the kind's offset) is `slotAddr`. -/
theorem il_slot_eq {V : Tables2} (x : GoArgs V) (t : MachineData)
    (hw : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) :
    x.wbase + ((11400714819323198485#64 * keyOf t) >>> 44 &&& 18446744073709551600#64) = slotAddr x t := by
  apply BitVec.eq_of_toNat_eq
  have h0 := slot_addr4z x.wbase (keyOf t) hw
  have h1 := il_slot_toNat x t hw
  unfold slotIx at h1
  omega

omit [XHost] in
/-- The result half of the slot's second word, read at an address whose offset from the area's address is
`16 j + 12`. -/
theorem il_res_read_at {a wbase : BitVec 64} {ws : List (BitVec 64)} {j : Nat}
    (h12 : (a - wbase).toNat = 16 * j + 12) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((a - wbase).toNat / 8) 0#64 >>>
      (8 * ((a - wbase).toNat % 8))))).toNat = (wRes ws j).toNat := by
  rw [h12]
  have e1 : (16 * j + 12) / 8 = 2 * j + 1 := by omega
  have e2 : 8 * ((16 * j + 12) % 8) = 32 := by omega
  rw [e1, e2]
  unfold wRes
  simp only [BitVec.toNat_setWidth]
  have := (BitVec.setWidth 32 (ws.getD (2 * j + 1) 0#64 >>> 32)).isLt
  simp only [BitVec.toNat_setWidth] at this
  omega

omit [XHost] in
theorem il_tag8u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = fld (hdrAt us j) 0 8 := by
  rw [← tag32u]
  simp only [BitVec.toNat_setWidth]
  omega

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
  exact ⟨hsp, h13, h14, h15, hdf, hk, hal, hle, hlimr hle, hlim48, hrdi, hP, hdec, hcut, hacc,
    by rw [← hwl] at hwacc ⊢; exact hwacc, hwb, hstk, hok, hdd, htop, hcs, hracc,
    ⟨hok, hvok, hrdi, hdec, hrsi, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩⟩

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go k) (V : Tables2) (mk dd : Nat) (x : GoArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((instLiftGoC V mk dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hdf, hal, hargs, hacc0, hstk, hdd⟩ := hpre
  subst hst
  obtain ⟨hok, hvok, hrdi, hdec, hdep, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩ := id hargs
  have hrsi := hdep.le
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  have hwacc' : WrOK x.wbase (8 * x.ws.length) := by rw [hwl]; exact hwacc
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hrsi32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [satLbr] at hrsi; omega
  have hkey : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = keyOf s := LiftGo.key_or hrdi hrsi32
  rw [goC_pre]
  simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    xend
    exact il_go_end ⟨GiveUp.exhausted, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hm
      (il_af_cons (il_af_cons il_af_frame))
  ·
    have ht : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    obtain ⟨j, rfl⟩ := il_tag1 hok hv ht
    as_aux_lemma =>
     xcut .bvar
     · exact ⟨⟨il_frame hrsi (by simp) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal (il_ult_false hg) hargs hacc0 hstk hdd,
         rfl, rfl, rfl, rfl, rfl⟩, j, hv⟩
     · simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
       xsep hm
  ·
    have ht : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
    have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hne1 := il_tag_ne1 hok hv ht
    rw [hkey, il_slot_eq x s hwb]
    have hrcN := il_slot_toNat x s hwb
    have hjl : 2 * slotIx s + 1 < x.ws.length := by rw [hwl]; exact il_slot_lt s
    obtain ⟨A0, hA0e⟩ : ∃ A0, slotAddr x s + 4194304#64 = A0 := ⟨_, rfl⟩
    have hrc : A0 - 4194304#64 = slotAddr x s := by rw [← hA0e, BitVec.add_sub_cancel]
    have hb : x.wbase.toNat + 16 * slotIx s < 2 ^ 64 := by
      have h2 := il_slot_lt s
      have h3 := hwb
      simp only [aWords, kWords] at h2 h3
      omega
    have hA0N : A0.toNat = x.wbase.toNat + 16 * slotIx s := by
      rw [← hA0e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4194304 < 2 ^ 64), hrcN,
        Nat.mod_eq_of_lt hb]
    obtain ⟨ho0, ho8, ho12⟩ := il_slot_offs hA0N hwb (il_slot_lt s)
    rw [← hrc]
    clear hA0e hrcN hb
    have hrd0 : RdOK A0 8 := RdOK.within_wr hwacc' (by omega)
    have hrd8 : RdOK (A0 + 8#64) 4 := RdOK.within_wr hwacc' (by omega)
    have hrd12 : RdOK (A0 + 12#64) 4 := RdOK.within_wr hwacc' (by omega)
    have hrd := il_ret_rd hstk
    as_aux_lemma =>
      xrun hk
      ·
        as_aux_lemma =>
          xcut .miss
          · exact ⟨⟨il_frame (hdep.lt hv hne1) (by simp) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal (il_ult_false hg) hargs hacc0 hstk
              hdd, rfl, rfl, rfl, rfl, rfl⟩, rfl, hrc, rfl, v, hv, hne1⟩
          · simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            xsep hm
      ·
        as_aux_lemma =>
          xcut .miss
          · exact ⟨⟨il_frame (hdep.lt hv hne1) (by simp) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal (il_ult_false hg) hargs hacc0 hstk
              hdd, rfl, rfl, rfl, rfl, rfl⟩, rfl, hrc, rfl, v, hv, hne1⟩
          · simp only [Mem0, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
            xsep hm
      ·
        have hk1 : x.ws.getD ((A0 - x.wbase).toNat / 8) 0#64 = keyOf s := by assumption
        have hg1 : BitVec.setWidth 32 (x.ws.getD ((A0 + 8#64 - x.wbase).toNat / 8) 0#64) = x.gen.own := by assumption
        rw [ho0, show 16 * slotIx s / 8 = 2 * slotIx s by omega] at hk1
        rw [ho8, show (16 * slotIx s + 8) / 8 = 2 * slotIx s + 1 by omega] at hg1
        have hhit := memo_hit hmo (slotOf_lt (keyOf s)) (k := ilKind) (key := keyOf s) hk1 hg1
        have hst : IStable x.vs x.st (hOf s) (cOf s) (wRes x.ws (slotIx s)).toNat :=
          hhit _ _ hrdi (by show s.regs.rsi.toBitVec.toNat < 2 ^ 16; simp only [satLbr] at hrsi; omega) rfl
        as_aux_lemma =>
          xend
          refine il_go_ret (by simp) hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by omega) ?_
          refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left (il_post_of x.st x.img x.vi x.gen x.ws
              ⟨by rw [il_res_read_at ho12]; exact hst, hok, hvok, hvacc, Grow2.refl _, hwl, hmo, hsl,
                fun k _ _ _ => LiveFrom.refl k x.gen.walk x.ws⟩)))) ?_
          simp only [ILCells, ILRange, StoreCells2, HotCellsApp2, HotCells]
          xsep hm

end ConLecheX86.F2.Prove.F5.InstLift.Go
