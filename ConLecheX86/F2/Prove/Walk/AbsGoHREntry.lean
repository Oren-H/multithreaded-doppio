import ConLecheX86.Prove.Walk.AbsGoREntry
import ConLecheX86.F2.Prove.Walk.AbsGoHStep
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.F2.Prove.Walk.JmpTail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsGoH
open ConLecheX86.F2.Prove.Walk.AbsGo (awr_fvar_in awr_fvar_out)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

variable [XHost]

omit [XHost] in
/-- The index read `movl 8(%r15,%rdi,4), %ecx` of a free variable: unit `h + 2`, the low half of
`u64At us (h + 2) = pack idx ty`. -/
theorem rFvar_lo {us : List (BitVec 32)} {j i ty : Nat} (hf : u64At us j = pack i ty) (hi : i < 2 ^ 32) :
    (us.getD j 0#32).toNat = i := by
  have h := u64At_low us j
  rw [hf] at h
  simp only [pack, BitVec.toNat_ofNat] at h
  rw [show (0#32 : BitVec 32) = 0 from rfl, ← h]
  omega

set_option maxHeartbeats 4000000 in
/-- **The region of `abs_goh__fvar`**: the index test; out of range (`abs_goh__keep`) the handle itself, the memory as it
came; in range the stack guard (give up), then the tail jump to `st_mk_bvar (c + (d + k - 1 - idx))`. -/
theorem r_fvar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64)
    (hc : Callees V mk dd) (x : AbsArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((absGoHC V mk dd).Outcome dd x R ra t) .fvar := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, i, ty, hv⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some (.fvar i ty) := by rw [hrdi]; exact hv
  have hi32 := rFvar_idx_lt hok.wf hv'
  obtain ⟨-, hfo, hspan, -⟩ := node_words hok hv'
  have hfo' : u64At x.img.us (s.regs.rdi.toBitVec.toNat + 2) = pack i ty := hfo
  have hspan' : s.regs.rdi.toBitVec.toNat + 6 ≤ x.img.us.length := by
    simp only [Node.units, Node.small, Node.words] at hspan; simpa using hspan
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  have hE : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hok hvok hvacc' hlen hmemo hst
  rw [absGoHC_pre]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  have hI : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = i := by
    rw [BitVec.toNat_setWidth, rFvar_lo hfo' hi32]; omega
  have hD := rFvar_d h13 hd32
  have hK := rFvar_k h13 hd32
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [absLim] at hc0; omega
  have hrsi : s.regs.rsi.toBitVec.toNat = cOf t := by rw [hsi]
  have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
    simp only [BitVec.toNat_setWidth]; rw [← hrdi]; omega
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      rename_i hult hg
      have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
      have hdd' := hdd hge'
      have hmk : mk ≤ dd := by omega
      have hbv := Contract.Meets.mono_room hc.bvar hmk hd64
      have hin := (rFvar_ult hI hD hK hi32 hd32 hk32).mp hult
      have hix := rFvar_arg (C := s.regs.rsi.toBitVec) hI hD hK hk32 hc32 hin
      have hrun0 : awr x.d x.k (hOf t) (cOf t) x.st = x.st.internE2 (.bvar (cOf t + (x.d + x.k - 1 - i))) :=
        awr_fvar_in hv hin.1 hin.2
      refine exit_runs (fun m hm' => ?_)
      refine jmp_tail hbv (C := absGoHC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
        (y := (⟨x.st, x.img, x.vi⟩ : MkArgs2 V))
        (F := ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
          ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws))
        ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends
        (fun _ hst => Or.inl hst)
      case hsp => exact hsp
      case hsv => exact ⟨hbx, hbp, h12, h13', h14, h15⟩
      case hkp => exact hkept
      case hdf => exact hdf
      case hal => exact hal
      case hd => omega
      case hargs => exact ⟨hok, hvok, trivial⟩
      case hacc => exact ⟨hacc, hvacc, trivial⟩
      case hstk => exact hstk
      case hm =>
        dsimp only
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, MachineData.noMem, StoreCells2, HotCellsApp2,
          HotCells, sepConj_emp]
        xsep hm'
      case hpost =>
        intro u
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, sepExists_sepConj]
        refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
        rw [sepConj_assoc]
        refine pure_elim fun hφ => ?_
        obtain ⟨hmk, hok', hvok', hvacc2, hgr, -⟩ := hφ
        rw [hix, hrsi] at hmk
        have hX : Ext x.st st' := internE_ext hok.wf hmk
        have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (u.regs.rax.toBitVec.toNat, st') := by
          rw [hrun0]; exact hmk
        rw [h14] at hvacc2
        have hls := LS.OK.after_mk hE hX hok' hvok' hvacc2 hgr
        refine entails_trans ?_ (post_of_awr (mk := mk) (dd := dd) (t := t) (st := u) st' img' vi' x.ws hok.wf
          (by rw [← show s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat from hrdi]; exact hhd)
          ⟨hrun, hls.img, hls.vok, hls.vacc, hls.grow, hls.len, hls.memo, hls.stamps, hls.live⟩)
        simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells, sepConj_emp]
        rw [← h14, ← h15]
        xent
      case hends =>
        intro a u h
        obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := h
        exact ⟨by rw [ha]; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩
    ·
      rename_i hult
      have hout : ¬ (x.d ≤ i ∧ i < x.d + x.k) := by
        intro hin
        have := (rFvar_ult hI hD hK hi32 hd32 hk32).mpr hin
        rw [this] at hult
        exact absurd hult (by decide)
      have hrun : awr x.d x.k (hOf t) (cOf t) x.st = some (hOf t, x.st) := ConLecheX86.F2.Prove.Walk.AbsGo.awr_fvar_out hv hout
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of_awr x.st x.img x.vi x.ws hok.wf
          (by rw [← show s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat from hrdi]; exact hhd)
          ⟨by rw [hx32]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
            fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15]
      xsep hm

/-! ## The entry `abs_goh` -/

omit [XHost] in
/-- The tag byte of a viewed node's header unit is its tag. -/
theorem rEntry_hdr_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 0 8 = tagOf (.e v) := by
  obtain ⟨⟨res, hh⟩, -⟩ := node_words hok hv
  exact hh.tag

omit [XHost] in
/-- The entry's F_FVAR test clear (`testl $256, %eax` on the header unit): the node has no free variable. -/
theorem rEntry_fvcut {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hz : img.us.getD h 0#32 &&& 256#32 = 0#32) : fvCut st h = true := by
  have h1 : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 8 1 = 0 :=
    (unit_bit_iff (img.us.getD h 0#32) (i := 8) (by decide)).mp
      (by rw [show BitVec.twoPow 32 8 = 256#32 from by decide]; exact hz)
  have hfv := fv_bit hok hv
  cases hb : st.hasFV h
  · simp [fvCut, hb]
  · rw [hb] at hfv
    have h2 : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 8 1 = 1 := (eq_iff_iff.mp hfv).mpr rfl
    omega

omit [XHost] in
/-- The low byte of a unit is the field `[0, 8)` of its header word. -/
theorem rEntry_tag8 (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  show (us.getD j 0#32).toNat % 2 ^ 8 = (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  rw [Nat.mod_eq_of_lt (by omega : (us.getD j 0#32).toNat < 2 ^ 64)]

omit [XHost] in
/-- **The slot `j` of the area as three cells at the text's addresses**: `w` is the slot word, the slot's address
less 2097152, so the key, the stamp and the result sit at `w + 2097152`, `w + 2097160`, `w + 2097164`. -/
theorem slot_cells_at (a w : BitVec 64) (ws : List (BitVec 64)) (j : Nat)
    (hA : w + 2097152#64 = a + BitVec.ofNat 64 (16 * j)) (hj : 2 * j + 1 < ws.length) :
    (a ↦₆₄* ws) = (((w + 2097152#64) ↦₆₄ wKey ws j) ∗ (((w + 2097160#64) ↦₃₂ wGen ws j) ∗
      (((w + 2097164#64) ↦₃₂ wRes ws j) ∗ ConLecheX86.Prove.F11.SlotRest a ws (16 * j)))) := by
  have e8 : w + 2097160#64 = w + 2097152#64 + 8#64 := by
    rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
  have e12 : w + 2097164#64 = w + 2097152#64 + 12#64 := by
    rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
  have := ConLecheX86.Prove.F11.slot_split a ws (J := 16 * j) (by omega) (by omega)
  rw [show 16 * j / 16 = j by omega] at this
  rw [this, e8, e12, hA]

set_option maxHeartbeats 4000000 in
/-- **The region of the entry `abs_goh`**: the F_FVAR bit of the header clear (`abs_goh__keep`: the node itself, the
model's cut, the memory as it came); the tag 2 (to `abs_goh__fvar`), the key
`h | c << 32` and its slot in kind 2, the probe: the hit returns the slot's result (the memo invariant `AbsP`
says it is the walk's, with the store unchanged); otherwise to `abs_goh__miss`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (x : AbsArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V mk dd x R ra t).Region ((absGoHC V mk dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, hwA', hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  rw [absGoHC_pre]
  simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  obtain ⟨-, hhl, -⟩ := kid_facts2 hok hhd
  have hc32 : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by simp only [absLim] at hc; omega
  have hkey : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = keyOf t := by
    rw [key_or hh32 hc32, keyOf, hdi, hsi]
  have hrcx : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 2097152#64).toNat = x.wbase.toNat + 16 * slotIx t := by
    rw [slot_addr _ _ hnw, hkey]; rfl
  have hslot : 2 * slotIx t + 1 < x.ws.length := by
    have := slotOf_lt (keyOf t)
    rw [hlen]; unfold slotIx kslot absWalkKind; simp only [kSlots, aWords, kWords] at *; omega
  have hwA2 : WrOK x.wbase 16777216 := hwA
  have hlen2 : x.ws.length = 2097152 := hlen
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hh32t : hOf t < 2 ^ 32 := by rw [← hrdi]; exact hh32
  have hc16 : cOf t < 2 ^ 31 := by
    have h := hc; simp only [absLim] at h; unfold cOf; rw [← hsi]; omega
  have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
  obtain ⟨v, hv⟩ := view_of_isSome hhd
  have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us s.regs.rdi.toBitVec.toNat) 0 8 = tagOf (.e v) := rEntry_hdr_tag hok hv
  have hx32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := by
    simp only [BitVec.toNat_setWidth]; rw [← hrdi]; omega
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
    exact this
  as_aux_lemma =>
    xrun hk
    ·
      have h1 : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := by assumption
      have hb : ∃ i ty, x.st.viewE? (hOf t) = some (.fvar i ty) := by
        have e := congrArg BitVec.toNat h1
        rw [rEntry_tag8, htag] at e
        obtain ⟨i, ty, rfl⟩ := (rEntry_tag2 v).mp e
        exact ⟨i, ty, by rw [← hrdi]; exact hv⟩
      xcut .fvar
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hb⟩
      · rw [absGoHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]; exact hm
    ·
      have hnb : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 2#8) = false →
          ∀ i ty, x.st.viewE? (hOf t) ≠ some (.fvar i ty) := by
        intro h1 i ty hi
        rw [← hrdi, hv] at hi
        cases hi
        have e : (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)).toNat = 2 := by
          rw [rEntry_tag8, htag]; rfl
        have e' : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 2#8 := BitVec.eq_of_toNat_eq e
        rw [e'] at h1; exact absurd h1 (by decide)
      have hnb' := hnb (by assumption)
      have hrcS : (slotAddr x t + 2097152#64).toNat = x.wbase.toNat + 16 * slotIx t := by
        have := slotOf_lt (keyOf t)
        rw [slotAddr, BitVec.sub_add_cancel]
        unfold slotIx kslot absWalkKind at *
        simp only [kSlots, aWords, kWords] at *
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hrcA : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64) + 2097152#64) = slotAddr x t + 2097152#64 := BitVec.eq_of_toNat_eq (by rw [hrcx, hrcS])
      have hrc0 : (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>> 44 &&&
          18446744073709551600#64)) = slotAddr x t := by
        rw [← BitVec.add_sub_cancel (x.wbase + ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 |||
          s.regs.rdi.toBitVec)) >>> 44 &&& 18446744073709551600#64)) 2097152#64, hrcA, BitVec.add_sub_cancel]
      rw [hrcA] at hrcx
      clear hrcS hrcA
      rw [hrc0]
      clear hrc0
      obtain ⟨ho0, ho8, ho12⟩ := slot_offs hrcx hnw (by rw [← hlen]; exact hslot)
      generalize (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) = ky at hkey ⊢
      generalize hw : slotAddr x t = w at hrcx ho0 ho8 ho12 ⊢
      generalize hj : slotIx t = j at hrcx ho0 ho8 ho12 hslot
      have hA : w + 2097152#64 = x.wbase + BitVec.ofNat 64 (16 * j) := by
        have := (w + 2097152#64).isLt
        apply BitVec.eq_of_toNat_eq
        rw [hrcx, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      clear hrcx
      have e8 : w + 2097160#64 = w + 2097152#64 + 8#64 := by rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
      have e12 : w + 2097164#64 = w + 2097152#64 + 12#64 := by rw [BitVec.add_assoc]; exact congrArg (w + ·) (by decide)
      have ho8' : (w + 2097160#64 - x.wbase).toNat = 16 * j + 8 := by rw [e8]; exact ho8
      have ho12' : (w + 2097164#64 - x.wbase).toNat = 16 * j + 12 := by rw [e12]; exact ho12
      clear ho8 ho12
      have hrd0 : RdOK (w + 2097152#64) 8 := RdOK.within_wr hwA2 (by omega)
      have hrd8 : RdOK (w + 2097160#64) 4 := RdOK.within_wr hwA2 (by omega)
      have hrd4 : RdOK (w + 2097164#64) 4 := RdOK.within_wr hwA2 (by omega)
      have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
        have := (stack_top hstk (n := 0) (Nat.zero_le _)).1
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this
        exact this
      rw [slot_cells_at x.wbase w x.ws j hA hslot]
      xnormt
      xstep
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hkey, hw.symm,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [absGoHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]
          rw [slot_cells_at x.wbase w x.ws j hA hslot]; xsep hm
      ·
        xcut .miss
        · exact ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hkey, hw.symm,
            by show (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).setWidth 8 = _; rw [hrdi], hnb'⟩
        · rw [absGoHC_pre]; simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells]; rw [← h14, ← h15]
          rw [slot_cells_at x.wbase w x.ws j hA hslot]; xsep hm
      ·
        xend
        have hkw : x.ws.getD (2 * j) 0#64 = ky := (by assumption : wKey x.ws j = ky)
        have hgw : BitVec.setWidth 32 (x.ws.getD (2 * j + 1) 0#64) = x.gen := (by assumption : wGen x.ws j = x.gen)
        rw [hkey] at hkw
        have hlive := memo_hit hmemo (slotOf_lt (keyOf t)) (key := keyOf t)
          (by show x.ws.getD (2 * slotIx t) 0#64 = keyOf t; rw [hj]; exact hkw)
          (by show (x.ws.getD (2 * slotIx t + 1) 0#64).setWidth 32 = x.gen; rw [hj]; exact hgw)
        have hrun : awr x.d x.k (hOf t) (cOf t) x.st =
            some ((wRes x.ws (kslot absWalkKind (slotOf (keyOf t)))).toNat, x.st) :=
          hlive (hOf t) (cOf t) hh32t hc16 rfl
        have hres : (BitVec.setWidth 64 (wRes x.ws j)).toNat =
            (wRes x.ws (kslot absWalkKind (slotOf (keyOf t)))).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (wRes x.ws j).isLt; omega), ← hj]; rfl
        refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by omega) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (post_of_awr x.st x.img x.vi x.ws hok.wf
          (by rw [← show s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat from hrdi]; exact hhd)
            ⟨by rw [hres]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
              fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
        rw [← hsp]
        simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15]
        rw [slot_cells_at x.wbase w x.ws j hA hslot]
        exact hm
    ·
      rename_i hzz
      have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32 := by
        first
          | (guard_hyp hzz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 256#32 = 0#32
             exact hzz)
          | (guard_hyp hzz : BitVec.setWidth 32 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) &&& 256#32 = 0#32
             simpa only [BitVec.setWidth_eq] using hzz)
          | (guard_hyp hzz : BitVec.setWidth 32 (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) &&&
                256#32 = 0#32
             simpa only [BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq] using hzz)
          | exact hzz
      have hfc : fvCut x.st (hOf t) = true := by rw [← hrdi]; exact rEntry_fvcut hok hv hz
      have hrun : awrE x.d x.k (hOf t) (cOf t) x.st = some (hOf t, x.st) :=
        ConLecheX86.F2.Prove.Walk.AbsGo.awrE_cut hfc
      xend
      refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13', h14, h15⟩ hkept (by omega) ?_
      rw [← hsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (post_of x.st x.img x.vi x.ws
          ⟨by rw [hx32]; exact hrun, hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst,
            fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15]
      xsep hm
    all_goals first | exact hrs0 | (simp only [Reg64s.get64]; exact hrs0)

end ConLecheX86.F2.Prove.Walk.AbsGoH
