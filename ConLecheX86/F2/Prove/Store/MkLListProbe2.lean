import ConLecheX86.F2.Prove.Store.MkLListIn2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLListIn
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
open ConLecheX86.F2.Prove.Store.MkLList (Args Args.v pl withWs internLsC2_eq getD_set_ne32 getD_set_self32)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.Store.GenVar (n_le low_eqV low_neV rax32V varBounds_of_kids)

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## Facts the regions use -/

namespace Probe

/-! ## The image after the pad store, for the hit's post -/

/-- The units of the call with the pad unit at the old top stand for the call's store. -/
theorem imgOK_pad {x : Args} (hok : StoreImgOK2 x.st x.img) : StoreImgOK2 x.st (padImg x) := by
  have htop := hok.top
  have h2 := hok.wf2.top_two
  have hag : ∀ j, j < x.st.top → (x.img.us.set x.img.top 0#32).getD j 0 = x.img.us.getD j 0 :=
    fun j hj => getD_set_ne32 (by omega)
  refine ⟨hok.wf2, ⟨?_, ?_, ?_, ?_, fun h ent hent =>
    ArenaOK2.fvr_old (st := x.st) hok.wf hok.arena hag hent⟩, hok.top, hok.limit, hok.tapp, hok.tlam, hok.tpi,
    hok.behind.congr (fun _ => rfl) rfl (List.length_set ..) hag⟩
  · show (x.img.us.set x.img.top 0#32).length = x.st.cap
    rw [List.length_set]; exact hok.arena.len
  · show (x.img.us.set x.img.top 0#32).getD 0 0 = 0
    rw [hag 0 (by omega)]; exact hok.arena.unit0
  · show (x.img.us.set x.img.top 0#32).getD 1 0 = 0
    rw [hag 1 (by omega)]; exact hok.arena.unit1
  · intro h ent hent
    obtain ⟨hh, hf⟩ := hok.arena.node h ent hent
    have hs := hok.wf2.span h ent hent
    have hu := Node.units_pos ent.node
    refine ⟨?_, fieldsOK2_of_eq (fun m hm => hag m (by simp only [Handle] at *; omega)) hf⟩
    have e : hdrAt (x.img.us.set x.img.top 0#32) h = hdrAt x.img.us h := by
      unfold hdrAt; rw [hag h (by simp only [Handle] at *; omega)]
    rw [e]; exact hh

/-- The payload facts hold on the units with the pad unit (they read below the top only). -/
theorem pay_pad {x : Args} (hok : StoreImgOK2 x.st x.img) (hp : PayloadOK2 x.st x.img.us) :
    PayloadOK2 x.st (padImg x).us :=
  GenChunkMk.PayloadOK2.of_agree hok.wf2 hp (fun j hj => getD_set_ne32 (by have := hok.top; omega))

omit [XHost] in
/-- The pad store keeps the length, the units below the top, the top and the hot tables. -/
theorem grow_pad (x : Args) : Grow2 x.img (padImg x) :=
  ⟨List.length_set .., fun j hj => getD_set_ne32 (by omega), Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [XHost] in
/-- The pad unit is 0. -/
theorem pad_pad (x : Args) (hlt : x.img.top < x.img.us.length) :
    Pad02 x.img (padImg x) (placeU x.img.top x.v) :=
  fun _ => getD_set_self32 hlt

/-! ## The facts the compares leave -/

omit [XHost] in
/-- The tag byte compared equal with 21 (`cmpb $21, 0(%r15,%r11,4)`). -/
theorem tag21_eq {us : List (BitVec 32)} {i : Nat} (h : BitVec.setWidth 8 (us.getD i 0#32) = 21#8) :
    fld (hdrAt us i) 0 8 = 21 := by
  rw [← toNat_unit_lowU, h]; rfl

omit [XHost] in
theorem tag21_ne {us : List (BitVec 32)} {i : Nat} (h : (BitVec.setWidth 8 (us.getD i 0#32) == 21#8) = false) :
    fld (hdrAt us i) 0 8 ≠ 21 := by
  intro he
  have e : BitVec.setWidth 8 (us.getD i 0#32) = 21#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_unit_lowU, he]; rfl
  rw [e] at h
  simp at h

omit [XHost] in
/-- The handle in a slot word: its high half (`shrq $32, %r11`). -/
theorem hdl_r11 {r : BitVec 64} {x : Args} {i : Nat} (h : r = x.g.slot i) : (r >>> 32).toNat = x.g.hdl i := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]; rfl

/-- A slot whose low half is the hash of the call's node is not empty (the hash of a chunk has bit 31 set). -/
theorem slot_ne0 {x : Args} (hv : Virt x) {i : Nat} (hh : (x.g.slot i).toNat % 2 ^ 32 = hash32 x.v) :
    x.g.slot i ≠ 0#64 := by
  intro h0
  have hc : hash32 x.v / 2 ^ 31 = 1 := by rw [hash32_class]; exact hv.var
  rw [h0, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mod] at hh
  omega

/-- The probe goes on to step `d + 1` when slot `d` holds another node: an empty slot lies after it. -/
theorem next_lt {x : Args} (hg : GenOKx x.st x.g) {d : Nat}
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) : d + 1 < x.g.n := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := hg.exists_empty (x.g.home x.v)
  rcases Nat.lt_or_ge de d with h | h
  · exact (hprev de h).1 hz
  · have : de = d := by omega
    subst this; exact hs hz

/-- The earlier slots of step `d + 1`. -/
theorem prev_succ {x : Args} {d : Nat}
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) (hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v) :
    ∀ e, e < d + 1 → x.g.slot (slotAt x e) ≠ 0#64 ∧ (stP x).node? (x.g.hdl (slotAt x e)) ≠ some x.v := by
  intro e he
  rcases Nat.lt_or_ge e d with h | h
  · exact hprev e h
  · have : e = d := by omega
    subst this; exact ⟨hs, hnot⟩

/-- The words of the call's node number `2 + ⌈k/2⌉`; its key words `1 + ⌈k/2⌉`. -/
theorem words_ll (x : Args) : x.v.words = 2 + (x.hs.length + 1) / 2 := by
  have h1 := ConLecheX86.Prove.Store.GenVar.var_span (v := x.v) rfl
  have h2 := key_len x
  have h3 : genOff x.v = 0 := rfl
  omega

omit [XHost] in
theorem and1_toNat (r : BitVec 64) : (r &&& 1#64).toNat = r.toNat % 2 := by
  rw [BitVec.toNat_and]
  show r.toNat &&& 1 = r.toNat % 2
  exact Nat.and_one_is_mod _

omit [XHost] in
/-- `testq $1, %rsi` nonzero: `k` is odd. -/
theorem odd_of_and1 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : (r &&& 1#64 == 0#64) = false) :
    n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exfalso
    have e : r &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [and1_toNat, hr, h0]; rfl)
    rw [e] at h
    simp at h
  · exact h1

omit [XHost] in
/-- `testq $1, %rsi` zero: `k` is even. -/
theorem even_of_and1 {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (h : r &&& 1#64 = 0#64) : n % 2 = 0 := by
  have e := congrArg BitVec.toNat h
  rw [and1_toNat, hr] at e
  exact e

omit [XHost] in
/-- The hit's answer: the high half of slot `d`'s word (`movl 4(%r8,%rax), %eax`), the slot's handle. -/
theorem hit_rax {x : Args} {d : Nat} {r : BitVec 64} (hr : r.toNat = 8 * slotAt x d) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD ((r.toNat + 4) / 8) 0#64 >>>
      (8 * ((r.toNat + 4) % 8))))).toNat = x.g.hdl (slotAt x d) := by
  rw [hr, show (8 * slotAt x d + 4) / 8 = slotAt x d by omega, show 8 * ((8 * slotAt x d + 4) % 8) = 32 by omega]
  have := (x.g.slots.getD (slotAt x d) 0#64).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show _ = (x.g.slots.getD (slotAt x d) 0#64).toNat / 2 ^ 32
  omega

end Probe

open Probe

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- The slot test: an empty slot goes to the miss, an occupied one (its low half not the hash) to the next slot. -/
theorem r_chk {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hr11, hlow⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hv := virt hok hg hp hdec hn32 hroom
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrun hk
  ·
    have hz : s.regs.r11.toBitVec = 0#64 := by assumption
    xcut (.miss d)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, by rw [← hr11, hz]⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hnz : (s.regs.r11.toBitVec == 0#64) = false := by assumption
    have hs : x.g.slot (slotAt x d) ≠ 0#64 := by
      intro h0; rw [hr11, h0] at hnz; exact absurd hnz (by decide)
    have hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hwl hs (Or.inl hlow)
    xcut (.next d)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The next slot: the byte offset of slot `d + 1`, its word in `r11`, its low half compared with the hash. -/
theorem r_next {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hs, hnot⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  have hG0 : WrOK x.g.base (8 * x.g.n) := hG
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG0
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hwl1 : slotAt x (d + 1) < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  have hd1 : d + 1 < x.g.n := next_lt hg hprev hs
  have hw1 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat = 8 * slotAt x (d + 1) := by
    rw [wrap8 x.g hrax hwl hg.lg_le]
    show _ = 8 * x.g.walk (x.g.home x.v) (d + 1)
    rw [GenImg.walk_succ]
  have hi1 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8 = slotAt x (d + 1) := by
    omega
  have hprev1 := prev_succ hprev hs hnot
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) == BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by
      assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi1] at hl
    xcut (.chk (d + 1))
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hw1, hd1, hprev1⟩, ?_, hl⟩
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hleq : BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.r10.toBitVec := by
      assumption
    rw [hr10] at hleq
    have hl := low_eqV hleq
    rw [hi1] at hl
    xcut (.tag (d + 1))
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hw1, hd1, hprev1⟩, ?_, hl⟩
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The tag and word 1 of the slot's node: either differs, the next slot; both equal, the key compare at word 0 (or
the odd last word when `k < 2`). -/
theorem r_tag {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hr11, hlow⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  have hv := virt hok hg hp hdec hn32 hroom
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hs := slot_ne0 hv hlow
  obtain ⟨hb2, hb4, hb32⟩ := node_below hv hok.wf2 hg hwl hs
  have ht := hok.top
  have h0 : genOff x.v = 0 := rfl
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hpl : x.img.top ≤ pl x := by unfold pl; omega
  have hroom' : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length := by omega
  have hhd : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl (slotAt x d) := hdl_r11 hr11
  have hlen : (x.img.us.set x.img.top 0#32).length = x.img.us.length := List.length_set ..
  have hbt : (s.regs.r11.toBitVec >>> 32).toNat < (x.img.us.set x.img.top 0#32).length := by omega
  have hbt3 : (s.regs.r11.toBitVec >>> 32).toNat + 2 + 1 < (x.img.us.set x.img.top 0#32).length := by omega
  have hklen := key_len x
  have hu0 : (x.img.us.set x.img.top 0#32).getD (s.regs.r11.toBitVec >>> 32).toNat 0#32 =
      (candL x).getD (x.g.hdl (slotAt x d)) 0#32 := by
    rw [hhd]; exact mem_cand hn32 hroom' (by omega)
  have e2 : (s.regs.r11.toBitVec >>> 32).toNat + 2 = x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0) := by omega
  have hm0 : u64At (x.img.us.set x.img.top 0#32) ((s.regs.r11.toBitVec >>> 32).toNat + 2) =
      u64At (candL x) (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) := by
    rw [e2]; exact mem_cand64 hn32 hroom' (by omega)
  have hk0 : (genKeyWords x.v).getD 0 0#64 = s.regs.rsi.toBitVec := by
    rw [key_zero]; apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat]; omega
  have hc0 : u64At (candL x) (pl x + 2 * (genOff x.v + 1 + 0)) = s.regs.rsi.toBitVec := by
    rw [h0, cand_key hv (j := 0) (by omega), hk0]
  have hr9 : (s.regs.rsi.toBitVec >>> 1).toNat = np x := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi]
  have hr11' : s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 =
      t.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 := by
    rw [h15]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [hhd, BitVec.toNat_ofNat]
    omega
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have htne : (BitVec.setWidth 8 ((x.img.us.set x.img.top 0#32).getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        21#8) = false := by assumption
    rw [hu0] at htne
    have hne := tag21_ne htne
    have hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hwl hs
        (Or.inr (Or.inl (by rw [cand_tag21 hv]; exact hne)))
    xcut (.next d)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have hwne : (u64At (x.img.us.set x.img.top 0#32) ((s.regs.r11.toBitVec >>> 32).toNat + 2) ==
        s.regs.rsi.toBitVec) = false := by assumption
    rw [hm0, ← hc0] at hwne
    have hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hwl hs
        (Or.inr (Or.inr ⟨0, by omega, fun he => by rw [he] at hwne; simp at hwne⟩))
    xcut (.next d)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have htq : BitVec.setWidth 8 ((x.img.us.set x.img.top 0#32).getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
        21#8 := by assumption
    have hweq : u64At (x.img.us.set x.img.top 0#32) ((s.regs.r11.toBitVec >>> 32).toNat + 2) =
        s.regs.rsi.toBitVec := by assumption
    have hz1 : s.regs.rsi.toBitVec >>> 1 = 0#64 := by assumption
    rw [hu0] at htq
    have htag : fld (hdrAt (candL x) (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt (candL x) (pl x)) 0 8 := by
      rw [tag21_eq htq, cand_tag21 hv]
    rw [hm0, ← hc0] at hweq
    have hnp : np x = 0 := by rw [← hr9, hz1]; rfl
    xcut (.codd d)
    · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, hs, hlow, htag, hr11', hr9, ?_, ?_⟩
      · show (0#64 : BitVec 64).toNat = np x
        rw [hnp]; rfl
      · intro i hi
        have : i = 0 := by omega
        subst this
        exact hweq
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  ·
    have htq : BitVec.setWidth 8 ((x.img.us.set x.img.top 0#32).getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
        21#8 := by assumption
    have hweq : u64At (x.img.us.set x.img.top 0#32) ((s.regs.r11.toBitVec >>> 32).toNat + 2) =
        s.regs.rsi.toBitVec := by assumption
    have hnz1 : (s.regs.rsi.toBitVec >>> 1 == 0#64) = false := by assumption
    rw [hu0] at htq
    have htag : fld (hdrAt (candL x) (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt (candL x) (pl x)) 0 8 := by
      rw [tag21_eq htq, cand_tag21 hv]
    rw [hm0, ← hc0] at hweq
    have hnp : 0 < np x := by
      rcases Nat.eq_zero_or_pos (np x) with h | h
      · have e : s.regs.rsi.toBitVec >>> 1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr9, h]; rfl)
        rw [e] at hnz1; exact absurd hnz1 (by decide)
      · exact h
    have hnp32 : np x < 2 ^ 32 := by simp only [np]; omega
    xcut (.cmp d 0)
    · refine ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8,
        hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11', hr9, by first | trivial | rfl, ?_⟩, hnp⟩
      intro i hi
      have : i = 0 := by omega
      subst this
      exact hweq
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- Key word `1 + j` of the slot's node against the caller's handles `2 j`, `2 j + 1`: differs, the next slot;
equal, the next pair or the odd last word. -/
theorem r_cmp {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.cmp d j) := by
  xenter hk
  obtain ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hs, hlow, htag, hr11, hr9, hrcx, hkw⟩, hj⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  have hv := virt hok hg hp hdec hn32 hroom
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  obtain ⟨hb2, hb4, hb32⟩ := node_below hv hok.wf2 hg hwl hs
  have h0 : genOff x.v = 0 := rfl
  have hwds := words_ll x
  have hklen := key_len x
  have hnpd : np x = x.hs.length / 2 := rfl
  have hj2 : 2 * j + 1 < x.hs.length := by simp only [np] at hj; omega
  have hcb := cmp_bound0 hv hok.wf2 hwl hs hlow htag (j := 1 + j) (by omega) (Or.inr (hkw 0 (by omega)))
  have ht := hok.top
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hpl : x.img.top ≤ pl x := by unfold pl; omega
  have hroom' : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length := by omega
  have hlen : (x.img.us.set x.img.top 0#32).length = x.img.us.length := List.length_set ..
  have hr15 := s.regs.r15.toBitVec.isLt
  have hoB : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
      4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + j))) := by
    rw [hr11, ← h15]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx, h0]
    omega
  have hiB : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + j)) := by omega
  have hRdB : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 :=
    RdOK.within_wr hB (by rw [hoB]; omega)
  have hRdC : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 :=
    RdOK.within hrd' (by
      rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hrcx, BitVec.toNat_ofNat]
      omega)
  have hbd : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + j)) + 1 < x.img.top := by omega
  have hcj : u64At (candL x) (pl x + 2 * (genOff x.v + 1 + (1 + j))) = u64At x.hs (2 * j) := by
    rw [h0, cand_key hv (j := 1 + j) (by omega), key_pair x hj]
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  rw [w32RO_pair s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) (by rw [hrcx]; exact hj2),
    ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
  bv_hiddenK xstep 4
  all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
  ·
    have hne : (u64At (x.img.us.set x.img.top 0#32)
        ((s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) ==
        u64At x.hs (2 * s.regs.rcx.toBitVec.toNat)) = false := hbr.out
    clear hbr
    rw [hiB, mem_cand64 hn32 hroom' hbd, hrcx, ← hcj] at hne
    have hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hwl hs
        (Or.inr (Or.inr ⟨1 + j, by omega, fun he => by rw [he] at hne; simp at hne⟩))
    xcut (.next d)
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
        hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hdi, hr8] at hm
      simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) (by rw [hrcx]; exact hj2),
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
        (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
          t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
      xsep hm
    all_goals (first | omega | (simp only [pm, np]; omega))
  · xrunH hk
    ·
      have heq : u64At (x.img.us.set x.img.top 0#32)
          ((s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) =
          u64At x.hs (2 * s.regs.rcx.toBitVec.toNat) := hbr.out
      clear hbr
      have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r9.toBitVec = true := by assumption
      rw [hiB, mem_cand64 hn32 hroom' hbd, hrcx, ← hcj] at heq
      have hj1 : j + 1 < np x := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrcx, hr9, BitVec.toNat_ofNat] at hlt
        simp only [np] at hj ⊢
        omega
      xcut (.cmp d (j + 1))
      · refine ⟨⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8,
          hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, hr9, ?_, ?_⟩, hj1⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat = j + 1
          rw [BitVec.toNat_add, hrcx, BitVec.toNat_ofNat]
          simp only [np] at hj
          omega
        · intro i hi
          rcases Nat.lt_or_ge i (1 + j) with h | h
          · exact hkw i h
          · have : i = 1 + j := by omega
            subst this
            exact heq
      · rw [hsp, h14, h15, hdi, hr8] at hm
        simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
        rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) (by rw [hrcx]; exact hj2),
          ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
          (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
            t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
        xsep hm
      all_goals (first | omega | (simp only [pm, np]; omega))
    ·
      have heq : u64At (x.img.us.set x.img.top 0#32)
          ((s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) =
          u64At x.hs (2 * s.regs.rcx.toBitVec.toNat) := hbr.out
      clear hbr
      have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r9.toBitVec = false := by assumption
      rw [hiB, mem_cand64 hn32 hroom' hbd, hrcx, ← hcj] at heq
      have hj1 : j + 1 = np x := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hrcx, hr9, BitVec.toNat_ofNat] at hlt
        simp only [np] at hj ⊢
        omega
      xcut (.codd d)
      · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8,
          hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, hr9, ?_, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat = np x
          rw [BitVec.toNat_add, hrcx, BitVec.toNat_ofNat]
          simp only [np] at hj hj1 ⊢
          omega
        · intro i hi
          rcases Nat.lt_or_ge i (1 + j) with h | h
          · exact hkw i h
          · have : i = 1 + j := by omega
            subst this
            exact heq
      · rw [hsp, h14, h15, hdi, hr8] at hm
        simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
        rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) (by rw [hrcx]; exact hj2),
          ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
          (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
            t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
        xsep hm
      all_goals (first | omega | (simp only [pm, np]; omega))

set_option maxHeartbeats 4000000 in
/-- The odd last word and the hit: for an even `k` every key word is equal already; for an odd `k` the last key
word against the last handle (differs: the next slot). The hit returns the slot's handle, the store and T_GEN
unchanged, the pad unit written. -/
theorem r_codd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.codd d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8, hr10,
    hrax, hd, hprev⟩, hs, hlow, htag, hr11, hr9, hrcx, hkw⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hS, hB, hA, hL, hP⟩ := hacc'
  have hG0 : WrOK x.g.base (8 * x.g.n) := hG
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG0
  have hrd' : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd
  have hv := virt hok hg hp hdec hn32 hroom
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  obtain ⟨hb2, hb4, hb32⟩ := node_below hv hok.wf2 hg hwl hs
  have h0 : genOff x.v = 0 := rfl
  have hwds := words_ll x
  have hklen := key_len x
  have ht := hok.top
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hpl : x.img.top ≤ pl x := by unfold pl; omega
  have hroom' : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.us.length := by omega
  have htl : x.img.top < x.img.us.length := by omega
  have hlen : (x.img.us.set x.img.top 0#32).length = x.img.us.length := List.length_set ..
  have hr15 := s.regs.r15.toBitVec.isLt
  have hoff4 : (s.regs.rax.toBitVec + 4#64).toNat = 8 * slotAt x d + 4 := by
    rw [BitVec.toNat_add, hrax, BitVec.toNat_ofNat]; omega
  have hnp : np x = x.hs.length / 2 := rfl
  simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
  rw [← h14, ← h15, ← hr8, ← hsp, ← hdi]
  xrunH hk
  ·
    have hod : (s.regs.rsi.toBitVec &&& 1#64 == 0#64) = false := by assumption
    have hodd : x.hs.length % 2 = 1 := odd_of_and1 hsi hod
    have hb1 : 2 * s.regs.rcx.toBitVec.toNat < x.hs.length := by omega
    have hcb := cmp_bound0 hv hok.wf2 hwl hs hlow htag (j := 1 + np x) (by omega) (Or.inr (hkw 0 (by omega)))
    have hoB : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat =
        4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + np x))) := by
      rw [hr11, ← h15]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx, h0]
      omega
    have hiB : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4 =
        x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + np x)) := by omega
    have hRdB : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64) 8 :=
      RdOK.within_wr hB (by rw [hoB]; omega)
    have hRdC : RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64) 4 :=
      RdOK.within hrd' (by
        rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hrcx, BitVec.toNat_ofNat]
        omega)
    have hbd : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + (1 + np x)) + 1 < x.img.top := by omega
    have hcj : u64At (candL x) (pl x + 2 * (genOff x.v + 1 + (1 + np x))) =
        BitVec.setWidth 64 (x.hs.getD (2 * np x) 0#32) := by
      rw [h0, cand_key hv (j := 1 + np x) (by omega), key_odd x hodd]
    rw [w32RO_at s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb1,
      ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
    xrunH hk
    ·
      have hne : (u64At (x.img.us.set x.img.top 0#32)
          ((s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) ==
          BitVec.setWidth 64 (x.hs.getD (2 * s.regs.rcx.toBitVec.toNat) 0#32)) = false := by assumption
      rw [hiB, mem_cand64 hn32 hroom' hbd, hrcx, ← hcj] at hne
      have hnot : (stP x).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
        GenOKx.next_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hwl hs
          (Or.inr (Or.inr ⟨1 + np x, by omega, fun he => by rw [he] at hne; simp at hne⟩))
      xcut (.next d)
      · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd, hn32, hroom⟩, hr8,
          hr10, hrax, hd, hprev⟩, hs, hnot⟩
      · rw [hsp, h14, h15, hdi, hr8] at hm
        simp only [LkMem, StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
        rw [w32RO_at t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb1,
          ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec]
        xsep hm
      all_goals (first | omega | (simp only [pm, np]; omega))
    ·
      have heq : u64At (x.img.us.set x.img.top 0#32)
          ((s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 + 16#64 - s.regs.r15.toBitVec).toNat / 4) =
          BitVec.setWidth 64 (x.hs.getD (2 * s.regs.rcx.toBitVec.toNat) 0#32) := by assumption
      rw [hiB, mem_cand64 hn32 hroom' hbd, hrcx, ← hcj] at heq
      have hall : ∀ i, i < (genKeyWords x.v).length →
          u64At (candL x) (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
            u64At (candL x) (pl x + 2 * (genOff x.v + 1 + i)) := by
        intro i hi
        rcases Nat.lt_or_ge i (1 + np x) with h | h
        · exact hkw i h
        · have : i = 1 + np x := by omega
          subst this
          exact heq
      have hv0 : x.st.node? (x.g.hdl (slotAt x d)) = some x.v := by
        rw [← Store.padTop2_node? x.st x.v]
        exact GenOKx.hit_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hv.fit
          (varBounds_of_kids hv.ok.wf hv.kids) hwl hs hlow htag hall
      xend
      refine mk_ret x.st (padImg x) x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, imgOK_pad hok, hg, pay_pad hok hp, grow_pad x, rfl, rfl, pad_pad x htl⟩ ?_
      · rw [internLsC2_eq hok hn32 hroom, ConLecheX86.F2.Prove.Store.GenVar.intern2_hit hok.wf hv0, hit_rax hrax]
      · show m ⊨ _
        rw [hsp, h14, h15, hr8, hdi] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
        rw [w32RO_at t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb1,
          ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec]
        xsep hm
  ·
    have hev : s.regs.rsi.toBitVec &&& 1#64 = 0#64 := by assumption
    have heven : x.hs.length % 2 = 0 := even_of_and1 hsi hev
    have hall : ∀ i, i < (genKeyWords x.v).length →
        u64At (candL x) (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
          u64At (candL x) (pl x + 2 * (genOff x.v + 1 + i)) :=
      fun i hi => hkw i (by omega)
    have hv0 : x.st.node? (x.g.hdl (slotAt x d)) = some x.v := by
      rw [← Store.padTop2_node? x.st x.v]
      exact GenOKx.hit_var hv.gen hv.ok.wf2 hv.ok.arena hv.pay hv.cand hv.var hv.fit
        (varBounds_of_kids hv.ok.wf hv.kids) hwl hs hlow htag hall
    xend
    refine mk_ret x.st (padImg x) x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, imgOK_pad hok, hg, pay_pad hok hp, grow_pad x, rfl, rfl, pad_pad x htl⟩ ?_
    · rw [internLsC2_eq hok hn32 hroom, ConLecheX86.F2.Prove.Store.GenVar.intern2_hit hok.wf hv0, hit_rax hrax]
    · show m ⊨ _
      rw [hsp, h14, h15, hr8, hdi] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, padImg]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkLListIn
