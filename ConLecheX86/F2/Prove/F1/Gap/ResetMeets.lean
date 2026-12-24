import ConLecheX86.F2.Prove.F1.Gap.ResetG
import ConLecheX86.F2.Prove.F10.ResetIds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.F1.Masks (MasksOK covers_lzero)
open ConLecheX86.Prove.F1.Apply (IdImg MapImg Rooms IdCells IdAcc any_absorb Kept.trans' StackAt.call16)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom grantPad sat_open3 wpS_open3 mapOK_one mapOK_empty)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply (ImgOK)
open ConLecheX86.F2.Prove.F10.ResetIds (mkNAnonVC mkLZeroVC intern_lt)

namespace ConLecheX86.F2.Prove.F1.Gap.Reset

/-! ## The code -/

/-- `fr_reset_ids:` (5 instructions). -/
def b0 : Program := ⸨prog|
fr_reset_ids:
  cmpl    $0, 3696(%r14)
  jne     cl_exhausted
  movq    1048(%r14), %rcx
  movq    1024(%r14), %rdx
  jmp     fr_reset_ids__nm_t⸩

/-- `fr_reset_ids__nm:` (2 instructions). -/
def b1 : Program := ⸨prog|
fr_reset_ids__nm:
  subq    $1, %rcx
  movl    $0, (%rdx,%rcx,4)⸩

/-- `fr_reset_ids__nm_t:` (5 instructions). -/
def b2 : Program := ⸨prog|
fr_reset_ids__nm_t:
  testq   %rcx, %rcx
  jne     fr_reset_ids__nm
  movq    1056(%r14), %rcx
  movq    1032(%r14), %rdx
  jmp     fr_reset_ids__lv_t⸩

/-- `fr_reset_ids__lv:` (2 instructions). -/
def b3 : Program := ⸨prog|
fr_reset_ids__lv:
  subq    $1, %rcx
  movl    $0, (%rdx,%rcx,4)⸩

/-- `fr_reset_ids__lv_t:` (5 instructions). -/
def b4 : Program := ⸨prog|
fr_reset_ids__lv_t:
  testq   %rcx, %rcx
  jne     fr_reset_ids__lv
  movq    1064(%r14), %rcx
  movq    1040(%r14), %rdx
  jmp     fr_reset_ids__ex_t⸩

/-- `fr_reset_ids__ex:` (2 instructions). -/
def b5 : Program := ⸨prog|
fr_reset_ids__ex:
  subq    $1, %rcx
  movl    $0, (%rdx,%rcx,4)⸩

/-- `fr_reset_ids__ex_t:` (15 instructions). -/
def b6 : Program := ⸨prog|
fr_reset_ids__ex_t:
  testq   %rcx, %rcx
  jne     fr_reset_ids__ex
  movl    $0, 3696(%r14)
  movq    $1, 1048(%r14)
  movq    $1, 1056(%r14)
  movq    $0, 1064(%r14)
  subq    $8, %rsp
  callq   st_mk_nanon
  movq    1024(%r14), %rdx
  movl    %eax, (%rdx)
  callq   st_mk_lzero
  movq    1032(%r14), %rdx
  movl    %eax, (%rdx)
  addq    $8, %rsp
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## An array cleared from a place on -/

/-- `c` with every word from `i` on 0. -/
def clearFrom (c : List (BitVec 32)) (i : Nat) : List (BitVec 32) := c.take i ++ List.replicate (c.length - i) 0#32

variable {c : List (BitVec 32)} {i n : Nat}

theorem clearFrom_length : (clearFrom c i).length = c.length := by
  unfold clearFrom; rw [List.length_append, List.length_take, List.length_replicate]; lia

theorem clearFrom_getD (k : Nat) : (clearFrom c i).getD k 0#32 = if k < i then c.getD k 0#32 else 0#32 := by
  have h0 : ∀ m j, (List.replicate m 0#32).getD j 0#32 = 0#32 := fun m j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold clearFrom
  rcases Nat.lt_or_ge k (c.take i).length with h | h
  · have h' := h
    rw [List.length_take] at h'
    rw [ite_eq_left (by lia), List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_take_of_lt (by lia), ← List.getD_eq_getElem?_getD]
  · have h' := h
    rw [List.length_take] at h'
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD, h0]
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)]; rfl
    · rfl

theorem clearFrom_zero (k : Nat) : (clearFrom c 0).getD k 0#32 = 0#32 := by rw [clearFrom_getD]; rfl

/-- Two arrays of one length with the same words. -/
theorem ext_getD {a b : List (BitVec 32)} (hl : a.length = b.length) (h : ∀ k, a.getD k 0#32 = b.getD k 0#32) : a = b := by
  refine List.ext_getElem hl fun k h1 h2 => ?_
  have := h k
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

theorem clearFrom_self (h : ∀ k, n ≤ k → c.getD k 0#32 = 0#32) : clearFrom c n = c := by
  refine ext_getD clearFrom_length fun k => ?_
  rw [clearFrom_getD]
  split
  · rfl
  · exact (h k (by lia)).symm

theorem clearFrom_set (hi : i < c.length) : (clearFrom c (i + 1)).set i 0#32 = clearFrom c i := by
  refine ext_getD (by rw [List.length_set, clearFrom_length, clearFrom_length]) fun k => ?_
  rw [clearFrom_getD]
  by_cases hk : k = i
  · subst hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [clearFrom_length]; exact hi), ite_eq_right (Nat.lt_irrefl _)]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => hk e.symm), ← List.getD_eq_getElem?_getD, clearFrom_getD]
    by_cases h : k < i
    · rw [ite_eq_left h, ite_eq_left (by lia)]
    · rw [ite_eq_right h, ite_eq_right (by lia)]

/-- The word that a loop writes with `i + 1` words to go. -/
theorem idx4 {r : BitVec 64} (h : r.toNat = i + 1) (hi : i + 1 ≤ 2 ^ 32) : ((r - 1#64) * 4#64).toNat / 4 = i := by
  simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

/-- The maps with the three arrays cleared from `a`, `b` and `c` on. -/
def idsAt (x : IdImg) (a b c : Nat) : IdImg :=
  { x with nm := ⟨x.nm.base, clearFrom x.nm.cells a⟩, lv := ⟨x.lv.base, clearFrom x.lv.cells b⟩, ex := ⟨x.ex.base, clearFrom x.ex.cells c⟩ }

theorem idsAt_self {x : IdImg} (h : ResetOK x false) : idsAt x x.nn x.nl x.ne = x := by
  obtain ⟨h1, h2, h3⟩ := h.zero rfl
  unfold idsAt
  rw [clearFrom_self h1, clearFrom_self h2, clearFrom_self h3]

theorem gapWord_false : gapWord false = 0#32 := rfl

theorem gapWord_zero {b : Bool} (h : gapWord b = 0#32) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd h (by decide)

/-- An interned node's handle is not 0. -/
theorem intern_ne {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hk : st.KidsOK v) (hi : st.intern2 v = some (h, st')) : h ≠ 0 := by
  obtain ⟨hwf', -, hN, -⟩ := ConLecheX86.Link.intern2_spec hwf hk hi
  unfold Store.node? at hN
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.1 hN
  exact Nat.pos_iff_ne_zero.mp (hwf'.span h ent he).1

/-- The maps that the call leaves: all words 0 but word 0 of the names and of the levels. -/
def idsStart (x : IdImg) (a b : BitVec 64) : IdImg :=
  { x with nm := ⟨x.nm.base, (clearFrom x.nm.cells 0).set 0 (BitVec.setWidth 32 a)⟩, lv := ⟨x.lv.base, (clearFrom x.lv.cells 0).set 0 (BitVec.setWidth 32 b)⟩,
           ex := ⟨x.ex.base, clearFrom x.ex.cells 0⟩, nn := 1, nl := 1, ne := 0 }

variable [XHost] {V : Tables2}

/-- **The start of a stream's parse**: the two makers' handles, and the law under the start of the renumbering. -/
theorem start_ok {st st1 st2 : Store} {ids : IdImg} {img2 : StoreImg2} {a b : BitVec 64} (hr : IdsRoom ids) (hT : ids.tab.OK) (hwf : st.WF) (hwf1 : st1.WF)
    (h1 : st.mkNAnon2 = some (a.toNat, st1)) (h2 : st1.mkLZero2 = some (b.toNat, st2)) (hok2 : StoreImgOK2 st2 img2) :
    startMF2 st = .ok ⟨st2, #[a.toNat], #[b.toNat], #[], #[]⟩ ∧ GapOK ⟨st2, #[a.toNat], #[b.toNat], #[], #[]⟩ .start img2 (idsStart ids a b) false := by
  obtain ⟨-, hX1, hN1⟩ := ConLecheX86.Link.mkNAnon2_spec hwf h1
  obtain ⟨-, hX2, hN2⟩ := ConLecheX86.Link.mkLZero2_spec hwf1 h2
  have hl1 := intern_lt (v := .n .anonymous) hwf trivial (by decide) h1
  have hl2 := intern_lt (v := .l .zero) hwf1 trivial (by decide) h2
  have hn1 := intern_ne (v := .n .anonymous) hwf trivial h1
  have hn2 := intern_ne (v := .l .zero) hwf1 trivial h2
  refine ⟨by rw [startMF2]; simp [liftO, h1, h2, bind, Except.bind]; rfl, ?_⟩
  have hR : Rooms (idsStart ids a b) := ⟨by simp only [idsStart, List.length_set, clearFrom_length]; exact hr.nm, by simp only [idsStart, List.length_set, clearFrom_length]; exact hr.lv,
    by simp only [idsStart, clearFrom_length]; exact hr.ex, hr.maps.le, hr.maps.two⟩
  have himg : ImgOK ⟨st2, #[a.toNat], #[b.toNat], #[], #[]⟩ img2 (idsStart ids a b) := by
    refine ⟨hok2, mapOK_one (m := ⟨ids.nm.base, clearFrom ids.nm.cells 0⟩) (Nat.le_trans (Nat.le_add_right _ ids.xl) (Nat.le_of_eq (clearFrom_length.trans hr.nm).symm)) clearFrom_zero hr.pos rfl hl1,
      mapOK_one (m := ⟨ids.lv.base, clearFrom ids.lv.cells 0⟩) (Nat.le_of_eq (clearFrom_length.trans hr.lv).symm) clearFrom_zero hr.pos rfl hl2,
      mapOK_empty (m := ⟨ids.ex.base, clearFrom ids.ex.cells 0⟩) (Nat.le_trans (Nat.le_add_right _ ids.xl) (Nat.le_of_eq (clearFrom_length.trans hr.ex).symm)) clearFrom_zero, hR, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_toArray, List.mem_singleton] at hg
      subst hg
      show (st2.decodeN _).isSome = true
      rw [ConLecheX86.Link.decodeN_ext hX2 hN1]; rfl
    · intro g hg
      simp only [List.mem_toArray, List.mem_singleton] at hg
      subst hg
      show (st2.decodeL _).isSome = true
      rw [hN2]; rfl
    · intro g hg
      simp at hg
    ·
      refine (MasksOK.of_zero hT st2 clearFrom_zero clearFrom_zero hr.xl hr.exm hr.lvm).level_none _ fun m => ?_
      rw [show (BitVec.setWidth 32 b).toNat = b.toNat by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hl2]
      exact covers_lzero hwf1 h2 _ m
  exact GapOK.of_dense himg ⟨fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; exact hn1, fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; exact hn2,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-! ## The cuts -/

theorem frResetG_pre (x : ResetArgsG V) (t : MachineData) :
    (frResetG V).pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗ GCells t.regs.r14.toBitVec x.ids x.b)) := rfl

/-- The entry, and one cut per loop head: `i` words to go. -/
inductive Cut | entry | nm (i : Nat) | lv (i : Nat) | ex (i : Nat)

/-- What every cut says of the registers. -/
def Frm (dg : Nat) (x : ResetArgsG V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (frResetG V).acc x s ∧
    StackAt (dg + 16) s.regs.rsp.toBitVec

/-- What a loop's head says: `i` of the `n` words at `b` to go; the mark was 0 at the entry. -/
def At (x : ResetArgsG V) (b : BitVec 64) (n i : Nat) (s : MachineData) : Prop := s.regs.rdx.toBitVec = b ∧ s.regs.rcx.toBitVec.toNat = i ∧ i ≤ n ∧ x.b = false

/-- The memory at a loop's head. -/
def Mem (dg : Nat) (x : ResetArgsG V) (R : SepProp) (ra : Int64) (ids : IdImg) (s : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ (V.cells s.regs.r14.toBitVec x.vi ∗ GCells s.regs.r14.toBitVec ids false)) ∗ R))

def cuts (dg : Nat) (x : ResetArgsG V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "fr_reset_ids" | .nm _ => "fr_reset_ids__nm_t" | .lv _ => "fr_reset_ids__lv_t" | .ex _ => "fr_reset_ids__ex_t"
  pre
    | .entry => fun s => Frm dg x t s
    | .nm i => fun s => Frm dg x t s ∧ At x x.ids.nm.base x.ids.nn i s
    | .lv i => fun s => Frm dg x t s ∧ At x x.ids.lv.base x.ids.nl i s
    | .ex i => fun s => Frm dg x t s ∧ At x x.ids.ex.base x.ids.ne i s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗ ((frResetG V).pre x t.noMem ∗ R))
    | .nm i => Mem dg x R ra (idsAt x.ids i x.ids.nl x.ids.ne)
    | .lv i => Mem dg x R ra (idsAt x.ids 0 i x.ids.ne)
    | .ex i => Mem dg x R ra (idsAt x.ids 0 0 i)
  meas
    | .entry => fun _ => 3 * 2 ^ 33
    | .nm i => fun _ => 2 * 2 ^ 33 + i
    | .lv i => fun _ => 2 ^ 33 + i
    | .ex i => fun _ => i

/-- An end at a maker's give-up: the contract's end, the caller's frame unchanged. -/
theorem exh_out {dg : Nat} {x : ResetArgsG V} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat} {a : Int64} {s : MachineData}
    (ha : a = Kraken.Labels.label! "cl_exhausted") (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hm : s.dmem ⊨ anyHeap ∗ R) : Runs a s ((cuts dg x R ra t).Tgt ((frResetG V).Outcome (dg + 16) x R ra t) n) :=
  Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha), h14, h15, hdf, hkept⟩, hm⟩))

/-! ## The entry -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : ResetArgsG V) (R : SepProp) (ra : Int64) (t : MachineData) (hr : ResetOK x.ids x.b) :
    (cuts dg x R ra t).Region ((frResetG V).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩ := hpre
  have hS := hsa.state
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcap := hr.room.le
  have hnn := hr.nn
  rw [frResetG_pre]
  simp only [GCells, IdCells]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    rw [← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm⟩
  ·
    have hb : x.b = false := gapWord_zero (by assumption)
    have hs := idsAt_self (hb ▸ hr)
    xcut (.nm x.ids.nn)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, rfl, ?_, Nat.le_refl _, hb⟩
      show (BitVec.ofNat 64 x.ids.nn).toNat = x.ids.nn
      rw [BitVec.toNat_ofNat]; lia
    · rw [hb] at hm
      rw [hs]
      simp only [Mem, GCells, IdCells]
      xsep hm
    · show 2 * 2 ^ 33 + x.ids.nn < 3 * 2 ^ 33
      lia

/-- One step of the names' loop, or on to the next. -/
theorem r_nm {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : ResetArgsG V) (R : SepProp) (ra : Int64) (t : MachineData) (hr : ResetOK x.ids x.b) (i : Nat) :
    (cuts dg x R ra t).Region ((frResetG V).Outcome (dg + 16) x R ra t) (.nm i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, hcx, hin, hb⟩ := hpre
  have hS := hsa.state
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcap := hr.room.le
  have hn := hr.nn
  have hlen : (clearFrom x.ids.nm.cells i).length = x.ids.cap + x.ids.xl := clearFrom_length.trans hr.room.nm
  simp only [Mem, GCells, IdCells, idsAt]
  rcases i with _ | i
  · have h0 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hcx
    have hn' := hr.nl
    xrun hk
    xcut (.lv x.ids.nl)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, rfl, ?_, Nat.le_refl _, hb⟩
      show (BitVec.ofNat 64 x.ids.nl).toNat = x.ids.nl
      rw [BitVec.toNat_ofNat]; lia
    · simp only [Mem, GCells, IdCells, idsAt]
      xsep hm
    · show 2 ^ 33 + x.ids.nl < 2 * 2 ^ 33 + 0
      lia
  · have hix := idx4 hcx (by lia)
    have hW : WrOK s.regs.rdx.toBitVec (4 * x.ids.cap) := by rw [hdx]; exact hia.1
    rw [← hdx]
    xrun hk
    ·
      have h0 : s.regs.rcx.toBitVec = 0#64 := by assumption
      rw [h0] at hcx; exact absurd hcx (by simp)
    · rw [hix, clearFrom_set (by have := hr.room.nm; lia)]
      xcut (.nm i)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, ?_, by lia, hb⟩
        show (s.regs.rcx.toBitVec - 1#64).toNat = i
        rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; lia
      · simp only [Mem, GCells, IdCells, idsAt]
        rw [← hdx]
        xsep hm
      · show 2 * 2 ^ 33 + i < 2 * 2 ^ 33 + (i + 1)
        lia

/-- One step of the levels' loop, or on to the next. -/
theorem r_lv {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : ResetArgsG V) (R : SepProp) (ra : Int64) (t : MachineData) (hr : ResetOK x.ids x.b) (i : Nat) :
    (cuts dg x R ra t).Region ((frResetG V).Outcome (dg + 16) x R ra t) (.lv i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, hcx, hin, hb⟩ := hpre
  have hS := hsa.state
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcap := hr.room.le
  have hn := hr.nl
  have hlen : (clearFrom x.ids.lv.cells i).length = x.ids.cap := clearFrom_length.trans hr.room.lv
  simp only [Mem, GCells, IdCells, idsAt]
  rcases i with _ | i
  · have h0 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hcx
    have hn' := hr.ne
    xrun hk
    xcut (.ex x.ids.ne)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, rfl, ?_, Nat.le_refl _, hb⟩
      show (BitVec.ofNat 64 x.ids.ne).toNat = x.ids.ne
      rw [BitVec.toNat_ofNat]; lia
    · simp only [Mem, GCells, IdCells, idsAt]
      xsep hm
    · show x.ids.ne < 2 ^ 33 + 0
      lia
  · have hix := idx4 hcx (by lia)
    have hW : WrOK s.regs.rdx.toBitVec (4 * x.ids.cap) := by rw [hdx]; exact hia.2.1
    rw [← hdx]
    xrun hk
    ·
      have h0 : s.regs.rcx.toBitVec = 0#64 := by assumption
      rw [h0] at hcx; exact absurd hcx (by simp)
    · rw [hix, clearFrom_set (by have := hr.room.lv; lia)]
      xcut (.lv i)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, ?_, by lia, hb⟩
        show (s.regs.rcx.toBitVec - 1#64).toNat = i
        rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; lia
      · simp only [Mem, GCells, IdCells, idsAt]
        rw [← hdx]
        xsep hm
      · show 2 ^ 33 + i < 2 ^ 33 + (i + 1)
        lia

/-- One step of the expressions' loop; at its end the mark, the counters and the two makers. -/
theorem r_ex {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon")) (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero"))
    (x : ResetArgsG V) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img) (hv : V.ok x.st x.img x.vi) (hr : ResetOK x.ids x.b) (i : Nat) :
    (cuts dg x R ra t).Region ((frResetG V).Outcome (dg + 16) x R ra t) (.ex i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, hcx, hin, hb⟩ := hpre
  have hS := hsa.state
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hcap := hr.room.le
  have hn := hr.ne
  have hlen : (clearFrom x.ids.ex.cells i).length = x.ids.cap + x.ids.xl := clearFrom_length.trans hr.room.ex
  simp only [Mem, GCells, IdCells, idsAt]
  rcases i with _ | i
  · have h0 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hcx
    have hNm := hia.1
    have hLv := hia.2.1
    have hlnm : (clearFrom x.ids.nm.cells 0).length = x.ids.cap + x.ids.xl := clearFrom_length.trans hr.room.nm
    have hllv : (clearFrom x.ids.lv.cells 0).length = x.ids.cap := clearFrom_length.trans hr.room.lv
    have hcap1 : 1 ≤ x.ids.cap := hr.room.pos
    have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by lia)
    rw [grantPad _ _ hdg]
    xrun hk
    xcallHe hna with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact ⟨hsa, hva, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact StackAt.call16 hstk (by lia)
    case hargs => exact ⟨hok, hv, trivial⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hends
      repeat (first
        | exact exh_out ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'
        | replace hm' := any_absorb hm')
    case hret =>
      intro s' _
      simp only [mkVC2]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hi1, hok1, hv1, hva1, hgr1, -⟩ := hφ
      have hsa1 := StoreAcc2.of_grow hsa hgr1
      xrun hk
      xcallHe hlz with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e1]
        xent
      case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hacc => exact ⟨hsa1, hva1, trivial⟩
      case hstk =>
        show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact StackAt.call16 hstk (by lia)
      case hargs => exact ⟨hok1, hv1, trivial⟩
      case hend =>
        intro ra' a' s'' hends hm'
        obtain ⟨ha, -, h14', h15', hdf', hk'⟩ := hends
        repeat (first
          | exact exh_out ha (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk') hm'
          | replace hm' := any_absorb hm')
      case hret =>
        intro s'' _
        simp only [mkVC2]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hi2, hok2, hv2, hva2, hgr2, -⟩ := hφ
        xrun hk
        refine exit_end (fun m' hm' => ?_)
        have hwf1 := hok1.wf
        have hi1' : x.st.mkNAnon2 = some (s'.regs.rax.toBitVec.toNat, st1) := hi1
        have hi2' : st1.mkLZero2 = some (s''.regs.rax.toBitVec.toNat, st2) := hi2
        obtain ⟨hg, hl⟩ := start_ok (ids := x.ids) hr.room hr.tab hok.wf hwf1 hi1' hi2' hok2
        have hsa2 := StoreAcc2.of_grow hsa1 hgr2
        refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, hkept, trivial⟩
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8; rw [hsp]; rfl
        · apply sysv_ret_mem (by lia)
          simp only [frResetG, MachineData.noMem]
          have hva2' : V.acc t.regs.r14.toBitVec vi2 := by rw [← h14]; exact hva2
          rw [h14, h15] at hsa2
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (Entails.sepExists_right _ (Entails.sepExists_right img2 (Entails.sepExists_right vi2
              (Entails.sepExists_right (idsStart x.ids s'.regs.rax.toBitVec s''.regs.rax.toBitVec) (SepProp.pure_intro
                ⟨hg, hl, hv2, Grow2.trans hgr1 hgr2, hsa2, hva2', hia, ⟨rfl, rfl, rfl, rfl, .refl _, rfl⟩, hb⟩)))))))) ?_
          rw [← hsp, grantPad _ _ hdg]
          simp only [GCells, IdCells, idsStart, gapWord_false]
          rw [← h14, ← h15]
          refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
          xsep hm'
  · have hix := idx4 hcx (by lia)
    have hW : WrOK s.regs.rdx.toBitVec (4 * x.ids.cap) := by rw [hdx]; exact hia.2.2.1
    rw [← hdx]
    xrun hk
    ·
      have h0 : s.regs.rcx.toBitVec = 0#64 := by assumption
      rw [h0] at hcx; exact absurd hcx (by simp)
    · rw [hix, clearFrom_set (by have := hr.room.ex; lia)]
      xcut (.ex i)
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, ⟨hsa, hva, hia⟩, hstk⟩, hdx, ?_, by lia, hb⟩
        show (s.regs.rcx.toBitVec - 1#64).toNat = i
        rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; lia
      · simp only [Mem, GCells, IdCells, idsAt]
        rw [← hdx]
        xsep hm
      · show i < i + 1
        lia

/-! ## The theorem -/

/-- **`fr_reset_ids` meets its contract** at every placement `k`, given the two makers' contracts with any reservation `dg`. -/
theorem frReset_meets_codeG {k : Nat} (hk : XInfixAt code k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon")) (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero")) :
    (frResetG V).Meets (dg + 16) (Kraken.Labels.label! "fr_reset_ids") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hv, hr⟩ := hargs
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg x R ra t hr | .nm i => r_nm hk dg x R ra t hr i | .lv i => r_lv hk dg x R ra t hr i | .ex i => r_ex hk dg hdg hna hlz x R ra t hok hv hr i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.Gap.Reset
