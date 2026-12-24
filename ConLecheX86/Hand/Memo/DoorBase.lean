import ConLecheX86.Hand.Memo.DoorCode
import ConLecheX86.Hand.Memo.RangeBound
import ConLecheX86.F2.Prove.Walk.DoorCall
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.WalkReads
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.DoorMeets
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumK NumOK NumAcc NumCells NumCellsW numW wnWords oWn oldW rangeShC ShutAt Shut0)
open ConLecheX86.F2.Prove.Kept.RangeMF3 (range_lbr range_load range_known lbr_above)
open ConLecheX86.F2.Prove.Walk.Lr (kn_rd_arg kn_acc_arg)

/-! ## The two views -/

/-- How the images of the whole view `V1` go into those of the view `V` without the kept tables: `T` the tables' cells but the counter's. -/
structure DoorView [XHost] (V1 V : Tables2) where
  f : V1.Img → V.Img
  num : V1.Img → NumK
  T : BitVec 64 → V1.Img → SepProp
  g : V1.Img → V.Img → NumK → V1.Img
  ok1 : ∀ {st img vi}, V1.ok st img vi → V.ok st img (f vi)
  acc1 : ∀ {S vi}, V1.acc S vi → V.acc S (f vi)
  cells1 : ∀ S vi, V1.cells S vi = V.cells S (f vi) ∗ (T S vi ∗ NumCells S (num vi).1)
  ok2 : ∀ {st st' img img' vi vi'} (c), V1.ok st img vi → st.WF → Ext st st' → V.ok st' img' vi' → V1.ok st' img' (g vi vi' c)
  acc2 : ∀ {S vi vi'} (c), V1.acc S vi → V.acc S vi' → V1.acc S (g vi vi' c)
  cells2 : ∀ S vi vi' c, V1.cells S (g vi vi' c) = V.cells S vi' ∗ (T S vi ∗ NumCells S c.1)

variable [XHost]

/-- The whole view and the one without the kept tables. -/
def doorView (V : Tables2) (G : TblImg) : DoorView (imT V G) V where
  f vi := (@id (V.Img × TblImg) vi).1
  num vi := (@id (V.Img × TblImg) vi).2.num
  T S vi := tblCells0 S (@id (V.Img × TblImg) vi).2
  g vi vi' c := @id (V.Img × TblImg) (vi', { (@id (V.Img × TblImg) vi).2 with num := c })
  ok1 := fun ⟨h1, _, _⟩ => h1
  acc1 := fun ⟨h1, _⟩ => h1
  cells1 := fun S vi => by
    show V.cells S (@id (V.Img × TblImg) vi).1 ∗ tblCells S (@id (V.Img × TblImg) vi).2 = _
    rw [tblCells_split]
  ok2 := fun c ⟨_, h2, h3⟩ hwf hx h => ⟨h, (show TblOK _ { (@id (V.Img × TblImg) _).2 with num := c } from h2.ext hwf hx), h3⟩
  acc2 := fun c ⟨_, h2⟩ h => ⟨h, h2⟩
  cells2 := fun S vi vi' c => by
    show V.cells S vi' ∗ tblCells S { (@id (V.Img × TblImg) vi).2 with num := c } = _
    rw [tblCells_split, tblCells0_num]

/-! ## The look at the values -/

omit [XHost] in
/-- `(%rsi,%r8,4)`, 32 bits, `rsi` the end of the values' cells and `r8` the negative of `j`: the entry `j` places before the end. -/
theorem rd_neg {P F : SepProp} {T r : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 (T - BitVec.ofNat 64 (4 * vs.length)) vs ∗ F)
    (hT : 4 * vs.length ≤ T.toNat) (hr : r.toNat = 2 ^ 64 - j) (h1 : 1 ≤ j) (hj : j ≤ vs.length) :
    X86WP.MemRd (Satisfies P) (T + r * 4#64 + 0#64) .W32 (vs.getD (vs.length - j) 0#32) := by
  have hr' : (r + 1#64).toNat = (2 ^ 64 - (j - 1)) % 2 ^ 64 := by
    have := T.isLt
    rw [BitVec.toNat_add, hr]; simp only [BitVec.toNat_ofNat]; lia
  have := kn_rd_arg (r := r + 1#64) (q := j - 1) h hT hr' (by lia)
  rwa [show T + (r + 1#64) * 4#64 + 18446744073709551612#64 = T + r * 4#64 + 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show vs.length - 1 - (j - 1) = vs.length - j by lia] at this

/-- Its access check. -/
theorem acc_neg {T r : BitVec 64} {l j : Nat} (h : RdOK (T - BitVec.ofNat 64 (4 * l)) (4 * l)) (hT : 4 * l ≤ T.toNat)
    (hr : r.toNat = 2 ^ 64 - j) (h1 : 1 ≤ j) (hj : j ≤ l) : RdOK (T + r * 4#64 + 0#64) 4 := by
  have hr' : (r + 1#64).toNat = (2 ^ 64 - (j - 1)) % 2 ^ 64 := by
    have := T.isLt
    rw [BitVec.toNat_add, hr]; simp only [BitVec.toNat_ofNat]; lia
  have := kn_acc_arg (r := r + 1#64) (q := j - 1) h hT hr' (by lia)
  rwa [show T + (r + 1#64) * 4#64 + 18446744073709551612#64 = T + r * 4#64 + 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this

omit [XHost] in
/-- A header word at most 65,535 has the stored range 0. -/
theorem shut_of_low {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle} {E : Expr} (hd : st.decodeE c = some E)
    (h : (img.us.getD c 0#32).toNat ≤ 65535) : lbrCut st c 0 = true := by
  have h1 := range_lbr hok hd
  rw [range_load] at h1
  have h2 : st.lbr c = 0 := by rw [← h1]; lia
  simp only [lbrCut, h2]
  decide

omit [XHost] in
/-- **What the door's look gives**: where the headers of the last `lbr e - d` values are at most 65,535, the values that the root can name are shut. -/
theorem shutAt_of_look {V : Tables2} {x : Args V} {e d : Nat} (hok : StoreImgOK2 x.st x.img) (ha : ArgsDec x.st x.args x.As) (hs : x.st.lbr e < satLbr)
    (hn : x.st.lbr e - d ≤ x.vs.length)
    (h : ∀ i, 1 ≤ i → i ≤ x.st.lbr e - d → (x.img.us.getD (x.vs.getD (x.vs.length - i) 0#32).toNat 0#32).toNat ≤ 65535) : ShutAt x e d := by
  refine ⟨fun i hi w hw => ?_, fun _ _ => .inr hs⟩
  have hi1 : i < x.st.lbr e - d := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hj : x.vs.length - 1 - i < x.args.size := by rw [x.size_args]; lia
  rw [Array.getElem?_eq_getElem hj] at hw
  have hw' : (x.vs.getD (x.vs.length - (i + 1)) 0#32).toNat = w := by
    have h2 := Option.some.inj hw
    rw [← h2, show x.vs.length - (i + 1) = x.vs.length - 1 - i by lia]
    have h3 : x.vs.length - 1 - i < x.vs.length := by lia
    simp only [Args.args, List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some]
  have hl := h (i + 1) (by lia) (by lia)
  rw [hw'] at hl
  have hdw : x.st.decodeE w = some (x.As[x.vs.length - 1 - i]'(ha.1 ▸ hj)) := by
    rw [← Option.some.inj hw]; exact ha.2 _ hj _
  exact shut_of_low hok hdw hl

omit [XHost] in
/-- Where nothing is put in, nothing is asked. -/
theorem shutAt_none {V : Tables2} {x : Args V} {e d : Nat} (h : min (x.st.lbr e - d) x.vs.length = 0) (hs : x.vs.length ≠ 0 → d < satLbr → x.st.lbr e < satLbr) : ShutAt x e d :=
  ⟨fun i hi _ _ => absurd hi (by rw [h]; exact Nat.not_lt_zero _), fun h1 h2 => .inr (hs h1 h2)⟩

/-! ## The cut table -/

inductive DCut | entry | vt (j : Nat) | opn

/-- The registers of the entry, but the scratch ones. -/
def Same (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
    Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The memory of the entry. -/
def DoorMem {V1 : Tables2} (dd : Nat) (x : Args V1) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V1.cells t.regs.r14.toBitVec x.vi ∗
      Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) ∗ R)

/-- The number of values that the root can name. -/
abbrev named {V1 : Tables2} (x : Args V1) (t : MachineData) : Nat := x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat

def cuts (V1 : Tables2) (dm dd : Nat) (x : Args V1) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts DCut where
  lab
    | .entry => "inst_rev_range_m"
    | .vt _ => "inst_rev_range_m__vt"
    | .opn => "inst_rev_range_m__open"
  pre
    | .entry => fun s => s = t ∧ Facts V1 dm dd x t
    | .vt j => fun s => Same t s ∧ Facts V1 dm dd x t ∧ (1 ≤ j ∧ j ≤ named x t ∧ named x t ≤ x.vs.length ∧ x.st.lbr t.regs.rdi.toBitVec.toNat < satLbr) ∧
        s.regs.r8.toBitVec.toNat = 2 ^ 64 - j ∧
        ∀ i, j < i → i ≤ named x t → (x.img.us.getD (x.vs.getD (x.vs.length - i) 0#32).toNat 0#32).toNat ≤ (BitVec.setWidth 32 s.regs.r10.toBitVec).toNat
    | .opn => fun s => Same t s ∧ Facts V1 dm dd x t ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false
  mem _ := fun _ => SepProp.Satisfies (DoorMem dd x R ra t)
  meas
    | .entry => fun _ => 100
    | .vt j => fun _ => 1 + j
    | .opn => fun _ => 0

/-! ## The way to `inst_rev_range_c` -/

/-- **The jump to the closed door**: from the entry's registers and memory, where the values that the root can name are shut. -/
theorem door_jump {V1 : Tables2} {dm dd : Nat} (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) {x : Args V1} {R : SepProp} {ra : Int64}
    {t s : MachineData} (hS : Same t s) (hF : Facts V1 dm dd x t) (hsh : ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat)
    (hm : s.dmem ⊨ DoorMem dd x R ra t) :
    Runs (Kraken.Labels.label! "inst_rev_range_c") s ((rangeC V1 dm dd).Outcome dd x R ra t) := by
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ := hS
  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  obtain ⟨-, hargs, hacc, hstk, -, hal, hdd⟩ := hF
  refine jmp_tail hc (y := x) (x := x) (C := rangeC V1 dm dd) (F := SepProp.emp) (R := R) (ra := ra) (t := t) hsp hsaved hkept hdf (by rw [hsp]; exact hal)
    (by lia) ?_ ?_ ?_ (by show StackAt dd s.regs.rsp.toBitVec; rw [hsp]; exact hstk) (fun u => ?_) (fun _ _ => trivial) (fun a u h => ?_) (fun _ h => h)
  · rw [emp_sepConj, hsp]
    show s.dmem ⊨ _ ∗ _ ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V1.cells s.regs.r14.toBitVec x.vi ∗
      Cells s.regs.r14.toBitVec s.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) ∗ R)
    rw [h14, h15, hsi]
    exact hm
  · show (rangeC V1 dm dd).args x s ∧ ShutAt x s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat
    rw [hdi, hcx]
    refine ⟨?_, hsh⟩
    simp only [rangeC, hsp, hdi, hsi, hdx] at hargs ⊢
    exact hargs
  · show (rangeC V1 dm dd).acc x s
    simp only [rangeC, h14, h15, hsi] at hacc ⊢
    exact hacc
  · rw [sepConj_emp]
    refine Entails.of_eq ?_
    simp only [rangeShC, rangeC, MachineData.noMem, h14, h15, hsi, hdi, hcx]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2.trans h14, h3.trans h15, h4, Kept.trans' hkept h5⟩

/-- The jump at an exit of a region. -/
theorem exit_door {V1 : Tables2} {dm dd n : Nat} (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) {x : Args V1} {R : SepProp} {ra : Int64}
    {t s : MachineData} {M : DataMem → Prop} (hS : Same t s) (hF : Facts V1 dm dd x t) (hsh : ShutAt x t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat)
    (hm : ∀ m, M m → m ⊨ DoorMem dd x R ra t) :
    ExitS (fun a s' => Runs a s' ((cuts V1 dm dd x R ra t).Tgt ((rangeC V1 dm dd).Outcome dd x R ra t) n)) (Kraken.Labels.label! "inst_rev_range_c") s M :=
  exit_runs fun m h => Runs.mono (door_jump hc (s := { s with dmem := m }) hS hF hsh (hm m h)) fun _ h => Or.inl h

omit [XHost] in
theorem not_cut {st : Store} {e d : Nat} (h : ¬ st.lbr e < 65535 ∨ d < st.lbr e) : lbrCut st e d = false := by
  unfold lbrCut; exact cut_false h

set_option maxHeartbeats 4000000 in
/-- **The entry**: a root of unknown range, or one that names more than the values or than 32, goes the older way; a cut root goes to the closed door; else the look. -/
theorem r_entry {k : Nat} (hk : XInfixAt DoorCode.code_inst_rev_range_m k) {V1 : Tables2} {dm dd : Nat}
    (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) (x : Args V1) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V1 dm dd x R ra t).Region ((rangeC V1 dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec]; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hlb := range_lbr hok hdec
  have hsame : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩
  simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    have h0 : BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)) = 65535#32 := by assumption
    rw [h0] at hlb
    have h1 : x.st.lbr s.regs.rdi.toBitVec.toNat = 65535 := by rw [← hlb]; rfl
    xcut .opn
    · exact ⟨hsame, hF, not_cut (.inl (by lia))⟩
    · simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have h0 := range_known hok hdec (by assumption)
    have h1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = false)
    rw [hlb] at h1
    simp only [decide_eq_false_iff_not] at h1
    refine exit_door hc hsame hF (shutAt_none ?_ fun _ _ => h0) fun m hm => ?_
    · rw [show x.st.lbr s.regs.rdi.toBitVec.toNat - s.regs.rcx.toBitVec.toNat = 0 by lia]; exact Nat.zero_min _
    · simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      exact hm
  ·
    have h1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    rw [hlb] at h1
    simp only [decide_eq_true_eq] at h1
    xcut .opn
    · exact ⟨hsame, hF, not_cut (.inr h1)⟩
    · simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have h1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    rw [hlb] at h1
    simp only [decide_eq_true_eq] at h1
    xcut .opn
    · exact ⟨hsame, hF, not_cut (.inr h1)⟩
    · simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have h0 := range_known hok hdec (by assumption)
    have h1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    have h2 := ult_eq (by assumption : s.regs.rdx.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16))) - s.regs.rcx.toBitVec) = false)
    have h6 := ult_eq (by assumption : (32#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16))) - s.regs.rcx.toBitVec) = false)
    obtain ⟨w, hw⟩ : ∃ w, w = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16))) := ⟨_, rfl⟩
    rw [← hw] at hlb h1 h2 h6 ⊢
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h6
    have h3 : (w - s.regs.rcx.toBitVec).toNat = named x s := by
      rw [named, ← hlb, BitVec.toNat_sub]; lia
    rw [h3, hrdx] at h2
    rw [h3] at h6
    have h7 : named x s ≤ 32 := Nat.le_of_not_lt h6
    xcut (.vt (named x s))
    · refine ⟨hsame, hF, ⟨?_, Nat.le_refl _, by lia, h0⟩, ?_, fun i h4 h5 => absurd h5 (by lia)⟩
      · show 1 ≤ x.st.lbr _ - _
        lia
      · show (-(w - s.regs.rcx.toBitVec)).toNat = _
        rw [BitVec.toNat_neg, h3]
        have : 1 ≤ named x s := by show 1 ≤ x.st.lbr _ - _; lia
        have : named x s < 2 ^ 64 := by rw [← h3]; exact (w - s.regs.rcx.toBitVec).isLt
        lia
    · simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 1 + named x s < 100
      lia

end ConLecheX86.F2.Prove.Kept.DoorMeets
