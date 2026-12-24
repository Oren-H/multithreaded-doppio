import ConLecheX86.F2.Prove.Kept.PairFarPut
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

/-- The room for the first put, below three pushed words. -/
theorem room64a (r : BitVec 64) : memRegion (r - 64#64) 64 = (memRegion (r - 64#64) 32 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have h1 := memRegion_split (r - 64#64) 32 32 (by decide)
  have h2 := memRegion_split (r - 32#64) 8 24 (by decide)
  have h3 := memRegion_split (r - 24#64) 8 16 (by decide)
  have h4 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 64#64 + BitVec.ofNat 64 32 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h4
  refine h1.trans ?_
  rw [show memRegion (r - 32#64) 32 = _ from h2, show memRegion (r - 24#64) 24 = _ from h3, show memRegion (r - 16#64) 16 = _ from h4]

/-- The room for the second put: the first one's, where the two words behind it have been read. -/
theorem room_again (r a b : BitVec 64) : (memRegion (r - 64#64) 32 ∗ memRegion (r - 32#64) 8 ∗ ((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b)) ⊢
    (memRegion (r - 64#64) 16 ∗ memRegion (r - 48#64) 32 ∗ memRegion (r - 16#64) 8) := by
  have h1 := memRegion_split (r - 64#64) 16 16 (by decide)
  have h2 := memRegion_split (r - 48#64) 16 16 (by decide)
  have h3 := memRegion_split (r - 32#64) 8 8 (by decide)
  rw [show r - 64#64 + BitVec.ofNat 64 16 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 48#64 + BitVec.ofNat 64 16 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  rw [show memRegion (r - 64#64) 32 = _ from h1, show memRegion (r - 48#64) 32 = _ from h2, show memRegion (r - 32#64) 16 = _ from h3]
  refine entails_trans (Q := (memRegion (r - 64#64) 16 ∗ memRegion (r - 48#64) 16) ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8) ?_ (X86WP.Heap.Entails.of_eq (by ac_rfl))
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))

/-- The reservation behind the second put. -/
theorem room_back (r a : BitVec 64) : (memRegion (r - 64#64) 16 ∗ memRegion (r - 48#64) 32 ∗ memRegion (r - 16#64) 8 ∗ ((r - 8#64) ↦₆₄ a)) ⊢ memRegion (r - 64#64) 64 := by
  have h1 := memRegion_split (r - 64#64) 16 48 (by decide)
  have h2 := memRegion_split (r - 48#64) 32 16 (by decide)
  have h3 := memRegion_split (r - 16#64) 8 8 (by decide)
  rw [show r - 64#64 + BitVec.ofNat 64 16 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  rw [show r - 48#64 + BitVec.ofNat 64 32 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h2
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h3
  rw [show memRegion (r - 64#64) 64 = _ from h1, show memRegion (r - 48#64) 48 = _ from h2, show memRegion (r - 16#64) 16 = _ from h3]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (pointsTo64_memRegion _ _)))

/-- The offset of a word of the set. -/
theorem off_set {pb A : BitVec 64} {j o n : Nat} (hA : A = pb + BitVec.ofNat 64 (8 * j)) (hj : j + 3 < n) (hw : pb.toNat + 8 * n < 2 ^ 64) (ho : o < 32) :
    (A + BitVec.ofNat 64 o - pb).toNat = 8 * j + o := by
  have e : A + BitVec.ofNat 64 o - pb = BitVec.ofNat 64 (8 * j + o) := by rw [hA, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

theorem set_same {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : l.getD i 0#64 = v) (hi : i < l.length) : l.set i v = l := by
  apply List.ext_getElem? 
  intro q
  rw [List.getElem?_set]
  by_cases hq : i = q
  · subst hq
    rw [ite_eq_left rfl, ite_eq_left hi, List.getElem?_eq_getElem hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
    exact congrArg some h.symm
  · rw [ite_eq_right hq]

theorem getD_other {l : List (BitVec 64)} {i q : Nat} (v : BitVec 64) (h : i ≠ q) : (l.set i v).getD q 0#64 = l.getD q 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, ite_eq_right h, List.getD_eq_getElem?_getD]

/-- The offset of the set's first word. -/
theorem off_set0 {pb A : BitVec 64} {j n : Nat} (hA : A = pb + BitVec.ofNat 64 (8 * j)) (hj : j + 3 < n) (hw : pb.toNat + 8 * n < 2 ^ 64) : (A - pb).toNat = 8 * j := by
  have e : A - pb = BitVec.ofNat 64 (8 * j) := by rw [hA]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]; lia

theorem halves_valW {D N : BitVec 32} {k : Key} {r : Bool} {num : Nat} (w : BitVec 64) (hD : D.toNat = lowW k r) (hN : N.toNat = num) :
    putW (putW w 0 .W32 D) 4 .W32 N = valW r k.2 num := by
  apply BitVec.eq_of_toNat_eq
  have h1 := D.isLt
  have h2 := N.isLt
  rw [WcorePut.putW_hi32_toNat, WcorePut.putW_lo32_toNat, hD, hN]
  unfold valW lowW at *
  rw [BitVec.toNat_ofNat]
  lia

/-- The two halves of a word of the set written one behind the other. -/
theorem two_halves {L : List (BitVec 64)} {i : Nat} {D N : BitVec 32} {k : Key} {r : Bool} {num : Nat} (hi : i < L.length) (hD : D.toNat = lowW k r) (hN : N.toNat = num) :
    (L.set i (putW (L.getD i 0#64) 0 .W32 D)).set i (putW ((L.set i (putW (L.getD i 0#64) 0 .W32 D)).getD i 0#64) 4 .W32 N) = L.set i (valW r k.2 num) := by
  rw [List.set_set, getD_same _ hi, halves_valW _ hD hN]

/-- The first of two puts leaves room for the second. -/
theorem put_room {h h1 : HImg} {m : Std.HashMap Key Bool} {k : Key} {r : Bool} (hr : HRel h m) (hr1 : HRel h1 (put hBound m k r)) (h2 : ¬ h.room < 2) : 0 < h1.room := by
  have e := hr.room
  have e1 := hr1.room
  unfold put at e1
  rw [ite_eq_right (by lia)] at e1
  have := Std.HashMap.size_insert_le (m := m) (k := k) (v := r)
  lia

theorem mark_eq : (18446744073709551615#64 : BitVec 64) = markW := by decide

variable [XHost]

/-- What a callee's answer says is a fact of the state behind the call. -/
theorem open1 {α : Type} {φ : α → Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ B ∗ (C a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hp
  obtain ⟨a, hp⟩ := hp
  simp only [] at hp
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h a hp.1 m ⟨hh, hp.2, hk⟩

/-- **The return of the branch without room.** -/
theorem tight_ret {x : OverArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {ws' : List (BitVec 64)} (hreg : s.regs = t.regs) (hk0 : Kept t s) (hroom : x.h.room < 2)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs s st) (hkept : Kept s st)
    (hres : st.regs.rax = s.regs.rax ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.rsi = s.regs.rsi ∧ st.regs.rdi = s.regs.rdi ∧ st.regs.r8 = s.regs.r8 ∧ st.regs.r10 = s.regs.r10)
    (hws : ws' = tightWs x.ws x.j (keyW x.k.1.1 x.k.1.2) (valW x.r x.k.2 x.h.num))
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ ((HCells s.regs.r14.toBitVec x.h ∗ (x.pb ↦₆₄* ws')) ∗ R)) :
    overC.Outcome 64 x R ra t ⟨st, ra⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
  rw [hreg] at hrsp hres hm g1 g2 g3 g4 g5 g6
  obtain ⟨j1, j2, j3, j4⟩ := hkept
  obtain ⟨k1, k2, k3, k4⟩ := hk0
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, hres⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  simp only [overC, MachineData.noMem]
  refine entails_trans ?_ (SepProp.sepExists_intro (x.h, ws'))
  refine SepProp.pure_intro ?_
  unfold OverPost
  rw [ite_eq_left hroom]
  exact ⟨rfl, hws⟩

inductive OCut | entry | new (h : HImg) (m : Std.HashMap Key Bool)

def ocuts (x : OverArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts OCut where
  lab | .entry => "pm_over" | .new _ _ => "pm_over__new"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
    | .new h m => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
        s.regs.r10 = t.regs.r10 ∧ HRel h m ∧ m = putOld x.m x.old ∧ h.num = x.h.num ∧ h.base = x.h.base ∧ 0 < h.room ∧ ¬ x.h.room < 2
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ ((HCells s.regs.r14.toBitVec x.h ∗ (x.pb ↦₆₄* x.ws)) ∗ R))
    | .new h _ => fun s => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 64#64) 32 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r8.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rax.toBitVec)) ∗
        ((HCells s.regs.r14.toBitVec h ∗ (x.pb ↦₆₄* x.ws.set (x.j + 2) markW)) ∗ R))
  meas | .entry => fun _ => 2 | .new _ _ => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem o_entry {k : Nat} (hk : XInfixAt codeO k) (hin : inC.Meets 32 (Kraken.Labels.label! "pm_in")) (x : OverArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : overC.args x t) (hacc : overC.acc x t) (hstk : StackOK 64 t) :
    (ocuts x R ra t).Region (overC.Outcome 64 x R ra t) .entry := by
  xenter hk
  obtain ⟨hrel, hkey, hr8, hdx, hr10, hj, hwr, hold⟩ := id hargs
  obtain ⟨⟨hS, hM⟩, hW⟩ := id hacc
  obtain ⟨hreg, hdf, hk0⟩ := hpre
  obtain ⟨hsr, hsw⟩ := id hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hreg] at hr10 hS hsr hsw hal
  have hP : RdOK x.pb (8 * x.ws.length) := RdOK.of_wr hW
  have h10 : s.regs.r10.toBitVec.toNat = x.pb.toNat + 8 * x.j := by
    rw [hr10, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have o16 := off_set (o := 16) hr10 hj hwr (by decide)
  have o24 := off_set (o := 24) hr10 hj hwr (by decide)
  have hsv : Kraken.X64.SysV.SavedRegs t s := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hreg]
  have o0 := off_set0 hr10 hj hwr
  have o8 := off_set (o := 8) hr10 hj hwr (by decide)
  have o12 := off_set (o := 12) hr10 hj hwr (by decide)
  have o28 := off_set (o := 28) hr10 hj hwr (by decide)
  have hr32 : x.h.room < 2 ^ 32 := by have := hrel.room; unfold hBound at this; lia
  have hdw : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = lowW x.k x.r := by rw [BitVec.toNat_setWidth, hreg]; exact hdx
  have hnw : (BitVec.ofNat 32 x.h.num).toNat = x.h.num := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrel.num_lt
  rw [← hreg] at hr8
  rw [room64a]
  simp only [HCells]
  xrun hk
  ·
    have hroom : (BitVec.ofNat 32 x.h.room).ult 2#32 = false := by assumption
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
    have hw : x.ws.getD ((s.regs.r10.toBitVec + 16#64 - x.pb).toNat / 8) 0#64 = 18446744073709551615#64 := by assumption
    rw [show (s.regs.r10.toBitVec + 16#64 - x.pb).toNat = 8 * x.j + 16 from o16, show (8 * x.j + 16) / 8 = x.j + 2 by lia, mark_eq] at hw
    have hc : x.old = none := by
      cases ho : x.old with
      | none => rfl
      | some p =>
        rw [ho] at hold
        exact absurd (hold.2.2.1.symm.trans hw) hold.2.1
    xcut (.new x.h x.m)
    · refine ⟨?_, hsv, hdf, hk0, ?_, ?_, ?_, hrel, by rw [hc]; rfl, rfl, rfl, by lia, by lia⟩
      · show s.regs.rsp.toBitVec - 24#64 = _; rw [hreg]
      all_goals rw [← hreg]
    · rw [set_same hw (by lia), ← hreg]
      simp only [HCells]
      xsep hm
  ·
    have hroom : (BitVec.ofNat 32 x.h.room).ult 2#32 = false := by assumption
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
    have hw : (x.ws.getD ((s.regs.r10.toBitVec + 16#64 - x.pb).toNat / 8) 0#64 == 18446744073709551615#64) = false := by assumption
    rw [show (s.regs.r10.toBitVec + 16#64 - x.pb).toNat = 8 * x.j + 16 from o16, show (8 * x.j + 16) / 8 = x.j + 2 by lia, mark_eq] at hw ⊢
    rw [show (s.regs.r10.toBitVec + 24#64 - x.pb).toNat = 8 * x.j + 24 from o24, show (8 * x.j + 24) / 8 = x.j + 3 by lia]
    obtain ⟨k1, r1, hc⟩ : ∃ k1 r1, x.old = some (k1, r1) := by
      cases ho : x.old with
      | none =>
        rw [ho] at hold
        rw [show x.ws.getD (x.j + 2) 0#64 = markW from hold, beq_self_eq_true] at hw
        exact nomatch hw
      | some p => exact ⟨p.1, p.2, rfl⟩
    rw [hc] at hold
    obtain ⟨hk1, -, hw2, hw3⟩ := hold
    xcallHe hin with (⟨x.h, x.m, k1, r1⟩ : InArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [inC, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact ⟨hS, hM⟩
    case hstk =>
      show StackAt 32 (s.regs.rsp.toBitVec - 24#64 - 8)
      exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hargs =>
      refine ⟨hrel, hk1, hw2, ?_, by show 0 < x.h.room; lia⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.ws.getD (x.j + 3) 0#64))).toNat % 2 ^ 32 = lowW k1 r1
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← hw3]; lia
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s1 hres
      obtain ⟨-, e3, e4, -, e7⟩ := hres
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at e3 e4 e7
      simp only [inC]
      refine open1 (fun h1 hφ => ?_)
      obtain ⟨⟨hr1, hn1, hb1⟩, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk
      xcut (.new h1 (put hBound x.m k1 r1))
      · refine ⟨?_, hsv, rfl, hk0, ?_, ?_, ?_, hr1, by rw [hc]; rfl, hn1, hb1, put_room hrel hr1 (by lia), by lia⟩
        · show s.regs.rsp.toBitVec - 24#64 = _; rw [hreg]
        · rw [← hreg]; exact e3
        · rw [← hreg]; exact e4
        · rw [← hreg]; exact e7
      · rw [← hreg]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 32#64 - 32#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        xsep hm
  ·
    have hw : (x.ws.getD ((s.regs.r10.toBitVec + 16#64 - x.pb).toNat / 8) 0#64 == 18446744073709551615#64) = false := by assumption
    have hroom : (BitVec.ofNat 32 x.h.room).ult 2#32 = true := by assumption
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hroom
    rw [show (s.regs.r10.toBitVec + 16#64 - x.pb).toNat = 8 * x.j + 16 from o16, show (8 * x.j + 16) / 8 = x.j + 2 by lia, mark_eq] at hw
    have hw' : ¬ x.ws.getD (x.j + 2) 0#64 = markW := fun e => by rw [e, beq_self_eq_true] at hw; exact nomatch hw
    xend
    rw [o0, show (s.regs.r10.toBitVec + 8#64 - x.pb).toNat = 8 * x.j + 8 from o8, show (s.regs.r10.toBitVec + 12#64 - x.pb).toNat = 8 * x.j + 12 from o12,
      show (s.regs.r10.toBitVec + 16#64 - x.pb).toNat = 8 * x.j + 16 from o16, show (s.regs.r10.toBitVec + 24#64 - x.pb).toNat = 8 * x.j + 24 from o24,
      show 8 * x.j / 8 = x.j by lia, show (8 * x.j + 8) / 8 = x.j + 1 by lia, show (8 * x.j + 12) / 8 = x.j + 1 by lia, show (8 * x.j + 16) / 8 = x.j + 2 by lia,
      show (8 * x.j + 24) / 8 = x.j + 3 by lia, show (8 * x.j + 8) % 8 = 0 by lia, show (8 * x.j + 12) % 8 = 4 by lia,
      two_halves (k := x.k) (r := x.r) (num := x.h.num) (by simp only [List.length_set]; lia) hdw hnw, getD_other _ (by lia : x.j + 2 ≠ x.j + 1), hr8] at hm
    refine tight_ret hreg hk0 (by lia) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by unfold tightWs; rw [ite_eq_right hw']) ?_
    rw [room64a]
    simp only [HCells]
    xsep hm
  ·
    have hw : x.ws.getD ((s.regs.r10.toBitVec + 16#64 - x.pb).toNat / 8) 0#64 = 18446744073709551615#64 := by assumption
    have hroom : (BitVec.ofNat 32 x.h.room).ult 2#32 = true := by assumption
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hroom
    rw [show (s.regs.r10.toBitVec + 16#64 - x.pb).toNat = 8 * x.j + 16 from o16, show (8 * x.j + 16) / 8 = x.j + 2 by lia, mark_eq] at hw
    xend
    rw [o0, show (s.regs.r10.toBitVec + 8#64 - x.pb).toNat = 8 * x.j + 8 from o8, show (s.regs.r10.toBitVec + 12#64 - x.pb).toNat = 8 * x.j + 12 from o12,
      show (s.regs.r10.toBitVec + 28#64 - x.pb).toNat = 8 * x.j + 28 from o28,
      show 8 * x.j / 8 = x.j by lia, show (8 * x.j + 8) / 8 = x.j + 1 by lia, show (8 * x.j + 12) / 8 = x.j + 1 by lia,
      show (8 * x.j + 28) / 8 = x.j + 3 by lia, show (8 * x.j + 8) % 8 = 0 by lia, show (8 * x.j + 12) % 8 = 4 by lia, show (8 * x.j + 28) % 8 = 4 by lia,
      two_halves (k := x.k) (r := x.r) (num := x.h.num) (by simp only [List.length_set]; lia) hdw hnw, hr8] at hm
    refine tight_ret hreg hk0 (by lia) rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by unfold tightWs; rw [ite_eq_left hw]) ?_
    rw [room64a]
    simp only [HCells]
    xsep hm

set_option maxHeartbeats 4000000 in
theorem o_new {k : Nat} (hk : XInfixAt codeO k) (hin : inC.Meets 32 (Kraken.Labels.label! "pm_in")) (x : OverArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : overC.args x t) (hacc : overC.acc x t) (hstk : StackOK 64 t) (h : HImg) (mp : Std.HashMap Key Bool) :
    (ocuts x R ra t).Region (overC.Outcome 64 x R ra t) (.new h mp) := by
  xenter hk
  obtain ⟨hrel0, hkey, hr8, hdx, hr10, hj, hwr, hold⟩ := id hargs
  obtain ⟨⟨hS, hM⟩, hW⟩ := id hacc
  obtain ⟨hsp, hsaved, hdf, hk0, hsi, hdi, h10r, hrel, hmp, hnum, hbase, hroom, hroom2⟩ := hpre
  obtain ⟨hsr, hsw⟩ := id hstk
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : s.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← h10r] at hr10
  rw [← h14] at hS
  have hM' : WrOK h.base (8 * h.ws.length) := by rw [hbase, hrel.len, ← (show x.h.ws.length = 2 * 2 ^ hLg from hrel0.len)]; exact hM
  obtain ⟨q, hq⟩ : ∃ q, t.regs.rsp.toBitVec = q := ⟨_, rfl⟩
  rw [hq] at hsp hal hsr hsw ⊢
  have hr0 : RdOK s.regs.rsp.toBitVec 32 := by rw [hsp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [show q - 24#64 = s.regs.rsp.toBitVec from hsp.symm, show q - 16#64 = s.regs.rsp.toBitVec + 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q - 8#64 = s.regs.rsp.toBitVec + 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xrun hk
  have e16 : s.regs.rsp.toBitVec + 16#64 = q - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec + 24#64 = q := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_conseq (M' := Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((memRegion (q - 64#64) 16 ∗ memRegion (q - 48#64) 32 ∗ memRegion (q - 16#64) 8) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rax.toBitVec)) ∗
    ((HCells s.regs.r14.toBitVec h ∗ (x.pb ↦₆₄* x.ws.set (x.j + 2) markW)) ∗ R))) (fun m hm => ?_) ?_
  · rw [e24]
    refine SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (room_again q t.regs.rdx.toBitVec t.regs.r8.toBitVec)))) ?_
    rw [show q - 24#64 = s.regs.rsp.toBitVec from hsp.symm, show q - 16#64 = s.regs.rsp.toBitVec + 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  xcallHe hin with (⟨h, mp, x.k, x.r⟩ : InArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [inC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec + 16#64 - 8 = q - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show q - 16#64 - BitVec.ofNat 64 32 = q - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec + 16#64).toNat % 16 = 0; rw [e16]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact ⟨hS, hM'⟩
  case hstk =>
    show StackAt 32 (s.regs.rsp.toBitVec + 16#64 - 8)
    rw [e16]
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs => exact ⟨hrel, hkey, hr8, hdx, hroom⟩
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 hres
    obtain ⟨e2, e3, e4, e5, e7⟩ := hres
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at e2 e3 e4 e5 e7
    simp only [inC]
    refine open1 (fun h1 hφ => ?_)
    obtain ⟨⟨hr1, hn1, hb1⟩, h9⟩ := hφ
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at h9
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
    have hr10' : s1.regs.r10.toBitVec = x.pb + BitVec.ofNat 64 (8 * x.j) := by rw [e7]; exact hr10
    have h10n : s1.regs.r10.toBitVec.toNat = x.pb.toNat + 8 * x.j := by
      rw [hr10', BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hW' : WrOK x.pb (8 * (x.ws.set (x.j + 2) markW).length) := by rw [List.length_set]; exact hW
    have hlw : x.j + 3 < (x.ws.set (x.j + 2) markW).length := by rw [List.length_set]; exact hj
    have hwr' : x.pb.toNat + 8 * (x.ws.set (x.j + 2) markW).length < 2 ^ 64 := by rw [List.length_set]; exact hwr
    have hr1' : RdOK (s.regs.rsp.toBitVec + 16#64) 16 := by rw [e16]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    xrun hk
    xend
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, hk0, ⟨rfl, e2, e3.trans hsi, e4.trans hdi, e5, e7.trans h10r⟩⟩
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [hq, ← e24]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      rw [hq]
      have hi : (s1.regs.r10.toBitVec + 28#64 - x.pb).toNat = 8 * x.j + 28 := off_set (o := 28) hr10' hlw hwr' (by decide)
      have hn32 : BitVec.setWidth 32 s1.regs.r9.toBitVec = BitVec.ofNat 32 x.h.num := by
        rw [h9, hn1.trans hnum]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
      rw [hi, show (8 * x.j + 28) / 8 = x.j + 3 by lia, show (8 * x.j + 28) % 8 = 4 by lia, getD_other _ (by lia), hn32, e24, e16, h14] at hm
      rw [show s.regs.rsp.toBitVec + 8#64 = q - 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 24#64 = q - 48#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
      show m ⊨ memRegion q 8 ∗ memRegion (q - 64#64) 64 ∗ (_ ∗ R)
      refine SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono (room_back q t.regs.rax.toBitVec) (sepConj_mono_left
        (?_ : (HCells t.regs.r14.toBitVec h1 ∗ (x.pb ↦₆₄* overWs x.ws x.j x.h.num)) ⊢ _)))) ?_
      · simp only [overC, MachineData.noMem]
        refine entails_trans ?_ (SepProp.sepExists_intro (h1, overWs x.ws x.j x.h.num))
        refine SepProp.pure_intro ?_
        unfold OverPost
        rw [ite_eq_right hroom2]
        exact ⟨hmp ▸ hr1, hn1.trans hnum, hb1.trans hbase, rfl⟩
      · simp only [overWs]
        xsep hm

/-- **`pm_over` meets its contract.** -/
theorem pm_over_code {k : Nat} (hk : XInfixAt codeO k) (hin : inC.Meets 32 (Kraken.Labels.label! "pm_in")) : overC.Meets 64 (Kraken.Labels.label! "pm_over") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ocuts x R ra t).runs_label (fun | .entry => o_entry hk hin x R ra t hal hargs hacc hstk | .new h m => o_new hk hin x R ra t hal hargs hacc hstk h m) .entry rfl
    ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairFar
