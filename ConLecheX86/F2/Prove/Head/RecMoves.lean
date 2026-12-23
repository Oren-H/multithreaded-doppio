import ConLecheX86.F2.Models.Head.Slots
import ConLecheX86.F2.Prove.Head.WmCode
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head (Area putFields)

namespace ConLecheX86.F2.Prove.Head.RecMoves

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

/-- What a fired rule fixes for its moves: the base of the slots' words, the arena, the state, the places (slot numbers), the counts, the major; the areas
behind the first and the second block, and the last one. -/
structure Mv where
  P : BitVec 64
  B : BitVec 64
  img : StoreImg2
  σ : RState
  a : Nat
  b : Nat
  /-- the first argument afterwards -/
  a' : Nat
  /-- the top of the new environment -/
  e' : Nat
  p : Nat
  nf : Nat
  major : Handle
  A1 : Area
  A2 : Area
  A3 : Area

/-- The address of the slot `i`. -/
def Mv.at (x : Mv) (i : Nat) : BitVec 64 := x.P + BitVec.ofNat 64 (4 * i)

/-- What the moves leave as it was at `t0`. -/
def Same (t0 s : MachineData) : Prop :=
  s.regs.rbp = t0.regs.rbp ∧ s.regs.rsp = t0.regs.rsp ∧ s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧ s.regs.rbx = t0.regs.rbx ∧
    s.regs.r12 = t0.regs.r12 ∧ s.df = t0.df ∧ Kept t0 s

/-- The places: `C` the area as it stands, the counts what is left. -/
inductive Pl
  | r (C : Area) (i j n : Nat)
  | pre
  | q (C : Area) (i j n : Nat)
  | f
  | g (C : Area) (i : Nat) (m : Handle) (n : Nat)

variable [XHost]

/-- The access facts and the numbers that hold throughout. -/
structure Ok (x : Mv) (t0 : MachineData) : Prop where
  acc : WrOK x.P 8192
  lt : x.P.toNat + 8192 ≤ 2 ^ 64
  r15 : t0.regs.r15.toBitVec = x.B
  r12 : t0.regs.r12.toBitVec = x.at x.e'
  arena : RdOK x.B (4 * x.img.us.length)
  img : StoreImgOK2 x.σ.store x.img
  ha : x.a ≤ 1024
  hb : x.b ≤ 1024
  he : x.e' ≤ 1024
  ha' : x.a' ≤ 1024
  hp : x.a + x.p ≤ 1024
  hbp : x.b + x.p ≤ 1024
  hnf : x.nf ≤ x.e'
  w1 : x.A1.Wf
  w2 : x.A2.Wf
  up : (if x.b = x.a then x.A1 else x.A1.copyUp x.b x.a x.p) = x.A2
  put : putFields x.A2 x.e' x.major x.nf x.σ = .ok (x.A3, x.σ)

/-- The cut table. -/
def cuts (x : Mv) (F : SepProp) (t0 : MachineData) : Cuts Pl where
  lab
    | .r .. => "wm_run__rec_r"
    | .pre => "wm_run__rec_pre"
    | .q .. => "wm_run__rec_q"
    | .f => "wm_run__rec_f"
    | .g .. => "wm_run__rec_g"
  pre
    | .r C i j n => fun s => Same t0 s ∧ C.Wf ∧ 1 ≤ n ∧ n ≤ i ∧ n ≤ j ∧ i ≤ 1024 ∧ j ≤ 1024 ∧ C.copyDown i j n = x.A1 ∧
        s.regs.r8.toBitVec = x.at i ∧ s.regs.r11.toBitVec = x.at j ∧ s.regs.r10.toBitVec = x.at (j - n) ∧ i - n = x.a' ∧
        s.regs.rdi.toBitVec = x.at x.b ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * x.p) ∧ s.regs.rcx.toBitVec.toNat = x.nf ∧
        s.regs.rdx.toBitVec.toNat = x.major ∧ s.regs.r13.toBitVec = x.at x.a
    | .pre => fun s => Same t0 s ∧ s.regs.r8.toBitVec = x.at x.a' ∧
        s.regs.rdi.toBitVec = x.at x.b ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * x.p) ∧ s.regs.rcx.toBitVec.toNat = x.nf ∧
        s.regs.rdx.toBitVec.toNat = x.major ∧ s.regs.r13.toBitVec = x.at x.a
    | .q C i j n => fun s => Same t0 s ∧ C.Wf ∧ 1 ≤ n ∧ i + n ≤ 1024 ∧ j + n ≤ 1024 ∧ C.copyUp i j n = x.A2 ∧
        s.regs.r8.toBitVec = x.at x.a' ∧ s.regs.rdi.toBitVec = x.at i ∧ s.regs.r10.toBitVec = x.at j ∧ s.regs.rsi.toBitVec = x.at (j + n) ∧
        s.regs.rcx.toBitVec.toNat = x.nf ∧ s.regs.rdx.toBitVec.toNat = x.major
    | .f => fun s => Same t0 s ∧ s.regs.r8.toBitVec = x.at x.a' ∧ s.regs.rcx.toBitVec.toNat = x.nf ∧ s.regs.rdx.toBitVec.toNat = x.major
    | .g C i m n => fun s => Same t0 s ∧ C.Wf ∧ 1 ≤ n ∧ n ≤ i ∧ i ≤ 1024 ∧ putFields C i m n x.σ = .ok (x.A3, x.σ) ∧
        s.regs.r13.toBitVec = x.at x.a' ∧ s.regs.rdi.toBitVec = x.at i ∧ s.regs.rcx.toBitVec.toNat = n ∧ s.regs.rdx.toBitVec.toNat = m
  mem
    | .r C .. => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.P C.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F)
    | .pre => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.P x.A1.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F)
    | .q C .. => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.P C.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F)
    | .f => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.P x.A2.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F)
    | .g C .. => fun _ => SepProp.Satisfies (X86WP.Heap.pointsToWords32 x.P C.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F)
  meas
    | .r _ _ _ n => fun _ => 8000 + n
    | .pre => fun _ => 7000
    | .q _ _ _ n => fun _ => 5000 + n
    | .f => fun _ => 4000
    | .g _ _ _ n => fun _ => n

/-- The copy of one slot, in the words. -/
theorem copy_hp (C : Area) (i j : Nat) :
    (C.copy i j).hp = (C.hp.set i (C.hp.getD j 0#32)).set (1024 + i) (C.hp.getD (1024 + j) 0#32) := by
  simp only [Area.copy, Area.setH, Area.setP, Area.h, Area.p, Area.nSlots, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem at_sub {x : Mv} {i : Nat} (hi : i ≤ 1024) (h1 : 1 ≤ i) : x.at i - 4#64 = x.at (i - 1) := by
  unfold Mv.at
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.P.isLt
  omega

theorem at_add {x : Mv} {i : Nat} (hi : i < 1024) : x.at i + 4#64 = x.at (i + 1) := by
  unfold Mv.at
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.P.isLt
  omega

theorem at_off {x : Mv} {i : Nat} (hi : i ≤ 1024) : (x.at i - x.P).toNat = 4 * i := by
  unfold Mv.at
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega

theorem at_off2 {x : Mv} {i : Nat} (hi : i ≤ 1024) : (x.at i + 4096#64 - x.P).toNat = 4 * (1024 + i) := by
  unfold Mv.at
  rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat]; omega

theorem at_inj {x : Mv} {i j : Nat} (hi : i ≤ 1024) (hj : j ≤ 1024) (h : x.at i = x.at j) : i = j := by
  have h1 := at_off (x := x) hi
  rw [h, at_off hj] at h1; omega

theorem acc1 {x : Mv} (h : WrOK x.P 8192) {i : Nat} (hi : i < 1024) : WrOK (x.at i) 4 ∧ WrOK (x.at i + 4096#64) 4 :=
  ⟨h.within (by rw [at_off (by omega)]; omega), h.within (by rw [at_off2 (by omega)]; omega)⟩

/-- The memory between two steps: only the slots' words differ. -/
theorem mem_eq {P B : BitVec 64} {hp hp' us : List (BitVec 32)} {F : SepProp} {m : DataMem} (e : hp = hp')
    (hm : m ⊨ X86WP.Heap.pointsToWords32 P hp ∗ X86WP.Heap.pointsToWords32 B us ∗ F) :
    m ⊨ X86WP.Heap.pointsToWords32 P hp' ∗ X86WP.Heap.pointsToWords32 B us ∗ F := e ▸ hm

/-- One round of `putFields`. -/
theorem putFields_inv {C A' : Area} {i n : Nat} {m : Handle} {σ : RState} (h : putFields C i m (n + 1) σ = .ok (A', σ)) :
    ∃ f a, σ.store.viewE? m = some (.app f a) ∧ putFields (C.setH (i - 1) a) (i - 1) f n σ = .ok (A', σ) := by
  cases hv : σ.store.viewE? m with
  | none =>
    exfalso
    have h1 : (Red.view m : RM NodeE) σ = .error .exhausted := by
      unfold Red.view Red.readS
      rw [ConLecheX86.Link.Head.runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
      simp only [hv]; rfl
    have h2 : putFields C i m (n + 1) σ = .error .exhausted := by
      show Except.bind ((Red.view m : RM NodeE) σ) _ = _
      rw [h1]; rfl
    rw [h2] at h; cases h
  | some v =>
    have h1 : (Red.view m : RM NodeE) σ = .ok (v, σ) := by
      unfold Red.view Red.readS
      rw [ConLecheX86.Link.Head.runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)]
      simp only [hv]; rfl
    have h2 : putFields C i m (n + 1) σ = (match v with | .app f x => putFields (C.setH (i - 1) x) (i - 1) f n | _ => throw Stop.exhausted) σ := by
      show ((Red.view m : RM NodeE) >>= _) σ = _
      rw [ConLecheX86.Link.Head.runBind h1]; rfl
    rw [h2] at h
    cases v <;> first | exact ⟨_, _, rfl, h⟩ | cases h

set_option maxHeartbeats 4000000 in
theorem r_r {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) (Post : MachineState → Prop) (C : Area) (i j n : Nat) :
    (cuts x F t0).Region Post (.r C i j n) := by
  xenter hk
  obtain ⟨hK, hw, h1, hni, hnj, hi, hj, hcp, h8, h11, h10, ha', hdi, hsi, hcx, hdx, h13⟩ := hpre
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := hw.hp
  have e8 : s.regs.r8.toBitVec - 4#64 = x.at (i - 1) := by rw [h8]; exact at_sub hi (by omega)
  have e11 : s.regs.r11.toBitVec - 4#64 = x.at (j - 1) := by rw [h11]; exact at_sub hj (by omega)
  obtain ⟨w1, w2⟩ := acc1 ok.acc (i := i - 1) (by omega)
  obtain ⟨r1, r2⟩ := acc1 ok.acc (i := j - 1) (by omega)
  have o1 := at_off (x := x) (i := i - 1) (by omega)
  have o2 := at_off2 (x := x) (i := i - 1) (by omega)
  have o3 := at_off (x := x) (i := j - 1) (by omega)
  have o4 := at_off2 (x := x) (i := j - 1) (by omega)
  have r1' := RdOK.of_wr r1
  have r2' := RdOK.of_wr r2
  xrun hk
  simp only [e8, e11]
  xrun hk
  all_goals
    have eh : (C.hp.set ((x.at (i - 1) - x.P).toNat / 4) (C.hp.getD ((x.at (j - 1) - x.P).toNat / 4) 0#32)).set
        ((x.at (i - 1) + 4096#64 - x.P).toNat / 4) (C.hp.getD ((x.at (j - 1) + 4096#64 - x.P).toNat / 4) 0#32) =
        (C.copy (i - 1) (j - 1)).hp := by
      rw [copy_hp, o1, o2, o3, o4]
      simp only [Nat.mul_div_cancel_left _ (show 0 < 4 by decide)]
  ·
    have hne : (x.at (j - 1) == s.regs.r10.toBitVec) = false := by assumption
    have hn : 1 ≤ n := by
      refine Nat.pos_of_ne_zero fun h => ?_
      subst h
      rw [h10] at hne; simp at hne
    xcut (.r (C.copy (i - 1) (j - 1)) (i - 1) (j - 1) n)
    · exact ⟨hK, hw.copy _ _, hn, by omega, by omega, by omega, by omega, hcp, rfl, rfl, by rw [h10, show j - (n + 1) = j - 1 - n by omega], by omega,
        hdi, hsi, hcx, hdx, h13⟩
    · exact mem_eq eh hm
    · show 8000 + n < 8000 + (n + 1); omega
  ·
    have heq : x.at (j - 1) = s.regs.r10.toBitVec := by assumption
    have hn : n = 0 := by
      rw [h10] at heq
      have := at_inj (by omega) (by omega) heq
      omega
    subst hn
    xcut .pre
    · exact ⟨hK, by show x.at (i - 1) = _; rw [← ha'], hdi, hsi, hcx, hdx, h13⟩
    · refine mem_eq (eh.trans ?_) hm
      rw [← hcp]; rfl

set_option maxHeartbeats 4000000 in
theorem r_pre {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) (Post : MachineState → Prop) :
    (cuts x F t0).Region Post .pre := by
  xenter hk
  obtain ⟨hK, h8, hdi, hsi, hcx, hdx, h13⟩ := hpre
  have hup := ok.up
  xrun hk
  ·
    have heq : s.regs.rdi.toBitVec = s.regs.r13.toBitVec := by assumption
    have hb : x.b = x.a := at_inj ok.hb ok.ha (by rw [← hdi, ← h13, heq])
    rw [ite_eq_left hb] at hup
    xcut .f
    · exact ⟨hK, h8, hcx, hdx⟩
    · rw [hup] at hm; exact hm
  ·
    have hne : (s.regs.rdi.toBitVec == s.regs.r13.toBitVec) = false := by assumption
    have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
    have hb : x.b ≠ x.a := by intro h; rw [hdi, h13, h] at hne; simp at hne
    have hp0 : x.p = 0 := by
      rw [hsi] at hz
      have h1 := congrArg BitVec.toNat hz
      have := ok.hp
      simp only [BitVec.toNat_ofNat] at h1; omega
    rw [ite_eq_right hb, hp0] at hup
    xcut .f
    · exact ⟨hK, h8, hcx, hdx⟩
    · rw [← hup]; exact hm
  ·
    have hne : (s.regs.rdi.toBitVec == s.regs.r13.toBitVec) = false := by assumption
    have hz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    have hb : x.b ≠ x.a := by intro h; rw [hdi, h13, h] at hne; simp at hne
    have hp0 : x.p ≠ 0 := by intro h; rw [hsi, h] at hz; simp at hz
    rw [ite_eq_right hb] at hup
    xcut (.q x.A1 x.b x.a x.p)
    · refine ⟨hK, ok.w1, Nat.pos_of_ne_zero hp0, ok.hbp, ok.hp, hup, h8, hdi, h13, ?_, hcx, hdx⟩
      show s.regs.r13.toBitVec + s.regs.rsi.toBitVec = x.at (x.a + x.p)
      rw [hsi, h13]
      unfold Mv.at
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.mul_add]
    · exact hm
    · have := ok.hp; show 5000 + x.p < 7000; omega

set_option maxHeartbeats 4000000 in
theorem r_q {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) (Post : MachineState → Prop) (C : Area) (i j n : Nat) :
    (cuts x F t0).Region Post (.q C i j n) := by
  xenter hk
  obtain ⟨hK, hw, h1, hi, hj, hcp, h8, hdi, h10, hsi, hcx, hdx⟩ := hpre
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := hw.hp
  obtain ⟨w1, w2⟩ := acc1 ok.acc (i := i) (by omega)
  obtain ⟨r1, r2⟩ := acc1 ok.acc (i := j) (by omega)
  have o1 := at_off (x := x) (i := i) (by omega)
  have o2 := at_off2 (x := x) (i := i) (by omega)
  have o3 := at_off (x := x) (i := j) (by omega)
  have o4 := at_off2 (x := x) (i := j) (by omega)
  have r1' := RdOK.of_wr r1
  have r2' := RdOK.of_wr r2
  have eq10 : s.regs.r10.toBitVec + 4#64 = x.at (j + 1) := by rw [h10]; exact at_add (by omega)
  have eqdi : s.regs.rdi.toBitVec + 4#64 = x.at (i + 1) := by rw [hdi]; exact at_add (by omega)
  rw [← h10] at o3 o4 r1' r2'
  rw [← hdi] at o1 o2 w1 w2
  xrun hk
  all_goals
    have eh : (C.hp.set ((s.regs.rdi.toBitVec - x.P).toNat / 4) (C.hp.getD ((s.regs.r10.toBitVec - x.P).toNat / 4) 0#32)).set
        ((s.regs.rdi.toBitVec + 4096#64 - x.P).toNat / 4) (C.hp.getD ((s.regs.r10.toBitVec + 4096#64 - x.P).toNat / 4) 0#32) =
        (C.copy i j).hp := by
      rw [copy_hp, o1, o2, o3, o4]
      simp only [Nat.mul_div_cancel_left _ (show 0 < 4 by decide)]
  · have hne : (s.regs.r10.toBitVec + 4#64 == s.regs.rsi.toBitVec) = false := by assumption
    have hn : 1 ≤ n := by
      refine Nat.pos_of_ne_zero fun h => ?_
      subst h
      rw [eq10, hsi] at hne; simp at hne
    xcut (.q (C.copy i j) (i + 1) (j + 1) n)
    · exact ⟨hK, hw.copy _ _, hn, by omega, by omega, hcp, h8, eqdi, eq10, by rw [hsi, show j + (n + 1) = j + 1 + n by omega], hcx, hdx⟩
    · exact mem_eq eh hm
    · show 5000 + n < 5000 + (n + 1); omega
  · have heq : s.regs.r10.toBitVec + 4#64 = s.regs.rsi.toBitVec := by assumption
    have hn : n = 0 := by
      rw [eq10, hsi] at heq
      have := at_inj (by omega) (by omega) heq
      omega
    subst hn
    xcut .f
    · exact ⟨hK, h8, hcx, hdx⟩
    · refine mem_eq (eh.trans ?_) hm
      rw [← hcp]; rfl

/-- What stands at `wm_run__disp` behind the moves. -/
def Done (x : Mv) (F : SepProp) (t0 : MachineData) (Post : MachineState → Prop) : Prop :=
  ∀ (s : MachineData) (m : DataMem), Same t0 s → s.regs.r13.toBitVec = x.at x.a' →
    m ⊨ X86WP.Heap.pointsToWords32 x.P x.A3.hp ∗ X86WP.Heap.pointsToWords32 x.B x.img.us ∗ F →
    Runs (Kraken.Labels.label! "wm_run__disp") { s with dmem := m } Post

set_option maxHeartbeats 4000000 in
theorem r_f {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) {Post : MachineState → Prop}
    (hd : Done x F t0 Post) : (cuts x F t0).Region Post .f := by
  xenter hk
  obtain ⟨hK, h8, hcx, hdx⟩ := hpre
  have hput := ok.put
  xrun hk stops ["wm_run__disp"]
  · have hz : s.regs.rcx.toBitVec = 0#64 := by assumption
    have hn : x.nf = 0 := by rw [← hcx, hz]; rfl
    rw [hn] at hput
    have h3 : x.A2 = x.A3 := by injection hput with h; injection h
    refine exit_runs (fun m hm => Runs.mono (hd _ m hK h8 ?_) (fun st h => Or.inl h))
    rw [← h3]; exact hm
  · have hz : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    have hn : x.nf ≠ 0 := by
      intro h
      have : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hcx, h]; rfl)
      rw [this] at hz; simp at hz
    xcut (.g x.A2 x.e' x.major x.nf)
    · exact ⟨hK, ok.w2, Nat.pos_of_ne_zero hn, ok.hnf, ok.he, hput, h8, by show s.regs.r12.toBitVec = _; rw [hK.2.2.2.2.2.1]; exact ok.r12, hcx, hdx⟩
    · exact hm
    · have := ok.hnf; have := ok.he; show x.nf < 4000; omega

set_option maxHeartbeats 4000000 in
theorem r_g {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) {Post : MachineState → Prop}
    (hd : Done x F t0 Post) (C : Area) (i : Nat) (mj : Handle) (n : Nat) : (cuts x F t0).Region Post (.g C i mj n) := by
  xenter hk
  obtain ⟨hK, hw, h1, hni, hi, hput, h13, hdi, hcx, hdx⟩ := hpre
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨f, a, hv, hput⟩ := putFields_inv hput
  have hl := hw.hp
  obtain ⟨-, ⟨hu1, hu2⟩, hl1, hl2, hl32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts ok.img hv
  have hu1' : x.img.us.getD (mj + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : x.img.us.getD (mj + 2) 0#32 = BitVec.ofNat 32 a := hu2
  obtain ⟨hf, ha, -, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids ok.img.wf hv
  have hB : s.regs.r15.toBitVec = x.B := by rw [hK.2.2.2.1]; exact ok.r15
  have har := ok.arena
  have edi : s.regs.rdi.toBitVec - 4#64 = x.at (i - 1) := by rw [hdi]; exact at_sub hi (by omega)
  obtain ⟨w1, w2⟩ := acc1 ok.acc (i := i - 1) (by omega)
  have o1 := at_off (x := x) (i := i - 1) (by omega)
  have hdx2 : s.regs.rdx.toBitVec.toNat + 2 < x.img.us.length := by rw [hdx]; omega
  rw [← hB] at har ⊢
  xrun hk
  simp only [edi]
  xrun hk stops ["wm_run__disp"]
  all_goals
    have eh : C.hp.set ((x.at (i - 1) - x.P).toNat / 4) (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) = (C.setH (i - 1) a).hp := by
      rw [o1, Nat.mul_div_cancel_left _ (show 0 < 4 by decide), hdx, hu2']; rfl
    have edx : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
      rw [hdx, hu1', BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · have hz : (s.regs.rcx.toBitVec == 1#64) = false := by assumption
    have hn : 1 ≤ n := by
      refine Nat.pos_of_ne_zero fun h => ?_
      subst h
      have : s.regs.rcx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hcx]; rfl)
      rw [this] at hz; simp at hz
    xcut (.g (C.setH (i - 1) a) (i - 1) f n)
    · refine ⟨hK, hw.setH _ _, hn, by omega, by omega, hput, h13, rfl, ?_, edx⟩
      show (s.regs.rcx.toBitVec - 1#64).toNat = n
      rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hB] at hm; exact mem_eq eh hm
    · show n < n + 1; omega
  · have heq : s.regs.rcx.toBitVec = 1#64 := by assumption
    have hn : n = 0 := by
      have := congrArg BitVec.toNat heq
      rw [hcx] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hn
    have h3 : C.setH (i - 1) a = x.A3 := by injection hput with h; injection h
    refine exit_runs (fun m hm => Runs.mono (hd _ m hK h13 ?_) (fun st h => Or.inl h))
    rw [← h3]; rw [hB] at hm; exact mem_eq eh hm

theorem moves_runs {k : Nat} (hk : XInfixAt code_wm_run k) {x : Mv} {F : SepProp} {t0 : MachineData} (ok : Ok x t0) {Post : MachineState → Prop}
    (hd : Done x F t0 Post) (l : Pl) {s : MachineData} (hp : (cuts x F t0).pre l s) (hm : (cuts x F t0).mem l s s.dmem) :
    Runs (Kraken.Labels.label! ((cuts x F t0).lab l)) s Post :=
  (cuts x F t0).runs_label (fun
    | .r C i j n => r_r hk ok Post C i j n
    | .pre => r_pre hk ok Post
    | .q C i j n => r_q hk ok Post C i j n
    | .f => r_f hk ok hd
    | .g C i mj n => r_g hk ok hd C i mj n) l rfl hp hm

end ConLecheX86.F2.Prove.Head.RecMoves
