import X86Arm.Place

/-!
# One directive: an instruction, a jump, a call or a return, in both placements at once
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label! ZeroSizePrefix)
open Kraken.AArch64 (XReg XRegOrXzr RegWidth MemWidth)
open Kraken.X64 (Reg64 Reg Width AddrExpr RegOrMem Operand Operation Effects undefined)

attribute [local instance] addr64

section
variable {L : LabelLive} {p : List (Live × XDir)} {bs : List (List ADir)}
variable [l : WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]

variable (bs) in
/-- The AArch64 program. -/
abbrev arm : AProg := bs.flatten

variable (p bs) in
/-- The address of the `k`-th directive in the x86-64 placement with the shift `c`. -/
def ax (c k : Nat) : Int64 := l.start + .ofNat (pos p bs c k)

variable (bs) in
/-- The address of the `k`-th block. -/
def aa (k : Nat) : Int64 := l.start + .ofNat (off bs k)

theorem aa_eq (k : Nat) : (arm bs).toExecutable.addrOf (idx bs k) = aa bs k := rfl

theorem ax_eq (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) {c : Nat} (hc : c ≤ 2)
    {k : Nat} (hk : k ≤ p.length) : (letI := placeWf h4 h h0 c hc; (prog p).toExecutable.addrOf k) = ax p bs c k := by
  show l.start + .ofNat _ = _
  unfold ax
  rw [← place_before h4 h h0 hc hk]; rfl

theorem ax_clean {c k : Nat} (h : liveAt p k = .none) : ax p bs c k = aa bs k := by
  unfold ax aa pos; rw [h, shift_none]; rfl

variable (p bs) in
/-- **Program counters that belong together**, in the two x86-64 placements and on AArch64: the same directive, or an
address of which nothing is known, where no flag is live. -/
inductive At : Live → Int64 → Int64 → Int64 → Prop
  | dir (k : Nat) : k ≤ p.length → At (liveAt p k) (ax p bs 1 k) (ax p bs 2 k) (aa bs k)
  | any (v : Int64) : At .none v v v

theorem At.clean {v1 v2 v3 : Int64} (h : At p bs .none v1 v2 v3) : v1 = v3 ∧ v2 = v3 := by
  generalize hf : Live.none = f at h
  cases h with
  | dir k _ => exact ⟨ax_clean hf.symm, ax_clean hf.symm⟩
  | any => exact ⟨rfl, rfl⟩

/-- The addresses of a label. -/
theorem label_at (h4 : Four bs.flatten) (h : trBlocks L p = some bs) (h0 : headLive p = .none) {n : Label} {f}
    (hn : L n = some f) : ∃ g, (g = f ∨ g = .none) ∧ At p bs g
      (letI := placeWf h4 h h0 1 (by omega); @Labels.label! (prog p).toExecutable.labels n)
      (letI := placeWf h4 h h0 2 (by omega); @Labels.label! (prog p).toExecutable.labels n)
      (@Labels.label! (arm bs).toExecutable.labels n) := by
  by_cases hm : n ∈ Program.labels (prog p)
  · obtain ⟨k, hk⟩ := labels_get hm
    obtain ⟨f', hp⟩ := prog_get hk
    have hlt := (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨b, hb, ht⟩ := (trBlocks_get h).2 k _ _ hp
    simp only [trDir] at ht
    split at ht
    · rename_i h1
      cases ht
      have e : f' = f := by rw [hn] at h1; exact (Option.some.inj h1.1).symm
      subst e
      refine ⟨f', .inl rfl, ?_⟩
      have a3 := label_addr (arm bs) (flatten_get (j := 0) hb rfl)
      have a1 := (letI := placeWf h4 h h0 1 (by omega); label_addr (prog p) hk).trans
        (ax_eq h4 h h0 (by omega) (Nat.le_of_lt hlt))
      have a2 := (letI := placeWf h4 h h0 2 (by omega); label_addr (prog p) hk).trans
        (ax_eq h4 h h0 (by omega) (Nat.le_of_lt hlt))
      rw [a1, a2, a3, ← liveAt_get hp]
      exact .dir k (Nat.le_of_lt hlt)
    · cases ht
  · refine ⟨.none, .inr rfl, ?_⟩
    have a3 := label_none (arm bs) (n := n) (by rw [labels_eq h]; exact hm)
    have a1 := (letI := placeWf h4 h h0 1 (by omega); label_none (prog p) hm)
    have a2 := (letI := placeWf h4 h h0 2 (by omega); label_none (prog p) hm)
    rw [a1, a2, a3]
    exact .any _

theorem sub_none (f : Live) : Live.sub .none f = true := by simp [Live.sub, Live.none]

theorem Rel.weaken {f g : Live} {s : XData} {a : AState} (h : Rel f s a) (hg : g.sub f = true) : Rel g s a :=
  ⟨h.reg, h.mem, h.fl.sub hg⟩

/-- The run on AArch64. -/
abbrev RunA (Rd Wr : Nat → Prop) (bs : List (List ADir))
    [Layout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]
    (post : Kraken.AArch64.MachineState → Prop) (t : Kraken.AArch64.MachineState) : Prop :=
  Eventually (stepA Rd Wr (ExecIn (arm bs)) (arm bs).toExecutable) post t

/-- What one step of both x86-64 runs, to `mid1` and `mid2`, means for AArch64. -/
def Next (Rd Wr : Nat → Prop) (p : List (Live × XDir)) (bs : List (List ADir))
    [WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten]
    (mid1 mid2 : Kraken.X64.MachineState → Prop) (t : AData) (v : Int64) : Prop :=
  ∃ g s' t' v1 v2 v3, At p bs g v1 v2 v3 ∧ Rel g s' (abs t') ∧ mid1 ⟨s', v1⟩ ∧ mid2 ⟨s', v2⟩ ∧
    ∀ post, RunA Rd Wr bs post ⟨t', v3⟩ → RunA Rd Wr bs post ⟨t, v⟩

variable {Rd Wr : Nat → Prop} {Ex1 Ex2 : Std.Rco Int64 → Prop} {mid1 mid2 : Kraken.X64.MachineState → Prop}

/-- The labels `l1` and `l2` of the x86-64 placements and `l3` of the AArch64 one belong together. -/
def LabAt (L : LabelLive) (p : List (Live × XDir)) (bs : List (List ADir))
    [WellFormedLayout (Instr := AInstr) (Const := Kraken.AArch64.ConstExpr) bs.flatten] (l1 l2 l3 : Labels) : Prop :=
  ∀ n f, L n = some f → ∃ g, (g = f ∨ g = .none) ∧
    At p bs g (@Labels.label! l1 n) (@Labels.label! l2 n) (@Labels.label! l3 n)

/-- One x86-64 directive between `lo` and `hi`. -/
def One (l : Labels) (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (mid : Kraken.X64.MachineState → Prop) (d : XDir)
    (lo hi : Int64) (s : XData) : Prop :=
  AllP Rd Wr Ex mid (d.interp s ⟨lo, hi⟩ (fun s' => .done ⟨s', hi⟩) (fun a s' => .done ⟨s', a⟩))

variable {l1 l2 : Labels} (hl : LabAt L p bs l1 l2 (arm bs).toExecutable.labels)

theorem LabAt.clean {l3} (hl : LabAt L p bs l1 l2 l3) {n : Label} (hn : L n = some .none) :
    @Labels.label! l1 n = @Labels.label! l3 n ∧ @Labels.label! l2 n = @Labels.label! l3 n := by
  obtain ⟨g, hg, ha⟩ := hl n _ hn
  have : g = .none := by simpa using hg
  subst this
  exact ha.clean

include hl

/-- The operations that `trOp` translates. -/
theorem op_next {m : Nat} {f : Live} {w : Width} {op : XOp w} (hlt : m < p.length) {c : List M}
    (hb : bs[m]? = some (c.map fun m => .instr m.arm))
    (hop : trOp (fun l => L l = some .none) f (liveAt p (m + 1)) op = some c)
    {s : XData} {t : AData} (hr : Rel f s (abs t))
    (x1 : One l1 Rd Wr Ex1 mid1 (.instr (.regular .W64 w op)) (ax p bs 1 m) (ax p bs 1 (m + 1)) s)
    (x2 : One l2 Rd Wr Ex2 mid2 (.instr (.regular .W64 w op)) (ax p bs 2 m) (ax p bs 2 (m + 1)) s) :
    Next Rd Wr p bs mid1 mid2 t (aa bs m) := by
  obtain ⟨s', a', i1, i2, i3⟩ := trOp_sim (A := @Labels.label! (arm bs).toExecutable.labels) op hop hr
    ⟨l1, fun n hn => (hl.clean (by simpa using hn)).1, _, _, _, _, _, x1.2⟩
  obtain ⟨t', rfl, r⟩ := run_steps (q := arm bs) (i := idx bs m) (fun j x hj => flatten_get hb (by simp [hj])) i1
  refine ⟨_, s', t', _, _, _, .dir (m + 1) hlt, i2, ?_, ?_, fun post hp => r post ?_⟩
  · exact @i3 l1 (fun n hn => (hl.clean (by simpa using hn)).1) _ _ _ _ _ _ _ x1.2
  · exact @i3 l2 (fun n hn => (hl.clean (by simpa using hn)).2) _ _ _ _ _ _ _ x2.2
  · have := idx_succ hb
    rw [List.length_map] at this
    rw [← this]; exact hp

theorem jcc_next {m : Nat} {f : Live} {w : Width} (hlt : m < p.length) {cc} {n : Label} {u c g}
    (hc : cond cc = some (u, c)) (hn : L n = some g) (hu : u.sub f = true) (hg : g.sub f = true)
    (hv : (liveAt p (m + 1)).sub f = true) (hb : bs[m]? = some [ins (.B_cond c (.label n))])
    {s : XData} {t : AData} (hr : Rel f s (abs t))
    (x1 : One l1 Rd Wr Ex1 mid1 (.instr (.regular .W64 w (.jcc cc n))) (ax p bs 1 m) (ax p bs 1 (m + 1)) s)
    (x2 : One l2 Rd Wr Ex2 mid2 (.instr (.regular .W64 w (.jcc cc n))) (ax p bs 2 m) (ax p bs 2 (m + 1)) s) :
    Next Rd Wr p bs mid1 mid2 t (aa bs m) := by
  have hq := flatten_get (j := 0) hb rfl
  have e : c.interp t.status = cc.interp s.status := cond_eq hc hr.fl hu
  have x1 := x1.2
  have x2 := x2.2
  simp only [Operation.interp] at x1 x2
  have st := fun post => stepA_at (q := arm bs) (Rd := Rd) (Wr := Wr) (post := post) (t := t) hq
  simp only [Kraken.AArch64.Instr.interp, Kraken.AArch64.Operation.interp, e] at st
  by_cases hs : cc.interp s.status = true
  · rw [if_pos hs] at x1 x2
    simp only [if_pos hs] at st
    obtain ⟨g', hg', ha⟩ := hl n g hn
    refine ⟨g', s, t, _, _, _, ha, hr.weaken ?_, x1, x2, fun post hp => st post ⟨⟨_, _, hq, rfl⟩, hp⟩⟩
    rcases hg' with rfl | rfl
    · exact hg
    · exact sub_none f
  · rw [if_neg hs] at x1 x2
    simp only [if_neg hs] at st
    refine ⟨_, s, t, _, _, _, .dir (m + 1) hlt, hr.weaken hv, x1, x2, fun post hp => st post ⟨⟨_, _, hq, rfl⟩, ?_⟩⟩
    have := idx_succ hb
    rw [Nat.add_zero]
    show RunA Rd Wr bs post ⟨t, (arm bs).toExecutable.addrOf (idx bs m + 1)⟩
    rw [show idx bs m + 1 = idx bs (m + 1) from this.symm]; exact hp

omit hl in
theorem ofInt_signed (x : BitVec 64) : Int64.ofInt x.toInt = .ofBitVec x := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofBitVec, BitVec.ofInt_toInt]

omit hl in
theorem Int64.add_sub (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

omit hl in
theorem rel_target {_ : Labels} (n : Label) (lo hi : Int64) :
    Int64.ofBitVec (hi + (Kraken.X64.ConstExpr.sub (.label n) .after_current_instruction).interp! ⟨lo, hi⟩).toBitVec =
      label! n := by
  rw [Int64.ofBitVec_toBitVec]
  exact Int64.add_sub _ _

theorem jmp_next {m : Nat} {f : Live} {w : Width} {n : Label} {g}
    (hn : L n = some g) (hg : g.sub f = true) (hb : bs[m]? = some [ins (.B (.label n))])
    {s : XData} {t : AData} (hr : Rel f s (abs t))
    (x1 : One l1 Rd Wr Ex1 mid1 (.instr (.regular .W64 w (.jmp (.rel (.sub (.label n) .after_current_instruction)))))
      (ax p bs 1 m) (ax p bs 1 (m + 1)) s)
    (x2 : One l2 Rd Wr Ex2 mid2 (.instr (.regular .W64 w (.jmp (.rel (.sub (.label n) .after_current_instruction)))))
      (ax p bs 2 m) (ax p bs 2 (m + 1)) s) :
    Next Rd Wr p bs mid1 mid2 t (aa bs m) := by
  have hq := flatten_get (j := 0) hb rfl
  have x1 := x1.2
  have x2 := x2.2
  simp only [Operation.interp, Kraken.X64.RelRegOrMem.interp, rel_target] at x1 x2
  obtain ⟨g', hg', ha⟩ := hl n g hn
  refine ⟨g', s, t, _, _, _, ha, hr.weaken ?_, x1, x2,
    fun post hp => stepA_at (q := arm bs) (t := t) hq ⟨⟨_, _, hq, rfl⟩, hp⟩⟩
  rcases hg' with rfl | rfl
  · exact hg
  · exact sub_none f

theorem call_next (h4 : Four bs.flatten) {m : Nat} {f : Live} {w : Width} (hlt : m < p.length) {n : Label} {g}
    (hn : L n = some g) (hg : g.sub f = true) (hv : liveAt p (m + 1) = .none)
    (hb : bs[m]? = some
      [ins (.ADR (xr _ .X30) (.int64 12)), .instr (M.push (.reg .X30) (gpr .rsp)).arm, ins (.BL (.label n))])
    {s : XData} {t : AData} (hr : Rel f s (abs t))
    (x1 : One l1 Rd Wr Ex1 mid1 (.instr (.regular .W64 w (.call (.rel (.sub (.label n) .after_current_instruction)))))
      (ax p bs 1 m) (ax p bs 1 (m + 1)) s)
    (x2 : One l2 Rd Wr Ex2 mid2 (.instr (.regular .W64 w (.call (.rel (.sub (.label n) .after_current_instruction)))))
      (ax p bs 2 m) (ax p bs 2 (m + 1)) s) :
    Next Rd Wr p bs mid1 mid2 t (aa bs m) := by
  have hq0 := flatten_get (j := 0) hb rfl
  have hq1 := flatten_get (j := 1) hb rfl
  have hq2 := flatten_get (j := 2) hb rfl
  have x1 := x1.2
  have x2 := x2.2
  simp only [Operation.interp, Kraken.X64.RelRegOrMem.interp, rel_target, allP_store, ax_clean hv] at x1 x2
  obtain ⟨⟨q2, q3⟩, x1⟩ := x1
  obtain ⟨_, x2⟩ := x2
  let ad : BitVec 64 := s.regs.get64 .rsp - 8
  let ra : BitVec 64 := (aa bs (m + 1)).toBitVec
  let t1 : AData := { t with regs := t.regs.setRegOrZr (xr .W64 .X30) ra }
  have ht1 : abs t1 = (abs t).set .X30 ra := setZr t .W64 (.reg .X30) ra
  have hreg (q : Reg64) : (abs t1).reg (gpr q) = s.regs.get64 q := by
    rw [ht1, set_other _ _ (by cases q <;> decide)]; exact hr.reg q
  obtain ⟨t2, ht, r⟩ := run_steps (q := arm bs) (i := idx bs m + 1) (c := [M.push (.reg .X30) (gpr .rsp)]) (t := t1)
    (Rd := Rd) (Wr := Wr)
    (a := { (abs t1).set (gpr .rsp) ad with mem := Mem.storeInt s.dmem ad 8 ra.toInt })
    (fun j x hj => by cases j <;> simp at hj; subst hj; exact hq1)
    ⟨_, ⟨by rw [hreg]; exact q2, by rw [hreg]; exact hr.mem ▸ q3, by
      have : (abs t1).get (.reg .X30) = ra := by rw [ht1]; exact set_same ..
      rw [hreg, this]
      exact congrArg (fun x => AState.mk _ _ (Mem.storeInt x _ _ _)) hr.mem.symm⟩, rfl⟩
  let t3 : AData := { t2 with regs := t2.regs.setRegOrZr (xr .W64 .X30) ra }
  have ht3 : abs t3 = (abs t2).set .X30 ra := setZr t2 .W64 (.reg .X30) ra
  obtain ⟨g', hg', ha⟩ := hl n g hn
  have e3 := idx_succ hb
  -- the two ways in which the return address is computed
  have o1 := size_eq (arm bs) hq0
  have o2 := size_eq (arm bs) hq1
  have o3 := size_eq (arm bs) hq2
  have z1 : l.size (idx bs m + 0) = 4 := by unfold Layout.size; rw [hq0]; exact h4 _ _ hq0
  have z2 : l.size (idx bs m + 1) = 4 := by unfold Layout.size; rw [hq1]; exact h4 _ _ hq1
  have z3 : l.size (idx bs m + 2) = 4 := by unfold Layout.size; rw [hq2]; exact h4 _ _ hq2
  have r1 : BitVec.ofInt 64 ((aa bs m).toInt + (12 : Int64).toInt) = ra := by
    rw [BitVec.ofInt_add, ofInt_int64, ofInt_int64]
    show _ = (aa bs (m + 1)).toBitVec
    have : off bs (m + 1) = off bs m + 12 := by
      unfold off; rw [e3]
      show _ = (arm bs).toExecutable.sizeBefore (idx bs m + 0) + 12
      show (arm bs).toExecutable.sizeBefore (idx bs m + 2 + 1) = _
      rw [o3, z3, o2, z2, o1, z1]
    unfold aa
    rw [this]
    simp [BitVec.add_assoc]
  have r2 : BitVec.ofInt 64 ((arm bs).toExecutable.addrOf (idx bs m + 2 + 1)).toInt = ra := by
    rw [ofInt_int64]
    show ((arm bs).toExecutable.addrOf (idx bs m + 3)).toBitVec = ((arm bs).toExecutable.addrOf (idx bs (m + 1))).toBitVec
    rw [e3]; rfl
  refine ⟨g', { s with regs := s.regs.set64 .rsp ad, dmem := Mem.storeInt s.dmem ad 8 ra.toInt }, t3, _, _, _, ha,
    ⟨fun q => ?_, ?_, ?_⟩, x1, x2, fun post hp => ?_⟩
  · show (abs t3).reg _ = (s.regs.set64 .rsp ad).get64 q
    rw [ht3, set_other _ _ (by cases q <;> decide), ht]
    show ((abs t1).set (gpr .rsp) ad).reg (gpr q) = _
    rw [xget_set]
    split
    · subst q; exact set_same ..
    · rename_i hq; rw [set_other _ _ fun h => hq (gpr_inj.mp h)]; exact hreg q
  · show (abs t3).mem = _
    rw [ht3]
    show (abs t2).mem = _
    rw [ht]
  · have hfl : FRel f s.status (abs t3).fl := by
      rw [ht3]
      show FRel f _ (abs t2).fl
      rw [ht]
      exact hr.fl
    rcases hg' with rfl | rfl
    · exact hfl.sub hg
    · exact frel_none _ _
  · refine stepA_at (q := arm bs) (t := t) hq0 ⟨⟨_, _, hq0, rfl⟩, ?_⟩
    show RunA Rd Wr bs post ⟨{ t with regs := t.regs.setRegOrZr (xr .W64 .X30) (BitVec.ofInt 64 ((aa bs m).toInt + (12 : Int64).toInt)) }, _⟩
    rw [r1]
    refine r post (stepA_at (q := arm bs) hq2 ⟨⟨_, _, hq2, rfl⟩, ?_⟩)
    show RunA Rd Wr bs post ⟨{ t2 with regs := t2.regs.setRegOrZr (xr .W64 .X30) (BitVec.ofInt 64 ((arm bs).toExecutable.addrOf (idx bs m + 2 + 1)).toInt) }, _⟩
    rw [r2]
    exact hp

omit hl in
theorem ret_next {m : Nat} {f : Live} {w : Width} (hb : bs[m]? = some [.instr (M.pop .X30 (gpr .rsp)).arm, ins (.RET (xr _ .X30))])
    {s : XData} {t : AData} (hr : Rel f s (abs t))
    (x1 : One l1 Rd Wr Ex1 mid1 (.instr (.regular .W64 w .ret)) (ax p bs 1 m) (ax p bs 1 (m + 1)) s)
    (x2 : One l2 Rd Wr Ex2 mid2 (.instr (.regular .W64 w .ret)) (ax p bs 2 m) (ax p bs 2 (m + 1)) s) :
    Next Rd Wr p bs mid1 mid2 t (aa bs m) := by
  have hq0 := flatten_get (j := 0) hb rfl
  have hq1 := flatten_get (j := 1) hb rfl
  have x1 := x1.2
  have x2 := x2.2
  simp only [Operation.interp, allP_load] at x1 x2
  obtain ⟨⟨q2, q3⟩, x1⟩ := x1
  obtain ⟨_, x2⟩ := x2
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp q3
  let ad : BitVec 64 := s.regs.get64 .rsp
  have hv' : memVal s.dmem ad .W64 = BitVec.ofInt 64 v := by
    have hv : Mem.loadInt s.dmem ad 8 = some v := hv
    simp [memVal, hv]
  obtain ⟨t', ht, r⟩ := run_steps (q := arm bs) (i := idx bs m) (c := [M.pop .X30 (gpr .rsp)]) (t := t) (Rd := Rd) (Wr := Wr)
    (a := (((abs t).set (gpr .rsp) (ad + 8)).set .X30 (.ofInt 64 v)))
    (fun j x hj => by cases j <;> simp at hj; subst hj; exact hq0)
    ⟨_, ⟨by rw [hr.reg]; exact q2, v, by rw [hr.reg, hr.mem]; exact hv, by rw [hr.reg]⟩, rfl⟩
  refine ⟨.none, _, t', _, _, _, .any _, ?_, x1, x2, fun post hp => r post (stepA_at (q := arm bs) hq1
    ⟨⟨_, _, hq1, rfl⟩, ?_⟩)⟩
  · rw [ht]
    refine ⟨fun q => ?_, hr.mem, ⟨by simp [Live.none], by simp [Live.none], by simp [Live.none], by simp [Live.none]⟩⟩
    show (((abs t).set (gpr .rsp) _).set .X30 _).reg (gpr q) = (s.regs.set64 .rsp (ad + 8)).get64 q
    rw [set_other _ _ (by cases q <;> decide), xget_set]
    split
    · subst q; exact set_same ..
    · rename_i hq; rw [set_other _ _ fun h => hq (gpr_inj.mp h)]; exact hr.reg q
  · have e : (abs t').reg .X30 = .ofInt 64 v := by rw [ht]; exact set_same ..
    have e2 : Int64.ofInt (t'.regs.getRegOrZr (xr .W64 .X30)).signed = .ofBitVec (memVal s.dmem ad .W64) := by
      rw [hv', ← e, BitVec.signed, show t'.regs.getRegOrZr (xr .W64 .X30) = (abs t').reg .X30 from
        (getZr t' .W64 (.reg .X30)).trans (gw64 ..)]
      exact ofInt_signed ((abs t').reg .X30)
    show AllP _ _ _ _ (Kraken.Effects.done ⟨t', Int64.ofInt (t'.regs.getRegOrZr (xr .W64 .X30)).signed⟩)
    rw [e2]; exact hp

end

end X86Arm
