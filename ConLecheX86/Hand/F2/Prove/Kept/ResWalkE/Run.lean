import X86WP.Loop.Tactic
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Arm
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

inductive Cut
  | set
  | two (f a : Nat)
  | lt (ty w b : Nat)
  | one (c : Nat)
  | proj (sn i e : Nat)
  | const (c us : Nat)
  | nat (w : Nat)
  | str (w : Nat)
  | leaf (vis : HSet) (us : List (BitVec 32))
  | k1 (f a : Nat) (vis : HSet) (us : List (BitVec 32))
  | l1 (ty w b : Nat) (vis : HSet) (us : List (BitVec 32))
  | l2 (ty w b : Nat) (vis0 vis : HSet) (us : List (BitVec 32))
  | mark (vis : HSet) (us : List (BitVec 32))
  | no (vis : HSet) (us : List (BitVec 32))

variable [XHost]

/-- The registers at the entry's stack pointer: the dispatch writes `rcx` alone. -/
structure EntR (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rdi : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec
  df : s.df = false
  rdx : s.regs.rdx = t.regs.rdx
  rax : s.regs.rax.toBitVec = 1#64

def Marks (x : RArgs) (vis : HSet) (us : List (BitVec 32)) : Prop := ArenaOK2 { x.st with res := vis } us ∧ FreshW x.st x.us us

/-- The memory at the entry's stack pointer. -/
def OutMem (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws t.regs.rsp.toBitVec ∗ R)

def cuts (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .set => "res_walk_set" | .two .. => "res_walk_set__two" | .lt .. => "res_walk_set__let" | .one .. => "res_walk_set__fvar" | .proj .. => "res_walk_set__proj"
    | .const .. => "res_walk_set__const" | .nat .. => "res_walk_set__nat" | .str .. => "res_walk_set__str" | .leaf .. => "res_walk_set__leaf"
    | .k1 .. => "res_walk_set__k1" | .l1 .. => "res_walk_set__l1" | .l2 .. => "res_walk_set__l2" | .mark .. => "res_walk_set__mark" | .no .. => "res_walk_set__no"
  pre
    | .set => fun s => s.regs = t.regs ∧ SetPre n x R ra t ∧ s.df = false
    | .two f a => fun s => EntR t s ∧ Static n x t ∧ (∃ v, x.st.viewE? x.h = some v ∧ Bin v f a) ∧ f < x.h ∧ a < x.h ∧ (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        x.us.getD (x.h + 1) 0#32 = BitVec.ofNat 32 f ∧ x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 a
    | .lt ty w b => fun s => EntR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.letE ty w b) ∧ ty < x.h ∧ w < x.h ∧ b < x.h ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 ty ∧ x.us.getD (x.h + 3) 0#32 = BitVec.ofNat 32 w ∧ x.us.getD (x.h + 6) 0#32 = BitVec.ofNat 32 b
    | .one c => fun s => EntR t s ∧ Static n x t ∧ c < x.h ∧ x.h + 6 ≤ x.us.length ∧ (x.st.decodeE c).isSome ∧ x.us.getD (x.h + 3) 0#32 = BitVec.ofNat 32 c ∧
        (∀ vis', Kid x c x.vis = some (true, vis') → RwRes x true (vis'.insert x.h)) ∧ (∀ vis', Kid x c x.vis = some (false, vis') → RwRes x false vis')
    | .proj sn i e => fun s => EntR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.proj sn i e) ∧ e < x.h ∧ sn < x.h ∧ (x.st.decodeN sn).isSome ∧ (x.st.decodeE e).isSome ∧
        x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 sn ∧ x.us.getD (x.h + 3) 0#32 = BitVec.ofNat 32 e
    | .const c us => fun s => EntR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.const c us) ∧ c < x.h ∧ (x.st.decodeN c).isSome ∧ x.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 c
    | .nat w => fun s => EntR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.natLit w)
    | .str w => fun s => EntR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.strLit w) ∧ x.us.getD (x.h + 3) 0#32 = (if w < byteMark then 0#32 else 1#32)
    | .leaf vis us => fun s => EntR t s ∧ Static n x t ∧ RwRes x true (vis.insert x.h) ∧ Marks x vis us
    | .k1 f a vis us => fun s => ArmR t s ∧ Static n x t ∧ (∃ v, x.st.viewE? x.h = some v ∧ Bin v f a) ∧ f < x.h ∧ a < x.h ∧ (x.st.decodeE a).isSome ∧
        us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 a ∧ Kid x f x.vis = some (true, vis) ∧ Marks x vis us
    | .l1 ty w b vis us => fun s => ArmR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.letE ty w b) ∧ ty < x.h ∧ w < x.h ∧ b < x.h ∧ (x.st.decodeE w).isSome ∧ (x.st.decodeE b).isSome ∧
        us.getD (x.h + 3) 0#32 = BitVec.ofNat 32 w ∧ us.getD (x.h + 6) 0#32 = BitVec.ofNat 32 b ∧ Kid x ty x.vis = some (true, vis) ∧ Marks x vis us
    | .l2 ty w b vis0 vis us => fun s => ArmR t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.letE ty w b) ∧ ty < x.h ∧ w < x.h ∧ b < x.h ∧ (x.st.decodeE b).isSome ∧
        us.getD (x.h + 6) 0#32 = BitVec.ofNat 32 b ∧ Kid x ty x.vis = some (true, vis0) ∧ Kid x w vis0 = some (true, vis) ∧ Marks x vis us
    | .mark vis us => fun s => ArmR t s ∧ Static n x t ∧ RwRes x true (vis.insert x.h) ∧ Marks x vis us
    | .no vis us => fun s => Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ s.regs.rdx = t.regs.rdx ∧ RwRes x false vis ∧ Marks x vis us
  mem
    | .set | .two .. | .lt .. | .one .. | .proj .. | .const .. | .nat .. | .str .. => fun _ => Satisfies (OutMem x R ra t x.us)
    | .no _ us | .leaf _ us => fun _ => Satisfies (OutMem x R ra t us)
    | .k1 _ _ _ us | .l1 _ _ _ _ us | .l2 _ _ _ _ _ us | .mark _ us => fun _ => Satisfies (ArmMem x R ra t us)
  meas
    | .set => fun _ => 6
    | .two .. | .lt .. | .proj .. | .const .. | .nat .. | .str .. => fun _ => 5
    | .leaf .. => fun _ => 0
    | .one .. => fun _ => 4
    | .k1 .. | .l1 .. => fun _ => 3
    | .l2 .. => fun _ => 2
    | .mark .. | .no .. => fun _ => 1

theorem r_no (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (vis : HSet) (us : List (BitVec 32)) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.no vis us) := by
  intro s hpre m hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpre
  exact Runs.done (.inl (.inr (.inl ⟨rfl, h1, h2, h3, vis, us, h4, h5.1, h5.2, hm⟩)))

set_option maxHeartbeats 1000000 in
/-- **The node is resolved**: its own bit is cleared. -/
theorem r_mark {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (vis : HSet) (us : List (BitVec 32)) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.mark vis us) := by
  xenter hk
  obtain ⟨hs, hst, hres, har, hfw⟩ := hpre
  obtain ⟨v, hv⟩ := viewE_of_decodeE hst.dec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hwf := hst.wf
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; lia
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  simp only [Handle] at hs1 hs2
  have hwl : us.length = x.us.length := hfw.1
  have hcap32 : us.length ≤ 2 ^ 32 := by lia
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ := hs
  have hW : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15, hwl]; exact hst.wrB
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := hW
  have hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hst.lim hst.ge
  have hst16 := hst.stk.guard (slack := 16) hlo
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hR : RdOK s.regs.rsp.toBitVec 16 := by
    rw [hrs]
    exact hst16.1.within (by
      rw [show t.regs.rsp.toBitVec - 8#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      decide)
  have hdi := hst.rdi
  try simp only [Handle] at hdi
  have hix : t.regs.rdi.toBitVec.toNat < us.length := by lia
  have hback := armMem_back (x := x) (R := R) (ra := ra) (t := t) (ws := us.set x.h (us.getD x.h 0#32 &&& ~~~1024#32)) hlo
  show wpS _ _ _ _ (Satisfies (ArmMem x R ra t us))
  unfold ArmMem rwCells
  rw [ht8, ← h14, ← h15]
  xrun hk
  xcut (.leaf vis us)
  · exact ⟨⟨by rw [ht8], hbx, hbp, h12, h13, h14, h15, rfl, hdf, hdx, hax⟩, hst, hres, har, hfw⟩
  · have hb := armMem_back (x := x) (R := R) (ra := ra) (t := t) (ws := us) hlo
    refine Satisfies.mono hb ?_
    unfold ArmMem rwCells
    rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm

/-- The arena's words behind the marks: their number and its bound. -/
theorem units_of {n : Nat} {x : RArgs} {t : MachineData} {vis : HSet} {us : List (BitVec 32)} (hst : Static n x t) (h : Marks x vis us) :
    us.length = x.us.length ∧ us.length ≤ 2 ^ 32 := by
  have h1 : x.us.length = x.st.cap := hst.ar.len
  have h2 := hst.wf.cap_le
  exact ⟨h.2.1, by rw [h.2.1]; lia⟩

/-- The node has three units at least. -/
theorem node_room {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {v : NodeE} (hv : x.st.viewE? x.h = some v) : x.h + 3 ≤ x.us.length := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · lia
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; lia
  obtain ⟨hs1, hs2⟩ := hst.wf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  simp only [Handle] at hs1 hs2 ⊢
  lia

/-- A let has eight units. -/
theorem let_room {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {ty w b : Nat} (hv : x.st.viewE? x.h = some (.letE ty w b)) : x.h + 8 ≤ x.us.length := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw8 : ent.node.units = 8 := by rw [hentv]; rfl
  obtain ⟨hs1, hs2⟩ := hst.wf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  simp only [Handle] at hs1 hs2 ⊢
  lia

/-- The marks keep a let's third word. -/
theorem let_unit {n : Nat} {x : RArgs} {t : MachineData} (hst : Static n x t) {ty w b : Nat} (hv : x.st.viewE? x.h = some (.letE ty w b)) {us : List (BitVec 32)}
    (hf : FreshW x.st x.us us) : us.getD (x.h + 6) 0#32 = x.us.getD (x.h + 6) 0#32 := by
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  have hw8 : ent.node.units = 8 := by rw [hentv]; rfl
  exact hf.keep hst.wf hent (by simp only [Handle]; lia) (by simp only [Handle]; lia)

/-- The two words of the frame may be read; the node; the room. -/
theorem frame_of {n : Nat} {x : RArgs} {t s : MachineData} (hst : Static n x t) (hs : ArmR t s) :
    RdOK s.regs.rsp.toBitVec 16 ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by
  have hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hst.lim hst.ge
  refine ⟨?_, hst.rdi, hlo⟩
  rw [hs.rsp]
  exact (hst.stk.guard (slack := 16) hlo).1.within (by
    rw [show t.regs.rsp.toBitVec - 8#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide)

theorem kid_bit {x : RArgs} {vis : HSet} {us : List (BitVec 32)} (h : Marks x vis us) {c : Handle} (hdc : (x.st.decodeE c).isSome = true) :
    (us.getD c 0#32 &&& 1024#32 = 0#32) ↔ vis.contains c = true := by
  obtain ⟨vc, hvc⟩ := viewE_of_decodeE hdc
  obtain ⟨entc, hentc, _⟩ := nodes_of_viewE hvc
  exact nres_clear2 (h.1.node c entc hentc).1

set_option maxHeartbeats 1000000 in
/-- **The second child of an application, a lambda, an arrow.** -/
theorem r_k1 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (vis : HSet)
    (us : List (BitVec 32)) : (cuts n x R ra t).Region (SetOut x R ra t) (.k1 f a vis us) := by
  xenter hk
  obtain ⟨hs, hst, ⟨v, hv, hbin⟩, hf, ha, hda, hu, hkf, hmk⟩ := hpre
  have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x f x.vis) fun vis => seqW (Kid x a vis) fun vis => some (true, vis.insert x.h) :=
    crGo_bin (st := { x.st with res := {} }) hst.new hv hbin hf ha
  have hyes : ∀ vis', Kid x a vis = some (true, vis') → RwRes x true (vis'.insert x.h) := fun vis' h => by
    unfold RwRes; rw [hrw, hkf, seqW_true, h, seqW_true]
  have hno : ∀ vis', Kid x a vis = some (false, vis') → RwRes x false vis' := fun vis' h => by unfold RwRes; rw [hrw, hkf, seqW_true, h, seqW_false]
  have hbit := kid_bit hmk hda
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hR, hdi, hlo⟩ := frame_of hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15, hmk.2.1]; exact hst.wrB
  have hh3 := node_room hst hv
  try simp only [Handle] at hh3 ha
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hix : t.regs.rdi.toBitVec.toNat + 2 < us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = a := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  show wpS _ _ _ _ (Satisfies (ArmMem x R ra t us))
  unfold ArmMem rwCells
  rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  clear hu
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.mark vis us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, hyes vis (crGo_vis (hbit.1 hz)), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : vis.contains a = false := by
      cases hc : vis.contains a
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hda hnc hmk.1 hmk.2 (fun st h => .inl h) hno ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.mark vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, hyes vis' h1, h2, h3⟩
    · exact hm

set_option maxHeartbeats 1000000 in
/-- **A let's value.** -/
theorem r_l1 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) (vis : HSet)
    (us : List (BitVec 32)) : (cuts n x R ra t).Region (SetOut x R ra t) (.l1 ty w b vis us) := by
  xenter hk
  obtain ⟨hs, hst, hv, hty, ha, hb, hda, hdb, hu, hub, hkf, hmk⟩ := hpre
  have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x ty x.vis) fun vis => seqW (Kid x w vis) fun vis => seqW (Kid x b vis) fun vis =>
      some (true, vis.insert x.h) := crGo_let (st := { x.st with res := {} }) hst.new hv hty ha hb
  have hno : ∀ vis', Kid x w vis = some (false, vis') → RwRes x false vis' := fun vis' h => by unfold RwRes; rw [hrw, hkf, seqW_true, h, seqW_false]
  have hbit := kid_bit hmk hda
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hR, hdi, hlo⟩ := frame_of hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15, hmk.2.1]; exact hst.wrB
  have hh3 := let_room hst hv
  try simp only [Handle] at hh3 ha
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hix : t.regs.rdi.toBitVec.toNat + 3 < us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (t.regs.rdi.toBitVec.toNat + 3) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = w := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  show wpS _ _ _ _ (Satisfies (ArmMem x R ra t us))
  unfold ArmMem rwCells
  rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  clear hu
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.l2 ty w b vis vis us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, hv, hty, ha, hb, hdb, hub, hkf, crGo_vis (hbit.1 hz), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : vis.contains w = false := by
      cases hc : vis.contains w
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hda hnc hmk.1 hmk.2 (fun st h => .inl h) hno ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.l2 ty w b vis vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, hv, hty, ha, hb, hdb, (let_unit hst hv h3).trans ((let_unit hst hv hmk.2).symm.trans hub), hkf, h1, h2, h3⟩
    · exact hm

set_option maxHeartbeats 1000000 in
/-- **A let's body**, its last child. -/
theorem r_l2 {k : Nat} (hk : XInfixAt code k) (n : Nat) (hih : ∀ m, m < n → SetRuns m) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) (vis0 vis : HSet)
    (us : List (BitVec 32)) : (cuts n x R ra t).Region (SetOut x R ra t) (.l2 ty w b vis0 vis us) := by
  xenter hk
  obtain ⟨hs, hst, hv, hty, hw, ha, hda, hu, hk0, hkf, hmk⟩ := hpre
  have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x ty x.vis) fun vis => seqW (Kid x w vis) fun vis => seqW (Kid x b vis) fun vis =>
      some (true, vis.insert x.h) := crGo_let (st := { x.st with res := {} }) hst.new hv hty hw ha
  have hyes : ∀ vis', Kid x b vis = some (true, vis') → RwRes x true (vis'.insert x.h) := fun vis' h => by
    unfold RwRes; rw [hrw, hk0, seqW_true, hkf, seqW_true, h, seqW_true]
  have hno : ∀ vis', Kid x b vis = some (false, vis') → RwRes x false vis' := fun vis' h => by unfold RwRes; rw [hrw, hk0, seqW_true, hkf, seqW_true, h, seqW_false]
  have hbit := kid_bit hmk hda
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  obtain ⟨hR, hdi, hlo⟩ := frame_of hst hs
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15, hmk.2.1]; exact hst.wrB
  have hh3 := let_room hst hv
  try simp only [Handle] at hh3 ha
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hix : t.regs.rdi.toBitVec.toNat + 6 < us.length := by lia
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (us.getD (t.regs.rdi.toBitVec.toNat + 6) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = b := by rw [← hC, hdi]; exact rd_unit64 hu (by lia)
  have hixC : C.toNat < us.length := by lia
  have hmf : ∀ mm : Mem 64, mm ⊨ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.rdi.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R) → mm ⊨ ArmMem x R ra t us := by
    intro mm hm
    unfold ArmMem rwCells
    rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  show wpS _ _ _ _ (Satisfies (ArmMem x R ra t us))
  unfold ArmMem rwCells
  rw [ht8, ← h14, ← h15, show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  clear hu
  xstep 3
  rw [hC]
  xrun hk
  ·
    rename_i hz
    rw [hCn] at hz
    xcut (.mark vis us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩, hst, hyes vis (crGo_vis (hbit.1 hz)), hmk⟩
    · exact hmf _ (by xsep hm)
  ·
    rename_i hz
    have hnc : vis.contains b = false := by
      cases hc : vis.contains b
      · rfl
      · rw [hCn] at hz; exact absurd (hbit.2 hc) (beq_eq_false_iff_ne.mp hz)
    refine X86WP.wpS_conseq (M' := Satisfies (ArmMem x R ra t us)) (fun mm hm => hmf mm (by xsep hm))
      (wpS_callKid hih hst hda hnc hmk.1 hmk.2 (fun st h => .inl h) hno ⟨hrs, hbx, hbp, h12, h13, h14, h15, hdf, hdx, hax⟩ hCn ?_)
    intro s' vis' us' h1 h2 h3 hs'
    xrun hk
    xcut (.mark vis' us')
    · exact ⟨⟨hs'.rsp, hs'.rbx, hs'.rbp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df, hs'.rdx, hs'.rax⟩, hst, hyes vis' h1, h2, h3⟩
    · exact hm

end ConLecheX86.F2.Prove.Kept.Fresh.E
