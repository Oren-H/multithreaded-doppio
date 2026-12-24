import ConLecheX86.F2.Prove.F7.Moved.MoveSides
import ConLecheX86.F2.Prove.F7.Moved.MoveEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)
open ConLecheX86.F2.Prove.Ctx (AtC rdC rd_in cwd)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (live_facts)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The second look from its first call on, and the text behind it. -/
def b_again : Program := ⸨prog|
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl %ebp, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl 20(%r15,%r8,4), %r12d
  shlq $32, %r12
  orq %rsi, %r12
  movl %ebx, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  movl %ebp, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  shlq $32, %rax
  orq %rbx, %rax⸩

/-- The variable's place and the first variable of its type, and the text behind them. -/
def b_table : Program := ⸨prog|
  movl 20(%r15,%r8,4), %eax
  cmpq 3672(%r14), %rax
  jae mq_move__shut
  shlq $4, %rax
  cmpl %r8d, 277872640(%r14,%rax)
  jne mq_move__shut
  movl 277872644(%r14,%rax), %ecx
  cmpq 3672(%r14), %rcx
  jae mq_move__shut
  shlq $4, %rcx
  movl 277872640(%r14,%rcx), %esi
  testl %esi, %esi
  je mq_move__shut
  cmpl $1073741824, 8(%r15,%rsi,4)
  jne mq_move__shut
  movl 12(%r15,%rsi,4), %ecx
  cmpl %ecx, 12(%r15,%r8,4)
  jne mq_move__shut
  movq %r12, %r9
  movl %ebx, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl %ebp, %edi
  callq mq_walk
  testl %eax, %eax
  jne mq_move__shut
  movl 20(%r15,%r8,4), %r12d
  shlq $32, %r12
  orq %rsi, %r12
  movl %ebx, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %ebx
  movl %ebp, %edi
  movq %r12, %rsi
  shrq $32, %rsi
  movl $1, %edx
  callq ctx_close
  movl %eax, %edi
  movl %r12d, %esi
  xorl %edx, %edx
  callq inst1_m
  shlq $32, %rax
  orq %rbx, %rax⸩

variable [XHost] {W : KView} {hs : W.Stk} (hc : W.CtxR hs) {k : Nat} (hk : XInfixAt moveCode k) (nm : Nat) (y : KArgs (KView.withEnv W) MA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- What holds of the machine and the call all through a try. -/
structure Lk (nm : Nat) (s : MachineData) : Prop where
  r14 : s.regs.r14.toBitVec = y.S
  r15 : s.regs.r15.toBitVec = y.B
  lo : y.lo.toNat + 32776 ≤ s.regs.rsp.toBitVec.toNat
  wr : WrOK (s.regs.rsp.toBitVec - 32776#64) 32776
  wS : WrOK y.S 4096
  rB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length)
  wT : RdOK (y.S + 277872640#64) (4 * 262144)

theorem lk_of {s : MachineData} (hc : W.CtxR hs) (hnm : 32840 ≤ nm) (he : Ent y t nm) (hr : TryR y t s) : Lk y nm s := by
  obtain ⟨⟨h14, h15, -, hrep, -, -, -, hneed⟩, ⟨hacc, -, harea⟩, -⟩ := he
  have hneed' : y.lo.toNat + nm ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hrl := t.regs.rsp.toBitVec.isLt
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hr.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h1 := (StackArea.guard (slack := 32800) harea (show y.lo.toNat + 32800 ≤ t.regs.rsp.toBitVec.toNat by lia)).2
  have hBs : s.regs.r15.toBitVec = y.B := by rw [hr.r15]; exact h15
  exact ⟨by rw [hr.r14]; exact h14, hBs, by lia, by rw [hr.rsp]; exact h1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hacc.1.1, by rw [hBs]; exact hacc.1.2.1, by rw [← (hc.tab hrep.2.2.2.2).len]; exact hc.acc hacc.2.2.2.2⟩

/-- The memory of a try beside the stack's area and the arena. -/
def lookF (S : BitVec 64) (p : BitVec 32) (g c : BitVec 64) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 y.x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 y.x.img.limit) ∗
    ((S + 3672#64) ↦₆₄ hc.top y.x.kept) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) (hc.ws y.x.kept) ∗ ((S + 3744#64) ↦₃₂ p) ∗ ((S + 3824#64) ↦₆₄ g) ∗
    ((S + 3832#64) ↦₆₄ c) ∗ restM hc S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ SavedM ra t ∗ R

theorem tryM_look (p : BitVec 32) (g c : BitVec 64) : TryM hc y R ra t p g c =
    memRegion y.lo ((t.regs.rsp.toBitVec - 24#64).toNat - y.lo.toNat) ∗ (X86WP.Heap.pointsToWords32 y.B y.x.img.us ∗ lookF hc y R ra t y.S p g c) := by
  unfold TryM cellsM lookF
  ac_rfl

/-! ## The model's answers behind the first look -/

/-- The credit behind the first look. -/
abbrev credN (n : Nat) (r : MqW) : BitVec 64 := cred y.σ - BitVec.ofNat 64 (n - r.left)

section Model

variable {n : Nat} {r : MqW}

theorem plain_shut (ht : Try y n) (hr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (h : r.ok = false) : Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (credN y n r) := by
  unfold Plain
  rw [move_try ht.stands ht.deep ht.gate ht.num hr]
  dsimp only
  rw [ite_eq_left h]; rfl

theorem plain_out (ht : Try y n) (hr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (h : r.ok = true) (hx : r.x = 0) : Plain y y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n r) := by
  unfold Plain
  rw [move_try ht.stands ht.deep ht.gate ht.num hr]
  dsimp only
  rw [ite_eq_right (by rw [h]; decide), ite_eq_left hx]; rfl

theorem plain_none (ht : Try y n) (hr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (h : r.ok = true) (hx : r.x ≠ 0) (hf : y.σ.mqFirst r.x = none) :
    Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (credN y n r) := by
  unfold Plain
  rw [move_try ht.stands ht.deep ht.gate ht.num hr]
  dsimp only
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right hx, hf]; rfl

theorem plain_second (ht : Try y n) (hr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (h : r.ok = true) (hx : r.x ≠ 0) {p q : Nat} {x' : Handle} (hf : y.σ.mqFirst r.x = some (p, q, x'))
    (h2 : (y.σ.store.mqLook x' y.a.a y.a.b n).ok = false) : Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (credN y n r) := by
  unfold Plain
  rw [move_try ht.stands ht.deep ht.gate ht.num hr]
  dsimp only
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right hx, hf]
  dsimp only
  rw [ite_eq_left h2]; rfl

theorem run_some (ht : Try y n) (hr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (h : r.ok = true) (hx : r.x ≠ 0) {p q : Nat} {x' : Handle} (hf : y.σ.mqFirst r.x = some (p, q, x'))
    (h2 : (y.σ.store.mqLook x' y.a.a y.a.b n).ok = true) :
    mqMoveH y.a.d y.a.a y.a.b y.σ = .ok (some ⟨p, q, r.x, x'⟩, setW y.σ (mqw y.σ.hm.w y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n r))) := by
  rw [move_try ht.stands ht.deep ht.gate ht.num hr]
  dsimp only
  rw [ite_eq_right (by rw [h]; decide), ite_eq_right hx, hf]
  dsimp only
  rw [ite_eq_right (by rw [h2]; decide)]; rfl

end Model

/-- What the routines behind the looks must be, and the stack. -/
structure Need (W : KView) (nm nc ni : Nat) : Prop where
  walk : ∀ N, WalkRuns N (Kraken.Labels.label! "mq_walk")
  close : (ctxCloseC (KView.withEnv W) nc).Meets 0 (Kraken.Labels.label! "ctx_close")
  inst : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m")
  free : CtxFree (KView.withEnv W)
  nc : nc + 40 ≤ nm
  ni : ni + 40 ≤ nm
  nm : 32840 ≤ nm

/-- The state's facts under other scratch registers. -/
theorem TryR.set {s q : MachineData} (hr : TryR y t s) (e1 : q.regs.rsp = s.regs.rsp) (e2 : q.regs.rbx = s.regs.rbx) (e3 : q.regs.rbp = s.regs.rbp) (e4 : q.regs.r13 = s.regs.r13)
    (e5 : q.regs.r14 = s.regs.r14) (e6 : q.regs.r15 = s.regs.r15) (e7 : q.df = s.df) : TryR y t q :=
  ⟨by rw [e1]; exact hr.rsp, by rw [e2]; exact hr.rbx, by rw [e3]; exact hr.rbp, e4.trans hr.r13, e5.trans hr.r14, e6.trans hr.r15, e7.trans hr.df, ⟨hr.kept.1, hr.kept.2.1, hr.kept.2.2.1, hr.kept.2.2.2⟩⟩

include hk

set_option maxHeartbeats 2000000 in
/-- **The second look over the two sides**, and what follows. -/
theorem look_again {nc ni : Nat} (N : Need W nm nc ni) (he : Ent y t nm) {n : Nat} (ht : Try y n) {r : MqW} (hrr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (hok : r.ok = true) (hx : r.x ≠ 0)
    {p q : Nat} {x' : Handle} (hf : y.σ.mqFirst r.x = some (p, q, x')) (hat : y.σ.opened[p]? = some r.x) (hl' : LiveE y.σ.store x') {s : MachineData} (hr : TryR y t s)
    (hdi : s.regs.rdi.toBitVec.toNat = y.a.a) (hsi : s.regs.rsi.toBitVec.toNat = x') (h8 : s.regs.r8.toBitVec.toNat = r.x) (h9 : s.regs.r9.toBitVec.toNat = n) :
    wpS b_again (fun s' => Runs (Host.addrOf (k + b_move.length + b_move_look.length)) s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60))
      (fun a s' => Runs a s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60)) s
      (SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n r))) := by
  obtain ⟨⟨-, -, ⟨-, -, -, hla, hlb⟩, hrep, -⟩, -, -⟩ := id he
  have L := lk_of nm y t hc N.nm he hr
  have hn : n ≤ 2048 := by rw [ht.num]; exact Nat.min_le_right _ _
  have hwf := hrep.1.wf
  have hx32 : r.x < 2 ^ 32 := by
    obtain ⟨T, hv⟩ := (hc.tab hrep.2.2.2.2).name p r.x hat hx
    exact ConLecheX86.Prove.F7.LiveE.lt32 hwf (Option.isSome_iff_exists.2 ⟨_, hv⟩)
  have hlf := look_from hwf hla hlb hx (hrr ▸ hok) (hrr ▸ rfl) x'
  have hle1 := wk_le (y := x') hwf y.a.a r.x n hla hx32
  have hS := L.r14
  have hBs := L.r15
  unfold b_again
  rw [tryM_look, ← hBs, ← hr.rsp]
  refine wpS_walkA (lo := y.lo) (st := y.σ.store) (img := y.x.img) x' y.a.a r.x n N.walk (by xtgt) (by xent) hrep.1 hla hdi hsi h8 h9 (hl'.lt32 hwf) hx32 hn L.lo L.rB L.wr ?_
  intro ax1 di1 r81 r91 fl1 hw1
  simp only [mqOut]
  xrun hk
  ·
    rename_i h1
    xcut (.shut (credN y n r))
    case pre =>
      refine ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, plain_second y ht hrr hok hx hf ?_⟩
      rw [hlf.1, andW_no (hw1.one h1)]; exact hw1.one h1
    case mem => rw [tryM_look, ← hBs, ← hr.rsp]; exact hm
  rename_i h1
  obtain ⟨h81, h91⟩ := hw1.fine (hw1.zero h1)
  rw [hlf.2.1 (hw1.zero h1)] at h81
  have hbp := ConLecheX86.Prove.F7.zx32 hr.rbp (hlb.lt32 hwf)
  refine wpS_walkA (lo := y.lo) (st := y.σ.store) (img := y.x.img) x' y.a.b r.x (wk y.σ.store x' y.a.a r.x n).left N.walk (by xtgt) (by xent) hrep.1 hlb hbp hsi h81 h91 (hl'.lt32 hwf) hx32
    (Nat.le_trans hle1.1 hn) L.lo L.rB L.wr ?_
  intro ax2 di2 r82 r92 fl2 hw2
  have hand : andW (wk y.σ.store x' y.a.a r.x n) (wk y.σ.store x' y.a.b) = wk y.σ.store x' y.a.b r.x (wk y.σ.store x' y.a.a r.x n).left := by
    rw [andW_go (hw1.zero h1), hlf.2.1 (hw1.zero h1)]
  rw [hand] at hlf
  simp only [mqOut]
  xstep 2
  · rename_i h2
    xcut (.shut (credN y n r))
    case pre =>
      refine ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, plain_second y ht hrr hok hx hf ?_⟩
      rw [hlf.1]; exact hw2.one h2
    case mem => rw [tryM_look, ← hBs, ← hr.rsp]; exact hm
  rename_i h2
  obtain ⟨h82, -⟩ := hw2.fine (hw2.zero h2)
  rw [hlf.2.2 (hw2.zero h2)] at h82
  rw [hBs, hr.rsp, ← tryM_look hc y R ra t]
  exact sides hc hk nm y R ra t N.close N.inst N.free N.nc N.ni he (m := ⟨p, q, r.x, x'⟩) ⟨run_some y ht hrr hok hx hf (by rw [hlf.1]; exact hw2.zero h2), hat, hx, hl'⟩
    (hr.set y t rfl rfl rfl rfl rfl rfl rfl) h82 hsi

set_option maxHeartbeats 2000000 in
/-- **The variable's place and the first variable of its type**, out of the table's words, and what follows. -/
theorem look_table {nc ni : Nat} (N : Need W nm nc ni) (he : Ent y t nm) {n : Nat} (ht : Try y n) {r : MqW} (hrr : r = y.σ.store.mqLook 0 y.a.a y.a.b n) (hok : r.ok = true) (hx : r.x ≠ 0)
    {s : MachineData} (hr : TryR y t s) (h8 : s.regs.r8.toBitVec.toNat = r.x) (h12 : s.regs.r12.toBitVec.toNat = n) :
    wpS b_table (fun s' => Runs (Host.addrOf (k + b_move.length + b_move_look.length)) s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60))
      (fun a s' => Runs a s' ((moveCuts hc y R ra t nm).Tgt (Out nm y R ra t) 60)) s
      (SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n r))) := by
  obtain ⟨⟨-, -, ⟨-, -, -, hla, hlb⟩, hrep, -⟩, -, -⟩ := id he
  have L := lk_of nm y t hc N.nm he hr
  have hwf := hrep.1.wf
  have hkept := hrep.2.2.2.2
  have hT := hc.tab hkept
  have hP := hc.places hkept
  obtain ⟨i0, T0, hvX⟩ := look_var hwf hla hlb (hrr ▸ hx)
  rw [← hrr] at hvX
  have hlX : LiveE y.σ.store r.x := Option.isSome_iff_exists.2 ⟨_, hvX⟩
  have hx32 : r.x < 2 ^ 32 := hlX.lt32 hwf
  have hsX : s.regs.r8.toBitVec.toNat + 6 ≤ y.x.img.us.length := by rw [h8]; exact (ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hrep.1.arena hvX).2
  obtain ⟨-, -, hlen32, -, -⟩ := live_facts hrep.1 hla
  have hS := L.r14
  have hBs := L.r15
  have hB := L.rB
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact L.wS
  have hW : RdOK (s.regs.r14.toBitVec + 277872640#64) (4 * 262144) := by rw [hS]; exact L.wT
  have hlen := hT.le
  have htop := hT.top
  obtain ⟨P, hPv⟩ : ∃ P, BitVec.setWidth 64 (y.x.img.us.getD (s.regs.r8.toBitVec.toNat + 5) 0#32) = P := ⟨_, rfl⟩
  have hPn : P.toNat = (y.x.img.us.getD (r.x + 5) 0#32).toNat := by
    rw [← hPv, h8, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  have hno : ∀ p, y.σ.opened[p]? = some r.x → p = P.toNat := fun p hp => by rw [hPn]; exact (hP p r.x hp hx).symm
  have hnone : (∀ p : Nat, y.σ.opened[p]? ≠ some r.x) → Plain y y.σ.hm.w.mqPlace (BitVec.ofNat 64 (y.σ.store.top + mqAgain)) (credN y n r) := fun h => plain_none y ht hrr hok hx (first_none h)
  have h8' : (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat = r.x := by rw [BitVec.toNat_setWidth, h8]; exact Nat.mod_eq_of_lt hx32
  unfold b_table
  simp only [TryM, cellsM]
  rw [← hS, ← hBs]
  xrun hk
  ·
    rename_i h1
    rw [hPv, BitVec.ult_eq_decide, decide_eq_false_iff_not, htop] at h1
    xcut (.shut (credN y n r))
    case pre =>
      refine ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, hnone fun p hp => ?_⟩
      have h2 := (List.getElem?_eq_some_iff.mp hp).1
      rw [hno p hp] at h2; exact h1 h2
    case mem => simp only [TryM, cellsM]; rw [← hS, ← hBs]; xsep hm
  rename_i h1 _ _
  rw [hPv, BitVec.ult_eq_decide, decide_eq_true_eq, htop] at h1
  have a0 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) (rfl : P.toNat = P.toNat) (by lia) (by decide) (by lia)
  have r0 : RdOK _ 4 := hW.within a0.within
  have b0 : 4 * P.toNat + 0 < (hc.ws y.x.kept).length := by rw [hT.len]; lia
  rw [hPv]
  refine rd_in (rdC rfl a0 (by xent) b0) fun hr0 => ?_
  rw [show s.regs.r14.toBitVec + P <<< 4 + BitVec.ofNat 64 277872640 = s.regs.r14.toBitVec + P <<< 4 + 277872640#64 from rfl] at hr0 r0
  xrun hk
  ·
    rename_i h2
    xcut (.shut (credN y n r))
    case pre =>
      refine ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, hnone fun p hp => ?_⟩
      have h3 := hT.node p r.x hp
      unfold cwd at h3
      rw [hno p hp, Nat.add_zero] at h3
      rw [BitVec.eq_of_toNat_eq (h3.trans h8'.symm), beq_self_eq_true] at h2
      exact nomatch h2
    case mem => simp only [TryM, cellsM]; rw [← hS, ← hBs]; xsep hm
  rename_i h2
  have hat : y.σ.opened[P.toNat]? = some r.x := by
    obtain ⟨v, hv⟩ : ∃ v, y.σ.opened[P.toNat]? = some v := ⟨_, List.getElem?_eq_getElem h1⟩
    have h3 := hT.node _ v hv
    unfold cwd at h3
    rw [Nat.add_zero, h2, h8'] at h3
    rw [hv, h3]
  obtain ⟨T, i, x', hvx, -, -, -, hqle, hcx', hx'0, hvx', hqat, hfirst⟩ := first_some hwf hT hP hat hx
  obtain ⟨Q, hQv⟩ : ∃ Q, BitVec.setWidth 64 ((hc.ws y.x.kept).getD (4 * P.toNat + 1) 0#32) = Q := ⟨_, rfl⟩
  have hQn : Q.toNat = cwd (hc.ws y.x.kept) P.toNat 1 := by
    rw [← hQv, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  rw [← hQn] at hqle hcx' hqat hfirst
  have a1 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 1) (c := 277872644) (rfl : P.toNat = P.toNat) (by lia) (by decide) (by lia)
  have r1 : RdOK _ 4 := hW.within a1.within
  have b1 : 4 * P.toNat + 1 < (hc.ws y.x.kept).length := by rw [hT.len]; lia
  refine rd_in (rdC rfl a1 (by xent) b1) fun hr1 => ?_
  rw [show s.regs.r14.toBitVec + P <<< 4 + BitVec.ofNat 64 277872644 = s.regs.r14.toBitVec + P <<< 4 + 277872644#64 from rfl] at hr1 r1
  xrun hk
  ·
    rename_i h3
    exfalso
    rw [hQv, BitVec.ult_eq_decide, decide_eq_false_iff_not, htop] at h3
    lia
  have a2 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) (rfl : Q.toNat = Q.toNat) (by lia) (by decide) (by lia)
  have r2 : RdOK _ 4 := hW.within a2.within
  have b2 : 4 * Q.toNat + 0 < (hc.ws y.x.kept).length := by rw [hT.len]; lia
  rw [hQv]
  refine rd_in (rdC rfl a2 (by xent) b2) fun hr2 => ?_
  rw [show s.regs.r14.toBitVec + Q <<< 4 + BitVec.ofNat 64 277872640 = s.regs.r14.toBitVec + Q <<< 4 + 277872640#64 from rfl] at hr2 r2
  have hl' : LiveE y.σ.store x' := Option.isSome_iff_exists.2 ⟨_, hvx'⟩
  have hx'32 : x' < 2 ^ 32 := hl'.lt32 hwf
  obtain ⟨V, hV⟩ : ∃ V, BitVec.setWidth 64 ((hc.ws y.x.kept).getD (4 * Q.toNat) 0#32) = V := ⟨_, rfl⟩
  have hVn : V.toNat = x' := by
    unfold cwd at hcx'
    rw [← hV, ← hcx', Nat.add_zero, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))
  have hsV : V.toNat + 6 ≤ y.x.img.us.length := by rw [hVn]; exact (ConLecheX86.F2.Prove.F11.viewE_span hrep.1.wf2 hrep.1.arena hvx').2
  obtain ⟨hui, hut⟩ := unpack (ConLecheX86.F2.Roots.ViewE.fields_of_view2 hrep.1.arena hvx') (by decide) ((kids hwf hvx').2.lt32 hwf)
  obtain ⟨-, huX⟩ := unpack (ConLecheX86.F2.Roots.ViewE.fields_of_view2 hrep.1.arena hvx) (num_fits hrep.1.wf2 hvx) ((kids hwf hvx).2.lt32 hwf)
  rw [← hVn] at hui hut
  rw [← h8] at huX
  xrun hk
  ·
    rename_i h4
    exfalso
    unfold cwd at hcx'
    rw [Nat.add_zero, h4] at hcx'
    exact hx'0 hcx'.symm
  rw [hV]
  generalize Flags.logic _ _ = fl0
  xrun hk
  ·
    rename_i h4
    exfalso
    rw [huX, hut, beq_self_eq_true] at h4
    exact nomatch h4
  have hrb := ConLecheX86.Prove.F7.zx32 hr.rbx (hla.lt32 hwf)
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n r))) (fun m hm => by simp only [TryM, cellsM]; rw [← hS, ← hBs]; xsep hm) ?_
  exact look_again hc hk nm y R ra t N he ht hrr hok hx hfirst hat hl' (hr.set y t rfl rfl rfl rfl rfl rfl rfl) hrb hVn h8 h12

set_option maxHeartbeats 2000000 in
/-- **A try**: the first look over the two sides says no, or finds no variable, or finds `x`. -/
theorem r_look {nc ni : Nat} (N : Need W nm nc ni) (n : Nat) : (moveCuts hc y R ra t nm).Region (Out nm y R ra t) (.look n) := by
  xenter hk
  obtain ⟨hr, he, ht, h9, hdi⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, hla, hlb⟩, hrep, -⟩, -, -⟩ := id he
  have L := lk_of nm y t hc N.nm he hr
  have hn : n ≤ 2048 := by rw [ht.num]; exact Nat.min_le_right _ _
  have hwf := hrep.1.wf
  have hS := L.r14
  have hBs := L.r15
  have hle1 := wk_le (y := 0) hwf y.a.a 0 n hla (by decide)
  rw [tryM_look, ← hBs, ← hr.rsp]
  xrun hk
  refine wpS_walkA (lo := y.lo) (st := y.σ.store) (img := y.x.img) 0 y.a.a 0 n N.walk (by xtgt) (by xent) hrep.1 hla hdi rfl rfl h9 (by decide) (by decide) hn L.lo L.rB L.wr ?_
  intro ax1 di1 r81 r91 fl1 hw1
  simp only [mqOut]
  xrun hk
  ·
    rename_i h1
    have e : y.σ.store.mqLook 0 y.a.a y.a.b n = wk y.σ.store 0 y.a.a 0 n := by rw [look_eq, andW_no (hw1.one h1)]
    have h2 := plain_shut y ht rfl (by rw [e]; exact hw1.one h1)
    rw [e] at h2
    xcut (.ended n (wk y.σ.store 0 y.a.a 0 n).left)
    case pre => exact ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, hw1.ended (hw1.one h1), h9, hle1.1, hn, h2⟩
    case mem => rw [tryM_look, ← hBs, ← hr.rsp]; exact hm
  rename_i h1
  obtain ⟨h81, h91⟩ := hw1.fine (hw1.zero h1)
  have hbp := ConLecheX86.Prove.F7.zx32 hr.rbp (hlb.lt32 hwf)
  have hle2 := wk_le (y := 0) hwf y.a.b (wk y.σ.store 0 y.a.a 0 n).x (wk y.σ.store 0 y.a.a 0 n).left hlb hle1.2
  refine wpS_walkA (lo := y.lo) (st := y.σ.store) (img := y.x.img) 0 y.a.b (wk y.σ.store 0 y.a.a 0 n).x (wk y.σ.store 0 y.a.a 0 n).left N.walk (by xtgt) (by xent) hrep.1 hlb hbp rfl h81 h91 (by decide) hle1.2
    (Nat.le_trans hle1.1 hn) L.lo L.rB L.wr ?_
  intro ax2 di2 r82 r92 fl2 hw2
  have e : y.σ.store.mqLook 0 y.a.a y.a.b n = wk y.σ.store 0 y.a.b (wk y.σ.store 0 y.a.a 0 n).x (wk y.σ.store 0 y.a.a 0 n).left := by rw [look_eq, andW_go (hw1.zero h1)]
  rw [← e] at hw2 hle2
  simp only [mqOut]
  xstep 2
  ·
    rename_i h2
    have h3 := plain_shut y ht rfl (hw2.one h2)
    xcut (.ended n (y.σ.store.mqLook 0 y.a.a y.a.b n).left)
    case pre => exact ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, hw2.ended (hw2.one h2), h9, Nat.le_trans hle2.1 hle1.1, hn, h3⟩
    case mem => rw [tryM_look, ← hBs, ← hr.rsp]; exact hm
  rename_i h2
  have hok := hw2.zero h2
  obtain ⟨h82, h92⟩ := hw2.fine hok
  have hsub : s.regs.r9.toBitVec - r92 = BitVec.ofNat 64 (n - (y.σ.store.mqLook 0 y.a.a y.a.b n).left) := by
    have h3 := Nat.le_trans hle2.1 hle1.1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h9, h92]; exact h3)), BitVec.toNat_ofNat, h9, h92]
    lia
  have hw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact L.wS
  rw [hBs, hr.rsp, ← tryM_look hc y R ra t]
  simp only [TryM, cellsM]
  rw [← hS, ← hBs]
  xstep 5
  ·
    rename_i h3
    rw [hsub]
    have h4 : r82.toNat = 0 := lo_eq (v := 0#64) (by rw [h82]; exact hle2.2) (by decide) h3
    have h5 := plain_out y ht rfl hok (h82.symm.trans h4)
    xcut (.out y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n (y.σ.store.mqLook 0 y.a.a y.a.b n)))
    case pre => exact ⟨hr.set y t rfl rfl rfl rfl rfl rfl rfl, he, h5⟩
    case mem => simp only [TryM, cellsM]; rw [← hS, ← hBs]; xsep hm
  rename_i h3
  rw [hsub]
  have h4 : (y.σ.store.mqLook 0 y.a.a y.a.b n).x ≠ 0 := by rw [← h82]; exact lo_ne (v := 0#64) h3
  refine X86WP.wpS_conseq (M' := SepProp.Satisfies (TryM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate (credN y n (y.σ.store.mqLook 0 y.a.a y.a.b n))))
    (fun m hm => by simp only [TryM, cellsM]; rw [← hS, ← hBs]; xsep hm) ?_
  exact look_table hc hk nm y R ra t N he ht rfl hok h4 (hr.set y t rfl rfl rfl rfl rfl rfl rfl) h82 h9

end ConLecheX86.F2.Prove.F7.Moved
