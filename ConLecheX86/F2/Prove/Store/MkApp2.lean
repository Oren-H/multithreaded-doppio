import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86.F2.Prove.Store.MkApp2Behind
import ConLecheX86.F2.Prove.Store.MkApp2New
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86.F2.Prove.Store.MkApp2Far
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5
import ConLecheX86.F2.Prove.Store.HotRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

/-! ## The first place's four slots, written out in the text -/

/-- What stands before the look at the slot of index `d` in `st_mk_app`. -/
def LookPre (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ CutAcc x s

set_option maxHeartbeats 2000000 in
/-- **One look of `st_mk_app`**: an empty slot goes to `miss`, the key's node is the answer, another node: on. -/
theorem look_wpS {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) {M0 : Nat} (hM : 0 < M0) {rest : Program} {Q : MachineData → Prop} {s : MachineData}
    (hpre : LookPre x t d s) (hb : Before x d)
    (hgo : ∀ s' : MachineData, LookPre x t d s' → Before x (d + 1) →
      wpS rest Q (fun a s' => Runs a s' ((cuts x R ra t).Tgt (mkAppRC.Outcome 0 x R ra t) M0)) s' (lookMem x R ra s')) :
    wpS (bLk ++ rest) Q (fun a s' => Runs a s' ((cuts x R ra t).Tgt (mkAppRC.Outcome 0 x R ra t) M0)) s (lookMem x R ra s) := by
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hac, hrS, hnb⟩ := hpre
  unfold bLk
  simp only [List.cons_append, List.nil_append]
  have hf32 := (kid_facts2 hok hfd).2.2
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hac.2.2.1
  simp only [lookMem, StoreCells2, HotCellsApp2]
  rw [← hr8]
  refine look_open hok hfd (T := s.regs.r8.toBitVec) (B := s.regs.r15.toBitVec) (X := s.regs.rdx.toBitVec) (by xent) (by xent) hac.2.1 hwT hdx
    fun v hslot raS raK rdS rdK => ?_
  xstep 3
  ·
    have hz : v = 0#32 := by assumption
    xcut (.miss d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, ?_, hb, hac, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · exact hM
  have hnz : (v == 0#32) = false := by assumption
  xstep 2
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by assumption
    xrun hk
    xend
    refine hit_ret hok hfd had hslot hr9 hu (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept rfl ?_
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2]
    rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    xsep hm
  ·
    have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
    refine wpS_conseq (M' := lookMem x R ra _) (fun m hm => ?_)
      (hgo _ ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hac, hrS, hnb⟩ (before_next hb hslot hr9 hf32 hnz hne))
    simp only [lookMem, StoreCells2, HotCellsApp2]
    rw [hr8] at hm
    xsep hm

/-- **One slot further** in the first place. -/
theorem next_wpS (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img) (d : Nat)
    (h4 : d % 4 ≠ 3) {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (hpre : LookPre x t d s) (hgo : ∀ s' : MachineData, LookPre x t (d + 1) s' → wpS rest Q E s' (lookMem x R ra s')) :
    wpS (bNx ++ rest) Q E s (lookMem x R ra s) := by
  obtain ⟨hp, hdi, hsi, hdx, hac, hrS, hnb⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hac.1
  obtain ⟨hX, -⟩ := far_on hok.tapp (k := x.k) hdx h4
  unfold bNx
  simp only [List.cons_append, List.nil_append]
  simp only [lookMem, StoreCells2, HotCellsApp2]
  xstep 2
  refine wpS_conseq (M' := lookMem x R ra _) (fun m hm => ?_) (hgo _ ⟨hp, hdi, hsi, hX, hac, hrS, hnb⟩)
  simp only [lookMem, StoreCells2, HotCellsApp2]
  exact hm

/-- **The search from the end of the first place on**, for a run that is to reach `T`: `T` holds of the caller's return with the key's node, and is reached from
`st_mk_app_swk` at an empty slot of the path. -/
theorem far_then {kf : Nat} (hkf : XInfixAt code_far kf) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) {T : MachineState → Prop} (hT : ∀ st, mkAppRC.Outcome 0 x R ra t st → T st)
    (hE : ∀ d u, EmptyAt x t d u → lookMem x R ra u u.dmem → Runs (Kraken.Labels.label! "st_mk_app_swk") u T) {s : MachineData} (hp : ProbeRegs x t s)
    (hdx : s.regs.rdx.toBitVec.toNat = x.slotAt 3) (hb : Before x 4) (hac : CutAcc x s) (hm : lookMem x R ra s s.dmem) :
    Runs (Kraken.Labels.label! "st_app_far") s T :=
  runs_trans (far_runs hkf x R ra t hok hfd had hp hdx hb hac hm) fun st h => by
    rcases h with h | ⟨d, hpc, he, hm⟩
    · exact Runs.done (hT _ h)
    · rw [hpc]; exact hE d _ he hm

/-! ## The second entry `st_mk_app_swk`: a probe in progress handed over by the caller -/

/-- The cuts of `st_mk_app_swk`: its two ways in (`entry`, the caller's first look; `empty`, an empty slot that `st_app_far` met) and the miss block. -/
inductive CutW | entry | empty (d : Nat) | miss (d : Nat)

/-- The cuts of `st_mk_app_swk` (the caller's probe `d0` at the entry; the children are the
halves of the key in `r9`). -/
def cutsW (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutW where
  lab | .entry => "st_mk_app_swk" | .empty _ => "st_mk_app_swk" | .miss _ => "st_mk_app_swk__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkAppSwkC2.args ⟨x, d0⟩ s ∧ mkAppSwkC2.acc ⟨x, d0⟩ s ∧ RdOK s.regs.rsp.toBitVec 8
    | .empty d => fun s => EmptyAt x t d s
    | .miss d => fun s => ProbeRegs x t s ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ x.img.tapp.slot (x.slotAt d) = 0 ∧
        Before x d ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkAppSwkC2.pre ⟨x, d0⟩ t.noMem ∗ R))
    | .empty _ => fun s => lookMem x R ra s
    | .miss _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2
    | .empty _ => fun _ => 1
    | .miss _ => fun _ => 0

/-- What stands in `st_mk_app_swk` when the slot of index `d` holds another node. -/
def SwkPre (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ CutAcc x s

set_option maxHeartbeats 2000000 in
/-- **One slot further in the first place, and the look there**, the compare first: the key's node is the answer, an empty slot goes to `miss`, another node: on. -/
theorem swkLook_wpS {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) (h4 : d % 4 ≠ 3)
    {M0 : Nat} (hM : 0 < M0) {rest : Program} {Q : MachineData → Prop} {s : MachineData} (hpre : SwkPre x t d s) (hb : Before x (d + 1))
    (hgo : ∀ s' : MachineData, SwkPre x t (d + 1) s' → Before x (d + 2) →
      wpS rest Q (fun a s' => Runs a s' ((cutsW x d0 R ra t).Tgt (mkAppRC.Outcome 0 x R ra t) M0)) s' (lookMem x R ra s')) :
    wpS (wLk ++ rest) Q (fun a s' => Runs a s' ((cutsW x d0 R ra t).Tgt (mkAppRC.Outcome 0 x R ra t) M0)) s (lookMem x R ra s) := by
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx0, hac, hrS, hnb⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hac.1
  have hf32 := (kid_facts2 hok hfd).2.2
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hac.2.2.1
  obtain ⟨hdx, -⟩ := far_on hok.tapp (k := x.k) hdx0 h4
  unfold wLk
  simp only [List.cons_append, List.nil_append]
  simp only [lookMem, StoreCells2, HotCellsApp2]
  xstep 2
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1) = X at hdx ⊢
  rw [← hr8]
  refine look_open hok hfd (T := s.regs.r8.toBitVec) (B := s.regs.r15.toBitVec) (X := X) (by xent) (by xent) hac.2.1 hwT hdx
    fun v hslot raS raK rdS rdK => ?_
  xstep 3
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by assumption
    xrun hk
    xend
    refine hit_ret hok hfd had hslot hr9 hu (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept rfl ?_
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2]
    rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    xsep hm
  have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
  xstep 2
  ·
    have hz : v = 0#32 := by assumption
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, ?_, hb, hac, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · exact hM
  ·
    have hnz : (v == 0#32) = false := by assumption
    refine wpS_conseq (M' := lookMem x R ra _) (fun m hm => ?_)
      (hgo _ ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hac, hrS, hnb⟩ (before_next hb hslot hr9 hf32 hnz hne))
    simp only [lookMem, StoreCells2, HotCellsApp2]
    rw [hr8] at hm
    xsep hm

set_option maxHeartbeats 2000000 in
/-- The caller's look, then the first place's three other slots, written out; behind them `st_app_far`. -/
theorem rw_entry {k kf : Nat} (hk : XInfixAt code_swk k) (hkf : XInfixAt code_far kf) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hr9, hr8, hdx, hd, hrax, himp, hprev, hnb⟩, hacc, hrS⟩ :=
    hpre
  have hac : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain rfl : d0 = 0 := hd
  rw [show mkAppSwkC2.pre ⟨x, 0⟩ t.noMem = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img from rfl]
  rw [← h14, ← h15]
  have hs32 : x.img.tapp.slot (x.slotAt 0) < 2 ^ 32 := (x.img.tapp.slots.getD (x.slotAt 0) 0).isLt
  have he32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = x.img.tapp.slot (x.slotAt 0) := by
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hs32]
  xstep 3
  ·
    have hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by assumption
    xcut (.miss 0)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hr9, hr8⟩, hdx, ?_, hprev, hac, hrS, hnb⟩
      rw [← he32, hz]; rfl
    · xsep hm
  have hnz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by assumption
  have hne : x.img.tapp.slot (x.slotAt 0) ≠ 0 := by
    rw [← he32]; exact slot_ne_of_beq hnz
  have hb1 : Before x (0 + 1) := by
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact hprev e he
    · exact ⟨hne, himp hne⟩
  have hM : 0 < 2 := by decide
  refine wpS_conseq (M' := lookMem x R ra _) (fun m hm => by simpa only [lookMem, memRegion_zero, SepProp.emp_sepConj] using hm) ?_
  refine swkLook_wpS hk x 0 R ra t hok hfd had 0 (by decide) hM ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hr9, hr8⟩, hdx, hac, hrS, hnb⟩ hb1
    fun s1 h1 b1 => ?_
  refine swkLook_wpS hk x 0 R ra t hok hfd had 1 (by decide) hM h1 b1 fun s2 h2 b2 => ?_
  refine swkLook_wpS hk x 0 R ra t hok hfd had 2 (by decide) hM h2 b2 fun s3 h3 b3 => ?_
  obtain ⟨hp3, hdx3, hac3⟩ := h3
  xstep 1
  refine exit_runs fun m hm => far_then hkf x R ra t hok hfd had (fun st h => Or.inl h)
    (fun d u he hu => Runs.done (Or.inr ⟨.empty d, rfl, ⟨he, hu⟩, Nat.lt_succ_self 1⟩)) hp3 hdx3 b3 hac3 hm

/-- An empty slot was met by `st_app_far`: the first test goes to the miss block. -/
theorem rw_empty {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (d : Nat) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.empty d) := by
  xenter hk
  obtain ⟨hp, hdx, hz, hb, hac, h0⟩ := hpre
  simp only [lookMem]
  xstep 3
  · xcut (.miss d)
    · exact ⟨hp, hdx, hz, hb, hac⟩
    · xsep hm
  · rename_i h
    rw [h0] at h
    exact absurd h (by decide)

set_option maxHeartbeats 4000000 in
theorem rw_miss {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hz, hprev, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2]
  rw [← hr8]
  have hwl : x.slotAt d < x.img.tapp.n := slotSeq_lt _ _ _
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : s.regs.rdx.toBitVec.toNat = x.slotAt d := hdx
  xstep 4
  generalize hF : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec) = F
  have hF' : F.toNat = x.f := by rw [← hF, hr9]; exact swk_key_lo hf32 ha32
  generalize hA : s.regs.r9.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := by rw [← hA, hr9]; exact swk_key_hi hf32 ha32
  clear hF hA
  xstep 20
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tapp.limit - x.img.tapp.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tapp.limit_lt
    have hlim : x.img.tapp.count < x.img.tapp.limit := room_pos hcnt (by omega)
    have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by
      assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.us.length := by
      have hl := hok.wf2.top_le
      have hc := hok.wf2.cap_le
      have h2 := hok.wf2.top_two
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws
        | (rw [hsaved.2.2.2.2.2]; exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws)
    refine HotRun.wpS_hotPut (us := x.img.us) (vs := x.img.tapp.slots) (F := ?FF) (by xent) (by show WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - (BitVec.ofNat 64 x.img.top).toNat)); rw [htopN]; exact hTW) (by rw [hlen]; exact hwT)
      hwS hws (by show (BitVec.ofNat 64 x.img.top).toNat + 3 ≤ _; rw [htopN]; exact htop3)
      (by show s.regs.rdx.toBitVec.toNat < _; rw [hlen, hidx]; exact hwl) ?_
    intro st
    xrun hk
    xend
    rw [hr9, pack_loU, pack_hiU hf32, hF', hA', htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
      ofNat_add_ofNat, hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := ConLecheX86.Prove.Store.HotOKs.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _, rfl, Nat.le_refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, missImg2, HotImg.put_n, put_base, put_count,
        put_limit, put_near, put_slots]
      xsep hm

/-- **`st_mk_app_swk` at an empty slot of the key's path** makes the node there: the outcome of `st_mk_app`. -/
theorem swk_empty {k kf : Nat} (hk : XInfixAt code_swk k) (hkf : XInfixAt code_far kf) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hok : StoreImgOK2 x.st x.img) (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) (u : MachineData)
    (he : EmptyAt x t d u) (hm : lookMem x R ra u u.dmem) :
    Runs (Kraken.Labels.label! "st_mk_app_swk") u (mkAppRC.Outcome 0 x R ra t) :=
  (cutsW x 0 R ra t).runs_label
    (fun | .entry => rw_entry hk hkf x 0 R ra t
         | .empty d => rw_empty hk x 0 R ra t d
         | .miss d => rw_miss hk x 0 R ra t d hok hfd had)
    (.empty d) rfl he hm

/-! ## `st_mk_app` -/

theorem r_probe {k ks kf : Nat} (hk : XInfixAt code k) (hks : XInfixAt code_swk ks) (hkf : XInfixAt code_far kf) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .probe := by
  xenter hk
  obtain ⟨hp, hdi, hsi, hdx, hac⟩ := hpre
  have hM : 0 < 2 ^ 64 + 1 := by omega
  xstep 1
  refine wpS_conseq (M' := lookMem x R ra _) (fun m hm => by simpa only [lookMem, memRegion_zero, SepProp.emp_sepConj] using hm) ?_
  refine look_wpS hk x R ra t hok hfd had 0 hM ⟨hp, hdi, hsi, hdx, hac⟩ (fun e he => absurd he (Nat.not_lt_zero e)) fun s1 h1 b1 => ?_
  refine next_wpS x R ra t hok 0 (by decide) h1 fun s2 h2 => look_wpS hk x R ra t hok hfd had 1 hM h2 b1 fun s3 h3 b2 => ?_
  refine next_wpS x R ra t hok 1 (by decide) h3 fun s4 h4 => look_wpS hk x R ra t hok hfd had 2 hM h4 b2 fun s5 h5 b3 => ?_
  refine next_wpS x R ra t hok 2 (by decide) h5 fun s6 h6 => look_wpS hk x R ra t hok hfd had 3 hM h6 b3 fun s7 h7 b4 => ?_
  obtain ⟨hp7, -, -, hdx7, hac7⟩ := h7
  xstep 1
  exact exit_runs fun m hm => far_then hkf x R ra t hok hfd had (fun st h => Or.inl h)
    (fun d u he hu => Runs.mono (swk_empty hks hkf x R ra t hok hfd had d u he hu) fun st h => Or.inl h) hp7 hdx7 b4 hac7 hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hz, hprev, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2]
  rw [← hr8]
  have hwl : x.slotAt d < x.img.tapp.n := slotSeq_lt _ _ _
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : s.regs.rdx.toBitVec.toNat = x.slotAt d := hdx
  xstep 3
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  xstep 19
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tapp.limit - x.img.tapp.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tapp.limit_lt
    have hlim : x.img.tapp.count < x.img.tapp.limit := room_pos hcnt (by omega)
    have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by
      assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.us.length := by
      have hl := hok.wf2.top_le
      have hc := hok.wf2.cap_le
      have h2 := hok.wf2.top_two
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws
        | (rw [hsaved.2.2.2.2.2]; exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws)
    refine HotRun.wpS_hotPut (us := x.img.us) (vs := x.img.tapp.slots) (F := ?FF) (by xent) (by show WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - (BitVec.ofNat 64 x.img.top).toNat)); rw [htopN]; exact hTW) (by rw [hlen]; exact hwT)
      hwS hws (by show (BitVec.ofNat 64 x.img.top).toNat + 3 ≤ _; rw [htopN]; exact htop3)
      (by show s.regs.rdx.toBitVec.toNat < _; rw [hlen, hidx]; exact hwl) ?_
    intro st
    xrun hk
    xend
    rw [hr9, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
      ofNat_add_ofNat, hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := ConLecheX86.Prove.Store.HotOKs.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _, rfl, Nat.le_refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, missImg2, HotImg.put_n, put_base, put_count,
        put_limit, put_near, put_slots]
      xsep hm

/-! ## The three entries meet their contracts -/

/-- **`st_mk_app` meets its contract** on every host that holds its code, at every placement `k`: the composition
of its regions. -/
theorem mkApp_meets_room {k ks kn kf : Nat} (hk : XInfixAt code k) (hks : XInfixAt code_swk ks) (hkn : XInfixAt code_new kn)
    (hkf : XInfixAt code_far kf) :
    mkAppRC.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .tab => r_tab hk x R ra t hok
         | .beh => r_beh hk x R ra t hok hfd had
         | .new => r_new hkn x R ra t hok hfd had
         | .probe => r_probe hk hks hkf x R ra t hok hfd had
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

theorem mkApp_meets_code {k ks kn kf : Nat} (hk : XInfixAt code k) (hks : XInfixAt code_swk ks) (hkn : XInfixAt code_new kn)
    (hkf : XInfixAt code_far kf) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  exact Runs.mono (mkApp_meets_room hk hks hkn hkf x R ra t hcall hargs hacc hstk) (fun _ hst => mkAppRC_outcome hst)

/-- **`st_mk_app_new` meets its contract** on every host that holds the code: the same cut table, entered at `new`. -/
theorem new_meets_code {k ks kn kf : Nat} (hk : XInfixAt code k) (hks : XInfixAt code_swk ks) (hkn : XInfixAt code_new kn)
    (hkf : XInfixAt code_far kf) :
    mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hr9, htop⟩ := hargs
  refine Runs.mono ((cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .tab => r_tab hk x R ra t hok
         | .beh => r_beh hk x R ra t hok hfd had
         | .new => r_new hkn x R ra t hok hfd had
         | .probe => r_probe hk hks hkf x R ra t hok hfd had
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .new rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hr9⟩, htop, hacc, hstk.ret (by decide)⟩ hmem) (fun _ hst => mkAppRC_outcome hst)

/-- **`st_mk_app_swk` meets its contract** on every host that holds its code, at every placement `k`: the
composition of its regions. -/
theorem swk_meets_code {k kf : Nat} (hk : XInfixAt code_swk k) (hkf : XInfixAt code_far kf) :
    mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hok : StoreImgOK2 x.st x.img := hargs.1
  have hfd : (x.st.decodeE x.f).isSome := hargs.2.1
  have had : (x.st.decodeE x.a).isSome := hargs.2.2.1
  refine Runs.mono ((cutsW x.toArgs x.d R ra t).runs_label
    (fun | .entry => rw_entry hk hkf x.toArgs x.d R ra t
         | .empty d => rw_empty hk x.toArgs x.d R ra t d
         | .miss d => rw_miss hk x.toArgs x.d R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem) (fun _ hst => mkAppRC_outcome hst)

end ConLecheX86.F2.Prove.Store.MkApp
