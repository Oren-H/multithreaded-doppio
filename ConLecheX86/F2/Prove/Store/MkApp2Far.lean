import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.Hand.Memo.LowCode
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GivenReads
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Prove.Store.HotRun2
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Hand.Prove.Store.HotSeq

namespace ConLecheX86.F2.Prove.Store.MkApp

/-! ## The slots visited are the sequence `slotSeq` -/

/-- `ecx` while the slots of the place `d / 4` are looked at: 65 at the place 1, 1 at the place 65. -/
def placesLeft (d : Nat) : BitVec 32 := BitVec.ofNat 32 (66 - d / 4)

/-- `r10d` behind the look at the slot `d`: how many slots of its place are still to be looked at. -/
def nearLeft (d : Nat) : BitVec 32 := BitVec.ofNat 32 (3 - d % 4)

section
variable {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st : Store} {g : HotImg}

theorem far_slots (ht : HotOKs keyOf Ex st g) (k : BitVec 64) :
    (∀ c, 1 ≤ c → c ≤ 65 → slotSeq g k (4 * (66 - c)) = placeAt g k (66 - c) ∧
      ∀ j, j < 3 → slotSeq g k (4 * (66 - c) + j + 1) = (slotSeq g k (4 * (66 - c) + j) + 1) % g.n) ∧
    ∀ d, 263 ≤ d → slotSeq g k (d + 1) = (slotSeq g k d + 1) % g.n := by
  refine ⟨fun c h1 h2 => ⟨?_, fun j hj => slotSeq_on g k (Or.inl (by lia))⟩, fun d hd => slotSeq_on g k (Or.inr (by lia))⟩
  have h := slotSeq_far ht.limit_lt k (n := 4 * (66 - c) - 1) (by lia) (by lia)
  have e : placeOf4 (4 * (66 - c) - 1) + 1 = 66 - c := by unfold placeOf4; lia
  rwa [e, show 4 * (66 - c) - 1 + 1 = 4 * (66 - c) by lia] at h

/-- `imulq HC, %r11` at the head of a place. -/
theorem far_key {k r : BitVec 64} {d : Nat} (hr : r = runKey4 k d) (h4 : d % 4 = 3) (hd : d < 263) :
    r * 11400714819323198485#64 = runKey4 k (d + 1) := by
  rw [hr, BitVec.mul_comm]
  exact runKey4_far k (by lia) (by lia)

/-- `cmpl $63, %ecx; jb`, not taken: one of the places 1 to 3, `mulq S_TAPP_NEAR`. -/
theorem far_near (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {d : Nat} (hr : r = runKey4 k (d + 1)) (h4 : d % 4 = 3) (hd : d < 263)
    (h : (placesLeft (d + 1)).ult 63#32 = false) :
    (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 g.near).unsigned) >>> 64)).toNat = slotSeq g k (d + 1) := by
  simp only [placesLeft, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  exact ht.near_step hr (by lia) (by lia)

/-- The same jump, taken: one of the places 4 to 65, `mulq S_TAPP_CAP`. -/
theorem far_whole (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {d : Nat} (hr : r = runKey4 k (d + 1)) (h4 : d % 4 = 3) (hd : d < 263)
    (h : (placesLeft (d + 1)).ult 63#32 = true) :
    (BitVec.ofInt 64 ((BitVec.unsigned r * (BitVec.ofNat 64 g.limit).unsigned) >>> 64)).toNat = slotSeq g k (d + 1) := by
  simp only [placesLeft, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  exact ht.far_step hr (by lia) (by lia) (by lia)

/-- The next slot of a place, `addq $1, %rdx; andq S_TAPP_MASKI, %rdx`; the running key is the place's. -/
theorem far_on (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {d : Nat} (hr : r.toNat = slotSeq g k d) (h4 : d % 4 ≠ 3) :
    ((r + 1#64) &&& BitVec.ofNat 64 (g.n - 1)).toNat = slotSeq g k (d + 1) ∧ runKey4 k d = runKey4 k (d + 1) :=
  ⟨ht.on_step hr (Or.inl (by lia)), (runKey4_on k (Or.inl (by lia))).symm⟩

/-- The next slot of the ring, by the same two instructions. -/
theorem far_ring (ht : HotOKs keyOf Ex st g) {k r : BitVec 64} {d : Nat} (hr : r.toNat = slotSeq g k d) (hd : 263 ≤ d) :
    ((r + 1#64) &&& BitVec.ofNat 64 (g.n - 1)).toNat = slotSeq g k (d + 1) :=
  ht.on_step hr (Or.inr (by lia))

end

/-! ### The two counters -/

/-- `subl $1, %r10d` behind the look at the slot `d + 1`. -/
theorem nearLeft_succ {d : Nat} (h4 : d % 4 ≠ 3) : nearLeft d - 1#32 = nearLeft (d + 1) := by
  unfold nearLeft
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- `subl $1, %r10d; jne`, not taken: the slot looked at is the place's last one. -/
theorem nearLeft_last (d : Nat) : nearLeft d = 1#32 ↔ d % 4 = 2 := by
  unfold nearLeft
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat]
  lia

/-- `movl $65, %ecx`. -/
theorem placesLeft_first : 65#32 = placesLeft 4 := by decide

/-- The count does not change inside a place. -/
theorem placesLeft_on {d : Nat} (h4 : d % 4 ≠ 3) : placesLeft d = placesLeft (d + 1) := by
  unfold placesLeft; rw [show (d + 1) / 4 = d / 4 by lia]

/-- `subl $1, %ecx` behind a place's last slot. -/
theorem placesLeft_succ {d : Nat} (h4 : d % 4 = 3) (hd : d < 264) : placesLeft d - 1#32 = placesLeft (d + 1) := by
  unfold placesLeft
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- `subl $1, %ecx; jne`, not taken: the place was the 65th, the next index is the ring's first. -/
theorem placesLeft_last {d : Nat} (hd : d < 264) : placesLeft d = 1#32 ↔ 260 ≤ d := by
  unfold placesLeft
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat]
  lia

variable [XHost]

/-! ## One look at a slot -/

/-- **The two reads of a look, before its run**: the slot of index `d` holds `v`, and the 8 bytes behind the header of the node `v` are its units 1 and 2 (an empty slot's are
those of node 0). -/
theorem look_open {x : Args} (hok : StoreImgOK2 x.st x.img) (hfd : (x.st.decodeE x.f).isSome) {d : Nat} {B T X : BitVec 64} {P F : SepProp}
    (h : P ⊢ ConLecheX86.Prove.Store.pointsToWords32 T x.img.tapp.slots ∗ F) {F2 : SepProp} (h2 : P ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ F2)
    (hB : RdOK B (4 * x.img.us.length)) (hT : WrOK T (4 * x.img.tapp.n)) (hX : X.toNat = x.slotAt d)
    {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (go : ∀ v : BitVec 32, x.img.tapp.slot (x.slotAt d) = (BitVec.setWidth 64 v).toNat → RdOK (T + X * 4#64) 4 →
      RdOK (B + BitVec.setWidth 64 v * 4#64 + 4#64) 8 → MemRd (Satisfies P) (T + X * 4#64) .W32 v →
      MemRd (Satisfies P) (B + BitVec.setWidth 64 v * 4#64 + 4#64) .W64 (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1)) → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := by
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  have hwl : x.slotAt d < x.img.tapp.n := slotSeq_lt _ _ _
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hv3 : (x.img.tapp.slots.getD X.toNat 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hX]; exact slot_facts2 hok (by lia) _ hwl
  generalize hv : x.img.tapp.slots.getD X.toNat 0#32 = v at hv3
  have hslot : x.img.tapp.slot (x.slotAt d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hX]; rfl
  have hv3z : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by rw [zext_toNat]; exact hv3
  have rdS := HotRun.rd_slotU (idx := X) h (by lia)
  rw [hv] at rdS
  exact go v hslot (RdOK.of_wr (FixRun.acc_unit0 (n := 4) hT (by lia))) (ConLecheX86.F2.Store.Given.acc_unit 4 8 hB (by lia) (by lia)) rdS
    (HotRun.rd_keyU h2 (by lia))

omit [XHost] in
/-- The look met another node: one slot more is behind. -/
theorem before_next {x : Args} {d : Nat} {v : BitVec 32} {r : BitVec 64} (hb : Before x d) (hslot : x.img.tapp.slot (x.slotAt d) = (BitVec.setWidth 64 v).toNat)
    (hr : r = x.k) (hf32 : x.f < 2 ^ 32) (hnz : (v == 0#32) = false) (hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == r) = false) :
    Before x (d + 1) := by
  intro e he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
  · exact hb e he
  · rw [hslot]
    exact ⟨by rw [zext_toNat]; exact slot_ne_of_beq hnz, notApp_of_ne64 hr hf32 hne⟩

/-- The look met the key's node: it is the answer. (On an empty slot the compare reads the units 1 and 2 of node 0, never the key: `hit_facts`.) -/
theorem hit_ret {x : Args} {R : SepProp} {ra : Int64} {t u : MachineData} (hok : StoreImgOK2 x.st x.img) (hfd : (x.st.decodeE x.f).isSome)
    (had : (x.st.decodeE x.a).isSome) {d : Nat} {v : BitVec 32} {r : BitVec 64} (hslot : x.img.tapp.slot (x.slotAt d) = (BitVec.setWidth 64 v).toNat)
    (hr : r = x.k) (hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = r) (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : u.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u) (hax : u.regs.rax.toBitVec = BitVec.setWidth 64 v)
    (hm : u.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ R)) :
    mkAppRC.Outcome 0 x R ra t ⟨u, ra⟩ := by
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  rw [hr] at hu
  obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
  rw [← hslot] at h1 h2
  refine mk_ret x.st x.img hsp hdf hsaved hkept ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ hm
  rw [hax, ← hslot]
  exact hit_facts hok (slotSeq_lt _ _ _) hf2 hf32 ha32 h1 h2

/-! ## The routine's place -/

class FarOK : Prop where
  out : ∃ k, XInfixAt code_far k
  low : ∃ k, XInfixAt ConLecheX86.F2.Prove.Kept.LowCode.code_inst_low k

/-! ## The cut table -/

/-- The memory while T_APP is searched. -/
abbrev lookMem (x : Args) (R : SepProp) (ra : Int64) (s : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))

/-- An empty slot was met at the index `d`: `rdx` is its number, `eax` is 0. -/
def EmptyAt (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ x.img.tapp.slot (x.slotAt d) = 0 ∧ Before x d ∧ CutAcc x s ∧
    BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32

/-- The ends of `st_app_far`: the caller's return with the key's node, or `st_mk_app_swk` at an empty slot of the path. -/
def FarPost (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  mkAppRC.Outcome 0 x R ra t st ∨
    ∃ d, st.pc = Kraken.Labels.label! "st_mk_app_swk" ∧ EmptyAt x t d st.data ∧ lookMem x R ra st.data st.data.dmem

/-- The cuts of `st_app_far`; `d` is the index of the slot looked at last (`first`: of the slot to be looked at). -/
inductive CutF | entry | place (d : Nat) | first (d : Nat) | near (d : Nat) | ring (d : Nat)

/-- The cut table of `st_app_far`. -/
def cutsF (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutF where
  lab | .entry => "st_app_far" | .place _ => "st_app_far__place" | .first _ => "st_app_far__first" | .near _ => "st_app_far__near" | .ring _ => "st_app_far__ring"
  pre
    | .entry => fun s => ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt 3 ∧ Before x 4 ∧ CutAcc x s
    | .place d => fun s => ProbeRegs x t s ∧ Before x (d + 1) ∧ CutAcc x s ∧ d % 4 = 3 ∧ d < 263 ∧
        s.regs.r11.toBitVec = runKey4 x.k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = placesLeft (d + 1)
    | .first d => fun s => ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ Before x d ∧ d < seqLen4 x.img.tapp ∧ CutAcc x s ∧ d % 4 = 0 ∧ d < 263 ∧
        s.regs.r11.toBitVec = runKey4 x.k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = placesLeft d
    | .near d => fun s => ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ Before x (d + 1) ∧ CutAcc x s ∧ d % 4 ≠ 3 ∧ d < 263 ∧
        s.regs.r11.toBitVec = runKey4 x.k d ∧ BitVec.setWidth 32 s.regs.rcx.toBitVec = placesLeft d ∧ BitVec.setWidth 32 s.regs.r10.toBitVec = nearLeft d
    | .ring d => fun s => ProbeRegs x t s ∧ s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ Before x (d + 1) ∧ CutAcc x s ∧ 263 ≤ d
  mem := fun _ s => lookMem x R ra s
  meas
    | .entry => fun _ => 2 ^ 64
    | .place d => fun _ => 2 * (seqLen4 x.img.tapp - d)
    | .first d => fun _ => 2 * (seqLen4 x.img.tapp - d) + 1
    | .near d => fun _ => 2 * (seqLen4 x.img.tapp - d)
    | .ring d => fun _ => 2 * (seqLen4 x.img.tapp - d)

/-! ## The regions -/

/-- `movq %r9, %r11; movl $65, %ecx`: 4 slots were looked at. -/
theorem rf_entry {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img) :
    (cutsF x R ra t).Region (FarPost x R ra t) .entry := by
  xenter hk
  obtain ⟨hp, hdx, hb, hac⟩ := hpre
  simp only [lookMem]
  xrun hk stops ["st_app_far__place"]
  xcut (.place 3)
  · refine ⟨hp, hb, hac, trivial, trivial, hp.2.2.2.2.1.trans ?_, placesLeft_first⟩
    rw [runKey4_on x.k (n := 2) (Or.inl (by decide)), runKey4_on x.k (n := 1) (Or.inl (by decide)), runKey4_on x.k (n := 0) (Or.inl (by decide))]; rfl
  · exact hm
  · show 2 * (seqLen4 x.img.tapp - 3) < 2 ^ 64
    have := hok.tapp.seqLen_lt
    lia

set_option maxHeartbeats 1000000 in
/-- The key's next place. -/
theorem rf_place {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img) (d : Nat) :
    (cutsF x R ra t).Region (FarPost x R ra t) (.place d) := by
  xenter hk
  obtain ⟨hp, hb, hac, h4, hd, h11, hcx⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hac.1.1
  have hd1 : d + 1 < seqLen4 x.img.tapp := hok.tapp.next_lt (fun e he => (hb e he).1)
  have hr := far_key h11 h4 hd
  simp only [lookMem, StoreCells2, HotCellsApp2]
  xstep 5
  rw [hcx]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s.regs.r11.toBitVec * 11400714819323198485#64 := ⟨_, rfl⟩
  rw [← hY] at hr ⊢
  clear hY
  xrun hk stops ["st_app_far__first"]
  ·
    have hu : (placesLeft (d + 1)).ult 63#32 = false := by with_reducible assumption
    have hX := far_near hok.tapp hr h4 hd hu
    generalize BitVec.ofInt 64 ((BitVec.unsigned Y * (BitVec.ofNat 64 x.img.tapp.near).unsigned) >>> 64) = X at hX ⊢
    xcut (.first (d + 1))
    · exact ⟨hp, hX, hb, hd1, hac, by lia, by lia, hr, hcx⟩
    · exact hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) + 1 < 2 * (seqLen4 x.img.tapp - d)
      lia
  ·
    have hu : (placesLeft (d + 1)).ult 63#32 = true := by with_reducible assumption
    have hX := far_whole hok.tapp hr h4 hd hu
    generalize BitVec.ofInt 64 ((BitVec.unsigned Y * (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64) = X at hX ⊢
    xcut (.first (d + 1))
    · exact ⟨hp, hX, hb, hd1, hac, by lia, by lia, hr, hcx⟩
    · exact hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) + 1 < 2 * (seqLen4 x.img.tapp - d)
      lia

set_option maxHeartbeats 2000000 in
/-- The look at a place's first slot. -/
theorem rf_first {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cutsF x R ra t).Region (FarPost x R ra t) (.first d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hb, hd1, ⟨hac, hrS, hnb⟩, h4, hd, h11, hcx⟩ := hpre
  have hf32 := (kid_facts2 hok hfd).2.2
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hac.2.2.1
  simp only [lookMem, StoreCells2, HotCellsApp2]
  rw [← hr8]
  refine look_open hok hfd (T := s.regs.r8.toBitVec) (B := s.regs.r15.toBitVec) (X := s.regs.rdx.toBitVec) (by xent) (by xent) hac.2.1 hwT hdx
    fun v hslot raS raK rdS rdK => ?_
  xrun hk stops ["st_app_far__near"]
  ·
    have hnz : (v == 0#32) = false := by assumption
    have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
    xcut (.near d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, before_next hb hslot hr9 hf32 hnz hne, ⟨hac, hrS, hnb⟩, by lia, hd, h11, hcx, ?_⟩
      show 3#32 = nearLeft d
      unfold nearLeft; rw [h4]
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · show 2 * (seqLen4 x.img.tapp - d) < 2 * (seqLen4 x.img.tapp - d) + 1
      lia
  ·
    have hz : v = 0#32 := by assumption
    refine exit_end fun m hm => Or.inr ⟨d, rfl, ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, ?_, hb, ⟨hac, hrS, hnb⟩, ?_⟩, ?_⟩
    · rw [hslot, hz]; rfl
    · show BitVec.setWidth 32 (BitVec.setWidth 64 v) = 0#32
      rw [hz]; rfl
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by assumption
    xend
    refine Or.inl (hit_ret hok hfd had hslot hr9 hu (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept rfl ?_)
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2]
    rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
/-- One slot further in a place, and the look there; behind its last slot the next place, or the ring. -/
theorem rf_near {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cutsF x R ra t).Region (FarPost x R ra t) (.near d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx0, hb, ⟨hac, hrS, hnb⟩, h4, hd, h11, hcx, hr10⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hac.1
  have hf32 := (kid_facts2 hok hfd).2.2
  have hd1 : d + 1 < seqLen4 x.img.tapp := hok.tapp.next_lt (fun e he => (hb e he).1)
  obtain ⟨hdx, hkey⟩ := far_on hok.tapp (k := x.k) hdx0 h4
  have h10 : BitVec.setWidth 32 s.regs.r10.toBitVec - 1#32 = nearLeft (d + 1) := by rw [hr10]; exact nearLeft_succ h4
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hac.2.2.1
  simp only [lookMem, StoreCells2, HotCellsApp2]
  xstep 3
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1) = X at hdx ⊢
  rw [← hr8]
  refine look_open hok hfd (T := s.regs.r8.toBitVec) (B := s.regs.r15.toBitVec) (X := X) (by xent) (by xent) hac.2.1 hwT hdx
    fun v hslot raS raK rdS rdK => ?_
  xstep 3
  ·
    have hz : v = 0#32 := by assumption
    xrun hk
    refine exit_end fun m hm => Or.inr ⟨d + 1, rfl, ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, ?_, hb, ⟨hac, hrS, hnb⟩, ?_⟩, ?_⟩
    · rw [hslot, hz]; rfl
    · show BitVec.setWidth 32 (BitVec.setWidth 64 v) = 0#32
      rw [hz]; rfl
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
  have hnz : (v == 0#32) = false := by assumption
  xstep 2
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by assumption
    xrun hk
    xend
    refine Or.inl (hit_ret hok hfd had hslot hr9 hu (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept rfl ?_)
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2]
    rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    xsep hm
  have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
  have hb1 := before_next hb hslot hr9 hf32 hnz hne
  clear rdS rdK raS raK
  xstep 2
  ·
    have hr : (BitVec.setWidth 32 s.regs.r10.toBitVec == 1#32) = false := by assumption
    have h4' : (d + 1) % 4 ≠ 3 := fun h => beq_eq_false_iff_ne.mp hr (hr10.trans ((nearLeft_last d).mpr (by lia)))
    xcut (.near (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hb1, ⟨hac, hrS, hnb⟩, h4', by lia, h11.trans hkey, hcx.trans (placesLeft_on h4), h10⟩
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) < 2 * (seqLen4 x.img.tapp - d)
      lia
  have hr : BitVec.setWidth 32 s.regs.r10.toBitVec = 1#32 := by assumption
  have h42 : d % 4 = 2 := (nearLeft_last d).mp (hr10.symm.trans hr)
  have hc : BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = placesLeft (d + 1 + 1) := by rw [hcx, placesLeft_on h4]; exact placesLeft_succ (by lia) (by lia)
  xrun hk stops ["st_app_far__place", "st_app_far__ring"]
  ·
    have hq : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 1#32) = false := by assumption
    have hl : ¬ 260 ≤ d := fun h => beq_eq_false_iff_ne.mp hq (hcx.trans ((placesLeft_last (by lia)).mpr h))
    xcut (.place (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hb1, ⟨hac, hrS, hnb⟩, by lia, by lia, h11.trans hkey, hc⟩
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) < 2 * (seqLen4 x.img.tapp - d)
      lia
  ·
    have hq : BitVec.setWidth 32 s.regs.rcx.toBitVec = 1#32 := by assumption
    have hl : 260 ≤ d := (placesLeft_last (by lia)).mp (hcx.symm.trans hq)
    xcut (.ring (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hb1, ⟨hac, hrS, hnb⟩, by lia⟩
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) < 2 * (seqLen4 x.img.tapp - d)
      lia

set_option maxHeartbeats 4000000 in
/-- One slot further behind the last place, and the look there. -/
theorem rf_ring {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cutsF x R ra t).Region (FarPost x R ra t) (.ring d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx0, hb, ⟨hac, hrS, hnb⟩, hd⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hac.1
  have hf32 := (kid_facts2 hok hfd).2.2
  have hd1 : d + 1 < seqLen4 x.img.tapp := hok.tapp.next_lt (fun e he => (hb e he).1)
  have hdx := far_ring hok.tapp (k := x.k) hdx0 hd
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hac.2.2.1
  simp only [lookMem, StoreCells2, HotCellsApp2]
  xstep 3
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1) = X at hdx ⊢
  rw [← hr8]
  refine look_open hok hfd (T := s.regs.r8.toBitVec) (B := s.regs.r15.toBitVec) (X := X) (by xent) (by xent) hac.2.1 hwT hdx
    fun v hslot raS raK rdS rdK => ?_
  xstep 3
  ·
    have hz : v = 0#32 := by assumption
    xrun hk
    refine exit_end fun m hm => Or.inr ⟨d + 1, rfl, ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, ?_, hb, ⟨hac, hrS, hnb⟩, ?_⟩, ?_⟩
    · rw [hslot, hz]; rfl
    · show BitVec.setWidth 32 (BitVec.setWidth 64 v) = 0#32
      rw [hz]; rfl
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
  have hnz : (v == 0#32) = false := by assumption
  xrun hk stops ["st_app_far__ring"]
  ·
    have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
    xcut (.ring (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, before_next hb hslot hr9 hf32 hnz hne, ⟨hac, hrS, hnb⟩, by lia⟩
    · simp only [lookMem, StoreCells2, HotCellsApp2]
      rw [hr8] at hm
      xsep hm
    · show 2 * (seqLen4 x.img.tapp - (d + 1)) < 2 * (seqLen4 x.img.tapp - d)
      lia
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by assumption
    xend
    refine Or.inl (hit_ret hok hfd had hslot hr9 hu (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept rfl ?_)
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2]
    rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    xsep hm

/-- **The search of T_APP behind the key's first place.** At `st_app_far`, with the key in `r9`, T_APP's base in `r8`, the number of the slot of index 3 in `rdx` and the
slots of the indices 0 to 3 held by other nodes, every run returns to the caller with the key's node, or is at `st_mk_app_swk` at the first empty slot of the key's path,
with `eax` = 0. -/
theorem far_runs {k : Nat} (hk : XInfixAt code_far k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) {s : MachineData} (hp : ProbeRegs x t s) (hdx : s.regs.rdx.toBitVec.toNat = x.slotAt 3)
    (hb : Before x 4) (hac : CutAcc x s) (hm : lookMem x R ra s s.dmem) : Runs (Kraken.Labels.label! "st_app_far") s (FarPost x R ra t) :=
  (cutsF x R ra t).runs_label
    (fun | .entry => rf_entry hk x R ra t hok
         | .place d => rf_place hk x R ra t hok d
         | .first d => rf_first hk x R ra t hok hfd had d
         | .near d => rf_near hk x R ra t hok hfd had d
         | .ring d => rf_ring hk x R ra t hok hfd had d)
    .entry rfl ⟨hp, hdx, hb, hac⟩ hm

end ConLecheX86.F2.Prove.Store.MkApp
