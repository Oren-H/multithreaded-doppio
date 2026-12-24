import ConLecheX86.F2.Prove.F9.PinsB.LitShapeCode
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons)
open ConLecheX86.Prove.F11 (LpsRO)

namespace ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsB
open ConLecheX86.F2.Prove.F9.PinsB.LitShape

variable [XHost]

/-- The contract's `pre`, unfolded to the cells the code and `pin_eqe` name. -/
theorem ls_pre (x : SArgs) (t : MachineData) :
    litShapeSC.pre x t = (X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
      X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs ∗ LpsRO x.A x.cv.lps ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

/-! ## The cut table: the entry and the two pin compares -/

inductive Cut | entry | k0 | k1

/-- The entry's registers, kept up to the two pin compares (`rax`, `rcx` and the flags are the only registers the
name compares write). -/
def Base (x : SArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ litShapeSC.args x s ∧ litShapeSC.acc x s

def cuts (x : SArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lit_shape_ok" | .k0 => "lit_shape_ok__k0" | .k1 => "lit_shape_ok__k1"
  pre
    | .entry => fun s => Base x t s
    | .k0 => fun s => Base x t s ∧ AtPin0 x s
    | .k1 => fun s => Base x t s ∧ AtPin1 x s
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (litShapeSC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 1
    | _ => fun _ => 0

/-- **A return** of `lit_shape_ok` with the stack untouched: the model's answer in `rax`, the cells handed back. -/
theorem ls_ret {x : SArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : litShapeM x.st x.hs x.cv = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (litShapeSC.pre x t.noMem ∗ R)) :
    litShapeSC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hb, hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  show litShapeSC.pre x t.noMem ⊢ litShapeSC.post x t.noMem st.noMem
  exact entails_refl _

/-! ## The regions -/

/-- The word `c(%r14)` as the entry `i` of the handle table. -/
theorem hs_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i)
    (hc2 : c < 2 ^ 32) : MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have := X86WP.Heap.MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

/-- The access check of `hs_rd`. -/
theorem hs_acc {S : BitVec 64} {n : Nat} (c i : Nat) (h : RdOK (S + 8192#64) (4 * n)) (hi : i < n)
    (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) : RdOK (S + BitVec.ofNat 64 c) 4 :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

/-- A load and its access, stated before a jump to the block that makes it. -/
theorem exitS_rd {E : Int64 → MachineData → Prop} {l : Int64} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    {n : Nat} (h : MemRd (Satisfies P) a w v) (hacc : RdOK a n)
    (k : MemRd (Satisfies P) a w v → RdOK a n → ExitS E l s (Satisfies P)) : ExitS E l s (Satisfies P) := k h hacc

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : SArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litShapeSC.Outcome 0 x R ra t) .entry := by
  xenter hk
  have hbase : Base x t s := hpre
  obtain ⟨-, -, -, -, -, ⟨h14, h15, ⟨-, hsi, -⟩, -, hps, -⟩, ⟨-, -, hhacc, hsa⟩⟩ := hpre
  have hrS : RdOK s.regs.rsp.toBitVec 8 :=
    StackOK.ret (t := s) (hsa.guard (slack := 0) (by have := hsa.1; lia)) (by decide)
  rw [ls_pre]
  refine wpS_lpsRO (A := x.A) (l := x.cv.lps) (F := ?FR) (by xent) fun vs hvm h32 hrd => ?_
  rw [pointsToWords32RO_cons, ← hsi]
  have hlen : x.hs.length = 4096 := hps.1
  rw [hlen, ← h14] at hhacc
  have hrL : RdOK s.regs.rsi.toBitVec 4 := by
    rw [hsi]; have h := hrd.sub 0 4 (by lia); simpa using h
  rw [← h14, ← h15]
  clear hsa hps hsi h14 h15
  xstep 2
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8204 3 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8204 3 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8208 4 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8208 4 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8212 5 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8212 5 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8256 16 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8256 16 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8592 100 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8592 100 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8264 18 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8264 18 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8268 19 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8268 19 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8272 20 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8272 20 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8568 94 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8568 94 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8572 95 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8572 95 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8576 96 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8576 96 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8580 97 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8580 97 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8584 98 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8584 98 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8588 99 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8588 99 hhacc (by lia) rfl (by lia)))) ?_
  xnorm
  xstep 1
  rotate_left
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8484 73 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8484 73 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8468 69 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8468 69 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8488 74 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8488 74 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8484 73 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8484 73 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 15008 1704 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 15008 1704 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8500 77 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8500 77 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8504 78 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8504 78 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8508 79 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8508 79 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8484 73 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8484 73 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 14976 1696 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 14976 1696 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8500 77 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8500 77 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 14980 1697 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 14980 1697 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8484 73 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 8484 73 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  refine exitS_rd (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 14984 1698 (by xent) (by rw [hlen]; lia) rfl (by lia))
    (hs_acc 14984 1698 hhacc (by lia) rfl (by lia)) (fun _ _ => ?_)
  focus xrun hk
  rotate_left
  all_goals
    have hb0 := hbase
    obtain ⟨hsp, hsaved, hdf, hkept, -, ⟨h14, h15, ⟨hdi, hsi, -⟩, ⟨hn32, -, -⟩, hps, -⟩, -⟩ := hb0
  ·
    xend
    rw [hsp] at hm
    refine ls_ret (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (litShapeM_none (by ls_look hdi hn32; rfl)) rfl ?_
    rw [ls_pre, lpsRO_eq hvm h32 hrd, pointsToWords32RO_cons, ← hsi, ← h14, ← h15]; xsep hm
  all_goals first
    | xcut .k0
      · exact ⟨hbase, h32, cntRO h32, _, rfl, litShapeM_k0 (by apply Exists.intro; ls_look hdi hn32)⟩
      · rw [ls_pre, lpsRO_eq hvm h32 hrd, pointsToWords32RO_cons, ← hsi, ← h14, ← h15]; xsep hm
    | xcut .k1
      · exact ⟨hbase, h32, cntRO h32, _, rfl, litShapeM_k1 (by apply Exists.intro; ls_look hdi hn32), hps.2.2 _ (by decide)⟩
      · rw [ls_pre, lpsRO_eq hvm h32 hrd, pointsToWords32RO_cons, ← hsi, ← h14, ← h15]; xsep hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
/-- **A fixed shape** (`k0`): no level parameter (`testl %ecx`) and the type is the pin (one handle compare). -/
theorem r_k0 {k : Nat} (hk : XInfixAt code k) (x : SArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litShapeSC.Outcome 0 x R ra t) .k0 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, -, ⟨-, -, ⟨-, -, hdx⟩, ⟨-, ht32, -⟩, -⟩, ⟨-, -, -, hsa⟩⟩,
    ⟨hl32, hcx, i, hax, hls⟩⟩ := hpre
  have hcxn : s.regs.rcx.toBitVec.toNat = x.cv.lps.length := by
    rw [hcx, BitVec.toNat_ofNat]; lia
  have hrS : RdOK s.regs.rsp.toBitVec 8 :=
    StackOK.ret (t := s) (hsa.guard (slack := 0) (by have := hsa.1; lia)) (by decide)
  clear hsa hcx
  xrun hk
  all_goals (xend; rw [hsp] at hm)
  ·
    have h0 : x.cv.lps.length = 0 := by
      have := nm_eq hcxn hl32 ‹BitVec.setWidth 32 s.regs.rcx.toBitVec = 0#32›; simpa using this
    have ht : x.cv.type = (x.hs.getD i 0#32).toNat := by
      have h := ‹BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.setWidth 32 s.regs.rax.toBitVec›
      rw [hax, sw32_64] at h
      exact nm_eq hdx ht32 h
    refine ls_ret (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ rfl hm
    rw [hls, h0, ht]; simp
  ·
    have h0 : x.cv.lps.length ≠ 0 := by
      have := nm_nb hcxn hl32 ‹(BitVec.setWidth 32 s.regs.rcx.toBitVec == 0#32) = false›; simpa using this
    refine ls_ret (b := false) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ rfl hm
    rw [hls, decide_eq_false h0, Bool.false_and]
  ·
    have ht : x.cv.type ≠ (x.hs.getD i 0#32).toNat := by
      have h := ‹(BitVec.setWidth 32 s.regs.rdx.toBitVec == BitVec.setWidth 32 s.regs.rax.toBitVec) = false›
      rw [hax, sw32_64] at h
      exact nm_nb hdx ht32 h
    refine ls_ret (b := false) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ rfl hm
    rw [hls, decide_eq_false ht, Bool.and_false]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
/-- **The shape at one level parameter** (`k1`): one level-parameter name (`cmpl $1, %ecx`), then `pin_eqe` on the
type and the pin with the map `u := param p`. -/
theorem r_k1 {k : Nat} (hk : XInfixAt code k) (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : SArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (litShapeSC.Outcome 0 x R ra t) .k1 := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨-, hsi, hdx⟩, ⟨-, -, v, hv⟩, hps, ⟨hwf2, har⟩, hneed, hlim⟩,
    ⟨hbacc, hlacc, hhacc, hsa⟩⟩, ⟨hl32, hcx, i, hax, hls, E, hdE⟩⟩ := hpre
  have hneed' : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hk1 := hls.trans (k1M_eq hdE (decCV_iff.mp hv).2.1)
  have hcxn : s.regs.rcx.toBitVec.toNat = x.cv.lps.length := by
    rw [hcx, BitVec.toNat_ofNat]; lia
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [ls_pre]
  refine wpS_lpsRO (A := x.A) (l := x.cv.lps) (F := ?FR) (by xent) fun vs hvm h32' hrd => ?_
  rw [pointsToWords32RO_cons, ← F2.Prove.F9.PinEq.RO.lrRO_eq (L := x.A + 4#64) hvm]
  rw [← hsp]
  rw [stack_split x.lo s.regs.rsp.toBitVec 32 hneed', region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard hneed'
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  clear hcx
  xrun hk
  ·
    have h1 : x.cv.lps.length = 1 := by
      have := nm_eq hcxn hl32 ‹BitVec.setWidth 32 s.regs.rcx.toBitVec = 1#32›; simpa using this
    have hdv := decCV_iff.mp hv
    have hA1 : x.S + 8192#64 + BitVec.ofNat 64 (4 * 80) = s.regs.r14.toBitVec + 8512#64 := by
      rw [h14, BitVec.add_assoc]; rfl
    have hA2 : x.S + 8192#64 + 320#64 = s.regs.r14.toBitVec + 8512#64 := hA1
    have hA3 : x.S + 8512#64 = s.regs.r14.toBitVec + 8512#64 := by rw [h14]
    have hB : x.A + BitVec.ofNat 64 (8 * 0 + 4) = s.regs.rsi.toBitVec + 4#64 := by rw [hsi]; try rfl
    have hB1 : x.A + 4#64 = s.regs.rsi.toBitVec + 4#64 := by rw [hsi]
    have hR : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xcallHe hE with (⟨x.S, x.B, x.st, x.us, x.hs, x.A, [], s.regs.rsp.toBitVec - 24#64,
        80, 0, [(x.hs.getD 80 0#32).toNat], x.cv.lps, [uN], v.levelParams, x.lo, x.lim,
        x.cv.type, (x.hs.getD i 0#32).toNat, v.type, E⟩ : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr) (frame := F)
    case hd => decide
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC, ConLecheX86.F2.Prove.F9.PinEq.RO.pinC, ConLecheX86.F2.Prove.F9.PinEq.RO.PCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        hA1, hA2, hA3, hB, hB1, hR, List.length_singleton, List.length_cons, List.length_nil, memRegion_zero]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨h14, h15, rfl, hdx, ?_, hwf2, har, ?_, hdv.2.2, hdE, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = _
        rw [hax, sw32_64, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (x.hs.getD i 0#32).isLt (by decide))]
      · have hlen : x.hs.length = 4096 := hps.1
        refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, hdv.2.1⟩
        · simp only [List.length_singleton] at hj
          obtain rfl : j = 0 := by lia
          rfl
        · dsimp only; rw [hlen]; simp
        · rw [hlen]; decide
        · simp only [List.length_singleton, h1]
        · have hn80 := hps.2.1
          simp only [List.getD_eq_getElem?_getD] at hn80
          dsimp only; simp [hn80]
      · exact hlim
    case hacc =>
      refine ⟨hbacc, hhacc, hrd.sub 4 (4 * x.cv.lps.length) (by lia), hlacc, ?_, ?_⟩
      · have h := hrd32.sub 8 24 (by lia)
        rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
      · have h := hsa.below (n := 32) hneed'
        show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
        rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [hR]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      simp only [ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC, ConLecheX86.F2.Prove.F9.PinEq.RO.pinC] at hres2
      obtain ⟨hax2, -⟩ := hres2
      xrun hk
      xend
      simp only [ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC, ConLecheX86.F2.Prove.F9.PinEq.RO.pinC, ConLecheX86.F2.Prove.F9.PinEq.RO.PCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        hA1, hA2, hA3, hB, hB1, hR, List.length_singleton, List.length_cons, List.length_nil, memRegion_zero] at hm
      refine ls_ret (b := x.st.pinEqE x.cv.type (ConLecheX86.F2.Prove.F9.PinEq.subE [uN] v.levelParams E))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept ?_ hax2 ?_
      · rw [hk1, h1]; simp
      · rw [ls_pre, lpsRO_eq hvm h32' hrd, pointsToWords32RO_cons,
          ← F2.Prove.F9.PinEq.RO.lrRO_eq (L := x.A + 4#64) hvm, hB1]
        simp only [MachineData.noMem]; rw [← hsp]
        refine Satisfies.mono (entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (frame_close32 x.lo s.regs.rsp.toBitVec hneed' 1#64
            (s.regs.r14.toBitVec + 8512#64) (s.regs.rsi.toBitVec + 4#64))))))))) hm
        xnormt
        xent
  ·
    xend
    have h1 : x.cv.lps.length ≠ 1 := by
      have := nm_nb hcxn hl32 ‹(BitVec.setWidth 32 s.regs.rcx.toBitVec == 1#32) = false›; simpa using this
    refine ls_ret (b := false) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ rfl ?_
    · rw [hk1]; simp [h1]
    · rw [ls_pre, lpsRO_eq hvm h32' hrd, pointsToWords32RO_cons,
        ← F2.Prove.F9.PinEq.RO.lrRO_eq (L := x.A + 4#64) hvm]
      simp only [MachineData.noMem]; rw [← hsp]
      refine Satisfies.mono (entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (region_close32 x.lo s.regs.rsp.toBitVec hneed')))))))) hm
      xnormt
      xent

/-! ## The function -/

theorem small_meets_code {k : Nat} (hk : XInfixAt code k)
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    litShapeSC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .k0 => r_k0 hk x R ra t | .k1 => r_k1 hk hE x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsB.LitShape.Small
