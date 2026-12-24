import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsBase
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.M4a.NatPinsLink
import ConLecheX86.Pilot.WordArrays
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)
open ConLecheX86.WordArrays (wordsRO_splitB)

namespace ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open ConLecheX86.F2.Prove.F9.PinsC.DmBase
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.PinTermGuard (hi_toNat b8_toNat hi_ne_sat hi_zero hi_ne_zero b8_zero b8_one)
open ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard (hdr_fields lo_hdrAt)

/-! ## The code -/

def b0 : Program := ⸨prog|
dm_tp_guard:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq %rdi, %rbx
  cmpq $4, 16(%rbx)
  ja cl_exhausted
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
dm_tp_guard__loop:
  cmpq 16(%rbx), %r12
  jae dm_tp_guard__yes
  movq 96(%rbx,%r12,8), %r13
  movl %r13d, %edi
  callq env_find
  testq %rax, %rax
  je dm_tp_guard__no
  movl 16(%rax), %ecx
  testl $256, (%r15,%rcx,4)
  jne dm_tp_guard__no
  movq %r13, %rdi
  shrq $32, %rdi
  movl (%r15,%rdi,4), %eax
  movl %eax, %ecx
  andl $4294901760, %ecx
  cmpl $4294901760, %ecx
  je cl_exhausted
  testl %ecx, %ecx
  jne dm_tp_guard__no
  testl $256, %eax
  jne dm_tp_guard__no
  callq consts_resolve
  testl %eax, %eax
  je dm_tp_guard__no
  addl $1, %r12d
  jmp dm_tp_guard__loop⸩

def b2 : Program := ⸨prog|
dm_tp_guard__yes:
  movl $1, %eax
  jmp dm_tp_guard__out⸩

def b3 : Program := ⸨prog|
dm_tp_guard__no:
  xorl %eax, %eax⸩

def b4 : Program := ⸨prog|
dm_tp_guard__out:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The model -/

section Model
variable {T : Tables2} {x : QX T} {hn ht : Handle} {rest : List (Handle × Handle)} {ci : CInfoH}

theorem tp_none (h : x.V.findV x.st hn = none) : tpGoM x ((hn, ht) :: rest) = some false := by
  simp only [tpGoM, h]

theorem tp_tyfv (h : x.V.findV x.st hn = some ci) (h2 : x.st.hasFV ci.cv.type = true) :
    tpGoM x ((hn, ht) :: rest) = some false := by
  simp only [tpGoM, h, h2, ↓reduceIte]

theorem tp_lbr (h : x.V.findV x.st hn = some ci) (h2 : x.st.hasFV ci.cv.type = false)
    (h3 : x.st.lbr ht ≠ satLbr) (h4 : x.st.lbr ht ≠ 0) : tpGoM x ((hn, ht) :: rest) = some false := by
  simp only [tpGoM, h, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

theorem tp_fv (h : x.V.findV x.st hn = some ci) (h2 : x.st.hasFV ci.cv.type = false)
    (h3 : x.st.lbr ht = 0) (h4 : x.st.hasFV ht = true) : tpGoM x ((hn, ht) :: rest) = some false := by
  have hz : (0 : Nat) ≠ satLbr := by decide
  simp only [tpGoM, h, h2, h3, hz, h4, Bool.false_eq_true, ↓reduceIte]

theorem tp_crf (h : x.V.findV x.st hn = some ci) (h2 : x.st.hasFV ci.cv.type = false)
    (h3 : x.st.lbr ht = 0) (h4 : x.st.hasFV ht = false) (h5 : crM x ht = some false) :
    tpGoM x ((hn, ht) :: rest) = some false := by
  have hz : (0 : Nat) ≠ satLbr := by decide
  simp only [tpGoM, h, h2, h3, hz, h4, h5, Bool.false_eq_true, ↓reduceIte]

theorem tp_crt (h : x.V.findV x.st hn = some ci) (h2 : x.st.hasFV ci.cv.type = false)
    (h3 : x.st.lbr ht = 0) (h4 : x.st.hasFV ht = false) (h5 : crM x ht = some true) :
    tpGoM x ((hn, ht) :: rest) = tpGoM x rest := by
  have hz : (0 : Nat) ≠ satLbr := by decide
  simp only [tpGoM, h, h2, h3, hz, h4, h5, Bool.false_eq_true, ↓reduceIte]

end Model

theorem dtPins_length (a : DTArgs) : (dtPins a).length = a.ps.length := by
  simp only [dtPins, List.length_map]

theorem dtPins_drop (a : DTArgs) {i : Nat} (hi : i < a.ps.length) :
    (dtPins a).drop i = (pinN (a.ps.getD i 0#64), pinT (a.ps.getD i 0#64)) :: (dtPins a).drop (i + 1) := by
  have hi' : i < (dtPins a).length := by rw [dtPins_length]; exact hi
  rw [List.drop_eq_getElem_cons hi']
  simp only [dtPins, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem dt_top {T : Tables2} {x : QX T} {a : DTArgs} (hm : a.m ≤ 4) : dmTpGuardM x a = tpGoM x (dtPins a) := by
  unfold dmTpGuardM; rw [ite_eq_right (by lia)]

theorem ult64l {n : Nat} (hn : n < 2 ^ 64) : (4#64).ult (BitVec.ofNat 64 n) = decide (4 < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ult64 {w : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) : w.ult (BitVec.ofNat 64 n) = decide (w.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ps_mem (a : DTArgs) {i : Nat} (hi : i < a.ps.length) : a.ps.getD i 0#64 ∈ a.ps := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem addr_swap8 (a j : BitVec 64) : a + 96#64 + j * 8#64 = a + j * 8#64 + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem add96_8 (a : BitVec 64) : a + 96#64 + 8#64 = a + 104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-! ## The found record -/

/-- The environment's cells with ENV's word list in front. -/
def EnvRestE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def EnvRestR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem env_E (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ EnvRestE S e := by
  unfold EnvCells EnvRestE; ac_rfl

theorem env_R (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ EnvRestR S e := by
  unfold EnvCells EnvRestR; ac_rfl

theorem toNat_addr {b : BitVec 64} {len o : Nat} (hg : b.toNat + 8 * len ≤ 2 ^ 64) (ho : o < len) :
    (b + BitVec.ofNat 64 (8 * o)).toNat = b.toNat + 8 * o := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by lia : 8 * o < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]

/-- **The record `env_find` found**, as one word list `A ↦₆₄* ws` of the environment's cells and the rest: its
address is `A + 8o`, its type is the low half of word `o + 2`. -/
theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : EnvRep st V img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (A : BitVec 64) (ws : List (BitVec 64)) (Rest : SepProp) (o : Nat),
      EnvCells S e = (A ↦₆₄* ws) ∗ Rest ∧ rax.toNat = A.toNat + 8 * o ∧ o + 6 ≤ ws.length ∧
      A.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ fld (ws.getD (o + 2) 0#64) 0 32 = c.cv.type ∧
      RdOK A (8 * ws.length) := by
  obtain ⟨o, ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩⟩ := h
  · have h6 := hc.1
    have hl := hr.et_le
    exact ⟨e.eb, e.ews, EnvRestE S e, o, env_E S e, toNat_addr hr.eb_geom.2 (by lia), by lia,
      hr.eb_geom.2, hc.2.2.2.1, RdOK.of_wr ha.1⟩
  · have h6 := hc.1
    have hl := hr.rt_le
    exact ⟨e.rb, e.rws, EnvRestR S e, o, env_R S e, toNat_addr (Nat.le_of_lt hr.rb_geom.2) (by lia), by lia,
      (Nat.le_of_lt hr.rb_geom.2), hc.2.2.2.1, RdOK.of_wr ha.2.2.2⟩

/-- The type of a found constant is a node of the store. -/
theorem findV_type_node {st : Store} {V : EnvV} {env : Env} (hok : EnvOKV st V env) {n : Handle} {c : CInfoH}
    (h : V.findV st n = some c) : ∃ ent, st.nodes[c.cv.type]? = some ent := by
  obtain ⟨ci, hci⟩ := ConLecheX86.Link.NatPins.findV_decodes hok h
  have hd := (ConLecheX86.Link.NatPins.decCV_parts (ConLecheX86.Link.NatPins.decCI_cv hci)).2.2
  cases hn : st.nodes[c.cv.type]? with
  | none => rw [ConLecheX86.Link.decodeE_none hn] at hd; exact absurd hd (by simp)
  | some ent => exact ⟨ent, rfl⟩

/-! ## The machine side -/

inductive Cut (T : Tables2) | entry | loop (y : QX T)

variable [XHost]

omit [XHost] in
theorem qrep_f {T : Tables2} {x : QX T} {f' : Nat} (h : QRep x) (hf : f' ≤ x.f) : QRep { x with f := f' } :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

omit [XHost] in
theorem step_f {T : Tables2} {x : QX T} {f' : Nat} (hf : f' ≤ x.f) : CheckStep x { x with f := f' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩

theorem ef_pre_eq (y : ConLecheX86.F2.Prove.Env.FindArgs) (t : MachineData) :
    ConLecheX86.F2.Prove.Env.envFindC.pre y t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ EnvCells t.regs.r14.toBitVec y.e ∗
      FuelCell t.regs.r14.toBitVec y.f := rfl

def cuts (T : Tables2) (c : QArgs T DTArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "dm_tp_guard" | .loop _ => "dm_tp_guard__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi
    | .loop y => fun s => s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rbx.toBitVec = c.a.A ∧ c.a.m ≤ 4 ∧ s.regs.r12.toBitVec.toNat ≤ c.a.m ∧ CheckStep c.x y ∧
        QRep y ∧ tpGoM c.x (dtPins c.a) = tpGoM c.x ((dtPins c.a).drop s.regs.r12.toBitVec.toNat)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dmTpGuardC T).pre c t.noMem ∗ R))
    | .loop y => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion c.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - c.x.lo.toNat) ∗
        ((QCells y ∗ DTCells c.a) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ => fun s => c.a.m - s.regs.r12.toBitVec.toNat

theorem args_eq (T : Tables2) (c : QArgs T DTArgs) (t : MachineData) :
    (dmTpGuardC T).args c t = (t.regs.r14.toBitVec = c.x.S ∧ t.regs.r15.toBitVec = c.x.B ∧
      (sigDT T).regs c.x c.a t ∧ QRep c.x ∧ c.x.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat) := rfl

theorem acc_eq (T : Tables2) (c : QArgs T DTArgs) (t : MachineData) :
    (dmTpGuardC T).acc c t = (QAcc c.x ∧ (RdOK (c.a.A + 16#64) 8 ∧ RdOK (c.a.A + 96#64) (8 * c.a.ps.length)) ∧
      StackArea c.x.lo t.regs.rsp.toBitVec) := rfl

theorem pre_eq (T : Tables2) (c : QArgs T DTArgs) (t : MachineData) :
    (dmTpGuardC T).pre c t = QCells c.x ∗ DTCells c.a ∗
      memRegion c.x.lo (t.regs.rsp.toBitVec.toNat - c.x.lo.toNat) := rfl

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (c : QArgs T DTArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (dmTpGuardC T).args c t) (hacc : (dmTpGuardC T).acc c t) :
    (cuts T c R ra t).Region ((dmTpGuardC T).Outcome 0 c R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi⟩ := hpre
  rw [args_eq] at hargs
  rw [acc_eq] at hacc
  obtain ⟨h14t, h15t, ⟨hdit, hm64, hml, hpl4, hnodes⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hrdm, hrdp⟩, harea⟩ := hacc
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hroom32 : c.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; lia
  have harea' : StackArea c.x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 32) hroom32
  have hA : s.regs.rdi.toBitVec = c.a.A := by rw [hdi]; exact hdit
  have hrdm' : RdOK (s.regs.rdi.toBitVec + 16#64) 8 := by rw [hA]; exact hrdm
  rw [pre_eq, ← hsp, stack_split hroom32, frame32]
  simp only [DTCells]
  rw [← hA]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, by xdrop hm⟩
  ·
    have hle : (4#64).ult (BitVec.ofNat 64 c.a.m) = false := by assumption
    rw [ult64l hm64] at hle
    simp only [decide_eq_false_iff_not] at hle
    xcut (.loop c.x)
    · refine ⟨?_, hsaved.2.1, h14', h15', hdf, hkept, hA, by lia, Nat.zero_le _, step_refl c.x, hrep, rfl⟩
      rw [hsp]
    · rw [hsaved.1, hsaved.2.2.1, hsaved.2.2.2.1, hA] at hm
      simp only [DTCells]
      xnorm_at hm
      xsep hm
    · show c.a.m - (0#64).toNat < 2 ^ 64
      simp only [BitVec.toNat_ofNat]; lia

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (c : QArgs T DTArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (dmTpGuardC T).args c t) (hacc : (dmTpGuardC T).acc c t)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (y : QX T) :
    (cuts T c R ra t).Region ((dmTpGuardC T).Outcome 0 c R ra t) (.loop y) := by
  xenter hk
  obtain ⟨hsp, hbp, h14', h15', hdf, hkept, hbx, hm4, hi, hstep, hrepy, hgo⟩ := hpre
  rw [args_eq] at hargs
  rw [acc_eq] at hacc
  obtain ⟨h14t, h15t, ⟨hdit, hm64, hml, hpl4, hnodes⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hrdm, hrdp⟩, harea⟩ := hacc
  have h14 : s.regs.r14.toBitVec = c.x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = c.x.B := by rw [h15']; exact h15t
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroomT : c.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have harea8 : StackArea c.x.lo (s.regs.rsp.toBitVec - 8) := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 from hrsp8]
    exact harea.below hroomT
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := harea8.guard (by have := harea8.1; lia)
  have hsr8 : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - 32#64 from hrsp8]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hlo : y.lo = c.x.lo := hstep.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst : y.st = c.x.st := hstep.2.2.1
  have hqaccy : QAcc y := qacc_step hstep hqacc
  have hlen : c.a.ps.length = c.a.m := hml hm4
  have hi32 : s.regs.r12.toBitVec.toNat < 2 ^ 32 := by lia
  have hsR : X86WP.RdOK s.regs.rsp.toBitVec 32 := by
    have h := (harea.guard (slack := 32) hroomT).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have hS : y.S = c.x.S := hstep.1
  have hB : y.B = c.x.B := hstep.2.1
  have hyS : y.S = s.regs.r14.toBitVec := by rw [hS, h14]
  have hyB : y.B = s.regs.r15.toBitVec := by rw [hB, h15]
  have hrdm' : RdOK (s.regs.rbx.toBitVec + 16#64) 8 := by rw [hbx]; exact hrdm
  have hV : y.V = c.x.V := hstep.2.2.2.2.2.1
  simp only [DTCells, QCells, StoreCells2]
  rw [← hbx, hyS, hyB]
  xstep 3
  rotate_left
  ·
    have hlt : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 c.a.m) = true := by assumption
    rw [ult64 hm64] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hil : s.regs.r12.toBitVec.toNat < c.a.ps.length := by lia
    have hwmem := ps_mem c.a hil
    obtain ⟨⟨vn, hvn⟩, ⟨vt, hvt⟩⟩ := hnodes _ hwmem
    have hdrop := dtPins_drop c.a hil
    have hrdp' : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 96#64) 8 := by
      rw [← hbx] at hrdp
      refine hrdp.within ?_
      have : (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 96#64 - (s.regs.rbx.toBitVec + 96#64)).toNat =
          s.regs.r12.toBitVec.toNat * 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    rw [wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8]
    xrun hk
    xcallHe hef with (⟨y.st, y.V, y.img, y.e, pinN (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64), 0, y.f⟩ :
      ConLecheX86.F2.Prove.Env.FindArgs) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ef_pre_eq, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨⟨hrepy.img, hrepy.env, by rw [hst]; exact ⟨vn, hvn⟩, zext32_toNat _⟩, hrepy.fuel⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [← hyS, ← hyB]; exact ⟨hqaccy.1, hqaccy.2.2.1⟩
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [ConLecheX86.F2.Prove.Env.envFindC, afterCall, MachineData.noMem] at hres1
      simp only [ConLecheX86.F2.Prove.Env.envFindC]
      refine wpS_open1 (fun f' hf' => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
      obtain ⟨hres, hdi1, h91, h101, h111⟩ := hres1
      cases hfv : EnvV.findV y.st y.V (pinN (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) with
      | none =>
        rw [hfv] at hres
        obtain ⟨hax, hdx1⟩ := hres
        xstep 2
        rotate_left
        · exfalso
          have h0 : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
          rw [hax] at h0
          exact absurd h0 (by decide)
        xrun hk
        xend
        have hno : dmTpGuardM c.x c.a = some false := by
          rw [dt_top hm4, hgo, hdrop]; exact tp_none (by rw [← hst, ← hV]; exact hfv)
        refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := { y with f := f' }) (v1 := t.regs.rbx.toBitVec)
          (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
          hkept (step_trans hstep (step_f hf')) (qrep_f hrepy hf') hno rfl ?_
        · dsimp only
        · simp only [sigDT, DTCells, QCells]
          rw [← hbx, hyS, hyB, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
          xsep hm
      | some ci =>
        rw [hfv] at hres
        have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrepy.env hres
        obtain ⟨A, ws, Rest, o, hEnv, hax, ho6, hg, hty, hRA⟩ :=
          crec_split hrepy.env hqaccy.2.2.1 hres s.regs.r14.toBitVec
        rw [hEnv]
        simp only [StoreCells2]
        have i2 : (s1.regs.rax.toBitVec + 16#64 - A).toNat / 8 = o + 2 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hX : @Eq Nat ((ws.getD (o + 2) 0#64).toNat % 2 ^ 32) ci.cv.type := by
          simpa only [fld, Nat.pow_zero, Nat.div_one] using hty
        obtain ⟨entT, hentT⟩ := findV_type_node hrepy.okv hfv
        have htlt : @LT.lt Nat _ ci.cv.type y.st.top := lt_top_of_nodes hrepy.img.wf hentT
        have htop := hrepy.img.wf.top_le
        have hcap := hrepy.img.wf.cap_le
        have hlenI := hrepy.img.arena.len
        have htyl : @LT.lt Nat _ ci.cv.type y.img.us.length := by lia
        have hty32 : @LT.lt Nat _ ci.cv.type (2 ^ 32) := by lia
        have hBw : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := by rw [← hyB]; exact hqaccy.1.2.1
        have hBr : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := hBw
        have hrcx : @Eq Nat (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64))).toNat ci.cv.type := by
          simp only [BitVec.toNat_setWidth]; lia
        have hra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
          refine hRA.within ?_
          have : (s1.regs.rax.toBitVec + 16#64 - A).toNat = 8 * o + 16 := by
            simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          lia
        obtain ⟨entW, hentW, -⟩ := node?_eq_some (by rw [hst]; exact hvt :
          y.st.node? (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = some (.e vt))
        have hwlt : @LT.lt Nat _ (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64 >>> 32).toNat y.st.top :=
          lt_top_of_nodes hrepy.img.wf hentW
        have hwl : (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64 >>> 32).toNat < y.img.us.length := by lia
        have hwl' : (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64).toNat >>> 32 < y.img.us.length := by
          rw [← BitVec.toNat_ushiftRight]; exact hwl
        have hwl'' : (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64).toNat / 2 ^ 32 < y.img.us.length := by
          rw [← Nat.shiftRight_eq_div_pow]; exact hwl'
        have hidxW : (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64 >>> 32).toNat =
            pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64) := rfl
        xstep 3
        · exact absurd (by assumption) hne0
        rw [i2]
        obtain ⟨HlT, HfT, -⟩ := hdr_fields hrepy.img hentT
        obtain ⟨HlW, HfW, -⟩ := hdr_fields hrepy.img hentW
        have hfvC : c.x.V.findV c.x.st (pinN (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = some ci := by
          rw [← hst, ← hV]; exact hfv
        have hgo1 : tpGoM c.x (dtPins c.a) = tpGoM c.x ((pinN (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64),
            pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) ::
              (dtPins c.a).drop (s.regs.r12.toBitVec.toNat + 1)) := by rw [hgo, hdrop]
        xrun hk
        ·
          xend
          exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' rfl hkept, by xdrop hm⟩
        ·
          rename_i _ hT _ _ _ hns _ hz _ h8
          rw [hrcx, ← lo_hdrAt] at hT
          rw [hidxW, ← lo_hdrAt] at hns hz h8
          have hfvT : c.x.st.hasFV ci.cv.type = false := by
            have := b8_zero hT; rw [HfT, hst] at this; simpa using this
          have hl0 : c.x.st.lbr (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = 0 := by
            rw [← hst, ← HlW]; exact hi_zero hz
          have hfvW : c.x.st.hasFV (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = false := by
            have := b8_zero h8; rw [HfW, hst] at this; simpa using this
          have hstep1 : CheckStep c.x { y with f := f' } := step_trans hstep (step_f hf')
          xcallHe hcr with (⟨{ y with f := f' }, pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)⟩ :
            QArgs T Handle) (frame := F)
          case hd => lia
          case hmem =>
            simp only [crC, qC, sigE, QCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, memRegion_zero]
            rw [hlo, hyS, hyB, hEnv]
            xnormt
            xent
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          case hdf => rfl
          case hargs =>
            simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨hyS.symm, hyB.symm, ⟨rfl, vt, by rw [hst]; exact hvt⟩, qrep_f hrepy hf', ?_⟩
            rw [hlo, hsr8]; lia
          case hacc =>
            simp only [crC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hqaccy, trivial, by rw [hlo]; exact harea8⟩
          case hstk => exact hstk0
          case hend =>
            intro ra' a' s' hends hm'
            exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
          case hret =>
            intro s2 hres2
            simp only [crC, qC] at hres2 ⊢
            obtain ⟨b, hb, hrax⟩ := hres2
            simp only [resB, afterCall] at hrax
            rw [crM_step hstep1] at hb
            refine wpS_open1 (fun z hz => ?_)
            obtain ⟨hstep2, hrepz⟩ := hz
            simp only [sigE, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
            xrun hk
            ·
              have hbt : b = true := b_true hrax (by assumption)
              subst hbt
              have hinc : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec + 1#32)).toNat =
                  s.regs.r12.toBitVec.toNat + 1 := by
                simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              xcut (.loop z)
              · refine ⟨hsp, hbp, h14', h15', rfl, hkept, hbx, hm4, ?_, step_trans hstep1 hstep2, hrepz, ?_⟩
                · simp only [hinc]; lia
                · simp only [hinc]; rw [hgo1, tp_crt hfvC hfvT hl0 hfvW hb]
              · rw [hlo] at hm
                simp only [DTCells]
                rw [← hbx, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
                xnorm_at hm
                xsep hm
              · simp only [hinc]; lia
            ·
              have hbf : b = false := b_false hrax (by assumption)
              subst hbf
              xend
              refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := z) (b := false) (v1 := t.regs.rbx.toBitVec)
                (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl
                ⟨rfl, hbp, rfl, rfl, h14', h15'⟩ hkept (step_trans hstep1 hstep2) hrepz
                (by rw [dt_top hm4, hgo1]; exact tp_crf hfvC hfvT hl0 hfvW hb) rfl ?_
              · dsimp only
              · rw [hlo] at hm
                simp only [sigDT, DTCells]
                rw [← hbx, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
                xnorm_at hm
                xsep hm
        ·
          rename_i hT _
          rw [hrcx, ← lo_hdrAt] at hT
          have hfvT : c.x.st.hasFV ci.cv.type = true := by rw [← hst]; exact cast HfT (b8_one hT)
          xend
          refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := { y with f := f' }) (b := false)
            (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl
            ⟨rfl, hbp, rfl, rfl, h14', h15'⟩ hkept (step_trans hstep (step_f hf')) (qrep_f hrepy hf')
            (by rw [dt_top hm4, hgo1]; exact tp_tyfv hfvC hfvT) rfl ?_
          · dsimp only
          · simp only [sigDT, DTCells, QCells, StoreCells2]
            rw [← hbx, hyS, hyB, hEnv, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
            xsep hm
        ·
          rename_i hT _ _ _ hns _ hnz _
          rw [hrcx, ← lo_hdrAt] at hT
          rw [hidxW, ← lo_hdrAt] at hns hnz
          have hfvT : c.x.st.hasFV ci.cv.type = false := by
            have := b8_zero hT; rw [HfT, hst] at this; simpa using this
          have h1 : c.x.st.lbr (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) ≠ satLbr := by
            rw [← hst, ← HlW]; exact hi_ne_sat hns
          have h2 : c.x.st.lbr (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) ≠ 0 := by
            rw [← hst, ← HlW]; exact hi_ne_zero hnz
          xend
          refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := { y with f := f' }) (b := false)
            (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl
            ⟨rfl, hbp, rfl, rfl, h14', h15'⟩ hkept (step_trans hstep (step_f hf')) (qrep_f hrepy hf')
            (by rw [dt_top hm4, hgo1]; exact tp_lbr hfvC hfvT h1 h2) rfl ?_
          · dsimp only
          · simp only [sigDT, DTCells, QCells, StoreCells2]
            rw [← hbx, hyS, hyB, hEnv, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
            xsep hm
        ·
          rename_i hT _ _ _ hns _ hz _ h8 _
          rw [hrcx, ← lo_hdrAt] at hT
          rw [hidxW, ← lo_hdrAt] at hz h8
          have hfvT : c.x.st.hasFV ci.cv.type = false := by
            have := b8_zero hT; rw [HfT, hst] at this; simpa using this
          have hl0 : c.x.st.lbr (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = 0 := by
            rw [← hst, ← HlW]; exact hi_zero hz
          have hfvW : c.x.st.hasFV (pinT (c.a.ps.getD s.regs.r12.toBitVec.toNat 0#64)) = true := by
            rw [← hst]; exact cast HfW (b8_one h8)
          xend
          refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := { y with f := f' }) (b := false)
            (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ rfl
            ⟨rfl, hbp, rfl, rfl, h14', h15'⟩ hkept (step_trans hstep (step_f hf')) (qrep_f hrepy hf')
            (by rw [dt_top hm4, hgo1]; exact tp_fv hfvC hfvT hl0 hfvW) rfl ?_
          · dsimp only
          · simp only [sigDT, DTCells, QCells, StoreCells2]
            rw [← hbx, hyS, hyB, hEnv, wordsRO_splitB _ s.regs.r12.toBitVec c.a.ps hil, addr_swap8, add96_8]
            xsep hm
  ·
    have hge : s.regs.r12.toBitVec.ult (BitVec.ofNat 64 c.a.m) = false := by assumption
    rw [ult64 hm64] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hjm : s.regs.r12.toBitVec.toNat = c.a.m := by lia
    have hyes : dmTpGuardM c.x c.a = some true := by
      rw [dt_top hm4, hgo, hjm, ← hlen, ← dtPins_length, List.drop_length]; rfl
    xrun hk
    xend
    refine qc_ret24 (sig := sigDT T) (m := dmTpGuardM) (y := y) (v1 := t.regs.rbx.toBitVec)
      (v2 := t.regs.r12.toBitVec) (v3 := t.regs.r13.toBitVec) hsp hroomT ?_ hdf ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
      hkept hstep hrepy hyes rfl ?_
    · dsimp only
    · simp only [sigDT, DTCells, QCells, StoreCells2]
      rw [← hbx, hyS, hyB]
      xsep hm

/-- **`dm_tp_guard` meets `dmTpGuardC T`** on every host that holds its code, at every placement `k`, RELATIVE to
`env_find`'s contract `envFindC` and `consts_resolve`'s contract `crC T`. -/
theorem dmTpGuard_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard") := by
  intro c R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T c R ra t).runs_label
    (fun | .entry => r_entry hk T c R ra t hargs hacc
         | .loop y => r_loop hk T hef hcr c R ra t hargs hacc hal y)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
