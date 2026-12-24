import ConLecheX86.F2.Prove.Kept.SecondXClear
import ConLecheX86.F2.Prove.Kept.SecondUse
import ConLecheX86.F2.Prove.Walk.JmpTail
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Cap16.ZeroSide (zwAnyC zwC ZwArgs)

namespace ConLecheX86.F2.Prove.Kept.SecondX

def X2Any (S b : BitVec 64) : SepProp :=
  ∃∗ t : X2Img, ⌜t.Fit ∧ t.base = b ∧ t.top < 2 ^ 32 ∧ (t.top = 1 → t.on = 0#32 ∧ t.ws = List.replicate (2 ^ x2Lg) 0#64)⌝ ∗ X2Cells S t

theorem X2Held.any {S b : BitVec 64} {m : ConLecheX86.Model.FormSets.Sets} : X2Held S b m ⊢ X2Any S b := by
  refine sepExists_elim fun t => pure_elim fun ⟨h, hb⟩ => Entails.sepExists_right t (Entails.pure_right ⟨h.fit, hb, ?_, fun h1 => ?_⟩ (entails_refl _))
  · rw [h.top]; split <;> decide
  · obtain ⟨hz, h0⟩ := h.top_one h1
    refine ⟨by rw [h.on, h0]; rfl, ?_⟩
    refine List.ext_getElem (by rw [h.len, List.length_replicate]) fun i h2 h3 => ?_
    have h4 := hz i (by rw [← h.len]; exact h2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at h4
    rw [h4, List.getElem_replicate]

theorem X2HeldIs.any {S b : BitVec 64} {off : Bool} {m : ConLecheX86.Model.FormSets.Sets} : X2HeldIs S b off m ⊢ X2Any S b := by
  cases off with
  | false => exact X2Held.any
  | true =>
    refine sepExists_elim fun t => pure_elim fun ⟨h, hb⟩ => ?_
    obtain ⟨ht, -, -, m', hc⟩ := h
    have e : x2Top = 3 := rfl
    exact Entails.sepExists_right t (Entails.pure_right ⟨hc.fit, hb, by lia, fun h1 => by lia⟩ (entails_refl _))

@[irreducible] def spareLen : Nat := 65536

theorem spareLen_eq : spareLen = 65536 := by unfold spareLen; rfl

def codeRules : Program := ⸨prog|
cap_zero_rules:
  subq $8, %rsp
  callq cap_zero_seen
  leaq 56098816(%r14), %rdi
  movl $524288, %esi
  callq cap_zero_seen
  addq $8, %rsp
  cmpl $1, 3876(%r14)
  jne kr_x2_clear
  retq⸩

structure ZrArgs extends ZwArgs where
  sp : List (BitVec 64)
  b : BitVec 64

variable [XHost]

def zrC : Contract ZrArgs where
  pre x t := (x.p ↦₆₄* x.ws) ∗ (((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* x.sp) ∗ X2Any t.regs.r14.toBitVec x.b)
  args x t := zwAnyC.args x.toZwArgs t ∧ x.sp.length = spareLen ∧ (t.regs.r14.toBitVec + 56098816#64).toNat + 524288 ≤ 2 ^ 64
  acc x t := WrOK x.p x.n ∧ WrOK (t.regs.r14.toBitVec + 56098816#64) 524288 ∧ WrOK t.regs.r14.toBitVec 4096 ∧ WrOK x.b x2Bytes
  post x t _ := (x.p ↦₆₄* List.replicate x.ws.length 0#64) ∗ (((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* List.replicate spareLen 0#64) ∗ X2Held t.regs.r14.toBitVec x.b ∅)
  res _ t s := s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The one cut: the entry. -/
def zrcuts (x : ZrArgs) (i : X2Img) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "cap_zero_rules"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
    (((x.p ↦₆₄* x.ws) ∗ (((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* x.sp) ∗ X2Cells t.regs.r14.toBitVec i)) ∗ R))
  meas _ _ := 0

set_option maxHeartbeats 4000000 in
theorem r_rules {k : Nat} (hk : XInfixAt codeRules k) (hz : zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) (hc : x2ClearC.Meets 32 (Kraken.Labels.label! "kr_x2_clear"))
    (x : ZrArgs) (i : X2Img) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : zrC.args x t.noMem) (hacc : zrC.acc x t.noMem) (hf : i.Fit) (hb : i.base = x.b) (ht : i.top < 2 ^ 32)
    (h1 : i.top = 1 → i.on = 0#32 ∧ i.ws = List.replicate (2 ^ x2Lg) 0#64)
    (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 32 t) (u : Unit) :
    (zrcuts x i R ra t).Region (zrC.Outcome 32 x R ra t) u := by
  xenter hk
  subst hpre
  obtain ⟨⟨hm1, hnw, hdi, hsi⟩, hsp, hspw⟩ := id hargs
  have hsp6 : x.sp.length = 65536 := hsp.trans spareLen_eq
  obtain ⟨hwA, hwSp, hwS, hw2⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hst : StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64) := ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  have hrT : RdOK (s.regs.r14.toBitVec + 3876#64) 4 := (RdOK.of_wr hwS).sub 3876 4 (by decide)
  simp only [X2Cells]
  rw [room32]
  xrun hk
  xcallH hz with (⟨x.p, x.ws⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwAnyC]; xnormt; xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs => exact ⟨hm1, hnw, hdi, hsi⟩
  case hacc => exact hwA
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hst
  case hret =>
  intro s1 hres1
  obtain ⟨-, -, -, -, hdx1, h81, h91, h101, h111⟩ := hres1
  xrun hk
  xcallH hz with (⟨s.regs.r14.toBitVec + 56098816#64, x.sp⟩ : ZwArgs)
  case hd => lia
  case hmem => simp only [zwAnyC, zwC]; xnormt; xent
  case hal => exact hal0
  case hdf => rfl
  case hargs => exact ⟨⟨8192, by decide, by rw [hsp6]⟩, by show _ + 8 * x.sp.length ≤ _; rw [hsp6]; exact hspw, rfl, by show _ = 8 * x.sp.length; rw [hsp6]; rfl⟩
  case hacc => show WrOK _ (8 * x.sp.length); rw [hsp6]; exact hwSp
  case hend => intro _ _ _ h; exact h.elim
  case hstk => exact hst
  case hret =>
  intro s2 hres2
  obtain ⟨-, -, -, -, hdx2, h82, h92, h102, h112⟩ := hres2
  xrun hk
  ·
    intro m hm
    have hd : s2.regs.rdx = s.regs.rdx := hdx2.trans hdx1
    have h8 : s2.regs.r8 = s.regs.r8 := h82.trans h81
    have h9 : s2.regs.r9 = s.regs.r9 := h92.trans h91
    have h10 : s2.regs.r10 = s.regs.r10 := h102.trans h101
    have h11 : s2.regs.r11 = s.regs.r11 := h112.trans h111
    refine ConLecheX86.F2.Prove.Walk.jmp_tail hc (y := (⟨i, ∅, 0⟩ : X2Args)) (C := zrC) (x := x) (R := R) (ra := ra) (t := s)
      (s := { s2 with regs := { s2.regs with rbx := s.regs.rbx, rsp := s.regs.rsp, rbp := s.regs.rbp, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
                      status := Flags.sub (BitVec.ofNat 32 i.top) 1#32, df := false, dmem := m })
      (F := (x.p ↦₆₄* List.replicate x.ws.length 0#64) ∗ ((s.regs.r14.toBitVec + 56098816#64) ↦₆₄* List.replicate spareLen 0#64))
      rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl hal (by decide) ?_ hf ⟨hwS, by show WrOK i.base _; rw [hb]; exact hw2⟩ hstk (fun u => ?_)
      (fun u hu => ⟨hu.1.rdx.trans hd, hu.2.trans h8, hu.1.r9.trans h9, hu.1.r10.trans h10, hu.1.r11.trans h11⟩) (fun _ _ h => h.elim) (fun st h => Or.inl h)
    · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗ (X2Cells s.regs.r14.toBitVec i ∗ (_ ∗ R))
      simp only [zwAnyC, zwC] at hm
      rw [hsp] at hm
      rw [room32]
      simp only [X2Cells]
      xsep hm
    · show X2Held s.regs.r14.toBitVec i.base ∅ ∗ _ ⊢ _ ∗ (_ ∗ X2Held s.regs.r14.toBitVec x.b ∅)
      rw [hb]
      exact Entails.of_eq (by ac_rfl)
  ·
    rename_i h0
    have hd : s2.regs.rdx = s.regs.rdx := hdx2.trans hdx1
    have h8 : s2.regs.r8 = s.regs.r8 := h82.trans h81
    have h9 : s2.regs.r9 = s.regs.r9 := h92.trans h91
    have h10 : s2.regs.r10 = s.regs.r10 := h102.trans h101
    have h11 : s2.regs.r11 = s.regs.r11 := h112.trans h111
    have ht1 : i.top = 1 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at this
      exact this
    obtain ⟨hon, hws⟩ := h1 ht1
    xend
    refine Or.inl ⟨rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, Kept.intro, ⟨hd, h8, h9, h10, h11⟩⟩
    refine sysv_ret_mem (by decide) (Satisfies.mono ?_ hm)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 32#64 from rfl, room32]
    have he : X2Rel i ∅ := by
      have h1' := X2Rel.empty (b := i.base) hf.wrap
      have : i = ⟨i.base, List.replicate (2 ^ x2Lg) 0#64, 1, 0#32⟩ := by
        cases i; simp only at hon hws ht1; subst hon; subst hws; subst ht1; rfl
      rwa [← this] at h1'
    simp only [zwAnyC, zwC]
    rw [hsp]
    have hh : X2Cells s.regs.r14.toBitVec i ⊢ X2Held s.regs.r14.toBitVec x.b ∅ := held_intro he hb
    simp only [X2Cells] at hh
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right hh)))))
    xent

theorem rules_meets_code {k : Nat} (hk : XInfixAt codeRules k) (hz : zwAnyC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) (hc : x2ClearC.Meets 32 (Kraken.Labels.label! "kr_x2_clear")) :
    zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have e : ∀ A B C D E : SepProp, A ∗ (B ∗ ((C ∗ (D ∗ X2Any t.regs.r14.toBitVec x.b)) ∗ E)) = X2Any t.regs.r14.toBitVec x.b ∗ (A ∗ (B ∗ ((C ∗ D) ∗ E))) := fun A B C D E => by ac_rfl
  have hm : t.dmem ⊨ X2Any t.regs.r14.toBitVec x.b ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗
      (((x.p ↦₆₄* x.ws) ∗ ((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* x.sp)) ∗ R))) := by rw [← e]; exact hmem
  obtain ⟨hh, hp, hj⟩ := hm
  unfold X2Any at hp
  rw [sepExists_sepConj] at hp
  obtain ⟨i, hp⟩ := hp
  dsimp only at hp
  rw [sepConj_assoc, pure_sepConj] at hp
  obtain ⟨⟨hf, hb, ht, h1⟩, hp⟩ := hp
  refine (zrcuts x i R ra t).runs_label (fun u => r_rules hk hz hc x i R ra t hargs hacc hf hb ht h1 hdf hal hstk u) () rfl rfl ⟨hh, ?_, hj⟩
  exact (Entails.of_eq (by ac_rfl)) hh hp

end ConLecheX86.F2.Prove.Kept.SecondX
