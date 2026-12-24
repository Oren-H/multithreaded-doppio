import ConLecheX86.F2.Prove.F9.CrEntry
import ConLecheX86.F2.Prove.F9.CrBCuts
import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.F2.Prove.F9.CrBOut
import ConLecheX86.F2.Prove.F9.CrOut
import ConLecheX86.F2.Prove.F9.CrBCall
import ConLecheX86.F2.Prove.F9.CrCall
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.F2.Prove.F9.CrShape
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open X86WP (XHost XInfixAt)
open ConLecheX86.F2.Prove.F9.CrBCode
open ConLeche (natName natZeroName natSuccName)
open ConLecheX86.Prove.F7.LitOk (slotsOf slotsOf_two NamesAt)

namespace ConLecheX86.F2.Prove.F9.Cr.B
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

/-! ## The model side: the base test, the leaves, the shapes -/

theorem ent_nb_bit {x : CArgs} (har : ArenaOK2 x.st x.img.us) {v : NodeE} (hv : x.st.node? x.h = some (.e v))
    (hb : (x.img.us.getD x.h 0#32 &&& 1024#32 == 0#32) = false) :
    (x.V.ovl.isEmpty && x.st.resBit x.h) = false := by
  have hr := rd_res har hv
  have h2 : x.st.resBit x.h = false := by
    cases hc : x.st.resBit x.h
    · rfl
    · exfalso; have := hr.2 hc; rw [this] at hb; exact absurd hb (by decide)
  simp [h2]

/-! ## The tail jumps -/

def FindRest (x : CArgs) : SepProp :=
  LitCell x.S x.lr ∗ (ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.hs) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
    ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws)

def NamesRest (x : CArgs) : SepProp :=
  LitCell x.S x.lr ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws)

theorem ent_find_post {ans : Handle → Option Bool} {x : CArgs} {n : Handle} {r : BitVec 64} {R : SepProp}
    (hok : AOK ans x x.aws) :
    (∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ FindCells { x with h := n } f' r) ∗ (FindRest x ∗ R) ⊢
      (∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat, ⌜AOK ans x aws' ∧ f' ≤ x.f⌝ ∗ CrCells x aws' f' r) ∗ R := by
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun f' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hf' => ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right x.aws ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right f' ?_
  rw [sepConj_assoc]
  refine Entails.pure_right ⟨hok, hf'⟩ ?_
  simp only [FindCells, CrCells, FindRest]
  xent

theorem ent_names_post {ans : Handle → Option Bool} {x : CArgs} {i c : Nat} {r : BitVec 64} {R : SepProp}
    (hok : AOK ans x x.aws) :
    (∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ NamesCells { x with h := i, c := c } f' r) ∗ (NamesRest x ∗ R) ⊢
      (∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat, ⌜AOK ans x aws' ∧ f' ≤ x.f⌝ ∗ CrCells x aws' f' r) ∗ R := by
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun f' => ?_
  rw [sepConj_assoc]
  refine Entails.pure_left fun hf' => ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right x.aws ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right f' ?_
  rw [sepConj_assoc]
  refine Entails.pure_right ⟨hok, hf'⟩ ?_
  simp only [NamesCells, CrCells, NamesRest]
  xent

variable [XHost]

theorem ent_tail_out {α : Type} {c : Contract α} {y : α} {R' : SepProp} {ans : Handle → Option Bool} {x : CArgs}
    {R : SepProp} {ra : Int64} {t s1 : MachineData} {st : MachineState}
    (hsp : s1.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s1) (hk : Kept t s1)
    (hpost : c.post y s1.noMem st.data.noMem ∗ R' ⊢ (crGoX ans).post x s1.noMem st.data.noMem ∗ R)
    (hres : c.res y s1.noMem st.data.noMem → (crGoX ans).res x t.noMem st.data.noMem)
    (hends : c.ends y s1.noMem st.pc st.data.noMem →
      ConLecheX86.Prove.Exit.GiveUpAt s1.noMem st.pc st.data.noMem ∧ st.pc = Kraken.Labels.label! "cl_exhausted")
    (hR : SepProp.anyHeap ∗ R' ⊢ SepProp.anyHeap ∗ R)
    (h : c.Outcome 0 y R' ra s1 st) : (crGoX ans).Outcome 0 x R ra t st := by
  obtain ⟨hb, hp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hb', hp', h12', h13', h14', h15'⟩, hm⟩, hk', hres'⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf, ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', hres hres'⟩
    have e : (crGoX ans).post x s1.noMem st.data.noMem = (crGoX ans).post x t.noMem st.data.noMem := by
      unfold crGoX crGoC; dsimp only; rw [hsp]
    rw [← e]
    rw [hsp] at hm
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h' => h')
      (fun _ h' => SepProp.Satisfies.mono hpost h') h) hm
  · exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans (hends hend).1 h14 h15 hk, (hends hend).2⟩,
      SepProp.Satisfies.mono hR hm⟩

theorem jump_find {T : MachineState → Prop} {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64}
    {t s1 : MachineData} {P : SepProp} {n : Handle}
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find"))
    (hT : ∀ st, (crGoX ans).Outcome 0 x R ra t st → T st)
    (hsp : s1.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s1) (hdf : s1.df = false)
    (hk : Kept t s1) (h14 : s1.regs.r14.toBitVec = x.S) (h15 : s1.regs.r15.toBitVec = x.B)
    (h12 : s1.regs.r12.toBitVec = baseW x.e) (hdi : s1.regs.rdi.toBitVec.toNat = n)
    (hok : StoreImgOK2 x.st x.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e) (hnm : ∃ w, x.st.node? n = some (.n w))
    (hf64 : x.f < 2 ^ 64) (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hsa : StoreAcc2 x.B x.S x.img) (hea : EnvAcc x.e)
    (hsta : StackArea x.lo t.regs.rsp.toBitVec) (haok : AOK ans x x.aws)
    (hans : ans x.h = some (findB x.st x.V n))
    (hmem : P ⊢ (s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s1.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (FindCells { x with h := n } x.f s1.regs.rsp.toBitVec ∗ (FindRest x ∗ R))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "cr_find") s1 (SepProp.Satisfies P) := by
  have hrsp : s1.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  refine ent_exitS_tail hf (x := { x with h := n }) (R := FindRest x ∗ R) (by decide) hmem ?_ hdf
    ⟨h14, h15, h12, hdi, hok, hrep, hnm, hf64, ?_⟩ ⟨hsa, hea, ?_⟩ ?_ ?_
  · rw [hrsp]; exact hal
  · show x.lo.toNat + 16 ≤ s1.regs.rsp.toBitVec.toNat
    rw [hrsp]; exact hlo
  · show StackArea x.lo s1.regs.rsp.toBitVec
    rw [hrsp]; exact hsta
  · show StackAt 0 s1.regs.rsp.toBitVec
    rw [hrsp]; exact StackArea.guard (slack := 0) hsta (by lia)
  · intro m st _ hout
    refine hT st (ent_tail_out (s1 := { s1 with dmem := m }) hsp hsv hk ?_ ?_ (fun h => h) ent_anyAbsE hout)
    · exact ent_find_post haok
    · intro hr; exact ⟨_, hans, hr⟩

theorem jump_names {T : MachineState → Prop} {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64}
    {t s1 : MachineData} {P : SepProp}
    (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hT : ∀ st, (crGoX ans).Outcome 0 x R ra t st → T st)
    (hsp : s1.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s1) (hdf : s1.df = false)
    (hk : Kept t s1) (h14 : s1.regs.r14.toBitVec = x.S) (h15 : s1.regs.r15.toBitVec = x.B)
    (h12 : s1.regs.r12.toBitVec = baseW x.e) (hdi : s1.regs.rdi.toBitVec.toNat = 8192 + 4 * 3)
    (hsi : s1.regs.rsi.toBitVec.toNat = 3)
    (hok : StoreImgOK2 x.st x.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e) (hhs : HNames x.st x.V x.lr x.hs)
    (hf64 : x.f < 2 ^ 64) (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hsa : StoreAcc2 x.B x.S x.img) (hea : EnvAcc x.e)
    (hrH : RdOK (x.S + 8192#64) (4 * x.hs.length))
    (hsta : StackArea x.lo t.regs.rsp.toBitVec) (haok : AOK ans x x.aws)
    (hans : ans x.h = some (litN x.st x.V x.hs))
    (hmem : P ⊢ (s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s1.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (NamesCells { x with h := 3, c := 3 } x.f s1.regs.rsp.toBitVec ∗ (NamesRest x ∗ R))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "cr_names") s1 (SepProp.Satisfies P) := by
  have hrsp : s1.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hl23, hnms, -⟩ := hhs
  refine ent_exitS_tail hn (x := { x with h := 3, c := 3 }) (R := NamesRest x ∗ R) (by decide) hmem ?_ hdf
    ⟨h14, h15, h12, hdi, hsi, (show 1 ≤ 3 by decide), by show 3 + 3 ≤ x.hs.length; lia, hok, hrep, ?_, hf64, ?_⟩
    ⟨hsa, hea, hrH, ?_⟩ ?_ ?_
  · rw [hrsp]; exact hal
  · intro j hj
    have hj' : j < 3 := hj
    exact names_node hnms j hj'
  · show x.lo.toNat + 48 ≤ s1.regs.rsp.toBitVec.toNat
    rw [hrsp]; exact hlo
  · show StackArea x.lo s1.regs.rsp.toBitVec
    rw [hrsp]; exact hsta
  · show StackAt 0 s1.regs.rsp.toBitVec
    rw [hrsp]; exact StackArea.guard (slack := 0) hsta (by lia)
  · intro m st _ hout
    refine hT st (ent_tail_out (s1 := { s1 with dmem := m }) hsp hsv hk ?_ ?_ (fun h => h) ent_anyAbsE hout)
    · exact ent_names_post haok
    · intro hr; exact ⟨_, hans, hr⟩

/-! ## The tags -/

/-! ## The tail jump to `lit_stored` -/

def LitRest (x : CArgs) (r : BitVec 64) : SepProp :=
  ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* x.aws) ∗
    memRegion x.lo ((r - BitVec.ofNat 64 16).toNat - x.lo.toNat)

def litArgs (x : CArgs) : ConLecheX86.F2.Prove.F7.LitC.Args := ⟨x.st, x.V, x.img, x.e, x.f, x.lr, x.hs⟩

omit [XHost] in
theorem ent_lit_post {ans : Handle → Option Bool} {x : CArgs} {r : BitVec 64} {R : SepProp} (hok : AOK ans x x.aws)
    (hlo : x.lo.toNat + 16 ≤ r.toNat) :
    memRegion (r - BitVec.ofNat 64 16) 16 ∗
        ((∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ ConLecheX86.F2.Prove.F7.LitC.Cells x.B x.S (litArgs x) f') ∗ (LitRest x r ∗ R)) ⊢
      (∃∗ aws' : List (BitVec 64), ∃∗ f' : Nat, ⌜AOK ans x aws' ∧ f' ≤ x.f⌝ ∗ CrCells x aws' f' r) ∗ R := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun f' => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm]
  refine Entails.pure_left fun hf' => ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right x.aws ?_
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_right f' ?_
  rw [sepConj_assoc]
  refine Entails.pure_right ⟨hok, hf'⟩ ?_
  simp only [ConLecheX86.F2.Prove.F7.LitC.Cells, litArgs, CrCells, LitRest]
  rw [split16 hlo, ConLecheX86.F2.Prove.F7.LitC.words32_eq]
  xent

theorem jump_lit {T : MachineState → Prop} {ans : Handle → Option Bool} {x : CArgs} {R : SepProp} {ra : Int64}
    {t s1 : MachineData} {P : SepProp} {w : Nat}
    (hl : (ConLecheX86.F2.Prove.F7.LitC.litStoredX x.h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (hT : ∀ st, (crGoX ans).Outcome 0 x R ra t st → T st)
    (hsp : s1.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t s1) (hdf : s1.df = false)
    (hk : Kept t s1) (h14 : s1.regs.r14.toBitVec = x.S) (h15 : s1.regs.r15.toBitVec = x.B)
    (hdi : s1.regs.rdi.toBitVec.toNat = x.h) (hv : x.st.node? x.h = some (.e (.strLit w)))
    (hok : StoreImgOK2 x.st x.img) (hrep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.V x.img x.e)
    (hhs : HNames x.st x.V x.lr x.hs) (hf64 : x.f < 2 ^ 64) (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hsa : StoreAcc2 x.B x.S x.img) (hea : EnvAcc x.e)
    (hrH : RdOK (x.S + 8192#64) (4 * x.hs.length))
    (hsta : StackArea x.lo t.regs.rsp.toBitVec) (haok : AOK ans x x.aws)
    (hans : ans x.h = some (litFlagAt (litS x.st x.V x.hs) w))
    (hmem : P ⊢ (s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x x.aws x.f s1.regs.rsp.toBitVec ∗ R)) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "lit_stored") s1 (SepProp.Satisfies P) := by
  have hrsp : s1.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hlen, hnms, hbas⟩ := hhs
  have hlo1 : x.lo.toNat + 16 ≤ s1.regs.rsp.toBitVec.toNat := by rw [hrsp]; exact hlo
  refine ent_exitS_tail hl (x := litArgs x) (R := LitRest x s1.regs.rsp.toBitVec ∗ R) (ra := ra) (by decide) ?_ ?_ hdf
    ⟨⟨hok, hrep, hf64, hlen, hbas⟩, hv, hdi, hnms⟩ ⟨?_, hea, ?_⟩ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ _ ∗ _ ∗ (ConLecheX86.F2.Prove.F7.LitC.Cells s1.regs.r15.toBitVec s1.regs.r14.toBitVec (litArgs x) x.f ∗ _)
    simp only [ConLecheX86.F2.Prove.F7.LitC.Cells, litArgs, CrCells, LitRest]
    rw [h14, h15, split16 hlo1, ConLecheX86.F2.Prove.F7.LitC.words32_eq]
    xent
  · rw [hrsp]; exact hal
  · show StoreAcc2 s1.regs.r15.toBitVec s1.regs.r14.toBitVec x.img
    rw [h14, h15]; exact hsa
  · show RdOK (s1.regs.r14.toBitVec + 8192#64) 16384
    rw [h14]; rw [hlen] at hrH; exact hrH
  · show StackAt 16 s1.regs.rsp.toBitVec
    rw [hrsp]; exact StackArea.guard (slack := 16) hsta hlo
  · intro m st _ hout
    refine hT st ?_
    obtain ⟨hb, hp, h12, h13, h14', h15'⟩ := hsv
    rcases hout with ⟨hpc, ⟨hrsp', hdf', ⟨hb', hp', h12', h13', h14'', h15''⟩, hm⟩, hk', hres'⟩ | ⟨hend, hm⟩
    · refine Or.inl ⟨hpc, ⟨by rw [hrsp', hsp], hdf', ⟨hb'.trans hb, hp'.trans hp, h12'.trans h12, h13'.trans h13,
        h14''.trans h14', h15''.trans h15'⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', ⟨_, hans, hres'⟩⟩
      have hm2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => sat_join_owned (by decide) h) hm)
      apply sysv_ret_mem (by decide)
      rw [memRegion_zero, emp_sepConj, ← hrsp]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right ?_) hm2
      have e : (ConLecheX86.F2.Prove.F7.LitC.litStoredX x.h w).post (litArgs x) { s1 with dmem := m }.noMem st.data.noMem =
          (∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗ ConLecheX86.F2.Prove.F7.LitC.Cells x.B x.S (litArgs x) f') := by
        rw [← h14, ← h15]; rfl
      rw [e]
      refine SepProp.entails_trans (ent_lit_post haok hlo1) ?_
      rw [hrsp]; exact SepProp.entails_refl _
    · refine Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1 h14' h15' hk, hend.2⟩, ?_⟩
      exact SepProp.Satisfies.mono ent_anyAbsE hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs)
    (_hc : (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go_b"))
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find")) (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, haccT, hal16, hretT⟩ := hpre
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, h12, hdi, hok, hrep, ⟨v, hv⟩, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩ := hargs0
  obtain ⟨hsa, hea, hrH, hrL, hwG, hwA, hsta⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [hregs]; exact h12
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hwf := hok.wf
  have har := hok.arena
  have hlive := rd_live2 hok hv
  have hsacc := hsa
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  have haok := (aokf_init (ans := ans) hal hmo hst).1
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x x.aws x.f s.regs.rsp.toBitVec ∗ R) →
      m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0]
    rw [← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  rw [show (crGoX ans).pre x t.noMem = CrCells x x.aws x.f t.regs.rsp.toBitVec from rfl]
  simp only [CrCells, StoreCells2]
  rw [← h14s, ← h15s, ← hsp]
  rw [← h14s] at hrL hwG hwS
  rw [← h15s] at hwB
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hmemC : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
      ((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 s.regs.r14.toBitVec x.img.tapp ∗
      HotCellsLam2 s.regs.r14.toBitVec x.img.tlam ∗
      HotCellsPi2 s.regs.r14.toBitVec x.img.tpi) ∗
      EnvCells s.regs.r14.toBitVec x.e ∗ FuelCell s.regs.r14.toBitVec x.f ∗ LitCell s.regs.r14.toBitVec x.lr ∗
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
      (x.A ↦₆₄* x.aws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x x.aws x.f s.regs.rsp.toBitVec ∗ R) := by
    intro m hm
    simp only [CrCells, StoreCells2]
    rw [← h14s, ← h15s]
    exact hm
  xrun hk stops ["cr_find", "cr_names"]
  all_goals try simp only [hdis] at *
  · xend
    exact cr_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  all_goals try (
    have hnb : (x.V.ovl.isEmpty && x.st.resBit x.h) = false := ent_nb_bit har hv (by assumption))
  all_goals try (
    xcut (.compound v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        ent_compound (ent_tagE har hv ‹_› (by decide)) (by decide), ent_ans_nb hspec hv hnb, rfl⟩
    · exact hmem0 m (hmemC m hm))
  all_goals try (
    xcut (.c3 v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        ent_compound3 (ent_tagE har hv ‹_› (by decide)) (by decide), ent_ans_nb hspec hv hnb⟩
    · exact hmem0 m (hmemC m hm))
  all_goals try (xend; exact cr_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm)
  all_goals try (
    xend
    first
    | exact cr_ret0 (aws := x.aws) (f := x.f) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        hsaved hkept (aokf_init hal hmo hst) (ent_leaf hspec hv (ent_tagE har hv ‹_› (by decide)) (by decide)) rfl
        (hmem0 m (hmemC m hm))
    | exact cr_ret0 (aws := x.aws) (f := x.f) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        hsaved hkept (aokf_init hal hmo hst) (hspec.2 _ v hv ((rd_res har hv).1 ‹_›)) rfl
        (hmem0 m (hmemC m hm)))
  all_goals try (
    obtain ⟨w, rfl⟩ := ent_strlit (ent_tagE har hv (k := 10) ‹_› (by decide))
    have hlim := hgf ‹_›
    refine jump_lit (hl x.h w) (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s
      (show s.regs.rdi.toBitVec.toNat = x.h by rw [hregs]; exact hdi) hv hok hrep hhs hf64
      (by lia) hal16 hsa hea hrH hsta haok (by rw [ent_ans_nb hspec hv hnb]; rfl) ?_
    simp only [CrCells, StoreCells2]
    rw [← h14s, ← h15s]
    xent)
  all_goals try (
    have h9 := ent_tagE har hv (k := 9) ‹_› (by decide)
    have hlim := hgf ‹_›
    refine jump_names hn (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s h12s (by rfl) (by rfl) hok hrep
      hhs hf64 (by lia) hal16 hsa hea hrH hsta haok
      (by rw [ent_ans_nb hspec hv hnb]; exact ent_natlit h9) ?_
    simp only [NamesCells, NamesRest, StoreCells2]
    rw [← h14s, ← h15s, memRegion_zero]
    xent)
  all_goals try (
    obtain ⟨n, ul, rfl⟩ := ent_const_of_tag (ent_tagE har hv (k := 4) ‹_› (by decide))
    have hnm := ent_const_name hwf hv
    have hus := ent_const_us hwf hv
    have hlim := hgf ‹_›
    have hf1 : u64At x.img.us (x.h + 2) = pack n ul := rd_fields2 har hv
    have hlo32 : x.img.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 n :=
      (u64At_pack hf1 (by simp only [Handle] at *; lia) (by simp only [Handle] at *; lia)).1
    rw [hlo32]
    refine jump_find hf (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s h12s ?_ hok hrep hnm.2 hf64
      (by lia) hal16 hsa hea hsta haok (by rw [ent_ans_nb hspec hv hnb]; rfl) ?_
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at *; lia
    · simp only [FindCells, FindRest, StoreCells2]
      rw [← h14s, ← h15s, memRegion_zero]
      xent)

set_option maxHeartbeats 4000000 in
theorem r_set {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : CArgs)
    (_hc : (crGoBelowX ans x.h).Meets 0 (Kraken.Labels.label! "cr_go_b"))
    (hf : crFindX.Meets 0 (Kraken.Labels.label! "cr_find")) (hn : crNamesX.Meets 0 (Kraken.Labels.label! "cr_names"))
    (hl : ∀ h w, (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored"))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region ((crGoX ans).Outcome 0 x R ra t) .set := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hargsT, hnb0, haccT, hal16, hretT⟩ := hpre
  have hnb : (x.V.ovl.isEmpty && x.st.resBit x.h) = false := hnb0
  have hsp : s.regs.rsp = t.regs.rsp := by rw [hregs]
  have hsaved : Kraken.X64.SysV.SavedRegs t s := by
    unfold Kraken.X64.SysV.SavedRegs; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiT : s.regs.rdi = t.regs.rdi := by rw [hregs]
  have hargs0 := hargsT
  have hacc0 := haccT
  obtain ⟨h14, h15, hbx, h12, hdi, hok, hrep, ⟨v, hv⟩, hhs, hspec, hal, hmo, hst, hlo, hA, hf64⟩ := hargs0
  obtain ⟨hsa, hea, hrH, hrL, hwG, hwA, hsta⟩ := hacc0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hregs]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hregs]; exact h15
  have h12s : s.regs.r12.toBitVec = baseW x.e := by rw [hregs]; exact h12
  have hdis : s.regs.rdi.toBitVec.toNat = x.h := by rw [hregs]; exact hdi
  have hret : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hretT
  have hwf := hok.wf
  have har := hok.arena
  have hlive := rd_live2 hok hv
  have hsacc := hsa
  obtain ⟨hwS, hwB, hwT1, hwT2, hwT3⟩ := hsacc
  have haok := (aokf_init (ans := ans) hal hmo hst).1
  have hgf : s.regs.rsp.toBitVec.ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    intro h; rw [← hsp]; simpa [BitVec.ult] using h
  have hmem0 : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x x.aws x.f s.regs.rsp.toBitVec ∗ R) →
      m ⊨ Mem0 x R ra t := by
    intro m hm
    simp only [Mem0]
    rw [← hsp, memRegion_zero]
    exact SepProp.Satisfies.mono (by xent) hm
  rw [show (crGoX ans).pre x t.noMem = CrCells x x.aws x.f t.regs.rsp.toBitVec from rfl]
  simp only [CrCells, StoreCells2]
  rw [← h14s, ← h15s, ← hsp]
  rw [← h14s] at hrL hwG hwS
  rw [← h15s] at hwB
  have hh : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hmemC : ∀ m, m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
      ((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 s.regs.r14.toBitVec x.img.tapp ∗
      HotCellsLam2 s.regs.r14.toBitVec x.img.tlam ∗
      HotCellsPi2 s.regs.r14.toBitVec x.img.tpi) ∗
      EnvCells s.regs.r14.toBitVec x.e ∗ FuelCell s.regs.r14.toBitVec x.f ∗ LitCell s.regs.r14.toBitVec x.lr ∗
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗
      ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
      (x.A ↦₆₄* x.aws) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R →
      m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (CrCells x x.aws x.f s.regs.rsp.toBitVec ∗ R) := by
    intro m hm
    simp only [CrCells, StoreCells2]
    rw [← h14s, ← h15s]
    exact hm
  xrun hk stops ["cr_find", "cr_names"]
  all_goals try simp only [hdis] at *
  · xend
    exact cr_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  all_goals try (
    xcut (.compound v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        ent_compound (ent_tagE har hv ‹_› (by decide)) (by decide), ent_ans_nb hspec hv hnb, rfl⟩
    · exact hmem0 m (hmemC m hm))
  all_goals try (
    xcut (.c3 v)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdiT⟩, ⟨hargsT, haccT, hal16, hgf ‹_›, hretT⟩, hv,
        ent_compound3 (ent_tagE har hv ‹_› (by decide)) (by decide), ent_ans_nb hspec hv hnb⟩
    · exact hmem0 m (hmemC m hm))
  all_goals try (xend; exact cr_exh2 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm)
  all_goals try (
    xend
    exact cr_ret0 (aws := x.aws) (f := x.f) (b := true) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        hsaved hkept (aokf_init hal hmo hst) (ent_leaf hspec hv (ent_tagE har hv ‹_› (by decide)) (by decide)) rfl
        (hmem0 m (hmemC m hm)))
  all_goals try (
    obtain ⟨w, rfl⟩ := ent_strlit (ent_tagE har hv (k := 10) ‹_› (by decide))
    have hlim := hgf ‹_›
    refine jump_lit (hl x.h w) (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s
      (show s.regs.rdi.toBitVec.toNat = x.h by rw [hregs]; exact hdi) hv hok hrep hhs hf64
      (by lia) hal16 hsa hea hrH hsta haok (by rw [ent_ans_nb hspec hv hnb]; rfl) ?_
    simp only [CrCells, StoreCells2]
    rw [← h14s, ← h15s]
    xent)
  all_goals try (
    have h9 := ent_tagE har hv (k := 9) ‹_› (by decide)
    have hlim := hgf ‹_›
    refine jump_names hn (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s h12s (by rfl) (by rfl) hok hrep
      hhs hf64 (by lia) hal16 hsa hea hrH hsta haok
      (by rw [ent_ans_nb hspec hv hnb]; exact ent_natlit h9) ?_
    simp only [NamesCells, NamesRest, StoreCells2]
    rw [← h14s, ← h15s, memRegion_zero]
    xent)
  all_goals try (
    obtain ⟨n, ul, rfl⟩ := ent_const_of_tag (ent_tagE har hv (k := 4) ‹_› (by decide))
    have hnm := ent_const_name hwf hv
    have hus := ent_const_us hwf hv
    have hlim := hgf ‹_›
    have hf1 : u64At x.img.us (x.h + 2) = pack n ul := rd_fields2 har hv
    have hlo32 : x.img.us.getD (x.h + 2) 0#32 = BitVec.ofNat 32 n :=
      (u64At_pack hf1 (by simp only [Handle] at *; lia) (by simp only [Handle] at *; lia)).1
    rw [hlo32]
    refine jump_find hf (fun st h => Or.inl h) hsp hsaved hdf hkept h14s h15s h12s ?_ hok hrep hnm.2 hf64
      (by lia) hal16 hsa hea hsta haok (by rw [ent_ans_nb hspec hv hnb]; rfl) ?_
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at *; lia
    · simp only [FindCells, FindRest, StoreCells2]
      rw [← h14s, ← h15s, memRegion_zero]
      xent)

end ConLecheX86.F2.Prove.F9.Cr.B
