import ConLecheX86.F2.Prove.Env.RecordArea
import ConLecheX86.F2.Prove.Env.LitTableTest
import ConLecheX86.F2.Prove.Env.TestModelSlots
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeForms
import ConLecheX86.F2.Prove.F9.PinsC.NatShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Pin (PinsOK)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB LList)
open ConLecheX86.F2.Prove.F9.PinsC.NatShape (off3 crec_fields)
open ConLecheX86.F2.Prove.F9.PinsB.LitShape (SlotsTie SArgs OArgs Beside ownedC ownedC_meets litShapeSC SRest)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- Every constant that the view finds decodes. -/
def FoundDec (st : Store) (V : EnvV) : Prop := ∀ n c, V.findV st n = some c → ∃ v, st.decCV c.cv = some v

/-- The argument of `lit_name_ok`: a name; the fixed slots hold the pinned names and types. -/
def sigName : ESig Handle where
  regs x n t := t.regs.rdi.toBitVec.toNat % 2 ^ 32 = n ∧ (∃ v, x.st.node? n = some (.n v)) ∧ PinsOK x.st x.hs ∧
    FoundDec x.st x.V
  need := 32

/-- The constant found at a name handle has that name. -/
theorem found_name {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {n : Handle} {c : CInfoH} (hf : V.findV st n = some c) :
    c.cv.name = n := by
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    cases hf
    simpa using List.find?_some hc'
  · unfold EnvT.findH at hf
    split at hf
    · rename_i i hi
      have hd : st.declOf n ≠ 0 := by rw [hi]; omega
      obtain ⟨v, hv⟩ := hr.decl_name n hd
      exact hr.name n v i c hv hi hf
    · cases hf

/-- `lit_name_ok`'s answer at a found constant. -/
theorem nameOkM_found {st : Store} {V : EnvV} {n : Handle} {c : CInfoH} (h : V.findV st n = some c) :
    nameOkM st V n = litShapeOkH st c.cv := by unfold nameOkM; rw [h]

theorem nameOkM_none {st : Store} {V : EnvV} {n : Handle} (h : V.findV st n = none) : nameOkM st V n = some false := by
  unfold nameOkM; rw [h]

variable [XHost]

/-- **The contract of `lit_name_ok`.** -/
def litNameC : Contract (EArgs Handle) := eC sigName (fun x n => (nameOkM x.st x.V n).getD false)

def ln0 : Program := ⸨prog|
lit_name_ok:
    subq $8, %rsp
    movl %edi, %edi
    callq env_find
    testq %rax, %rax
    je lit_name_ok__no
    movl 12(%rax), %esi
    leaq (%rdx,%rsi,8), %rsi
    movl 16(%rax), %edx
    addq $8, %rsp
    jmp lit_shape_ok⸩

def ln1 : Program := ⸨prog|
lit_name_ok__no:
    xorl %eax, %eax
    addq $8, %rsp
    retq⸩

def codeName : Program := ln0 ++ ln1

theorem tail_shape {T : MachineState → Prop} {t s : MachineData} {x : EX} {R P Rest : SepProp} {ra : Int64} {f : Nat}
    {n : Handle} {c : CInfoH} (L : LList) (htie : SlotsTie)
    (hc : litShapeSC.Meets 0 (Kraken.Labels.label! "lit_shape_ok")) (hmem : P ⊢ Body x R ra t f)
    (hcells : EnvCells t.regs.r14.toBitVec x.e = ((L.lb ↦₆₄* L.lw) ∗ Rest)) 
    (hL : ConLecheX86.Prove.F1.Decl.LpsAt L.lw L.lw.length L.o c.cv.lps) (hLa : L.acc)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x) (hf : f ≤ x.f)
    (hroom : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hdi : s.regs.rdi.toBitVec.toNat = c.cv.name) (hsi : s.regs.rsi.toBitVec = L.addr)
    (hdx : s.regs.rdx.toBitVec.toNat = c.cv.type) (hn32 : c.cv.name < 2 ^ 32) (ht32 : c.cv.type < 2 ^ 32)
    (hpins : PinsOK x.st x.hs) (hv : ∃ v, x.st.decCV c.cv = some v) (hfv : x.V.findV x.st n = some c)
    (hE : ∀ st, litNameC.Outcome 0 ⟨x, n⟩ R ra t st → T st) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "lit_shape_ok") s (Satisfies P) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hps, hm⟩ := htie _ _ _ hrep.img.wf hpins hv
  let g : OArgs := ⟨⟨t.regs.r14.toBitVec, t.regs.r15.toBitVec, x.st, x.img.us, x.hs, x.lim, x.lo, L.addr, c.cv⟩, L⟩
  have hsl := hrep.slack
  have hst : StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img =
      X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗ SRest t.regs.r14.toBitVec x.img := rfl
  have hB : Body x R ra t f = ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((L.lb ↦₆₄* L.lw) ∗ Beside g.x t.regs.rsp.toBitVec) ∗
        ((SRest t.regs.r14.toBitVec x.img ∗ Rest ∗ FuelCell t.regs.r14.toBitVec f) ∗ R))) := by
    unfold Body ECells Beside
    rw [hst, hcells]
    show _ = (_ ∗ ((_ ∗ (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗
      LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ _))
    rw [area8 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
    ac_rfl
  intro mm hmm
  have h1 : mm ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      (ownedC.pre g s.noMem ∗ ((SRest t.regs.r14.toBitVec x.img ∗ Rest ∗ FuelCell t.regs.r14.toBitVec f) ∗ R)) := by
    refine Satisfies.mono (Entails.trans hmem ?_) hmm
    rw [hB, memRegion_zero, emp_sepConj, hsp]
    show _ ⊢ _ ∗ ((_ ∗ Beside g.x s.regs.rsp.toBitVec) ∗ _)
    rw [hsp]
    exact Entails.refl _
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  refine (ownedC_meets hc).use (x := g)
    (R := (SRest t.regs.r14.toBitVec x.img ∗ Rest ∗ FuelCell t.regs.r14.toBitVec f) ∗ R) (ra := ra)
    (t := { s with dmem := mm })
    ⟨hal', hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_split_region (by omega) h)
      (X86WP.Heap.sat_split_retCell h1)⟩ ?_ ?_ ?_ ?_
  · refine ⟨⟨congrArg _ h14, congrArg _ h15, ⟨hdi, hsi, hdx⟩, ⟨hn32, ht32, hv⟩, hps, ⟨hrep.img.wf2, hrep.img.arena⟩, ?_, ?_⟩,
      rfl, hL⟩
    · show x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; exact hroom
    · show x.lo.toNat + 48 ≤ x.lim.toNat; simp only [cSlack] at hsl; omega
  · refine ⟨⟨RdOK.of_wr hacc.1.arena, (RdOK.of_wr hacc.1.state).sub 56 8 (by omega), ?_, ?_⟩, hLa⟩
    · show RdOK _ (4 * x.hs.length); rw [hrep.len]; exact hacc.2.2
    · show StackArea x.lo s.regs.rsp.toBitVec; rw [hsp]; exact harea
  · show StackAt 0 s.regs.rsp.toBitVec
    rw [hsp]; exact harea.guard (slack := 0) (by omega)
  · intro st ho
    refine Runs.done (hE st ?_)
    rcases ho with ⟨hpc, ⟨h1, h2, ⟨g1, g2, g3, g4, g5, g6⟩, h3⟩, hk, hr⟩ | ⟨hends, hany⟩
    · refine Or.inl ⟨hpc, ⟨?_, h2, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩,
        ?_⟩, ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1, hk.2.2.2.trans hkept.2.2.2⟩, ?_⟩
      · rw [h1]; show s.regs.rsp.toBitVec + 8 = _; rw [hsp]
      · have e : ({ s with dmem := mm } : MachineData).regs.rsp.toBitVec = t.regs.rsp.toBitVec := hsp
        rw [e] at h3
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h => ?_) h) h3
        rw [← sepConj_assoc] at h
        refine Satisfies.mono (sepConj_mono_left ?_) h
        show ((L.lb ↦₆₄* L.lw) ∗ Beside g.x s.regs.rsp.toBitVec) ∗ _ ⊢ ∃∗ f' : Nat, ⌜f' ≤ x.f⌝ ∗
          (ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))
        refine entails_trans ?_ (sepExists_intro f)
        refine entails_trans ?_ (pure_intro hf)
        rw [hsp]
        unfold ECells
        rw [hst, hcells]
        show ((_ ∗ (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us ∗
          LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ _) ⊢ _
        exact Entails.of_eq (by ac_rfl)
      · show resB ((nameOkM x.st x.V n).getD false) st.data.noMem
        obtain ⟨b, hb, hr⟩ := hr
        have e : nameOkM x.st x.V n = some b := (nameOkM_found hfv).trans (hm.symm.trans hb)
        rw [e]; exact hr
    · refine Or.inr ⟨GiveUpAt.trans (t := t.noMem) hends h14 h15 hkept, ?_⟩
      exact any_absorb hany

omit [XHost] in
theorem list_addr {a : BitVec 64} {w : BitVec 64} :
    a + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 = a + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld w 32 32) := by
  congr 1
  have h32 : w.toNat / 2 ^ 32 < 2 ^ 32 := by have := w.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  omega

open Tbl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_name {k : Nat} (hk : XInfixAt codeName k) (htie : SlotsTie)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsh : litShapeSC.Meets 0 (Kraken.Labels.label! "lit_shape_ok"))
    (x : EArgs Handle) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ent sigName x t) :
    (cuts1 "lit_name_ok" litNameC x R ra t).Region (litNameC.Outcome 0 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hal, hdf, ⟨hdi, hN, hpins, hdec⟩, hrep, hroom, hacc, harea⟩ := hx
  have hroom32 : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hroom
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 0) (by omega)
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hsr
  have hE : ∀ a' s', GiveUpAt s.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R →
      Runs a' s' ((cuts1 "lit_name_ok" litNameC x R ra s).Tgt (litNameC.Outcome 0 x R ra s) 0) :=
    fun a' s' h hm => Runs.done (Or.inl (giveup_eC h hm))
  refine wpS_wk (body_of_entry (sig := sigName) (c := x) (t := s) (by omega)) ?_
  xrun hk
  have hdi' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a := by
    rw [← hdi]; simp only [BitVec.toNat_setWidth]; omega
  refine call_find hef X86WP.tgt_label (Entails.refl _) rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ hal hrep (Nat.le_refl _)
    (by omega) hacc harea (n := x.a) hdi' hN hE ?_
  intro s1 f1 hf1 hres h1di h19 h110 h111
  clear h19 h110 h111
  cases hfv : x.x.V.findV x.x.st x.a with
  | none =>
    rw [hfv] at hres
    obtain ⟨hax, -⟩ := hres
    unfold Body
    xrun hk
    refine exit_end fun m hm => ?_
    refine ret_eC (by omega) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hf1 ?_ hm
    show resB ((nameOkM x.x.st x.x.V x.a).getD false) _
    rw [nameOkM_none hfv]; rfl
  | some c =>
    rw [hfv] at hres
    obtain ⟨a, ws, lim, o, Rest, hcells, hdx1, hax, hc, hlim, hpos, hgeo, hwl, hwE⟩ :=
      crecAt_area (S := s.regs.r14.toBitVec) hrep.env hacc.2.1 hres
    have ho6 := hc.1
    have hne0 : s1.regs.rax.toBitVec ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat (hax.symm.trans h0)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    obtain ⟨-, e2, e1⟩ := off3 hax hgeo (Nat.le_trans ho6 hlim)
    have i2 : (s1.regs.rax.toBitVec + 16#64 - a).toNat / 8 = o + 2 := by omega
    have i1 : (s1.regs.rax.toBitVec + 12#64 - a).toNat / 8 = o + 1 := by omega
    have m1 : (s1.regs.rax.toBitVec + 12#64 - a).toNat % 8 = 4 := by omega
    obtain ⟨-, ft, -, -⟩ := crec_fields hc
    have ra12 : RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
      rw [X86WP.eq_add_of_toNat e1]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have ra16 : RdOK (s1.regs.rax.toBitVec + 16#64) 4 := by
      rw [X86WP.eq_add_of_toNat e2]; exact X86WP.RdOK.of_wr (hwE.sub _ 4 (by omega))
    have hB : ∀ f', Body x.x R ra s f' = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.x.img ∗ ((a ↦₆₄* ws) ∗ Rest) ∗
          FuelCell s.regs.r14.toBitVec f' ∗ LimitCell s.regs.r14.toBitVec x.x.lim ∗ HCells s.regs.r14.toBitVec x.x.hs) ∗
          memRegion x.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.x.lo.toNat)) ∗ R := by
      intro f'; unfold Body ECells; rw [hcells]
    have hname := found_name hrep.env hfv
    have hlist := hc.2.2.1
    rw [hB]
    xrun hk
    all_goals (try exact absurd ‹s1.regs.rax.toBitVec = 0#64› hne0)
    refine tail_shape (n := x.a) (c := c) (f := f1) ⟨a, ws, ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32⟩ htie hsh
      (by rw [hB]; exact Entails.refl _) hcells ?_ (RdOK.of_wr hwE) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      ⟨rfl, rfl, rfl, rfl⟩ hal hrep hf1 hroom32 hacc harea ?_ ?_ ?_ ?_ ?_ hpins (hdec _ _ hfv) hfv
      (fun st ho => Or.inl ho)
    · exact ⟨Nat.le_trans hlist.1 hlim, hlist.2.1, hlist.2.2⟩
    · show s1.regs.rdi.toBitVec.toNat = _
      rw [h1di, hname]; exact hdi'
    · show s1.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((s1.regs.rax.toBitVec + 12#64 - a).toNat / 8) 0#64 >>>
          (8 * ((s1.regs.rax.toBitVec + 12#64 - a).toNat % 8)))) * 8#64 = _
      rw [i1, m1, hdx1]; exact list_addr
    · show (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD ((s1.regs.rax.toBitVec + 16#64 - a).toNat / 8) 0#64))).toNat = _
      rw [i2, ← ft]; simp only [BitVec.toNat_setWidth]; omega
    · rw [hname, ← hdi]; exact Nat.mod_lt _ (by decide)
    · rw [← ft]; exact Nat.mod_lt _ (by decide)

/-- **`lit_name_ok` meets its contract**, given `env_find`'s and `lit_shape_ok`'s. -/
theorem lit_name_ok_test {k : Nat} (hk : XInfixAt codeName k) (htie : SlotsTie)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsh : litShapeSC.Meets 0 (Kraken.Labels.label! "lit_shape_ok")) :
    litNameC.Meets 0 (Kraken.Labels.label! "lit_name_ok") :=
  meets1 fun x R ra t hx => r_name hk htie hef hsh x R ra t hx

end ConLecheX86.F2.Prove.Env.Tests
