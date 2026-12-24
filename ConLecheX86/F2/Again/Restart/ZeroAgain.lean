import ConLecheX86.F2.Again.Restart.Areas
import ConLecheX86.F2.Again.Restart.ZeroAgainCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Cap16.ZeroSide (zwC ZwArgs)

namespace ConLecheX86.F2.Again.Restart

structure ZaArgs where
  S : BitVec 64
  p : BitVec 64
  n : Nat

variable [XHost]

def zaC : Contract ZaArgs where
  pre x _ := memRegion x.p x.n ∗ (memRegion (x.S + 56098816#64) 524288 ∗ memRegion (x.S + 6979325952#64) 134217728)
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec.toNat = x.n
  acc x _ := AreaOK x.p x.n ∧ AreaOK (x.S + 56098816#64) 524288 ∧ AreaOK (x.S + 6979325952#64) 134217728
  post x _ _ := (x.p ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ (((x.S + 56098816#64) ↦₆₄* List.replicate (524288 / 8) 0#64) ∗ ((x.S + 6979325952#64) ↦₆₄* List.replicate (134217728 / 8) 0#64))

theorem zaC_post (x : ZaArgs) (t s : MachineData) : zaC.post x t s = ((x.p ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ (((x.S + 56098816#64) ↦₆₄* List.replicate (524288 / 8) 0#64) ∗
    ((x.S + 6979325952#64) ↦₆₄* List.replicate (134217728 / 8) 0#64))) := rfl

/-! ## The routine -/

omit [XHost] in
theorem stack16 (r : BitVec 64) : memRegion (r - BitVec.ofNat 64 16) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have h := memRegion_split (r - 16#64) 8 8 (by lia)
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

inductive ZaCut | entry

def zaCuts (x : ZaArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ZaCut where
  lab | .entry => "cap_zero_again"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ s.regs.rdi.toBitVec = x.p ∧ s.regs.rsi.toBitVec.toNat = x.n
  mem
    | .entry => fun _ => Satisfies (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion x.p x.n ∗ (memRegion (x.S + 56098816#64) 524288 ∗
        (memRegion (x.S + 6979325952#64) 134217728 ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ R))))))
  meas | .entry => fun _ => 0

theorem jump_mem {r ra : BitVec 64} {a : BitVec 64} {ws : List (BitVec 64)} {Z1 Z2 R : SepProp} :
    memRegion (r - 16#64) 8 ∗ ((a ↦₆₄* ws) ∗ (Z2 ∗ (Z1 ∗ ((r ↦₆₄ ra) ∗ (memRegion (r - 8#64) 8 ∗ R))))) =
      (r ↦₆₄ ra) ∗ (memRegion (r - BitVec.ofNat 64 16) 16 ∗ ((a ↦₆₄* ws) ∗ (Z1 ∗ (Z2 ∗ R)))) := by
  rw [stack16]; ac_rfl

omit [XHost] in
theorem area_open (a : BitVec 64) {C Z1 Z2 G : SepProp} :
    C ∗ (Z2 ∗ (Z1 ∗ (memRegion a 134217728 ∗ G))) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = 16777216⌝ ∗ (C ∗ ((a ↦₆₄* ws) ∗ (Z2 ∗ (Z1 ∗ G)))) := by
  have hw := region_words 16777216 a (by decide)
  have e : C ∗ (Z2 ∗ (Z1 ∗ (memRegion a 134217728 ∗ G))) = memRegion a (8 * 16777216) ∗ (C ∗ (Z2 ∗ (Z1 ∗ G))) := by
    rw [show 8 * 16777216 = 134217728 by decide]; ac_rfl
  rw [e]
  refine entails_trans (sepConj_mono_left hw) ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun ws => entails_trans ?_ (sepExists_intro ws)
  rw [sepConj_assoc]
  exact sepConj_mono_right (Entails.of_eq (by ac_rfl))

set_option maxHeartbeats 1000000 in
theorem za_entry {k : Nat} (hk : XInfixAt zaCode k) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) (x : ZaArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (h14 : t.regs.r14.toBitVec = x.S) (hacc : zaC.acc x t.noMem) (hstk : StackAt 16 t.regs.rsp.toBitVec) :
    (zaCuts x R ra t).Region (zaC.Outcome 16 x R ra t) .entry := by
  obtain ⟨a1, a2, a3⟩ := hacc
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hdi, hsi⟩ := hpre
  xrun hk
  refine zero_call_room hz ?_ hal ⟨by decide, by decide⟩ hstk a1 ?_ ?_ (fun s1 hs1 => ?_)
  · exact ⟨congrArg (·.toBitVec - 8#64) hsp, hsaved, hdf⟩
  · exact hdi
  · exact hsi
  rw [sepConj_left_comm (x.p ↦₆₄* _)]
  xrun hk
  refine zero_call_room hz ?_ hal ⟨by decide, by decide⟩ hstk a2 ?_ ?_ (fun s2 hs2 => ?_)
  · exact ⟨hs1.rsp, hs1.saved, hs1.df⟩
  · exact congrArg (· + 56098816#64) (hs1.r14.trans h14)
  · rfl
  obtain ⟨b1, -, -, -, b5, b6⟩ := a3
  obtain ⟨Z2, hZ2⟩ : ∃ Z : SepProp, Z = ((x.S + 56098816#64) ↦₆₄* List.replicate (524288 / 8) 0#64) := ⟨_, rfl⟩
  rw [← hZ2]
  refine wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono (area_open (x.S + 6979325952#64)) hm) ?_
  refine wpS_openEx (fun ws hlen => ?_)
  have hsp2 : (s2.regs.rsp.toBitVec + 8#64) = t.regs.rsp.toBitVec := by rw [hs2.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xstep 4
  xjmpRe hz with (⟨x.S + 6979325952#64, ws⟩ : ZwArgs)
  case ra => exact ra
  case room => exact 16
  case frame => exact (x.p ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ (Z2 ∗ R)
  case hdD => decide
  case hD => decide
  case hmem =>
    show _ ⊢ ((s2.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (memRegion (s2.regs.rsp.toBitVec + 8#64 - BitVec.ofNat 64 16) 16 ∗ (((x.S + 6979325952#64) ↦₆₄* ws) ∗ _))
    rw [hsp2, ← jump_mem]
    exact entails_refl _
  case hal => show (s2.regs.rsp.toBitVec + 8#64).toNat % 16 = 8; rw [hsp2]; exact hal
  case hdf => exact hs2.df
  case hargs =>
    exact ⟨b1, ⟨2097152, by decide, by rw [hlen]⟩, by show _ + 8 * ws.length ≤ _; rw [hlen]; exact b5, congrArg (· + 6979325952#64) (hs2.r14.trans h14), by show _ = 8 * ws.length; rw [hlen]; rfl⟩
  case hacc => show WrOK _ (8 * ws.length); rw [hlen]; exact b6
  case hstk => show StackAt 16 (s2.regs.rsp.toBitVec + 8#64); rw [hsp2]; exact hstk
  case hout =>
    rintro m' st - (⟨hpc, ⟨e1, e2, e3, e4⟩, -, -⟩ | ⟨hends, -⟩)
    · refine Runs.done (Or.inl (Or.inl ⟨hpc, ⟨?_, e2, ?_, ?_⟩, Kept.intro, trivial⟩))
      · refine e1.trans ?_
        show s2.regs.rsp.toBitVec + 8#64 + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp2]
      · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hs2.saved
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := e3
        exact ⟨g1.trans f1, g2.trans f2, g3.trans f3, g4.trans f4, g5.trans f5, g6.trans f6⟩
      · have e4' : (Kraken.Stack.Owned 8 (s2.regs.rsp.toBitVec + 8#64) ⋆ (Kraken.X64.Stack.Reserve 16 (s2.regs.rsp.toBitVec + 8#64) ⋆
            Satisfies (((x.S + 6979325952#64) ↦₆₄* List.replicate ws.length 0#64) ∗ ((x.p ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ (Z2 ∗ R))))) st.data.dmem := e4
        rw [hsp2, hlen, hZ2] at e4'
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (Entails.of_eq ?_) h) h) e4'
        show _ = ((x.p ↦₆₄* List.replicate (x.n / 8) 0#64) ∗ (((x.S + 56098816#64) ↦₆₄* List.replicate (524288 / 8) 0#64) ∗ ((x.S + 6979325952#64) ↦₆₄* List.replicate 16777216 0#64))) ∗ R
        ac_rfl
    · exact hends.elim

theorem za_meets_code {k : Nat} (hk : XInfixAt zaCode k) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) : zaC.Meets 16 (Kraken.Labels.label! "cap_zero_again") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 16 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  obtain ⟨h14, hdi, hsi⟩ := hargs
  refine (zaCuts x R ra t).runs_label (fun | .entry => za_entry hk hz x R ra t hal h14 hacc hstk) .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hdi, hsi⟩ ?_
  refine Satisfies.mono (Entails.of_eq ?_) hmem
  rw [stack16]
  show _ ∗ _ ∗ (memRegion x.p x.n ∗ (memRegion (x.S + 56098816#64) 524288 ∗ memRegion (x.S + 6979325952#64) 134217728)) ∗ R = _
  ac_rfl

theorem again_call (hz : zaC.Meets 16 (Kraken.Labels.label! "cap_zero_again")) {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData}
    (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64} (h14 : t.regs.r14.toBitVec = S) {o n : Nat} {l done : List (Nat × Nat)}
    (hok : ∀ p ∈ (o, n) :: (56098816, 524288) :: (6979325952, 134217728) :: l, AreaOK (S + BitVec.ofNat 64 p.1) p.2)
    (hdi : s.regs.rdi.toBitVec = S + BitVec.ofNat 64 o) (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) {F : SepProp}
    (h : ∀ s', Held t s' → (∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2) →
      wpS rest Q E s' (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S ((6979325952, 134217728) :: (56098816, 524288) :: (o, n) :: done)) (anyAreas S l)
        (memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ F)))) :
    wpS (⸨prog| callq cap_zero_again⸩ ++ rest) Q E s (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) (zeroWords S done)
      (anyAreas S ((o, n) :: (56098816, 524288) :: (6979325952, 134217728) :: l)) (memRegion (t.regs.rsp.toBitVec - 32#64) 16 ∗ F))) := by
  have h1 : AreaOK (S + BitVec.ofNat 64 o) n := hok _ (List.mem_cons_self ..)
  have h2 : AreaOK (S + 56098816#64) 524288 := hok (56098816, 524288) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 : AreaOK (S + 6979325952#64) 134217728 := hok (6979325952, 134217728) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hok' : ∀ p ∈ l, AreaOK (S + BitVec.ofNat 64 p.1) p.2 := fun p hp => hok p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  have hc : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc' : t.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 16 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show wpS (_ :: rest) Q E s _
  xcallHe hz with (⟨S, S + BitVec.ofNat 64 o, n⟩ : ZaArgs) (frame := F0)
  case F0 => exact zeroWords S done ∗ (anyAreas S l ∗ F)
  case hd => decide
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16) 16 ∗
      ((memRegion (S + BitVec.ofNat 64 o) n ∗ (memRegion (S + 56098816#64) 524288 ∗ memRegion (S + 6979325952#64) 134217728)) ∗ (zeroWords S done ∗ (anyAreas S l ∗ F))))
    rw [hc, hc']
    show memRegion _ 8 ∗ (zeroWords S done ∗ ((memRegion (S + BitVec.ofNat 64 o) n ∗ (memRegion (S + 56098816#64) 524288 ∗ (memRegion (S + 6979325952#64) 134217728 ∗ anyAreas S l))) ∗ (_ ∗ F))) ⊢ _
    exact Entails.of_eq (by ac_rfl)
  case hal => rw [hs.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hs.df
  case hargs => exact ⟨hs.r14.trans h14, hdi, by show s.regs.rsi.toBitVec.toNat = n; rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h1.lt⟩
  case hacc => exact ⟨h1, h2, h3⟩
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64)
    rw [hc]
    exact ⟨hstk.1.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia), hstk.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine wpS_conseq (M' := Satisfies _) (fun m hm => ?_) (h (afterCall s s1) ⟨hs.rsp, hs.saved, rfl⟩ hok')
    rw [zaC_post] at hm
    have hm' : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16) 16 ∗ _) := hm
    rw [hc, hc'] at hm'
    refine Satisfies.mono (Entails.of_eq ?_) hm'
    show _ = memRegion _ 8 ∗ ((((S + 6979325952#64) ↦₆₄* List.replicate (134217728 / 8) 0#64) ∗ (((S + 56098816#64) ↦₆₄* List.replicate (524288 / 8) 0#64) ∗
      (((S + BitVec.ofNat 64 o) ↦₆₄* List.replicate (n / 8) 0#64) ∗ zeroWords S done))) ∗ (anyAreas S l ∗ (_ ∗ F)))
    ac_rfl

end ConLecheX86.F2.Again.Restart
