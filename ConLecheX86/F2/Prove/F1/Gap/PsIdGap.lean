import ConLecheX86.F2.Prove.F1.Gap.PsIdNear
import ConLecheX86.F2.Prove.F1.Gap.MskOffC
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Std Std.ExtHashMap
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells offIds offIds_zero)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

/-- The four cells are bytes again. -/
theorem M2_M1 {y : IdA} {R : SepProp} {ra : Int64} {t : MachineData} {g : Bool} {F : FarImg} : M2 y R ra t g F ⊢ M1 y R ra t g F := by
  unfold M2 M1
  rw [stk_split]
  refine sepConj_mono_right (entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) (Entails.of_eq (by ac_rfl)))

/-- **The call as it stands behind the switch**: the maps' image without the masks, the mark set, the maps' length as the three bounds. -/
def offA (y : IdA) : IdA :=
  let c := BitVec.ofNat 64 (y.ids.cap + y.ids.xl)
  { y with ids := offIds y.ids, g := true, F := y.F.setBounds c c c, fs := gapFars (y.ids.cap + y.ids.xl) (y.ids.cap + y.ids.xl) (y.ids.cap + y.ids.xl) }

/-- What the switched call gives back, this call gives back. -/
theorem post_off {y : IdA} (ho : y.own = true) (hg : y.g = false) {t s : MachineData} : psIdC.post (offA y) t s ⊢ psIdC.post y t s := by
  refine sepExists_elim fun ids' => sepExists_elim fun g' => sepExists_elim fun F' => sepExists_elim fun fs' => pure_elim fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  obtain rfl : ids' = offIds y.ids := h0.elim id fun ⟨_, h, _⟩ => Bool.noConfusion (show true = false from h)
  exact Entails.sepExists_right (offIds y.ids) (Entails.sepExists_right g' (Entails.sepExists_right F' (Entails.sepExists_right fs' (Entails.pure_right
    ⟨.inr ⟨ho, hg, h4 rfl, rfl⟩, h1, h2, h3, (fun h => by rw [hg] at h; cases h), h5, (fun h => by rw [ho] at h; cases h), h7⟩ (entails_refl _)))))

/-- **What the call behind the switch brings, this call brings.** -/
theorem out_off {y : IdA} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (ho : y.own = true) (hg : y.g = false) (h : psIdC.Outcome 40 (offA y) R ra t st) :
    psIdC.Outcome 40 y R ra t st := by
  rcases h with ⟨hpc, ⟨r1, r2, r3, hmem⟩, hk, hr⟩ | h
  · exact Or.inl ⟨hpc, ⟨r1, r2, r3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (sepConj_mono_left (post_off ho hg)) h) h) hmem⟩, hk, hr⟩
  · exact Or.inr h

/-- The 40 bytes more that the line's own number may take: they stand in the frame. -/
def Low (y : IdA) (R : SepProp) (t : MachineData) : Prop :=
  y.own = true → t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackOK 80 t ∧ ∃ R0, R = memRegion (t.regs.rsp.toBitVec - 80#64) 40 ∗ R0

/-- The run from `ps_id__in` on, for every call at an image without masks. -/
def InRun (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (y : IdA), y.ids.xl = 0 → Low y R t → ∀ (lng : Bool) (n : Nat) (s : MachineData), (cuts y R ra t).pre (.inn lng n y.F y.fs) s → (cuts y R ra t).mem (.inn lng n y.F y.fs) s s.dmem →
    Runs (Kraken.Labels.label! "ps_id__in") s (psIdC.Outcome 40 y R ra t)

omit [XHost] in
theorem low_split (T : BitVec 64) : memRegion (T - 80#64) 40 = memRegion (T - 80#64) 32 ∗ memRegion (T - 48#64) 8 := by
  have h := memRegion_split (T - 80#64) 32 8 (by decide)
  rw [show T - 80#64 + BitVec.ofNat 64 32 = T - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

/-- The facts of the call behind the switch. -/
theorem base_off {y : IdA} {t s : MachineData} {n : Nat} (B : Base y t s n) (ho : y.own = true) (hg : y.g = false) : Base (offA y) t s n := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := B.args
  obtain ⟨c1, c2, c3, c4, c5⟩ := B.acc
  have hO := a7 ho
  rw [hg] at a6
  have hF := a6.off_ids hO.room
  have hl : ∀ κ, 1 ≤ κ → κ ≤ 3 → cntAt y.ids κ ≤ y.ids.cap + y.ids.xl := hF.le
  exact ⟨⟨a1, a2, a3, a4, a5, gap hF ⟨hl 1 (by lia) (by lia), Nat.le_refl _⟩ ⟨hl 2 (by lia) (by lia), Nat.le_refl _⟩ ⟨hl 3 (by lia) (by lia), Nat.le_refl _⟩ (fun _ => ⟨rfl, rfl, rfl⟩),
      fun _ => ⟨.inl rfl, rfl, hO.room, fun h => absurd rfl h, fun h => absurd rfl h⟩, a8⟩,
    ⟨c1, c2, c3, c4, fun _ => WrOK.zero _⟩, B.stk, B.saved, B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩

set_option maxHeartbeats 2000000 in
theorem r_far {k : Nat} (hk : XInfixAt code k) (hsw : mskOffC.Meets 32 (Kraken.Labels.label! "msk_off")) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (lng : Bool) (n : Nat)
    (hlow : Low y R t) (hin : y.ids.xl ≠ 0 → InRun R ra t) : (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.far lng n) := by
  xenter hk
  obtain ⟨B, hsp, ⟨h8, h9, h10, h11⟩, hkey, hkind, hown⟩ := hpre
  obtain ⟨hstk, -, hS, h14⟩ := accs B
  have hok := B.args.2.2.2.2.2.1
  have hcap := hok.cap
  rw [← hsp] at hstk
  have w1 := (hstk 8 (by lia) (by lia)).2
  have w2 := (hstk 16 (by lia) (by lia)).2
  have w3 := (hstk 24 (by lia) (by lia)).2
  have w4 := (hstk 32 (by lia) (by lia)).2
  have w5 := (hstk 40 (by lia) (by lia)).2
  clear hstk
  rw [← h14] at hS
  have hrS := RdOK.of_wr hS
  simp only [M1, Core]
  rw [stk_split, ← hsp, ← h14]
  simp only [GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  have hrsp : ∀ x : BitVec 64, x = s.regs.rsp.toBitVec - 32#64 → x = t.regs.rsp.toBitVec - 32#64 := fun x h => by rw [h, hsp]
  have hc := fun κ (a : 1 ≤ κ) (b : κ ≤ 3) => hok.le κ a b
  xrun hk
  ·
    rename_i hg
    have hg := gap_of.2 hg
    xcut (.inn lng n y.F y.fs)
    · exact ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hrsp _ rfl, ⟨by rw [← hg]; exact hok, rfl, rfl, fun _ => ⟨hg, rfl, rfl⟩⟩⟩, hkey, hkind⟩
    · rw [hg, show gapWord true = 1#32 from rfl] at hm
      simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words, ConLecheX86.Hand.Prove.F1.Far.FarImg.setBounds, show gapWord true = 1#32 from rfl]
      rw [← hsp, ← h14, ← h8, ← h9, ← h10, ← h11]
      xsep hm
  ·
    rename_i hg hmask
    have hg := gap_of.1 hg
    obtain ⟨ho, -⟩ := hown hg
    have hO := B.args.2.2.2.2.2.2.1 ho
    have hxm := B.acc.2.2.2.2 ho
    obtain ⟨hal, hs80, R0, rfl⟩ := hlow ho
    have B' := base_off B ho hg
    rw [hg] at hok
    xcallHe hsw with (y.ids : IdImg) (frame := f)
    case hd => lia
    case hmem =>
      simp only [mskOffC, IdCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [low_split, ← hsp]
      xnormt
      xent
    case hal => rw [← hsp] at hal; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact B.df
    case hargs => exact hO
    case hacc => exact ⟨hS, hxm⟩
    case hstk =>
      obtain ⟨hr, hw⟩ := hs80
      rw [← hsp] at hr hw
      show StackAt 32 (s.regs.rsp.toBitVec - 40#64 - 8#64)
      exact ⟨hr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hend => intro ra' a' s' hends _; exact hends.elim
    case hret =>
      intro s' hres
      obtain ⟨⟨e8, e9, e10⟩, eax, edx, esi, edi, e11⟩ := hres
      change s'.regs.r8.toBitVec = _ at e8
      change s'.regs.r9.toBitVec = _ at e9
      change s'.regs.r10.toBitVec = _ at e10
      change s'.regs.rax = s.regs.rax at eax
      change s'.regs.rdx = s.regs.rdx at edx
      change s'.regs.rsi = s.regs.rsi at esi
      change s'.regs.rdi = s.regs.rdi at edi
      xrun hk
      by_cases hx : y.ids.xl = 0
      ·
        have h0 := offIds_zero hx hO.xlen
        rw [hx, Nat.add_zero] at e8 e9 e10
        xcut (.inn lng n (y.F.setBounds (BitVec.ofNat 64 y.ids.cap) (BitVec.ofNat 64 y.ids.cap) (BitVec.ofNat 64 y.ids.cap)) (gapFars y.ids.cap y.ids.cap y.ids.cap))
        · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, rfl, B.kept, esi.trans B.rsi, edi.trans B.rdi, ?_, B.le, B.nolf, B.parse⟩, hrsp _ rfl, ⟨gap hok ⟨hc 1 (by lia) (by lia), Nat.le_refl _⟩
            ⟨hc 2 (by lia) (by lia), Nat.le_refl _⟩ ⟨hc 3 (by lia) (by lia), Nat.le_refl _⟩ (fun _ => ⟨rfl, rfl, rfl⟩), rfl, rfl, fun h => by rw [ho] at h; cases h⟩⟩, ?_, hkind⟩
          · show s'.regs.rdx.toBitVec = _; rw [edx]; exact B.rdx
          · unfold Key at hkey ⊢; dsimp only; rw [eax]; exact hkey
        · simp only [mskOffC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
          rw [h0, e8, e9, e10] at hm
          simp only [M2, Core, GCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words, ConLecheX86.Hand.Prove.F1.Far.FarImg.setBounds, show gapWord true = 1#32 from rfl]
          rw [low_split, ← hsp, ← h14, ← h8, ← h9, ← h10, ← h11]
          xsep hm
      ·
        refine exit_runs fun m hm => ?_
        refine runs_trans (hin hx (offA y) rfl hlow lng n _ ?_ ?_) fun st h => Runs.done (Or.inl (out_off ho hg h))
        · refine ⟨⟨⟨B'.args, B'.acc, B'.stk, B'.saved, rfl, B'.kept, esi.trans B'.rsi, edi.trans B'.rdi, ?_, B'.le, B'.nolf, B'.parse⟩, hrsp _ rfl,
            ⟨B'.args.2.2.2.2.2.1, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩, ?_, hkind⟩
          · show s'.regs.rdx.toBitVec = _; rw [edx]; exact B'.rdx
          · show Key y _ lng n
            unfold Key at hkey ⊢; dsimp only; rw [eax]; exact hkey
        · show Satisfies (M2 (offA y) _ ra t true (offA y).F) m
          simp only [mskOffC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
          rw [e8, e9, e10] at hm
          simp only [offA, M2, Core, GCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words, ConLecheX86.Hand.Prove.F1.Far.FarImg.setBounds, show gapWord true = 1#32 from rfl]
          rw [low_split, ← hsp, ← h14, ← h8, ← h9, ← h10, ← h11]
          xsep hm
  ·
    rename_i hg hmask
    have hg := gap_of.1 hg
    obtain ⟨ho, -⟩ := hown hg
    rw [hg] at hok
    xcut (.inn lng n (y.F.setBounds (BitVec.ofNat 64 y.ids.nn) (BitVec.ofNat 64 y.ids.nl) (BitVec.ofNat 64 y.ids.ne)) (gapFars y.ids.nn y.ids.nl y.ids.ne))
    · exact ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hrsp _ rfl, ⟨gap hok ⟨Nat.le_refl _, hc 1 (by lia) (by lia)⟩ ⟨Nat.le_refl _, hc 2 (by lia) (by lia)⟩ ⟨Nat.le_refl _, hc 3 (by lia) (by lia)⟩
        (fun e => by rw [e] at hmask; exact absurd hmask (by decide)), rfl, rfl, fun h => by rw [ho] at h; cases h⟩⟩, hkey, hkind⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words, ConLecheX86.Hand.Prove.F1.Far.FarImg.setBounds, show gapWord true = 1#32 from rfl]
      rw [← hsp, ← h14, ← h8, ← h9, ← h10, ← h11]
      xsep hm

/-- **`ps_id__out`**: the registers come back. -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (F : FarImg) (fs : Fars) (p : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.out n F fs p) := by
  xenter hk
  obtain ⟨B, hsp, hgood, hax⟩ := hpre
  obtain ⟨hstk, hrT, hS, h14⟩ := accs B
  have hT : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have r1 := (hstk 8 (by lia) (by lia)).1
  have r2 := (hstk 16 (by lia) (by lia)).1
  have r3 := (hstk 24 (by lia) (by lia)).1
  have r4 := (hstk 32 (by lia) (by lia)).1
  clear hstk
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = _ from e8] at r1
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = _ from e16] at r2
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = _ from e24] at r3
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = _ from hsp.symm] at r4
  rw [hT] at hrT
  simp only [M2]
  rw [e8, e16, e24, ← hsp]
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40, hT]
  xrun hk
  xend
  refine back (g' := true) (F' := F) (fs' := fs) (p := p) ⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩ ?_ ⟨rfl, rfl, rfl, rfl⟩ hax hgood ?_
  · show s.regs.rsp.toBitVec + 40#64 = _; rw [hT]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · refine Satisfies.mono M2_M1 ?_
    simp only [M2]
    rw [e8, e16, e24, ← hsp, e40, hT]
    xsep hm

end ConLecheX86.F2.Prove.F1.Gap.PsId
