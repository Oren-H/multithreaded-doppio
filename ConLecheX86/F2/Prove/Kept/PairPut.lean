import ConLecheX86.F2.Prove.Kept.PairPutW

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs freshC fCells FreshWords NameOK)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept.FreshUse (FStep FreshNext)

namespace ConLecheX86.F2.Prove.Kept.PairPut

open ConLecheX86.F2.Prove.Kept.PairHome ConLecheX86.F2.Prove.Kept.PairFar ConLecheX86.F2.Prove.Kept.PairTwo

/-- The lowest 64 bytes of the frame and the stack area below it: 16 of them belong to the area as `kr_fresh` has it. -/
theorem stk64 {lo r : BitVec 64} (h : lo.toNat + 64 ≤ r.toNat) : (memRegion lo ((r - 48#64 - 16#64).toNat - lo.toNat) ∗ memRegion (r - 64#64) 64) =
    (memRegion lo ((r - 32#64 - 16#64).toNat - lo.toNat) ∗ memRegion (r - 48#64) 48) := by
  have hr := r.isLt
  have e1 : (r - 48#64 - 16#64).toNat = r.toNat - 64 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - 32#64 - 16#64).toNat = r.toNat - 48 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e3 := memRegion_split (r - 64#64) 16 48 (by decide)
  have e4 := memRegion_split lo (r.toNat - 64 - lo.toNat) 16 (by lia)
  rw [show r - 64#64 + BitVec.ofNat 64 16 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e3
  rw [show lo + BitVec.ofNat 64 (r.toNat - 64 - lo.toNat) = r - 64#64 from by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at e4
  have e5 : memRegion (r - 64#64) 64 = (memRegion (r - 64#64) 16 ∗ memRegion (r - 48#64) 48) := e3
  have e6 : memRegion lo (r.toNat - 48 - lo.toNat) = (memRegion lo (r.toNat - 64 - lo.toNat) ∗ memRegion (r - 64#64) 16) := by
    rw [show r.toNat - 48 - lo.toNat = r.toNat - 64 - lo.toNat + 16 by lia]; exact e4
  rw [e1, e2, e5, e6, sepConj_assoc]

variable [XHost]

/-- What stands from the entry to every exit: the stack pointer, the kept registers, the table, the access facts. -/
def Ent (g : PutArgs) (t s0 : MachineData) : Prop :=
  s0.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s0 ∧ Kept t s0 ∧ g.x.OK ∧ g.a < 2 ^ 32 ∧ g.b < 2 ^ 32 ∧ g.x.Acc s0.regs.r14.toBitVec ∧ StackOK 64 s0 ∧
    Kraken.X64.Stack.EntryAligned s0 ∧ g.fx.lo.toNat + 64 ≤ s0.regs.rsp.toBitVec.toNat

/-- **The end of a piece is an outcome of the contract**, when the table behind it is the one that `After` names. -/
theorem done_out {g : PutArgs} {R : SepProp} {ra : Int64} {t s0 : MachineData} {st' : Store} {img' : StoreImg2} {P : Two → Prop} {st : MachineState} (hent : Ent g t s0)
    (hd : Done s0 ra P g.e (fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec g.fx img' (s0.regs.rsp.toBitVec - 48#64) ∗ R) st) (hpost : g.Post st' img') (hP : ∀ x', P x' → g.After img' x') :
    putC.Outcome 64 g R ra t st := by
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, ⟨k1, k2, k3, k4⟩, -⟩ := id hent
  rcases hd with ⟨hpc, hrsp, ⟨g1, g2, g3, g4, g5, g6⟩, hdf, ⟨j1, j2, j3, j4⟩, x', hx, hm⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp]; rfl, hdf, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩, ?_⟩,
      ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, trivial⟩
    apply sysv_ret_mem (by decide)
    refine Satisfies.mono ?_ hm
    unfold PRest
    rw [hsp, h14, h15]
    refine sepConj_mono_right (sepConj_mono_right ?_)
    simp only [putC, MachineData.noMem]
    refine entails_trans (Entails.of_eq (?_ : _ = (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec g.fx img' (t.regs.rsp.toBitVec - 48#64) ∗
      (x'.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e)) ∗ R)) (sepConj_mono_left ?_)
    · ac_rfl
    · refine entails_trans ?_ (sepExists_intro st')
      refine entails_trans ?_ (sepExists_intro (img', x'))
      exact pure_intro ⟨hpost, hP _ hx⟩
  · exact Or.inr ⟨GiveUpAt.trans he h14 h15 ⟨k1, k2, k3, k4⟩, ConLecheX86.Prove.Kept.Tail.any_absorb hm⟩

omit [XHost] in
/-- The table behind the call where both bits are clear. -/
theorem after_clear {g : PutArgs} {img' : StoreImg2} (ha : nres img'.us g.a = false) (hb : nres img'.us g.b = false) (x' : Two) (h : PutPost g.x ((g.a, g.b), g.e.toNat) g.r x') : g.After img' x' := by
  simp only [PutArgs.After, ha, hb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; exact h

omit [XHost] in
/-- The table behind the call where a bit is set and an overlay is in use. -/
theorem after_phase {g : PutArgs} {img' : StoreImg2} (h : (nres img'.us g.a || nres img'.us g.b) = true) (h0 : ¬ g.fx.ovl = 0#64) (x' : Two) (hp : PutPost g.x ((g.a, g.b), 2 + g.e.toNat) g.r x') :
    g.After img' x' := by
  simp only [PutArgs.After, h, h0, ↓reduceIte]; exact hp

omit [XHost] in
/-- The table behind the call where a bit is set and no overlay is in use. -/
theorem after_none {g : PutArgs} {img' : StoreImg2} (h : (nres img'.us g.a || nres img'.us g.b) = true) (h0 : g.fx.ovl = 0#64) : g.After img' g.x := by
  simp only [PutArgs.After, h, h0, ↓reduceIte]

/-- The memory at an exit to the write, `G` the 48 bytes under the return cell. -/
def WrMem (s0 : MachineData) (ra : Int64) (g : PutArgs) (img' : StoreImg2) (G R : SepProp) : SepProp :=
  (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G ∗ (g.x.Cells s0.regs.r14.toBitVec ∗ TowerCell s0.regs.r14.toBitVec g.e) ∗
    fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec g.fx img' (s0.regs.rsp.toBitVec - 32#64) ∗ R

theorem wrMem_pmem {s0 : MachineData} {ra : Int64} {g : PutArgs} {img' : StoreImg2} {G R : SepProp} (hG : G ⊢ memRegion (s0.regs.rsp.toBitVec - 48#64) 48)
    (hlo : g.fx.lo.toNat + 64 ≤ s0.regs.rsp.toBitVec.toNat) :
    WrMem s0 ra g img' G R ⊢ PMem s0 ra g.x g.e (fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec g.fx img' (s0.regs.rsp.toBitVec - 48#64) ∗ R) := by
  unfold WrMem PMem PRest fCells
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hG)) (Entails.of_eq ?_)
  have h := stk64 hlo
  generalize memRegion g.fx.lo ((s0.regs.rsp.toBitVec - 48#64 - 16#64).toNat - g.fx.lo.toNat) = A at *
  generalize memRegion (s0.regs.rsp.toBitVec - 64#64) 64 = B at *
  generalize memRegion g.fx.lo ((s0.regs.rsp.toBitVec - 32#64 - 16#64).toNat - g.fx.lo.toNat) = C at *
  generalize memRegion (s0.regs.rsp.toBitVec - 48#64) 48 = D at *
  generalize StoreCells2 s0.regs.r15.toBitVec s0.regs.r14.toBitVec img' = St
  generalize g.x.Cells s0.regs.r14.toBitVec = Tb
  generalize TowerCell s0.regs.r14.toBitVec g.e = Tw
  calc _ = (C ∗ D) ∗ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Tb ∗ Tw) ∗ St ∗ ((s0.regs.r14.toBitVec + 536#64) ↦₆₄ g.fx.ovl) ∗ ((s0.regs.r14.toBitVec + 704#64) ↦₆₄ g.fx.lit) ∗
          ((s0.regs.r14.toBitVec + 56#64) ↦₆₄ g.fx.lim) ∗ R := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

/-- The exit to `pm_put__write` with both keys' bits clear in the image `img'` that `Post` names. -/
theorem write_exit {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) {ι : Type} {C : Cuts ι} {n : Nat} {g : PutArgs} {R G : SepProp} {ra : Int64}
    {t s0 : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} (hent : Ent g t s0) (hdf : s0.df = false) (hr : RegsW g.a g.b g.r s0) (hpost : g.Post st' img')
    (hna : nres img'.us g.a = false) (hnb : nres img'.us g.b = false) (hG : G ⊢ memRegion (s0.regs.rsp.toBitVec - 48#64) 48) (hm : m ⊨ WrMem s0 ra g img' G R) :
    Runs (Kraken.Labels.label! "pm_put__write") { s0 with dmem := m } (C.Tgt (putC.Outcome 64 g R ra t) n) := by
  obtain ⟨hsp, hsaved, hkept, hok, ha, hb, hacc, hstk, hal, hlo⟩ := id hent
  exact runs_trans (write_runs hk ho hdf hok ha hb hacc hstk hal hr (Satisfies.mono (wrMem_pmem hG hlo) hm)) (fun st hd => Runs.done (Or.inl (done_out hent hd hpost (after_clear hna hnb))))

/-! ## From `pm_put__skip`: a key's bit stays set -/

/-- The memory at `pm_put__skip`: the three pushed words on the stack. -/
def SkMem (s0 : MachineData) (ra : Int64) (g : PutArgs) (img' : StoreImg2) (R : SepProp) : SepProp :=
  WrMem s0 ra g img' (memRegion (s0.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s0.regs.rsp.toBitVec - 32#64) 8 ∗ ((s0.regs.rsp.toBitVec - 24#64) ↦₆₄ s0.regs.rdx.toBitVec) ∗
    ((s0.regs.rsp.toBitVec - 16#64) ↦₆₄ s0.regs.rsi.toBitVec) ∗ ((s0.regs.rsp.toBitVec - 8#64) ↦₆₄ s0.regs.rdi.toBitVec)) R

/-- The exit to `pm_put__store` with the phase's two bits. -/
theorem phase_exit {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) {ι : Type} {C : Cuts ι} {n : Nat} {g : PutArgs} {R : SepProp} {ra : Int64}
    {t s0 : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} (hent : Ent g t s0) (hdf : s0.df = false) (hr : RegsW g.a g.b g.r s0) (hu : TagOf 2 s0.regs.r11.toBitVec) (hpost : g.Post st' img')
    (hset : (nres img'.us g.a || nres img'.us g.b) = true) (h0 : ¬ g.fx.ovl = 0#64)
    (hm : m ⊨ PMem s0 ra g.x g.e (fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec g.fx img' (s0.regs.rsp.toBitVec - 48#64) ∗ R)) :
    Runs (Kraken.Labels.label! "pm_put__store") { s0 with dmem := m } (C.Tgt (putC.Outcome 64 g R ra t) n) := by
  obtain ⟨hsp, hsaved, hkept, hok, ha, hb, hacc, hstk, hal, hlo⟩ := id hent
  exact runs_trans (store_runs hk ho hdf hok ha hb hacc hstk hal hr hu hm) (fun st hd => Runs.done (Or.inl (done_out hent hd hpost (after_phase hset h0))))

inductive SCut | skip

/-- The cut table of the piece; `s0` has the registers of the entry. -/
def scuts (s0 : MachineData) (g : PutArgs) (t : MachineData) (st' : Store) (img' : StoreImg2) (R : SepProp) (ra : Int64) : Cuts SCut where
  lab | .skip => "pm_put__skip"
  pre
    | .skip => fun s => Ent g t s0 ∧ s.regs.rsp = { toBitVec := s0.regs.rsp.toBitVec - 24#64 } ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = false ∧ Kept s0 s ∧ RegsW g.a g.b g.r s0 ∧
        g.Post st' img' ∧ (nres img'.us g.a || nres img'.us g.b) = true
  mem _ := fun _ => SepProp.Satisfies (SkMem s0 ra g img' R)
  meas _ := fun _ => 0

set_option maxHeartbeats 1000000 in
theorem r_skip {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (s0 : MachineData) (g : PutArgs) (t : MachineData) (st' : Store) (img' : StoreImg2) (R : SepProp)
    (ra : Int64) : (scuts s0 g t st' img' R ra).Region (putC.Outcome 64 g R ra t) .skip := by
  xenter hk
  obtain ⟨hent, hsp, hsaved, hdf, hkept, hr, hpost, hset⟩ := hpre
  obtain ⟨hsp0, hsaved0, hkept0, hok, ha, hb, hacc, hstk, hal, hlo⟩ := id hent
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hs : s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have e1 : s0.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := by rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : s0.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : s0.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst : RdOK s.regs.rsp.toBitVec 32 := by rw [← e1]; exact hstk.rd (by decide) (j := 24) (by decide) (by decide)
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact RdOK.of_wr hacc.1.1
  simp only [SkMem, WrMem, fCells]
  rw [e1, e2, e3, show s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 from hs, ← h14]
  have back : ∀ {m : DataMem}, m ⊨ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ s0.regs.rdx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s0.regs.rsi.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ s0.regs.rdi.toBitVec)) ∗
      (g.x.Cells s.regs.r14.toBitVec ∗ TowerCell s.regs.r14.toBitVec g.e) ∗
      (StoreCells2 s0.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ ((s.regs.r14.toBitVec + 536#64) ↦₆₄ g.fx.ovl) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ g.fx.lit) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ g.fx.lim) ∗ memRegion g.fx.lo ((s.regs.rsp.toBitVec - 24#64).toNat - g.fx.lo.toNat)) ∗ R →
      m ⊨ PMem s0 ra g.x g.e (fCells s0.regs.r15.toBitVec s0.regs.r14.toBitVec g.fx img' (s0.regs.rsp.toBitVec - 48#64) ∗ R) := by
    intro m hm
    refine Satisfies.mono (wrMem_pmem (PmPut.frame48p _ s0.regs.rsi.toBitVec s0.regs.rdi.toBitVec s0.regs.rdx.toBitVec) hlo) ?_
    unfold WrMem fCells
    rw [e1, e2, e3, show s0.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 24#64 by rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s0.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 by rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec - 8#64 - 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hs, ← h14]
    exact hm
  xrun hk stops ["pm_put__store"]
  ·
    have h0 : ¬ g.fx.ovl = 0#64 := by
      have h : (g.fx.ovl == 0#64) = false := by assumption
      simpa using h
    refine exit_runs (fun m hm => ?_)
    refine phase_exit hk ho (st' := st') (img' := img') ⟨?_, ⟨hbx.trans hsaved0.1, hbp.trans hsaved0.2.1, h12.trans hsaved0.2.2.1, h13.trans hsaved0.2.2.2.1, h14.trans hsaved0.2.2.2.2.1, h15.trans hsaved0.2.2.2.2.2⟩,
      ⟨hkept.1.trans hkept0.1, hkept.2.1.trans hkept0.2.1, hkept.2.2.1.trans hkept0.2.2.1, hkept.2.2.2.trans hkept0.2.2.2⟩, hok, ha, hb, ?_, ?_, ?_, ?_⟩ hdf hr (Or.inr ⟨rfl, rfl⟩) hpost hset h0 ?_
    · show ({ toBitVec := s.regs.rsp.toBitVec + 24#64 } : UInt64) = t.regs.rsp
      rw [← hs]; exact hsp0
    · show g.x.Acc s.regs.r14.toBitVec
      rw [h14]; exact hacc
    · show StackAt 64 (s.regs.rsp.toBitVec + 24#64)
      rw [← hs]; exact hstk
    · show (s.regs.rsp.toBitVec + 24#64).toNat % 16 = 8
      rw [← hs]; exact hal
    · show g.fx.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec + 24#64).toNat
      rw [← hs]; exact hlo
    · have hm1 := back hm
      unfold PMem PRest at hm1 ⊢
      rw [hs, ← h14, ← h15] at hm1
      exact hm1
  ·
    have h0 : g.fx.ovl = 0#64 := by assumption
    obtain ⟨g1, g2, g3, g4⟩ := hkept
    xend
    refine done_out (P := fun x' => x' = g.x) hent (Or.inl ⟨rfl, ?_, hsaved, hdf, ⟨g1, g2, g3, g4⟩, g.x, rfl, Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) (back hm)⟩) hpost
      (fun x' h => h ▸ after_none hset h0)
    show s.regs.rsp.toBitVec + 32#64 = s0.regs.rsp.toBitVec + 8#64
    rw [hs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The exit to `pm_put__skip` with a key's bit set in the image `img'` that `Post` names. -/
theorem skip_exit {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) {ι : Type} {C : Cuts ι} {n : Nat} {g : PutArgs} {R : SepProp} {ra : Int64}
    {t s0 s : MachineData} {m : DataMem} {st' : Store} {img' : StoreImg2} (hent : Ent g t s0) (hsp : s.regs.rsp = { toBitVec := s0.regs.rsp.toBitVec - 24#64 }) (hsaved : Kraken.X64.SysV.SavedRegs s0 s)
    (hdf : s.df = false) (hkept : Kept s0 s) (hr : RegsW g.a g.b g.r s0) (hpost : g.Post st' img') (hset : (nres img'.us g.a || nres img'.us g.b) = true) (hm : m ⊨ SkMem s0 ra g img' R) :
    Runs (Kraken.Labels.label! "pm_put__skip") { s with dmem := m } (C.Tgt (putC.Outcome 64 g R ra t) n) :=
  runs_trans ((scuts s0 g t st' img' R ra).runs_label (fun | .skip => r_skip hk ho s0 g t st' img' R ra) .skip rfl ⟨hent, hsp, hsaved, hdf, hkept, hr, hpost, hset⟩ hm) (fun _ h => Runs.done (Or.inl h))

/-! ## The entry -/

inductive Cut | entry

def cuts (g : PutArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pm_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ putC.args g s ∧ putC.acc g s ∧ StackOK 64 s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗ (putC.pre g t.noMem ∗ R))
  meas _ := fun _ => 2 ^ 64

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh"))
    (hn : FreshNext) (g : PutArgs) (R : SepProp) (ra : Int64) (t : MachineData) : (cuts g R ra t).Region (putC.Outcome 64 g R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hla, hlb, hcap, hdx, hhh, hfok, hdb, hok, hlo⟩, ⟨hacc, harea0, hT⟩, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hSw, hBw, hAw, hLw, hPw⟩ := hacc
  have hS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hB : RdOK s.regs.r15.toBitVec (4 * g.fx.img.us.length) := hBw
  have harea : StackArea g.fx.lo (s.regs.rsp.toBitVec - 48#64) := harea0.below (n := 48) (by have : g.fx.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := hlo; lia)
  have hax : g.a < 2 ^ 32 := by lia
  have hbx' : g.b < 2 ^ 32 := by lia
  have hent : Ent g t s := ⟨hsp, hsaved, hkept, hok, hax, hbx', hT, hstk, hal, hlo⟩
  have hsix : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = g.b := by rw [hsi]; exact Nat.mod_eq_of_lt hbx'
  have hrg : RegsW g.a g.b g.r s := ⟨hdi, hsix, hdx⟩
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have ha60 : s.regs.rdi.toBitVec.toNat < 2 ^ 60 := by lia
  have hb60 : s.regs.rsi.toBitVec.toNat < 2 ^ 60 := by lia
  have e24 : memRegion (s.regs.rsp.toBitVec - 48#64) 24 = memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗
      memRegion (s.regs.rsp.toBitVec - 32#64) 8 := by
    rw [show (24 : Nat) = 16 + 8 from rfl, memRegion_split _ 16 8 (by decide),
      show s.regs.rsp.toBitVec - 48#64 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have emem : ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗ (putC.pre g t.noMem ∗ R)) =
      WrMem s ra g g.fx.img (memRegion (s.regs.rsp.toBitVec - 48#64) 48) R := by
    show _ ∗ _ ∗ ((fCells t.regs.r15.toBitVec t.regs.r14.toBitVec g.fx g.fx.img (t.regs.rsp.toBitVec - 48#64) ∗ (g.x.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e)) ∗ R) = _
    rw [← hsp, ← h14, ← h15]
    unfold WrMem fCells
    have h := stk64 hlo
    generalize memRegion g.fx.lo ((s.regs.rsp.toBitVec - 48#64 - 16#64).toNat - g.fx.lo.toNat) = A at *
    generalize memRegion (s.regs.rsp.toBitVec - 64#64) 64 = B at *
    generalize memRegion g.fx.lo ((s.regs.rsp.toBitVec - 32#64 - 16#64).toNat - g.fx.lo.toNat) = C at *
    generalize memRegion (s.regs.rsp.toBitVec - 48#64) 48 = D at *
    generalize StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec g.fx.img = St
    generalize g.x.Cells s.regs.r14.toBitVec = Tb
    generalize TowerCell s.regs.r14.toBitVec g.e = Tw
    calc _ = (A ∗ B) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (Tb ∗ Tw) ∗ St ∗ ((s.regs.r14.toBitVec + 536#64) ↦₆₄ g.fx.ovl) ∗ ((s.regs.r14.toBitVec + 704#64) ↦₆₄ g.fx.lit) ∗
            ((s.regs.r14.toBitVec + 56#64) ↦₆₄ g.fx.lim) ∗ R := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  rw [emem]
  simp only [WrMem, fCells, StoreCells2]
  xrun hk stops ["pm_put__write", "pm_put__skip"]
  ·
    have hga : g.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    have hgb : g.fx.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    rw [hdi] at hga
    rw [hsi] at hgb
    have hna : nres g.fx.img.us g.a = false := by
      have := guard_eq g.fx.img.us g.a; rw [hga] at this; simpa using this
    have hnb : nres g.fx.img.us g.b = false := by
      have := guard_eq g.fx.img.us g.b; rw [hgb] at this; simpa using this
    refine exit_runs (fun m hm => ?_)
    refine write_exit hk ho (st' := g.fx.st) (img' := g.fx.img) (G := memRegion (s.regs.rsp.toBitVec - 48#64) 48) hent hdf hrg ?_ hna hnb (SepProp.entails_refl _) ?_
    · simp [PutArgs.Post, PmPut.Post, hna, hnb]
    · simp only [WrMem, fCells, StoreCells2, sub32_16]
      xsep hm
  ·
    have hga : ((g.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi, guard_eq] at hga
    have hna : nres g.fx.img.us g.a = true := by simpa using hga
    rw [e24]
    xcallHe hf with g.fx (frame := F)
    case hd => lia
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok
      exact ⟨f1, hdi.trans hhh.symm, f2, f3, f4, f5, f6, f7⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
      have hk2 : Kept t.noMem s'.noMem :=
        ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
        | replace hm' := Tail.any_absorb hm')
    case hacc =>
      refine ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' _
      simp only [freshC]
      refine Tail.wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = g.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      have hBw1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hBw
      have hfsA : freshStore g.fx.st g.fx.V g.a = some st1 := by rw [← hhh]; exact hfs
      have hA1 : WrOK img1.tapp.base (4 * img1.tapp.n) := by rw [hfw.1]; exact hAw
      have hL1 : WrOK img1.tlam.base (4 * img1.tlam.n) := by rw [hfw.1]; exact hLw
      have hP1 : WrOK img1.tpi.base (4 * img1.tpi.n) ∧ ArenaWr s.regs.r15.toBitVec img1 :=
        (StoreAcc2.of_geom ⟨hSw, hBw, hAw, hLw, hPw⟩ hlen1 (by rw [hfw.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rw [hfw.1]; exact ⟨rfl, rfl⟩)).2.2.2.2
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["pm_put__write", "pm_put__skip"]
      ·
        have hg1 : ((img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hdi, guard_eq] at hg1
        have hna1 : nres img1.us g.a = true := by simpa using hg1
        refine exit_runs (fun m hm => ?_)
        refine skip_exit hk ho (s0 := s) (st' := st1) (img' := img1) hent rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ hrg ?_ (by simp [hna1]) ?_
        · simp only [PutArgs.Post, PmPut.Post, FStep, hna, ↓reduceIte]
          refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
          simp [hna1]
        · simp only [SkMem, WrMem, fCells, StoreCells2, sub32_16]
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hna1 : nres img1.us g.a = false := by
          have := guard_eq img1.us g.a; rw [hg1] at this; simpa using this
        have hgb1 : ((img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hsi, guard_eq] at hgb1
        have hnb1 : nres img1.us g.b = true := by simpa using hgb1
        have hfok1 : FreshOK { g.fx with st := st1, img := img1, h := g.b } :=
          hn g.fx g.b st1 img1 hfok hdb ⟨hfs, hok1, hfw⟩
        xcallHe hf with { g.fx with st := st1, img := img1, h := g.b } (frame := F2)
        case hd => lia
        case hmem =>
          simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [e1, e2]
          xent
        case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfok1
          exact ⟨f1, hsi, f2, f3, f4, f5, f6, f7⟩
        case hend =>
          intro ra' a' s'' hends hm'
          obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
          have hk2 : Kept t.noMem s''.noMem :=
            ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
          repeat (first
            | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
            | replace hm' := Tail.any_absorb hm')
        case hacc =>
          refine ⟨⟨hSw, hBw1, hA1, hL1, hP1⟩, ?_⟩
          simp only [callEntry, Reg64s.get64, Reg64s.set64]
          rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          exact harea
        case hstk =>
          simp only [Reg64s.get64]
          refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hret =>
          intro s'' _
          simp only [freshC]
          refine Tail.wpS_open2 (fun st2 img2 hφ2 => ?_)
          obtain ⟨hfs2, hok2, hfw2, hrax2⟩ := hφ2
          have hlen2 : img2.us.length = g.fx.img.us.length := hfw2.2.1.trans hlen1
          have hB2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hB
          simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
          xrun hk stops ["pm_put__write", "pm_put__skip"]
          ·
            have hg2 : ((img2.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&&
                1024#32) == 0#32) = false := by assumption
            rw [hsi, guard_eq] at hg2
            have hnb2 : nres img2.us g.b = true := by simpa using hg2
            refine exit_runs (fun m hm => ?_)
            refine skip_exit hk ho (s0 := s) (st' := st2) (img' := img2) hent rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ hrg ?_ (by simp [hnb2]) ?_
            · simp only [PutArgs.Post, PmPut.Post, FStep, hna, ↓reduceIte]
              refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
              simp only [hna1, hnb1, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hfs2, hok2, hfw2⟩
            · simp only [SkMem, WrMem, fCells, StoreCells2, sub32_16]
              xsep hm
          ·
            have hg2 : img2.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
                = 0#32 := by assumption
            rw [hsi] at hg2
            have hnb2 : nres img2.us g.b = false := by
              have := guard_eq img2.us g.b; rw [hg2] at this; simpa using this
            have hna2 : nres img2.us g.a = false := FreshUse.nres_mono hfw2 hna1
            refine exit_runs (fun m hm => ?_)
            refine write_exit hk ho (st' := st2) (img' := img2)
              (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
                ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
                ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
                ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
              hent rfl hrg ?_ hna2 hnb2 (PmPut.frame48p _ _ _ _) ?_
            · simp only [PutArgs.Post, PmPut.Post, FStep, hna, ↓reduceIte]
              refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
              simp only [hna1, hnb1, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hfs2, hok2, hfw2⟩
            · simp only [WrMem, fCells, StoreCells2, sub32_16]
              xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hdi] at hg1
        have hna1 : nres img1.us g.a = false := by
          have := guard_eq img1.us g.a; rw [hg1] at this; simpa using this
        have hgb1 : img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hsi] at hgb1
        have hnb1 : nres img1.us g.b = false := by
          have := guard_eq img1.us g.b; rw [hgb1] at this; simpa using this
        refine exit_runs (fun m hm => ?_)
        refine write_exit hk ho (st' := st1) (img' := img1)
          (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
          hent rfl hrg ?_ hna1 hnb1 (PmPut.frame48p _ _ _ _) ?_
        · simp only [PutArgs.Post, PmPut.Post, FStep, hna, ↓reduceIte]
          refine ⟨st1, img1, ⟨hfsA, hok1, hfw⟩, ?_⟩
          simp [hna1, hnb1]
        · simp only [WrMem, fCells, StoreCells2, sub32_16]
          xsep hm
  ·
    have hga : g.fx.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32
        = 0#32 := by assumption
    have hgb : ((g.fx.img.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
        == 0#32) = false := by assumption
    rw [hdi] at hga
    rw [hsi, guard_eq] at hgb
    have hna : nres g.fx.img.us g.a = false := by
      have := guard_eq g.fx.img.us g.a; rw [hga] at this; simpa using this
    have hnb : nres g.fx.img.us g.b = true := by simpa using hgb
    rw [e24]
    xcallHe hf with { g.fx with h := g.b } (frame := F)
    case hd => lia
    case hmem =>
      simp only [freshC, fCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 32#64 - 16#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e1, e2]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := FreshUse.freshOK_at hfok hdb
      exact ⟨f1, hsi, f2, f3, f4, f5, f6, f7⟩
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hg', h14', h15', hdf', hk'⟩ := hends
      have hk2 : Kept t.noMem s'.noMem :=
        ⟨hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf', hk2⟩, hm'⟩))
        | replace hm' := Tail.any_absorb hm')
    case hacc =>
      refine ⟨⟨hSw, hBw, hAw, hLw, hPw⟩, ?_⟩
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact harea
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hret =>
      intro s' _
      simp only [freshC]
      refine Tail.wpS_open2 (fun st1 img1 hφ => ?_)
      obtain ⟨hfs, hok1, hfw, hrax⟩ := hφ
      have hlen1 : img1.us.length = g.fx.img.us.length := hfw.2.1
      have hB1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hB
      have hBw1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hBw
      simp only [fCells, StoreCells2, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk stops ["pm_put__write", "pm_put__skip"]
      ·
        have hg1 : ((img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32)
            == 0#32) = false := by assumption
        rw [hsi, guard_eq] at hg1
        have hnb1 : nres img1.us g.b = true := by simpa using hg1
        refine exit_runs (fun m hm => ?_)
        refine skip_exit hk ho (s0 := s) (st' := st1) (img' := img1) hent rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ hrg ?_ (by simp [hnb1]) ?_
        · simp only [PutArgs.Post, PmPut.Post, FStep, hna, hnb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · simp only [SkMem, WrMem, fCells, StoreCells2, sub32_16]
          xsep hm
      ·
        have hg1 : img1.us.getD s.regs.rsi.toBitVec.toNat 0#32 &&& 1024#32
            = 0#32 := by assumption
        rw [hsi] at hg1
        have hnb1 : nres img1.us g.b = false := by
          have := guard_eq img1.us g.b; rw [hg1] at this; simpa using this
        have hna1 : nres img1.us g.a = false := FreshUse.nres_mono hfw hna
        refine exit_runs (fun m hm => ?_)
        refine write_exit hk ho (st' := st1) (img' := img1)
          (G := memRegion (s.regs.rsp.toBitVec - 48#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec))
          hent rfl hrg ?_ hna1 hnb1 (PmPut.frame48p _ _ _ _) ?_
        · simp only [PutArgs.Post, PmPut.Post, FStep, hna, hnb, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfs, hok1, hfw⟩
        · simp only [WrMem, fCells, StoreCells2, sub32_16]
          xsep hm

/-- **`pm_put` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem put_meets_code {k : Nat} (hk : XInfixAt code k) (ho : overC.Meets 64 (Kraken.Labels.label! "pm_over")) (hf : freshC.Meets 16 (Kraken.Labels.label! "kr_fresh")) (hn : FreshNext) :
    putC.Meets 64 (Kraken.Labels.label! "pm_put") := by
  intro g R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts g R ra t).runs_label (fun | .entry => r_entry hk ho hf hn g R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairPut
