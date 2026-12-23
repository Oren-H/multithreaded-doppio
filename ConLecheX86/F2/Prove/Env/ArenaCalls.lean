import ConLecheX86.F2.Prove.Env.RecordArea
import ConLecheX86.F2.Prove.Env.TestModel
import ConLecheX86.F2.Prove.F11.G0.PiResult
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.Prove.F11.WalkPure

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)

namespace ConLecheX86.F2.Prove.Env.Tests

/-! ## The model's run at a plain store -/

/-- A store as a model state: the functions of the checker's core are not used. -/
@[reducible] def storeCtx : ConLecheX86.Model.Ind.IndCtx Store where
  store := id
  setStore := fun _ s => s
  infer := fun _ _ _ _ => .error .decline
  whnf := fun _ _ _ _ => .error .decline
  defeq := fun _ _ _ _ _ => .error .decline
  ensureSort := fun _ _ _ _ => .error .decline
  isEquivL := fun _ _ _ => .error .decline
  leqL := fun _ _ _ => .error .decline
  checkConstantVal := fun _ _ _ _ _ _ => .error .decline
  bumpGen := id

theorem piResM_eq (st : Store) (h : Handle) : piResM st h = ConLecheX86.F2.Prove.F11.G0.PiResult.piResP st h := by
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [piResM.eq_1, ConLecheX86.F2.Prove.F11.G0.PiResult.piResP.eq_1]
    rcases st.viewE? h with _ | v
    · rfl
    · cases v with
      | forallE ty b =>
        simp only
        by_cases hb : b < h
        · rw [dite_eq_left hb, dite_eq_left hb]; exact ih b hb
        · rw [dite_eq_right hb, dite_eq_right hb]
      | _ => rfl

/-- The body after the leading `∀`s is an expression node of a well-formed store. -/
theorem piResM_view {st : Store} (hwf : st.WF) : ∀ {h : Handle}, (st.viewE? h).isSome → (st.viewE? (piResM st h)).isSome := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hs
    rw [piResM.eq_1]
    split
    · rename_i ty b hv
      split
      · exact ih _ ‹_› (ConLecheX86.Prove.F11.WalkPureAux.kids hwf hv).2.1
      · exact hs
    · exact hs

variable [XHost]

/-! ## A call of any contract from a body -/

/-- **A call from the body of a test**, for a callee without a reservation whose memory `pre` is a part of the body's
cells and stack area; `F` is the rest. -/
theorem call_body {α : Type} {c : Contract α} {l : Kraken.Label} {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P F : SepProp} {ra : Int64} {f : Nat} {y : α}
    (hc : c.Meets 0 (Kraken.Labels.label! l))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! l).toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (hdf : s.df = false)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hroom : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hpre : ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ⊢ c.pre y (callEntry s 0).noMem ∗ F)
    (hargs : c.args y (callEntry s 0).noMem) (hacc : c.acc y (callEntry s 0).noMem)
    (hends : ∀ (ra : Int64) a' s', c.ends y (callEntry s ra).noMem a' s' → GiveUpAt t.noMem a' s')
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hk : ∀ (s' : MachineData), c.res y (callEntry s 0).noMem (afterCall s s').noMem →
      (c.post y (callEntry s 0).noMem (afterCall s s').noMem ∗ F ⊢
        ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∧
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := sub_toNat (n := 8) (by omega)
  have h16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := sub_toNat (n := 16) (by omega)
  have hsp16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp, sub8_8]
  have hsplit := area8 (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (by omega)
  rw [sub8_8] at hsplit
  have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := harea.below (n := 16) (by omega)
  have hB : Body x R ra t f = memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      ((ECells t.regs.r15.toBitVec t.regs.r14.toBitVec x f ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ R)) := by
    unfold Body; rw [hsplit]; ac_rfl
  refine wpS_callHe (x := y)
    (F := F ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ R))
    htgt hc (by omega) ?_ ?_ hdf hargs ?_ ?_ hacc ?_
  · refine Entails.trans hmem ?_
    rw [hB]
    simp only [Reg64s.get64, BitVec.sub_zero, memRegion_zero, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, ← sepConj_assoc (c.pre _ _)]
    exact sepConj_mono_right (sepConj_mono_left hpre)
  · rw [hsp, h8]; omega
  · intro s' hres
    obtain ⟨hpost, hw⟩ := hk s' hres
    refine wpS_wk ?_ hw
    rw [hB]
    simp only [Reg64s.get64, BitVec.sub_zero, memRegion_zero, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, ← sepConj_assoc (c.post _ _ _)]
    exact sepConj_mono_right (sepConj_mono_left hpost)
  · intro ra' a' s' he hm'
    exact hE a' s' (hends ra' a' _ he) (any_absorb (any_absorb (any_absorb hm')))
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hsp16]
    exact harea16.guard (slack := 0) (by rw [h16]; omega)

/-- The arena is the first part of the store's cells. -/
def SRestE (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗
    ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗ HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

omit [XHost] in
theorem storeCells2_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = X86WP.Heap.pointsToWords32 B img.us ∗ SRestE S img := rfl

/-- **A call of `ib_pi_result`** (`edi` = an expression handle `e`). -/
theorem call_piRes {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P : SepProp} {ra : Int64} {f : Nat} {e : Handle}
    (hc : (@ConLecheX86.F2.Prove.F11.G0.piResultC _ Store storeCtx).Meets 0 (Kraken.Labels.label! "ib_pi_result"))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "ib_pi_result").toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x)
    (hroom : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hdi : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = e) (he : (x.st.viewE? e).isSome)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hk : ∀ (s' : MachineData), s'.regs.rax.toBitVec.toNat = piResM x.st e →
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  letI := storeCtx
  refine call_body (y := (⟨x.st, x.img⟩ : ConLecheX86.F2.Prove.F11.G0.RArgs Store)) (F := SRestE t.regs.r14.toBitVec x.img ∗
    (EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec f ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
      HCells t.regs.r14.toBitVec x.hs) ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat))
    hc htgt hmem hsp hdf hal hroom harea ?_ ?_ ?_ ?_ hE ?_
  · show _ ⊢ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ _
    rw [h15, ECells, storeCells2_eq]
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨⟨hrep.img.wf2, hrep.img.arena⟩, ?_⟩
    show (x.st.viewE? (s.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
    rw [hdi]; exact he
  · show RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
    rw [h15]; exact RdOK.of_wr hacc.1.arena
  · intro _ _ _ h; exact absurd h (by simp [ConLecheX86.F2.Prove.F11.G0.piResultC])
  · intro s' hres
    refine ⟨?_, hk s' ?_⟩
    · show X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗ _ ⊢ _
      rw [h15, ECells, storeCells2_eq]
      exact Entails.of_eq (by ac_rfl)
    · obtain ⟨r, hr, hax⟩ := hres
      have hrun := ConLecheX86.F2.Prove.F11.G0.PiResult.piResult_runP (σ := Store) (s := x.st) hrep.img.wf
        ConLecheX86.Model.Ind.coreWalkFuel e he
        (ConLecheX86.Prove.F11.WalkPureAux.lt_fuel (by rw [← hdi]; exact Nat.mod_lt _ (by decide)))
      have hd : (callEntry s 0).noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = e := hdi
      rw [hd] at hr
      have hr' := hrun.symm.trans hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr'
      rw [piResM_eq]
      exact hax.trans hr'.1.symm

/-- **A call of `lvl_zeroness`** (`edi` = a level handle `u`). -/
theorem call_zero {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P : SepProp} {ra : Int64} {f : Nat} {u : Handle} {lv : ConLeche.Level}
    (hc : ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness"))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "lvl_zeroness").toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x)
    (hroom : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hdi : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = u) (hu : x.st.decodeL u = some lv)
    (hE : ∀ a' s', GiveUpAt t.noMem a' s'.noMem → s'.dmem ⊨ anyHeap ∗ R → E a' s')
    (hk : ∀ (s' : MachineData),
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Lvl.Zeroness.zclass lv) →
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := sub_toNat (n := 16) (by omega)
  have hsp16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp, sub8_8]
  have hsl := hrep.slack
  refine call_body (y := (⟨t.regs.r14.toBitVec, t.regs.r15.toBitVec, x.st, x.img.us, x.lo, x.lim, u, lv⟩ :
      ConLecheX86.F2.Prove.Lvl.Zeroness.Args)) (F := SRestE t.regs.r14.toBitVec x.img ∗
    (EnvCells t.regs.r14.toBitVec x.e ∗ FuelCell t.regs.r14.toBitVec f ∗ HCells t.regs.r14.toBitVec x.hs))
    hc htgt hmem hsp hdf hal hroom harea ?_ ?_ ?_ ?_ hE ?_
  · show _ ⊢ ConLecheX86.F2.Prove.Lvl.Zeroness.Cells _ (callEntry s 0).regs.rsp.toBitVec ∗ _
    rw [callEntry_rsp, hsp16, ECells, storeCells2_eq]
    unfold ConLecheX86.F2.Prove.Lvl.Zeroness.Cells LimitCell
    exact Entails.of_eq (by ac_rfl)
  · refine ⟨?_, ?_, hdi, hrep.img.wf2, hrep.img.arena, hu, ?_⟩
    · show s.regs.r14.toBitVec = _; rw [h14]
    · show s.regs.r15.toBitVec = _; rw [h15]
    · show x.lo.toNat + 32 ≤ x.lim.toNat
      unfold cSlack at hsl; omega
  · refine ⟨RdOK.of_wr hacc.1.arena, ?_, ?_⟩
    · have := (RdOK.of_wr hacc.1.state).sub 56 8 (by omega)
      exact this
    · show StackArea x.lo (callEntry s 0).regs.rsp.toBitVec
      rw [callEntry_rsp, hsp16]; exact harea.below (n := 16) (by omega)
  · intro ra' a' s' h
    exact GiveUpAt.trans (t := t.noMem) h h14 h15 hkept
  · intro s' hres
    refine ⟨?_, hk s' hres⟩
    show ConLecheX86.F2.Prove.Lvl.Zeroness.Cells _ (callEntry s 0).regs.rsp.toBitVec ∗ _ ⊢ _
    rw [callEntry_rsp, hsp16, ECells, storeCells2_eq]
    unfold ConLecheX86.F2.Prove.Lvl.Zeroness.Cells LimitCell
    exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.Env.Tests
