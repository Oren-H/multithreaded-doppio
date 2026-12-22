import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.F2.Prove.F7.KCall
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KImg KCells KRep KGeom KAcc KPadsKept rmC KAt)
open ConLecheX86.Prove.F7 (HD LiveE KnotWords resOH fuelTop cStackSlack KSig)
open ConLecheX86.Hand.Prove.F7.WhnfCoreUaC (uaH uaSig uaC)

namespace ConLecheX86.Hand.Prove.F7.WhnfUaCall

/-- A `none` answer of `uaH`: the unfolding said `none`. -/
theorem uaH_none {k : KnotH} {fe : EnvV} {d : Nat} {i : Handle} {σ σ' : RState}
    (h : uaH k fe d i σ = .ok (none, σ')) : M3c.unfoldDefinitionHF2 fe i σ = .ok (none, σ') := by
  unfold uaH at h
  simp only [bind, StateT.bind, Except.bind] at h
  rcases hu : M3c.unfoldDefinitionHF2 fe i σ with _ | ⟨_ | A, σu⟩ <;> rw [hu] at h
  · cases h
  · simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]
  · rcases hw : k.whnfCore false d A σu with _ | ⟨r, σr⟩ <;>
      simp [hw, Functor.map, StateT.map, bind, StateT.bind, Except.bind, Pure.pure, Except.pure] at h

/-- A `some` answer of `uaH`: the unfolding said `some A`, and `whnfCore` of `A` answered. -/
theorem uaH_some {k : KnotH} {fe : EnvV} {d : Nat} {i r : Handle} {σ σ' : RState}
    (h : uaH k fe d i σ = .ok (some r, σ')) :
    ∃ A σu, M3c.unfoldDefinitionHF2 fe i σ = .ok (some A, σu) ∧ k.whnfCore false d A σu = .ok (r, σ') := by
  unfold uaH at h
  simp only [bind, StateT.bind, Except.bind] at h
  rcases hu : M3c.unfoldDefinitionHF2 fe i σ with _ | ⟨_ | A, σu⟩ <;> rw [hu] at h
  · cases h
  · simp [Pure.pure, StateT.pure, Except.pure] at h
  · rcases hw : k.whnfCore false d A σu with _ | ⟨r', σr⟩
    · simp [hw, Functor.map, StateT.map, bind, StateT.bind, Except.bind, Pure.pure, Except.pure] at h
    · simp [hw, Functor.map, StateT.map, bind, StateT.bind, Except.bind, Pure.pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨A, σu, rfl, hw⟩

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

/-- **The call rule for `whnf_core_ua`**: `wpS_callK` at `uaC`, the continuation given the strict fuel fact. -/
theorem wpS_callUA {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {nua g : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (uaC V K nua g).Meets 0 f) (y : KArgs V HD)
    (hmem : P ⊢ KAt V y y.x y.φ ((uaSig nua).xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : (uaSig nua).regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ g) (htop : y.φ ≤ fuelTop)
    (hlo : y.lo.toNat + cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + (uaSig nua).need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (hxacc : (uaSig nua).xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Option Handle) (σ' : RState) (x' : KImg V) (φ' : Nat),
      uaH (K y.fe g y.e) y.fe y.a.d y.a.i y.σ = .ok (v, σ') → resOH v σ' (afterCall s s').noMem →
      KRep V y.fe x' σ' → KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → (v = none ∨ φ' + 1 ≤ y.φ) →
      KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' ((uaSig nua).xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ (uaSig nua).xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  · refine ⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  · intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [uaC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hstr, hpads⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hstr hpads mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.Hand.Prove.F7.WhnfUaCall
