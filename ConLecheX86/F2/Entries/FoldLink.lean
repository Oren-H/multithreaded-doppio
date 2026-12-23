import ConLecheX86.Isa.LinkTop
import ConLecheX86.F2.Entries.FoldHost
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.Weak
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Engine (xhostOf mem_At_len not_mem_At_nil)
open ConLecheX86.Engine.TopHeap

namespace ConLecheX86.F2.Entries.FoldLink

variable [Host] {code ro : Program} {k0 k1 : Nat}

omit [Host] in
/-- **B's memory of the second call is the contract's**: the bytes `w` of the work region, of its length,
with `Inv a w`, under the contract's `∃∗`. -/
theorem preFold_holds [X : XHost] {Inv : CallArgs → List (BitVec 8) → Prop} {a : CallArgs} {w : List (BitVec 8)}
    {h : Heap} (hP : Inv a w) (hl : w.length = a.wlen)
    (hh : (@V2.callPreFold X.toHost code ro k0 k1 a w).holds h) :
    (ConLecheX86.F2.Entries.callPreFold code ro k0 k1 Inv a).holds h := by
  obtain ⟨h1, h2, hd, rfl, hp, h3, h4, hd', rfl, hw, himg⟩ := hh
  exact ⟨h1, _, hd, rfl, hp, h3, h4, hd', rfl,
    ⟨w, Heap.empty, h3, Heap.empty_disjoint h3, (Heap.empty_union h3).symm, ⟨rfl, hl, hP⟩, hw⟩, himg⟩

/-- **B's pre memory of the second call gives its return memory at the refresh**: the pin data and the
image are read-only and kept, the work region's cells become a `memRegion` of its length. -/
theorem callPostFold_of_callPreFold {a : CallArgs} {w : List (BitVec 8)} {h : Heap}
    (g : BitVec 64 → BitVec 8) (hl : w.length = a.wlen) (hh : (V2.callPreFold code ro k0 k1 a w).holds h) :
    (V2.callPostFold code ro k0 k1 a).holds (refresh h g) := by
  unfold V2.callPreFold at hh
  unfold V2.callPostFold
  refine holds_refresh_sepConj hh (fun _ h => holds_refresh_ro (ROPlain.pointsToBytesRO _ _) h)
    (fun _ h => holds_refresh_sepConj h (fun _ h => ?_)
      (fun _ h => holds_refresh_ro (roPlain_textImage code ro k0 k1) h))
  have := holds_refresh_work (g := g) h
  rwa [hl] at this

theorem foldStep_eq_callStep (a : CallArgs) (t : MachineData) :
    V2.foldStep code ro k0 k1 a t = V2.callStep code ro k0 k1 (noInput a) t :=
  foldStep_eq code ro k0 k1 a t

theorem callAccFold_fold (a : CallArgs) (t : MachineData) :
    @CallAccFold (foldHost code ro k0 k1 a t) code ro k0 k1 a t := by
  have h0 : ConLecheX86.Check.STACK_ROOM = 0 := rfl
  exact ⟨fun j hj => Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)), fun j hj => Or.inl (Or.inl ⟨j, hj, rfl⟩),
    fun j hj => Or.inl ⟨j, hj, rfl⟩,
    fun j hj => Or.inl (Or.inr ⟨j, by rw [h0]; omega, by simp [h0]⟩),
    fun j hj => Or.inr ⟨j, by rw [h0]; omega, by simp [h0]⟩,
    fun x hx => Or.inr (Or.inr (Or.inr hx))⟩

theorem foldRun_of_goalFold {Inv : CallArgs → List (BitVec 8) → Prop}
    {a : CallArgs} {w : List (BitVec 8)} {R : SepProp} {ra : Int64} {t : MachineData}
    (hM : @GoalFold (foldHost code ro k0 k1 a t) code ro k0 k1 Inv)
    (hP : Inv a w) (hl : w.length = a.wlen)
    (hcall : Kraken.X64.SysV.Call STACK_ROOM (Satisfies (V2.callPreFold code ro k0 k1 a w ∗ R)) ra t)
    (hin : ConLecheX86.Hand.Own.PinCells.CallInE a t) (hapart : V2.CodeApart code k0 a t) :
    Eventually (V2.FirstReturn.StepIn code k0 (V2.callStep code ro k0 k1 (noInput a) t)) (V2.ReturnedFold ConLecheX86.Hand.Own.Claim.ClaimOwn code ro k0 k1 a R ra t)
      ⟨t, Kraken.Labels.label! V2.FOLD_ENTRY⟩ := by
  classical
  obtain ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, hsat0⟩ := hcall
  obtain ⟨_, ⟨h₁, h₂, hd12, rfl, hpre1, hR2⟩, hk0⟩ := hsat0
  letI : XHost := foldHost code ro k0 k1 a t
  have hcall' : Kraken.X64.SysV.Call STACK_ROOM
      (Satisfies ((clFoldC code ro k0 k1 Inv).pre a t.noMem ∗ exactly ((roPart h₁).union h₂))) ra t := by
    refine ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, ?_⟩
    exact ⟨_, ⟨h₁, _, disjoint_roPart hd12, rfl, preFold_holds hP hl hpre1, rfl⟩,
      kmatches_of_phys (union_roPart_phys h₁ h₂) hk0⟩
  have hrun := hM a _ ra t hcall' ⟨hin, hapart⟩ (callAccFold_fold a t)
    (ConLecheX86.Engine.stackOK_entry (code := code) (ro := ro) (k0 := k0) (k1 := k1) (a := noInput a) (t := t))
  have hrun2 := V2.eventually_sameMapIn (ConLecheX86.Engine.callStepIn_of_step1C hrun)
  refine eventually_weaken _ _ _ _ ?_ hrun2
  rintro st ⟨hout, hsm⟩
  obtain ⟨hpc, hret, _hkept, hres'⟩ := hout.resolve_right (fun ⟨hend, _⟩ => hend)
  obtain ⟨hrsp, hdf', hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1, hsat1⟩ := hret
  obtain ⟨_, ⟨hA, hB, hdAB, rfl, _, rfl⟩, hk1⟩ := hsat1
  have hkX := kmatches_right hdAB hk1
  have hkey : ∀ p b, h₁.phys p = some (.rw b) → p ∈ v1 := by
    intro p b hp
    have hv0 : p ∈ v0 := by
      have := hk0 p (.rw b) (by simp [Heap.union_phys, hp])
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp_all)
    have hy0 : p ∈ y0 := by
      rw [← hu0', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hv0
    have hnx0 : ¬ p ∈ x0 := by
      intro hx
      have : p ∈ x0.inter y0 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hx, hy0⟩
      rw [hd0] at this; exact Std.ExtHashMap.not_mem_empty this
    have ht : p ∈ t.dmem := by
      rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hy0
    have hst : p ∈ st.data.dmem := (hsm p).mpr ht
    obtain ⟨bs1, hl1, hx1e⟩ := hx1
    have hnx1 : ¬ p ∈ x1 := by
      intro hx
      rw [← hx1e] at hx
      apply hnx0
      rw [← hx0]
      exact mem_At_len (by rw [hl1, Int.toBytes_length]) hx
    have hy1 : p ∈ y1 := by
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hst
      exact hst.resolve_left hnx1
    obtain ⟨bsr, hlr, hu1e⟩ := hres1
    rw [← hu1', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hy1
    rcases hy1 with hu | hv
    · rw [← hu1e] at hu; exact absurd hu (not_mem_At_nil hlr)
    · exact hv
  let g : BitVec 64 → BitVec 8 := fun p => ((v1.get? p).getD 0).toBitVec
  have hrw : ∀ p b, h₁.phys p = some (.rw b) → v1.get? p = some (UInt8.ofBitVec (g p)) := by
    intro p b hp
    have hm := hkey p b hp
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_some_getElem hm]
    simp [g, Std.ExtHashMap.getElem?_eq_some_getElem hm]
  refine ⟨hpc, ⟨hrsp, hdf', hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1, ?_⟩,
    hsm, hres'⟩
  exact ⟨_, ⟨refresh h₁ g, h₂, disjoint_refresh_left g hd12, rfl,
    callPostFold_of_callPreFold g hl hpre1, hR2⟩, kmatches_refresh hkX hrw⟩

theorem foldConcl_of_goalFold {Inv : CallArgs → List (BitVec 8) → Prop}
    (hG : ∀ (a : CallArgs) (t : MachineData), @GoalFold (foldHost code ro k0 k1 a t) code ro k0 k1 Inv) :
    ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE Inv (ConLecheX86.Hand.Own.Weak.FoldConclIn ConLecheX86.Hand.Own.Claim.ClaimOwn code ro) code ro k0 k1 := by
  intro a w R ra t hP hl hcall hin hapart
  have h := foldRun_of_goalFold (hG a t) hP hl hcall hin hapart
  unfold ConLecheX86.Hand.Own.Weak.FoldConclIn
  rw [foldStep_eq_callStep]
  exact h

theorem foldConclFirst_of_goalFold {Inv : CallArgs → List (BitVec 8) → Prop}
    (hG : ∀ (a : CallArgs) (t : MachineData), @GoalFold (foldHost code ro k0 k1 a t) code ro k0 k1 Inv) :
    ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE Inv (V2.FoldConclFirst ConLecheX86.Hand.Own.Claim.ClaimOwn code ro) code ro k0 k1 := by
  intro a w R ra t hP hl hcall hin hapart hOut
  have h := foldRun_of_goalFold (hG a t) hP hl hcall hin hapart
  rw [foldStep_eq_callStep]
  exact V2.FirstReturn.firstReach_of_stepIn (fun _ hs => ⟨hs.1, hs.2.1.1⟩) (fun _ hs => hs.1) hOut h

theorem foldSteps_of_goalFold {Inv : CallArgs → List (BitVec 8) → Prop}
    (hG : ∀ (a : CallArgs) (t : MachineData), @GoalFold (foldHost code ro k0 k1 a t) code ro k0 k1 Inv) :
    ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE Inv (ConLecheX86.Hand.Own.Weak.FoldConclIn ConLecheX86.Hand.Own.Claim.ClaimOwn code ro) code ro k0 k1 ∧
      ConLecheX86.Hand.Own.Weak.FoldStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE Inv (V2.FoldConclFirst ConLecheX86.Hand.Own.Claim.ClaimOwn code ro) code ro k0 k1 :=
  ⟨foldConcl_of_goalFold hG, foldConclFirst_of_goalFold hG⟩

end ConLecheX86.F2.Entries.FoldLink
