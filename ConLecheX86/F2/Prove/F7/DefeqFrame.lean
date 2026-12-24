import ConLecheX86.F2.Prove.F7.DefeqCuts
import ConLecheX86.F2.Prove.Kept.NresBit

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
/-- The frame's addresses from `rsp` inside it. -/
theorem fr_lits (r : BitVec 64) : r + 40#64 - 40#64 = r ∧ r + 40#64 - 32#64 = r + 8#64 ∧ r + 40#64 - 24#64 = r + 16#64 ∧
    r + 40#64 - 16#64 = r + 24#64 ∧ r + 40#64 - 12#64 = r + 28#64 ∧ r + 40#64 - 8#64 = r + 32#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem fr_top {t s : MachineData} (h : InF t s) : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
  rw [h.1]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The frame and the return cell are readable and writable. -/
theorem fr_acc {n : Nat} {x : KArgs V HHD} {t s : MachineData} (hst : Stat V n x t) (h : InF t s) :
    RdOK s.regs.rsp.toBitVec (40 + 8) ∧ WrOK s.regs.rsp.toBitVec (40 + 8) := by
  obtain ⟨-, -, -, -, -, -, -, -, hlim, -, harea, -, hge, -⟩ := hst
  have hsl : cStackSlack = 331776 := rfl
  rw [h.1]; exact harea.guard (slack := 40) (by lia)

omit [XHost] in
/-- A give-up's memory with a part of the frame given up. -/
theorem any_drop {F R X : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ F) (h : F ⊢ R ∗ X) : m ⊨ anyHeap ∗ R := by
  have h1 := Satisfies.mono (sepConj_mono_right h) hm
  rw [sepConj_comm R X, ← sepConj_assoc] at h1
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) h1

set_option maxHeartbeats 1000000 in
/-- **A call inside the frame.** -/
theorem fcall {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool} {n : Nat} {β γ : Type} {regs : RState → β → MachineData → Prop} {res : γ → RState → MachineData → Prop}
    {nc : Nat} {m : β → EnvV → Bool → RM γ} {rk : Nat} {fl : Int64} {aw : Width} {tgt : RelRegOrMem} {rest : Program}
    {Q : MachineData → Prop} {P : PairKView V} {N : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64}
    {t s : MachineData} {σ1 : RState} {x1 : KImg V} {φ1 : Nat} {F X : SepProp}
    (hst : Stat V n x t)
    (htgt : ∀ mm, SepProp.Satisfies (CMem V x x1 φ1 t F) mm → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr fl.toBitVec)
    (hc : (rmC V { regs := regs, res := res, need := nc } m rk).Meets 0 fl) (a : β) (hnc : nc + 512 ≤ cStackSlack)
    (hs : InF t s) (hrep : KRep V x.fe x1 σ1) (hG : KGeom V x.x x1) (hφ : φ1 ≤ x.φ) (hrk : φ1 ≤ rk)
    (hregs : regs σ1 a (callEntry s 0).noMem) (hF : F ⊢ R ∗ X)
    (hret : ∀ (s2 : MachineData) (v : γ) (σ2 : RState) (x2 : KImg V) (φ2 : Nat),
      m a x.fe x.e σ1 = .ok (v, σ2) → res v σ2 s2.noMem → InF t s2 → KRep V x.fe x2 σ2 → KGeom V x.x x2 →
      σ1.store.Ext σ2.store → φ2 ≤ φ1 → KPadsKept σ1.store σ2.store x1.img x2.img →
      wpS rest Q (fun a s' => Runs a s' ((cuts V K bodyF P n x R ra t).Tgt ((defeqC V K n).Outcome 0 x R ra t) N)) s2
        (SepProp.Satisfies (CMem V x x2 φ2 t F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' ((cuts V K bodyF P n x R ra t).Tgt ((defeqC V K n).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (CMem V x x1 φ1 t F)) := by
  obtain ⟨hal, h14, h15, -, -, -, -, hφt, hlim, hacc, harea, -, hge, -⟩ := hst
  obtain ⟨hsp, hsaved, hdf, hkept⟩ := hs
  have hsl : cStackSlack = 331776 := rfl
  have h48 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hS : s.regs.r14.toBitVec = x.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hB : s.regs.r15.toBitVec = x.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hr40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) h48
    rwa [sub48_lits t.regs.rsp.toBitVec, ← hsp] at this
  refine ConLecheX86.F2.Prove.F7.wpS_callK V (F := F) htgt hc
    (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) ?hmem hS hB hregs hrep hrk (Nat.le_trans hφ hφt) hlim
    ?hneed (hacc.of_geom hG) trivial hareaC ?hal hdf ?hret ?hend
  case hmem =>
    show CMem V x x1 φ1 t F ⊢ KAt V (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) x1 φ1 emp
      s.regs.rsp.toBitVec F
    simp only [CMem, KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hsp]
    xent
  case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp, hr40]; lia
  case hal => rw [hsp, hr40]; lia
  case hret =>
    intro s2 v σ2 x2 φ2 hm2 hres2 hrep2 hG2 hX2 hφ2 hpk2
    refine wpS_ent ?_ (hret (afterCall s s2) v σ2 x2 φ2 hm2 hres2 ⟨hsp, hsaved, rfl, hkept⟩ hrep2 (hG.trans hG2) hX2 hφ2
      hpk2)
    show KAt V (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 a) x2 φ2 emp s.regs.rsp.toBitVec F ⊢ CMem V x x2 φ2 t F
    simp only [CMem, KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hsp]
    xent
  case hend =>
    intro ra' a' s'' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_
      (any_drop hm' hF)))
    · simp only [callEntry, X86WP.set64_rsp]; exact hsaved.2.2.2.2.1
    · simp only [callEntry, X86WP.set64_rsp]; exact hsaved.2.2.2.2.2
    · simp only [Kept]; exact hkept

/-- **The return** from the frame: the 40 bytes and the return cell given back. -/
theorem fret {n : Nat} {x : KArgs V HHD} {P : PairKView V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hst : Stat V n x t) (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {M : SepProp} (hM : M ⊢ FMid t)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v, σ')) (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hpk : KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ CMem V x x' φ' t (FTop V x P R ra t M)) :
    (defeqC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, hlim, -, -, -, hge, -⟩ := hst
  have hsl : cStackSlack = 331776 := rfl
  have h40 : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  refine de_retM V K (s := t) v σ' x' φ' rfl h40 hrsp hdf hsaved hkept hrun hrax hrep hgeo hext hφ hpk ?_
  refine Satisfies.mono ?_ hm
  simp only [CMem, FTop]
  refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono_left hM)))))) ?_
  simp only [FMid]
  xent

end ConLecheX86.F2.Prove.F7.Defeq
