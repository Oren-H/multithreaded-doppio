import DoppioParAsm.Release.LowRounds

/-!
# One later fold of a worker

At a start with the lowered count (`LowMem`) the memory reads as the cut view: the first records of the list only. So the call at
either place, `cap_tiers` with the release's `drv_fold` behind it, runs as `later_last` says, and its exit 0 says that a worker's
fold from 0 has gone over those records. `low_leg` is that, as the hypothesis `Leg` of `LowRounds.lean` wants it.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (WM)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.Decl (Iface Cells OrderCells DeclShape RecsV AccD)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Again

namespace Doppio.Par.Second

open Doppio.Par.EntryR (word_same later_last)

/-! ## The view of a start with a smaller count -/

section

variable [XHost]

/-- The front's view without its number of records. -/
def Uncounted (I : Iface) (S B lo r : BitVec 64) (q : FrontGhost I) : SepProp :=
  (Cells I S B q.d q.σ0 q.g0 ∗ (((S + 1192#64) ↦₆₄ q.ob) ∗ (q.ob ↦₃₂* q.os))) ∗ memRegion lo (r.toNat - lo.toNat)

/-- What the front's view says of its ghost. -/
def Said (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo : BitVec 64) (q : FrontGhost I) : Prop :=
  (I.P.front b pb = .ok (q.σ0, q.rs) ∧ DeclShape q.d ∧ q.os.length < 2 ^ 32 ∧ RecsV I q.d q.os q.rs q.σ0 ∧ (∀ r ∈ q.rs, I.Live q.σ0 q.g0 r) ∧ I.LoOK q.g0 lo ∧
    AccD I S B q.d ∧ RdOK q.ob (4 * q.os.length)) ∧ E q.g0

theorem front_out (I : Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo r : BitVec 64) :
    FrontOutRE I E b pb S B lo r = ∃∗ q : FrontGhost I, ⌜Said I E b pb S B lo q⌝ ∗ (((S + 1200#64) ↦₆₄ BitVec.ofNat 64 q.os.length) ∗ Uncounted I S B lo r q) := by
  unfold FrontOutRE
  refine congrArg SepProp.sepExists (funext fun q => ?_)
  unfold OrderCells Uncounted Said
  ac_rfl

/-- **The view with a smaller number is the cut view.** The rest of the order's numbers go with the other bytes. -/
theorem uncounted_cut (I : Iface) (E : I.G → Prop) {b pb : ByteArray} {S B lo r : BitVec 64} {q : FrontGhost I} (hq : Said I E b pb S B lo q) (n : Nat) :
    ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 (min n q.os.length)) ∗ Uncounted I S B lo r q ⊢ CutView I E n b pb S B lo r ∗ anyHeap := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hE⟩ := hq
  have e : (q.ob ↦₃₂* q.os) ⊢ (q.ob ↦₃₂* q.os.take n) ∗ anyHeap := by
    have := WordList.words32_append q.ob (q.os.take n) (q.os.drop n)
    rw [List.take_append_drop] at this
    exact entails_trans (show (q.ob ↦₃₂* q.os) ⊢ _ from Entails.of_eq this) (sepConj_mono_right (entails_anyHeap _))
  unfold Uncounted
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right e)))) ?_
  unfold CutView
  refine entails_trans ?_ (sepConj_mono_left (Entails.of_eq (front_out (cutI I n) (FromFull I E b pb S B) b pb S B lo r).symm))
  rw [sepExists_sepConj]
  refine entails_trans ?_ (sepExists_intro (⟨q.σ0, q.g0, q.rs.take n, q.d, q.ob, q.os.take n⟩ : FrontGhost (cutI I n)))
  dsimp only
  refine entails_trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
  rw [pure_sepConj]
  intro h hh
  refine ⟨⟨⟨cut_front h1, h2, Nat.lt_of_le_of_lt (List.length_take_le' _ _) h3, recsV_take h4 n, fun r hr => h5 r (List.mem_of_mem_take hr), h6, h7, ?_⟩,
    hE, q, rfl, h1, h2, h3, h4, h5, h7, h8⟩, ?_⟩
  · refine h8.within ?_
    rw [BitVec.sub_self, BitVec.toNat_zero, List.length_take]; lia
  · unfold Uncounted
    rw [List.length_take]
    exact Entails.of_eq (by
      show _ = (_ ∗ ((Cells I S B q.d q.σ0 q.g0 ∗ _) ∗ _)) ∗ _
      ac_rfl) h hh

/-- **A heap with one number at 1200 in the place of another** reads as the cut view, if it read as the front's view before. -/
theorem heap_cut (I : Iface) (E : I.G → Prop) {b pb : ByteArray} {S B lo r : BitVec 64} {A : SepProp} {g K : Heap} {M : Nat} (hM : M < 2 ^ 32)
    (hg : (((S + 1200#64) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly K).holds g) (hv : (FrontOutRE I E b pb S B lo r ∗ A).holds g) (n : Nat) :
    ((S + 1200#64) ↦₆₄ BitVec.ofNat 64 (min n M)) ∗ exactly K ⊢ CutView I E n b pb S B lo r ∗ (A ∗ anyHeap) := by
  rw [front_out, sepExists_sepConj] at hv
  obtain ⟨q, hv⟩ := hv
  dsimp only at hv
  rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hv
  obtain ⟨hq, hv⟩ := hv
  obtain ⟨e, hK⟩ := word_same hg hv
  have hl : M = q.os.length := by
    have h1 := congrArg BitVec.toNat e
    have h2 := hq.1.2.2.1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at h1
  subst hl
  refine entails_trans (sepConj_mono_right (exactly_of hK)) ?_
  rw [← sepConj_assoc]
  refine entails_trans (sepConj_mono_left (uncounted_cut I E hq n)) (Entails.of_eq ?_)
  ac_rfl

end

/-! ## The fold -/

section

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- A worker's start as the parts read it. -/
theorem low_cut {P : PartsF2 code ro k0 k1} {x : CallArgs} (hR : Reads P x) {M : Nat} (hM : M < 2 ^ 32) (n : Nat) {G : SepProp} {m : DataMem}
    (hm : LowMem x (BitVec.ofNat 64 M) (BitVec.ofNat 64 (min n M)) G m) :
    m ⊨ memRegion (P.top x - 8#64) 8 ∗ ((CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (NatOpTblCells ∗ anyHeap))) ∗ G) := by
  obtain ⟨K, hK, hm⟩ := hm
  obtain ⟨g, hg⟩ := low_heap (h := BitVec.ofNat 64 M) hm
  have hs := hK _ hg
  rw [← hR.mem] at hs
  unfold GoMem at hs
  have h1 := heap_cut (P.M x).I (P.E x) hM hg hs n
  rw [← sepConj_assoc] at hm
  refine Satisfies.mono (sepConj_mono_left h1) hm |> Satisfies.mono ?_
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = memRegion (P.top x - 8#64) 8 ∗
    ((CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (NatOpTblCells ∗ (anyHeap ∗ anyHeap)))) ∗ G))) ?_
  exact sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))))

/-- What one later fold needs of the parts `P`: the cut call of `cap_tiers`, the release's loop, and what its end says. -/
structure LaterAt (P : PartsF2 code ro k0 k1) (x : CallArgs) (n : Nat) (Claim : Prop) where
  reads : Reads P x
  T : CutTiers P n
  ok : CutOK P T x
  record : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit
  fold : (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (P.M x).I (P.L x)).Meets 0 (Kraken.Labels.label! "drv_fold")
  claim : RangeEnd P x record 0 n → Claim

/-- The ends of one later fold. -/
def LegEnd (x : CallArgs) (w : Saved) (ra : BitVec 64) (Claim : Prop) (F G : SepProp) (st : MachineState) : Prop :=
  (OutRegs w ra st.pc st.data ∧ Claim ∧ st.data.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)) ∨ GoUp x (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) G st.pc st.data

theorem low_end {P : PartsF2 code ro k0 k1} {x : CallArgs} {n : Nat} {Claim : Prop} (L : LaterAt P x n Claim) {w : Saved} {ra : BitVec 64} {F G : SepProp} {st : MachineState}
    (h : CutEnd P x L.record 0 n w ra F G st) : LegEnd x w ra Claim F G st := by
  rcases h with ⟨h1, h2, h3⟩ | hu
  · exact Or.inl ⟨h1, L.claim h2, h3⟩
  · rw [L.reads.B] at hu
    exact Or.inr hu

/-- The walk over the call of `cap_tiers`, at either place. -/
theorem low_call {P : PartsF2 code ro k0 k1} {x : CallArgs} {n : Nat} {Claim : Prop} (L : LaterAt P x n Claim) {tl : Program} (hTl : TailOK tl) {M : Nat} (hM : M < 2 ^ 32)
    {w : Saved} {ra : BitVec 64} {G F : SepProp} (hG : G ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : StartRegs x s)
    {Q : MachineData → Prop} {T : MachineState → Prop} (hT : ∀ st, LegEnd x w ra Claim F G st → T st) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label ConLecheX86.F2.Flush.Tiers.tiersLab) .after_current_instruction)))) :: (drvCall ++ tl)) Q (fun a s' => Runs a s' T) s
      (LowMem x (BitVec.ofNat 64 M) (BitVec.ofNat 64 (min n M)) G) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := L.reads.regs hs
  refine wpS_conseq (fun m hm => low_cut L.reads hM n hm) ?_
  refine wpS_call_at (F := (CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (NatOpTblCells ∗ anyHeap))) ∗ G)
    ?_ (by rw [hsp]; exact L.ok.cell) (by rw [hsp]; exact L.ok.al) hdf ?_
  · rw [hsp]; exact Entails.of_eq rfl
  · intro j hj m hm
    refine Runs.mono (later_last hTl hj P L.ok L.record L.fold hG hrR ?_ ?_) fun st h => hT st (low_end L h)
    · exact ⟨h14, h15, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdf⟩
    · refine Satisfies.mono ?_ hm
      rw [hsp]; unfold CutMemAt; exact Entails.of_eq (by rw [emp_sepConj]; ac_rfl)

end

section

variable [XHost] {code ro : Program} {k0 k1 : Nat}

def lcuts (x : CallArgs) (h l : BitVec 64) (G : SepProp) : Cuts GCut where
  lab _ := "cl_again__go"
  pre _ s := StartRegs x s
  mem _ _ m := LowMem x h l G m
  meas _ _ := 0

/-- **One later fold.** `L`: what it needs of the parts, for the call of `cap_tiers_2` (`true`) and of `cap_tiers` (`false`). -/
theorem low_leg {k : Nat} (hk : XInfixAt codeAgain k) {P : ∀ b, @PartsF2 (sign b) _ code ro k0 k1} {x : CallArgs} {n : Nat} {Claim : Prop} (L : ∀ b, @LaterAt _ (sign b) _ _ _ _ (P b) x n Claim)
    {M : Nat} (hM : M < 2 ^ 32) {w : Saved} {ra : BitVec 64} (hrR : RdOK w.ersp 8) : Leg x (BitVec.ofNat 64 M) (BitVec.ofNat 64 (min n M)) w ra Claim := by
  have hgo : XInfixAt againGo (k + (againHead ++ againGap).length) := by
    have h := hk; unfold codeAgain at h; exact h.append_right
  intro b G F hG st hat hs hm
  show Runs st.pc st.data (LegEnd x w ra Claim F G)
  cases b with
  | true =>
    rw [show st.pc = _ from hat]
    refine (lcuts x _ _ G).runs_label (fun .entry => ?_) .entry rfl hs hm
    xenter hgo
    have h := fun Q => @low_call _ (sign true) _ _ _ _ _ _ _ _ (L true) _ againTail_ok _ hM _ _ _ _ hG hrR _ hpre Q
      ((lcuts x (BitVec.ofNat 64 M) (BitVec.ofNat 64 (min n M)) G).Tgt (LegEnd x w ra Claim F G) 0) fun st h => Or.inl h
    xstep 1
    exact h _
  | false =>
    obtain ⟨k', hk', hpc⟩ := hat
    rw [hpc]
    have hout : ∃ j, XInfixAt againTail j := ⟨_, by have h := hgo; rw [againGo_eq] at h; exact h.append_right.append_right⟩
    refine runs_of_wpS_cont hk' (s := st.data) (M := LowMem x (BitVec.ofNat 64 M) (BitVec.ofNat 64 (min n M)) G) hm ?_
    exact @low_call _ (sign false) _ _ _ _ _ _ _ _ (L false) _ (wasTail_ok hout) _ hM _ _ _ _ hG hrR _ hs _ _ fun st h => h

end

end Doppio.Par.Second

#print axioms Doppio.Par.Second.low_leg
