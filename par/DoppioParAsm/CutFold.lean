import DoppioParAsm.Cut
import DoppioParAsm.CounterFold
import DoppioParModel.Worker
import ConLecheX86.F2.Again.GoTail

/-!
# A fold over the lowered number of records, from the entry of `cap_tiers`

`cl_mark` ends with a jump to `cap_tiers`, whose return leads to a call of the fold and then to the return with 0. The release
proves this walk for its own fold and for all the records (`fold_runs`, `ConLecheX86/F2/Again/GoTail.lean`), and what it says of
an exit 0 is con-leche's yes. Here the view holds the first `n` records (`CutView`), the fold may be `rg_drv_fold` with its
counter or the release's `drv_fold` (`foldAnyC`), and an exit 0 says `RangeEnd`: the model's worker fold over these records has
come to its end.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (WM)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Decl.Tbl30 (meets_map)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE FrontOutT frontOutE_eq)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Again (TailOK GoUp GoRegs GoRegsAt OutRegs absorb)
open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)

namespace Doppio.Par

/-! ## The two folds as one contract -/

/-- **What the walk asks of a fold**: the release's precondition with one assertion `X` more, and behind it `RangeFold` from `lo`. -/
def foldAnyC [XHost] (I : Iface) (rec : I.P.Rec → WM I.P.St Unit) (L : FlushI I) (X : BitVec 64 → SepProp) (lo : Nat) : Contract (DArgs I) where
  pre y t := ((Cells I y.S y.B y.d y.σ0 y.g0 ∗ OrderCells y.S y.ob y.os) ∗ StackCells y.lo t) ∗ X y.S
  args y t := (Cap16Fold.foldFC I L).args y t
  post y _ _ := ∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl lo y.σ0 y.g0 y.rs p.1 p.2⌝ ∗ anyHeap
  ends _ t a s := GiveUpAt t a s
  acc y t := (Cap16Fold.foldFC I L).acc y t

section
variable [XHost] {I : Iface} {rec : I.P.Rec → WM I.P.St Unit} {L : FlushI I}

/-- `rg_drv_fold`, with `lo` in the counter's cell. -/
theorem foldAny_range {d : Nat} {e : Int64} (h : (withTbl (rangeFoldC I rec L)).Meets d e) (lo : BitVec 64) :
    (withTbl (foldAnyC I rec L (fun S => CntCell S lo) lo.toNat)).Meets d e := by
  refine meets_map (c1 := withTbl (rangeFoldC I rec L)) (fun y : DArgs I => (y, lo)) (fun _ _ => emp) ?_ (fun _ _ h => h) (fun _ _ h => h) ?_
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h
  · intro y t
    rw [sepConj_emp]
    exact entails_refl _
  · intro y t s
    show ((∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl lo.toNat y.σ0 y.g0 y.rs p.1 p.2⌝ ∗ _) ∗ NatOpTblCells) ∗ emp ⊢
      (∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl lo.toNat y.σ0 y.g0 y.rs p.1 p.2⌝ ∗ anyHeap) ∗ NatOpTblCells
    rw [sepConj_emp]
    refine sepConj_mono_left (sepExists_elim fun p => entails_trans ?_ (sepExists_intro p))
    exact sepConj_mono_right (entails_anyHeap _)

/-- The release's `drv_fold`: it knows no range, so it checks every record of its list, as a worker does whose range starts at 0. -/
theorem foldAny_release {d : Nat} {e : Int64} (h : (Tbl30C16.foldXFC I L).Meets d e) :
    (withTbl (foldAnyC I rec L (fun _ => emp) 0)).Meets d e := by
  refine meets_map (c1 := Tbl30C16.foldXFC I L) (fun y : DArgs I => y) (fun _ _ => emp) ?_ (fun _ _ h => h) (fun _ _ h => h) ?_
    (fun _ _ _ h => trivial) (fun _ _ _ _ h => h) h
  · intro y t
    show ((((Cells I y.S y.B y.d y.σ0 y.g0 ∗ OrderCells y.S y.ob y.os) ∗ StackCells y.lo t) ∗ emp) ∗ NatOpTblCells) ⊢ _
    rw [sepConj_emp, sepConj_emp]
    exact entails_refl _
  · intro y t s
    show ((∃∗ p : I.P.St × I.G, ⌜Cap16Fold.FoldF I L.Fl y.σ0 y.g0 y.rs p.1 p.2⌝ ∗ _) ∗ NatOpTblCells) ∗ emp ⊢
      (∃∗ p : I.P.St × I.G, ⌜RangeFold I.P rec I.Grows L.Fl 0 y.σ0 y.g0 y.rs p.1 p.2⌝ ∗ anyHeap) ∗ NatOpTblCells
    rw [sepConj_emp]
    refine sepConj_mono_left (sepExists_elim fun p => entails_trans ?_ (sepExists_intro p))
    exact pure_elim fun hp => entails_trans (entails_anyHeap _) (pure_intro (foldF_iff_rangeFold.mp hp))

end

/-- **What an exit 0 says**, at an interface `I` with its flush `L`: the front read the file into `rs`, and the model's fold of a
worker whose range starts at `lo` has gone over the first `n` records, from the state behind `cap_tiers` (`tier`), and has given
up at none. -/
def RangeEndI (I : Iface) (L : FlushI I) (tier : I.P.St → I.P.St) (Ok : I.P.St → Prop) (rec : I.P.Rec → WM I.P.St Unit) (b pb : ByteArray) (lo n : Nat) : Prop :=
  ∃ (σ : I.P.St) (rs : List I.P.Rec) (g0 : I.G) (σn : I.P.St) (gn : I.G),
    I.P.front b pb = .ok (σ, rs) ∧ Ok σ ∧ (∀ r ∈ rs.take n, L.LiveF (tier σ) g0 r) ∧ RangeFold I.P rec I.Grows L.Fl lo (tier σ) g0 (rs.take n) σn gn

/-! ## The walk -/

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- `RangeEndI` at the parts of the release for the call `x`. -/
abbrev RangeEnd (P : PartsF2 code ro k0 k1) (x : CallArgs) (rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit) (lo n : Nat) : Prop :=
  RangeEndI (P.M x).I (P.L x) (P.tier x) (P.TierOk x) rec x.b x.pb lo n

/-- The call of the routine `l`. -/
def callL (l : String) : Program := [.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction))))]

/-- What must be known of the host and of the call, as the release's `GoOK`, with the access facts of the cut call. -/
structure CutOK (P : PartsF2 code ro k0 k1) {n : Nat} (T : CutTiers P n) (x : CallArgs) : Prop where
  boot : BootOK x
  el : P.ElOK x
  slice : SliceOk x.work x.wlen
  area : StackArea (P.lo x) (P.top x - 8#64)
  room : (P.lo x).toNat + (ConLecheX86.Prove.F9.Decl.room + 80) ≤ (P.top x - 8#64).toNat
  al : (P.top x).toNat % 16 = 0
  cell : WrOK (P.top x - 8#64) 8
  acc : ∀ e : MachineData, e.regs.r14.toBitVec = Wof x → e.regs.r15.toBitVec = P.B x → e.regs.rsp.toBitVec = P.top x - 8#64 → T.c.acc (T.y x) e
  tbl : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length)
  saves : RdOK (Wof x) 56

/-- **The return with 0**: to `ra`, with the registers of the entry's caller, and the claim. -/
def CutBack (P : PartsF2 code ro k0 k1) (x : CallArgs) (rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit) (lo n : Nat) (w : Saved) (ra : BitVec 64) (F : SepProp)
    (a : Int64) (s : MachineData) : Prop :=
  OutRegs w ra a s ∧ RangeEnd P x rec lo n ∧ s.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)

/-- Where the walk ends: the return with 0 and the claim, or one of the three exits that give up, with the frame as it was. -/
def CutEnd (P : PartsF2 code ro k0 k1) (x : CallArgs) (rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit) (lo n : Nat) (w : Saved) (ra : BitVec 64) (F Fr : SepProp)
    (st : MachineState) : Prop :=
  CutBack P x rec lo n w ra F st.pc st.data ∨ GoUp x (P.B x) Fr st.pc st.data

/-- The memory behind the return of `cap_tiers`; `e` is the state at its entry, `X` what the fold gets beside the view. -/
def CutTiered (P : PartsF2 code ro k0 k1) (n : Nat) (x : CallArgs) (e : MachineData) (X Fr : SepProp) : SepProp :=
  memRegion (P.top x - 8#64) 8 ∗ (NatOpTblCells ∗ (FrontOutT (cutI (P.M x).I n) (P.tier x) (P.TierOk x) (P.L x).LiveF
    (fun σ g => Cap16Fold.FoldStart (P.M x).I (P.L x) (Wof x) (P.B x) σ g) x.b x.pb (Wof x) (P.B x) (P.lo x) e ∗ (X ∗ (anyHeap ∗ Fr))))

set_option maxHeartbeats 4000000 in
/-- **The walk behind `cap_tiers`**: the fold and the return. -/
theorem cutRest_walk {tl : Program} (hTl : TailOK tl) {l : String} {k : Nat} (hk : XInfixAt (callL l ++ tl) k) (P : PartsF2 code ro k0 k1) {n : Nat}
    {T0 : CutTiers P n} {x : CallArgs} (H : CutOK P T0 x) {rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit} {lo : Nat} {X : BitVec 64 → SepProp}
    (hfold : (withTbl (foldAnyC (P.M x).I rec (P.L x) X lo)).Meets 0 (Kraken.Labels.label! l)) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {Q : MachineData → Prop} {T : MachineState → Prop} {s e : MachineData}
    (hs : GoRegs P x s) (he : e.regs.rsp.toBitVec = P.top x - 8#64) (hb : ∀ a s', CutBack P x rec lo n w ra F a s' → T ⟨s', a⟩)
    (hu : ∀ a s', GoUp x (P.B x) Fr a s' → T ⟨s', a⟩) :
    wpS (callL l ++ tl) Q (fun a s' => Runs a s' T) s (Satisfies (CutTiered P n x e (X (Wof x)) Fr)) := by
  obtain ⟨g14, g15, gsp, gdf⟩ := hs
  have hkt : XInfixAt tl (k + 1) := XInfixAt.append_right (a := callL l) hk
  unfold CutTiered FrontOutT callL
  simp only [List.cons_append, List.nil_append]
  refine wpS_open1 (fun q hq => ?_)
  obtain ⟨⟨σf, hfront, htok, hσ⟩, hshape, hlen, hrecs, hlive, hlo, hacD, hob, htl⟩ := hq
  obtain ⟨rs0, hfront, hrs⟩ := cut_front_inv hfront
  rw [show Cells (cutI (P.M x).I n) (Wof x) (P.B x) q.d q.σ0 q.g0 = Cells (P.M x).I (Wof x) (P.B x) q.d q.σ0 q.g0 from rfl]
  xcallHe hfold with (⟨Wof x, P.B x, q.d, q.σ0, q.g0, q.ob, q.os, q.rs, P.lo x⟩ : DArgs (P.M x).I) (frame := F3)
  case F3 => exact anyHeap ∗ Fr
  case hd => exact Nat.zero_le _
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - 0#64) 0 ∗ (_ ∗ _)
    rw [gsp, memRegion_zero, emp_sepConj]
    refine sepConj_mono_right ?_
    rw [ConLecheX86.Prove.F9.ArmX.withTbl_pre]
    simp only [foldAnyC, StackCells, he]
    rw [← gsp]
    xnormt
    xent
  case hal => rw [gsp]; exact H.al
  case hdf => exact gdf
  case hargs => exact ⟨g14, g15, hshape, hlen, hrecs, hlive, hlo, by show _ ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [gsp]; exact H.room, htl⟩
  case hacc => exact ⟨⟨hacD, hob, by show StackArea _ (s.regs.rsp.toBitVec - 8#64); rw [gsp]; exact H.area⟩, H.tbl⟩
  case hstk =>
    have h0 : WrOK (s.regs.rsp.toBitVec - 8#64 - 0#64) (0 + 8) := by rw [gsp]; simpa using H.cell
    exact ⟨RdOK.of_wr h0, h0⟩
  case hend =>
    intro ra' a' s' hends hm'
    have hg : GiveUpAt _ a' s'.noMem := hends
    refine Runs.done (hu a' s' ⟨hg.1, ?_, ?_, hg.2.2.2.1, ?_⟩)
    · rw [show s'.regs.r14 = s.regs.r14 from hg.2.1]; exact g14
    · rw [show s'.regs.r15 = s.regs.r15 from hg.2.2.1]; exact g15
    · refine Satisfies.mono ?_ hm'
      refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
      exact sepConj_mono_left (entails_anyHeap _)
  case hret =>
    intro s4 hres4
    simp only [ConLecheX86.Prove.F9.ArmX.withTbl, ConLecheX86.Prove.F9.ArmX.withRO, ConLecheX86.Prove.F9.PinsC.TblX, foldAnyC]
    rw [sepConj_assoc]
    refine wpS_open1 (fun p hp => ?_)
    have k14 : (afterCall s s4).regs.r14.toBitVec = Wof x := g14
    refine wpS_conseq (M' := Satisfies (ExitCells (afterCall s s4).regs.r14.toBitVec w ∗ ((w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)))) (fun m hm => Satisfies.mono ?_ hm) ?_
    · rw [k14]
      refine entails_trans (?_ : _ ⊢ anyHeap ∗ Fr) (entails_trans (sepConj_mono_right hFr) (Entails.of_eq (by ac_rfl)))
      repeat first | exact entails_refl _ | refine absorb ?_
    have hrs' : RdOK (afterCall s s4).regs.r14.toBitVec 56 := by rw [k14]; exact H.saves
    refine hTl hkt rfl hrs' hrR fun a s' ho hm => hb a s' ⟨ho, ⟨σf, rs0, q.g0, p.1, p.2, hfront, htok, ?_, ?_⟩, hm⟩
    · rw [← hσ, ← hrs]; exact hlive
    · rw [← hσ, ← hrs]; exact hp

/-- The memory at the entry of `cap_tiers`; `rb` is the return address on the stack. -/
def CutMemAt (P : PartsF2 code ro k0 k1) (n : Nat) (x : CallArgs) (X : SepProp) (rb : BitVec 64) : SepProp :=
  CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x ∗ ((P.top x - 8#64) ↦₆₄ rb) ∗ NatOpTblCells ∗ X ∗ anyHeap

/-- **A fold over the first `n` records, from the entry of `cap_tiers`**, whose return address is the place of the call of the
fold `l`. -/
theorem cutFold_runs {tl : Program} (hTl : TailOK tl) {l : String} {k : Nat} (hk : XInfixAt (callL l ++ tl) k) (P : PartsF2 code ro k0 k1) {n : Nat}
    {T0 : CutTiers P n} {x : CallArgs} (H : CutOK P T0 x) {rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit} {lo : Nat} {X : BitVec 64 → SepProp}
    (hfold : (withTbl (foldAnyC (P.M x).I rec (P.L x) X lo)).Meets 0 (Kraken.Labels.label! l)) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : GoRegsAt P x s)
    (hm : s.dmem ⊨ CutMemAt P n x (X (Wof x)) (Host.addrOf k).toBitVec ∗ Fr) :
    Runs (Kraken.Labels.label! ConLecheX86.F2.Flush.Tiers.tiersLab) s (CutEnd P x rec lo n w ra F Fr) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  have hpre := T0.pre x s.noMem h14 h15 hsp H.el H.boot H.slice
  have hal : s.regs.rsp.toBitVec.toNat % 16 = 8 := by
    have h16 := H.al
    rw [hsp]
    have := (P.top x).isLt
    rw [BitVec.toNat_sub, show (8#64 : BitVec 64).toNat = 8 from rfl]; lia
  have h0 : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) (0 + 8) := by rw [hsp]; simpa using H.cell
  refine Contract.Meets.use T0.meets (x := T0.y x) (R := T0.F x ∗ (anyHeap ∗ (NatOpTblCells ∗ (X (Wof x) ∗ Fr)))) (ra := Host.addrOf k) ⟨hal, hdf, ?_⟩
    (T0.args x s.noMem h14 h15 hsp H.el H.boot H.slice) (H.acc s.noMem h14 h15 hsp) ⟨RdOK.of_wr h0, h0⟩ ?_
  · refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (n := 0) (by decide) h) (sat_split_retCell ?_)
    refine Satisfies.mono ?_ hm
    rw [memRegion_zero, emp_sepConj, hsp]
    unfold CutMemAt
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((P.top x - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗
      ((CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x) ∗ (anyHeap ∗ (NatOpTblCells ∗ (X (Wof x) ∗ Fr)))))) ?_
    refine sepConj_mono_right (entails_trans (sepConj_mono_left hpre) (Entails.of_eq ?_))
    ac_rfl
  · rintro ⟨s', pc⟩ (⟨hpc, ⟨rsp', df', ⟨-, -, -, -, r14', r15'⟩, hm'⟩, -, hres⟩ | ⟨hends, hm'⟩)
    · dsimp only at hpc rsp' df' r14' r15' hm' hres
      subst hpc
      have hgo : GoRegs P x s' := ⟨by rw [r14']; exact h14, by rw [r15']; exact h15, by rw [rsp', hsp]; exact BitVec.sub_add_cancel _ _, df'⟩
      have hco := T0.post x s.noMem s'.noMem h14 h15 hsp H.el H.boot H.slice hres
      have hm2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (n := 0) (by decide) h) hm')
      have hm3 : s'.dmem ⊨ CutTiered P n x s.noMem (X (Wof x)) Fr := by
        refine Satisfies.mono ?_ hm2
        rw [memRegion_zero, emp_sepConj, hsp]
        unfold CutTiered
        refine sepConj_mono_right ?_
        refine entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (entails_trans (sepConj_mono_left hco) ?_)
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = NatOpTblCells ∗ (FrontOutT (cutI (P.M x).I n) (P.tier x) (P.TierOk x) (P.L x).LiveF
          (fun σ g => Cap16Fold.FoldStart (P.M x).I (P.L x) (Wof x) (P.B x) σ g) x.b x.pb (Wof x) (P.B x) (P.lo x) s.noMem ∗ (X (Wof x) ∗ ((anyHeap ∗ anyHeap) ∗ Fr))))) ?_
        exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
      exact runs_of_wpS_cont hk (s := s') hm3 (cutRest_walk hTl hk P H hfold hFr hrR hgo hsp (fun a s2 h => Or.inl h) (fun a s2 h => Or.inr h))
    · have hg := T0.ends _ _ _ _ hends
      dsimp only at hg hm'
      refine Eventually.done _ (Or.inr ⟨hg.1, ?_, ?_, hg.2.2.2.1, ?_⟩)
      · rw [show s'.regs.r14 = s.regs.r14 from hg.2.1]; exact h14
      · rw [show s'.regs.r15 = s.regs.r15 from hg.2.2.1]; exact h15
      · refine Satisfies.mono ?_ hm'
        refine entails_trans (Entails.of_eq (by ac_rfl : _ = (anyHeap ∗ T0.F x ∗ anyHeap ∗ NatOpTblCells ∗ X (Wof x)) ∗ Fr)) ?_
        exact sepConj_mono_left (entails_anyHeap _)

end Doppio.Par

#print axioms Doppio.Par.foldAny_range
#print axioms Doppio.Par.foldAny_release
#print axioms Doppio.Par.cutFold_runs
