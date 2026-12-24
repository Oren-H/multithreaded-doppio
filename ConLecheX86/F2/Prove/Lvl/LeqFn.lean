import ConLecheX86.Prove.Lvl.LeqFacts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit
import ConLecheX86.F2.Prove.Lvl.LeqExit
import ConLecheX86.F2.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.FormC
import ConLecheX86.F2.Prove.Lvl.SimpRoom

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

open ConLecheX86.Prove.Lvl.Leq (msplit toNat_sub_k toNat_add_k split56 frame56)

variable [XHost]

/-! ## The regions of `lvl_leq_core`, as one hypothesis -/

structure Regions (V : Tables2) : Prop where
  entry : ∀ (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
    (cuts V n x R ra t).Region ((leqBelow V n).Outcome 0 x R ra t) .entry
  top : ∀ (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2)
    (vi : V.Img), (cuts V n x R ra t).Region ((leqBelow V n).Outcome 0 x R ra t) (.top σ img vi)
  rest : ∀ (c : RCase) (n : Nat), (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core") →
    ∀ (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img),
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.rest c σ img vi)
  r1 : ∀ (c : ICase) (n : Nat), (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core") →
    ∀ (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img),
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.r1 c σ img vi)
  byc : ∀ (n : Nat), (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core") →
    ∀ (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img),
    (cuts V (n + 1) x R ra t).Region ((leqBelow V (n + 1)).Outcome 0 x R ra t) (.byc σ img vi)

/-! ## `lvl_leq_core`, by induction on the fuel bound -/

/-- Every call whose fuel is below `n` meets the contract: the self-calls of the `max` arms and of `byCases` run
at the fuel left after the round's unit (below the entry's), the induction hypothesis. -/
theorem meets_below {V : Tables2} (hreg : Regions V) :
    ∀ n, (leqBelow V n).Meets 0 (Kraken.Labels.label! "lvl_leq_core")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2.2.2.2.2.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hreg n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V (n + 1) x R ra t).runs_label
      (fun
        | .entry => hreg.entry (n + 1) x R ra t
        | .top σ img vi => hreg.top (n + 1) x R ra t σ img vi
        | .rest c σ img vi => hreg.rest c n hrec x R ra t σ img vi
        | .r1 c σ img vi => hreg.r1 c n hrec x R ra t σ img vi
        | .byc σ img vi => hreg.byc n hrec x R ra t σ img vi) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl, rfl, rfl⟩ hmem

/-- **`lvl_leq_core` meets `leqCoreC`** given its regions: an entry with fuel `f` is an entry of `leqBelow (f + 1)`. -/
theorem core_meets {V : Tables2} (hreg : Regions V) :
    (leqCoreC V).Meets 0 (Kraken.Labels.label! "lvl_leq_core") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hargs
  exact meets_below hreg (fuel0 t.noMem + 1) x R ra t hcall ⟨h1, h2, h3, h4, h5, h6, Nat.lt_succ_self _⟩ hacc hstk

omit [XHost] in
/-- The four words of `lvl_leq`'s frame and its callees' return cell at the top of the stack area. -/
theorem fn_split32 {lo T : BitVec 64} (h : lo.toNat + 32 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion lo ((T - 32#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : ∀ n : Nat, n ≤ 32 → (T - BitVec.ofNat 64 n).toNat = T.toNat - n := by
    intro n hn; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 (by lia), ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 8#64) (by rw [e 8 (by lia)]; lia),
    show T - 8#64 - 8#64 = T - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 16#64) (by rw [e 16 (by lia)]; lia), show T - 16#64 - 8#64 = T - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    ConLecheX86.Prove.Lvl.Zeroness.split8 (r := T - 24#64) (by rw [e 24 (by lia)]; lia), show T - 24#64 - 8#64 = T - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
theorem fn_sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem fn_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := fn_sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
/-- A level post opened: its witnesses and the rest. -/
theorem fn_open3 {α β γ : Type} {R : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp} {m : Mem 64}
    (hm : m ⊨ (∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ R) : ∃ a b c, φ a b c ∧ m ⊨ C a b c ∗ R := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

omit [XHost] in
/-- A level post closed from its witnesses (an entailment). -/
theorem fn_close3 {α β γ : Type} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (a : α) (b : β) (c : γ) (hφ : φ a b c) :
    C a b c ⊢ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c := by
  refine entails_trans (pure_intro hφ) ?_
  refine entails_trans (sepExists_intro (P := fun c => ⌜φ a b c⌝ ∗ C a b c) c) ?_
  refine entails_trans (sepExists_intro (P := fun b => ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) b) ?_
  exact sepExists_intro (P := fun a => ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) a

omit [XHost] in
theorem fn_zext_eq {r : BitVec 64} (h : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
theorem fn_larg_some {σ : RState} {r : BitVec 64} (h : LArg σ r) : ∃ l, σ.store.decodeL r.toNat = some l := by
  obtain ⟨-, h2⟩ := h
  exact Option.isSome_iff_exists.mp h2

omit [XHost] in
/-- A tail jump's state is a call state of the callee with no grant (Zww's `call0_sat`). -/
theorem fn_call0_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

omit [XHost] in
theorem fn_fuel_lit : (10000#64).toNat % 2 ^ 32 = Level.splitFuel := rfl

/-! ## `lvl_leq`: the tail jump's outcome -/

/-- **The tail jump** into `lvl_leq_split`: its outcome, entered at the jump state `s2` (the entry's `rsp`, callee-saved
registers and machine constants, the state `σ₂` after the two simplifications), is `lvl_leq`'s. -/
theorem leq_tail {V : Tables2} {x : LArgs V} {R : SepProp} {ra : Int64} {t s2 : MachineData} {st : MachineState}
    {σ₂ : RState} {img₂ : StoreImg2} {vi₂ : V.Img}
    (hsp : s2.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s2) (hkept : Kept t s2)
    (hrun : leqLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ =
      leqSplitLHF2 (s2.regs.rcx.toBitVec.toNat % 2 ^ 32) s2.regs.rdi.toBitVec.toNat s2.regs.rsi.toBitVec.toNat σ₂)
    (hlp : LPost V t.regs.r14.toBitVec x.σ σ₂ x.img img₂ vi₂)
    (h : (splitC V).Outcome 0 (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : LArgs V) R ra s2 st) :
    (leqC V).Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, trivial⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [← hsp]
      refine Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => ?_) h) hm
      simp only [splitC, leqC, lvC, MachineData.noMem] at hm' ⊢
      obtain ⟨σ₃, img₃, vi₃, ⟨o, hrun3, hres3, hlp3⟩, hm''⟩ := fn_open3 hm'
      rw [h14] at hlp3
      refine Satisfies.mono (sepConj_mono_left (fn_close3 (C := fun σ' img' vi' =>
        LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) σ₃ img₃ vi₃ ?hφ)) ?hrest
      case hφ => exact ⟨o, hrun.trans hrun3, hres3, hlp.trans hlp3⟩
      case hrest =>
        rw [h14, h15, hsp] at hm''
        exact hm''
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept, hm⟩

/-! ## `lvl_leq`: a return with a form's answer -/

theorem leq_out {V : Tables2} {x : LArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {o : Option Bool}
    {σ' : RState} {img' : StoreImg2} {vi' : V.Img}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : leqLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (o, σ'))
    (hres : st.regs.rax.toBitVec.toNat = ocode o) (hpost : LPost V t.regs.r14.toBitVec x.σ σ' x.img img' vi')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (leqC V).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  simp only [leqC, lvC, MachineData.noMem]
  exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left
    (fn_close3 (C := fun σ' img' vi' => LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) σ' img' vi' ⟨o, hrun, hres, hpost⟩))) hm

/-! ## `lvl_leq`: the one region -/

inductive WCut | entry

/-- `lvl_leq`'s cut table: its entry only (no loop). -/
def wcuts (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts WCut where
  lab | .entry => "lvl_leq"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leqC V).args x s ∧ (leqC V).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leqC V).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem w_entry {k : Nat} (hk : XInfixAt b_leq k) {V : Tables2}
    (hsimp : (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hform : FormC.LvlFormC)
    (hsplit : (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V x R ra t).Region ((leqC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  generalize hO : (leqC V).Outcome 0 x R ra t = O
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hvok, hls, hslack, hneed, hau, hav⟩, ⟨hsacc, hvacc, hsa⟩, hstk,
    hdi, hsi⟩ := hpre
  obtain ⟨lu, hlu⟩ := fn_larg_some hau
  obtain ⟨lv, hlv⟩ := fn_larg_some hav
  have hu32 := hau.1
  have hv32 := hav.1
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
  have hst32 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hr32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  have hsa32 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8) := by
    have h32 := StackArea.below (n := 32) hsa hneed
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h32
    exact h32
  have hlo32 : x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [leqC, lvC, LCells]
  rw [← h14, ← h15]
  rw [← hsp, fn_split32 (by lia)]
  xrun hk
  xcallHe hsimp with (⟨x.σ, x.img, x.vi, x.lo, x.lim⟩ : LArgs V) (frame := Fs1)
  case hd => decide
  case hmem =>
    simp only [SimpRoom.simpRC, simpC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [SimpRoom.simpRC, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hok, hvok, hls, hslack, hlo32, hu32, by rw [hlu]; rfl⟩
  case hacc =>
    simp only [SimpRoom.simpRC, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hsacc, hvacc, hsa32⟩
  case hstk => exact hst32
  case hend =>
    intro ra' a' s'' hends hm'
    rw [← hO]
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
  case hret =>
    intro s₁ _
    refine fn_wpS_open3 (fun σ₁ img₁ vi₁ hφ => ?_)
    obtain ⟨u', hrun1, ⟨hrax1, l1, hdl1, hdu'⟩, hlp1⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun1 hrax1 hdl1 hlp1
    simp only [LCells, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xrun hk
    have hu'32 : @LT.lt Nat instLTNat u' (2 ^ 32) := decodeL_lt32 hlp1.imgOK hdu'
    have hz1 : BitVec.setWidth 64 (BitVec.setWidth 32 s₁.regs.rax.toBitVec) = s₁.regs.rax.toBitVec :=
      fn_zext_eq (by lia)
    simp only [hz1, fn_zext_eq hv32]
    have hsacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₁ := hlp1.acc hsacc
    have hlv1 : σ₁.store.decodeL s.regs.rsi.toBitVec.toNat = some lv := decodeL_ext hlp1.ext hlv
    xcallHe hsimp with (⟨σ₁, img₁, vi₁, x.lo, x.lim⟩ : LArgs V) (frame := Fs2)
    case hd => decide
    case hmem =>
      simp only [SimpRoom.simpRC, simpC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => first | rfl | exact hdf
    case hargs =>
      simp only [SimpRoom.simpRC, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hlp1.imgOK, hlp1.tabs, hlp1.ls, hslack, hlo32, hv32, by rw [hlv1]; rfl⟩
    case hacc =>
      simp only [SimpRoom.simpRC, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsacc1, hlp1.tacc, hsa32⟩
    case hstk => exact hst32
    case hend =>
      intro ra' a' s'' hends hm'
      rw [← hO]
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        ConLecheX86.Prove.Lvl.Zeroness.any_of (by xent) hm'⟩))
    case hret =>
      intro s₂ hroom
      refine fn_wpS_open3 (fun σ₂ img₂ vi₂ hφ => ?_)
      obtain ⟨v', hrun2, ⟨hrax2, l2, hdl2, hdv'⟩, hlp2⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun2 hrax2 hdl2 hlp2
      simp only [LCells, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      have hv'32 : @LT.lt Nat instLTNat v' (2 ^ 32) := decodeL_lt32 hlp2.imgOK hdv'
      have hz2 : BitVec.setWidth 64 (BitVec.setWidth 32 s₂.regs.rax.toBitVec) = s₂.regs.rax.toBitVec :=
        fn_zext_eq (by lia)
      have hsacc2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₂ := hlp2.acc hsacc1
      have hdu2 : σ₂.store.decodeL u' = some (Level.simplify l1) := decodeL_ext hlp2.ext hdu'
      have hbig : x.lo.toNat + 331776 ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat := Nat.le_trans hslack hroom
      have hrB2 : RdOK s.regs.r15.toBitVec (4 * img₂.us.length) := hsacc2.2.1
      have hf : formAtLH σ₂.store u' v' = Level.form (Level.simplify l1) (Level.simplify l2) := by
        unfold formAtLH; rw [hdu2, hdv']
      simp only [StoreCells2, sepConj_assoc]
      xrun hk
      simp only [hz1, hz2]
      xcallHe hform.flat with (⟨s.regs.r15.toBitVec, σ₂.store, img₂.us, x.lo, u', Level.simplify l1, v', Level.simplify l2⟩ : Flat.Args)
        (frame := Ff)
      case hd => decide
      case hmem =>
        simp only [FormC.formC, Flat.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => first | rfl | exact hdf
      case hargs =>
        simp only [FormC.formC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨trivial, hrax1, hrax2, hlp2.imgOK.wf2, hlp2.imgOK.arena, hdu2, hdv', by lia⟩
      case hacc =>
        simp only [FormC.formC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hrB2, hsa32⟩
      case hstk => exact hst32
      case hend =>
        intro ra' a' s'' hends
        exact hends.elim
      case hret =>
        intro s₃ hraxf
        simp only [FormC.formC] at hraxf
        simp only [FormC.formC, Flat.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        have hfl := FormC.flat_le (Level.simplify l1) (Level.simplify l2)
        have hnl := FormC.nf_le (Level.simplify l1) (Level.simplify l2)
        simp only [afterCall] at hraxf
        have hlp12 := h14 ▸ hlp1.trans hlp2
        have hout : ∀ (c : Nat), formAtLH σ₂.store u' v' = c → c ≠ 0 → leqLHF2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.σ = .ok (some (c % 2 == 1), σ₂) := by
          intro c hc h0
          subst hc
          rw [← hdi, ← hsi]; exact leq_form hrun1 hrun2 h0
        xrun hk
        rotate_left
        ·
          xend
          rw [← hO]
          have h0 := FormC.t_pos hraxf ‹(BitVec.setWidth 32 s₃.regs.rax.toBitVec == 0#32) = false›
          refine leq_out (σ' := σ₂) (img' := img₂) (vi' := vi₂) ?_ ?_ ?_ hkept
            (hout _ (hf.trans (FormC.form_flat h0)) h0) ?_ hlp12 ?_
          · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
          · rfl
          · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
          · exact (FormC.t_bit hfl hraxf).trans (FormC.ocode_some _).symm
          · show m ⊨ _
            simp only [LCells, StoreCells2, sepConj_assoc]
            rw [← hsp, ← h14, ← h15, fn_split32 (by lia)]
            xsep hm
        ·
          have h0 := FormC.t_zero hfl hraxf ‹BitVec.setWidth 32 s₃.regs.rax.toBitVec = 0#32›
          have hf' := hf.trans (FormC.form_nf h0)
          simp only [hz1, hz2]
          xcallHe hform.nf with (⟨s.regs.r15.toBitVec, σ₂.store, img₂.us, x.lo, u', Level.simplify l1, v', Level.simplify l2⟩ : Flat.Args)
            (frame := Fn)
          case hd => decide
          case hmem =>
            simp only [FormC.formC, Flat.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            xent
          case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          case hdf => first | rfl | exact hdf
          case hargs =>
            simp only [FormC.formC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨trivial, hrax1, hrax2, hlp2.imgOK.wf2, hlp2.imgOK.arena, hdu2, hdv', by unfold FormC.nfNeed; lia⟩
          case hacc =>
            simp only [FormC.formC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hrB2, hsa32⟩
          case hstk => exact hst32
          case hend =>
            intro ra' a' s'' hends
            exact hends.elim
          case hret =>
            intro s₄ hraxn
            simp only [FormC.formC] at hraxn
            simp only [FormC.formC, Flat.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
            rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            simp only [afterCall] at hraxn
            xrun hk
            rotate_left
            ·
              xend
              rw [← hO]
              have h0 := FormC.t_pos hraxn ‹(BitVec.setWidth 32 s₄.regs.rax.toBitVec == 0#32) = false›
              refine leq_out (σ' := σ₂) (img' := img₂) (vi' := vi₂) ?_ ?_ ?_ hkept
                (hout _ hf' h0) ?_ hlp12 ?_
              · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
              · rfl
              · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
              · exact (FormC.t_bit hnl hraxn).trans (FormC.ocode_some _).symm
              · show m ⊨ _
                simp only [LCells, StoreCells2, sepConj_assoc]
                rw [← hsp, ← h14, ← h15, fn_split32 (by lia)]
                xsep hm
            ·
              have h1 := FormC.t_zero hnl hraxn ‹BitVec.setWidth 32 s₄.regs.rax.toBitVec = 0#32›
              simp only [hz1, hz2]
              refine exit_runs (fun m hm => ?_)
              refine Contract.Meets.use hsplit (x := (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : LArgs V)) (R := R) (ra := ra)
                ?_ ?_ ?_ ?_ ?_
              · refine fn_call0_sat hal rfl ?_
                simp only [splitC, lvC, LCells, StoreCells2, MachineData.noMem, sepConj_assoc]
                rw [fn_split32 (by lia)]
                xsep hm
              · simp only [splitC, lvC, MachineData.noMem]
                refine ⟨hlp2.imgOK, hlp2.tabs, hlp2.ls, hslack, by lia, ⟨by lia, by rw [hrax1, hdu2]; rfl⟩,
                  ⟨by lia, by rw [hrax2, hdv']; rfl⟩⟩
              · exact ⟨hsacc2, hlp2.tacc, hsa⟩
              · exact hstk
              · intro st hst
                rw [← hO]
                refine Eventually.done _ (Or.inl (leq_tail (h := hst) ?_ ?_ ?_ ?_ ?_))
                · exact hsp
                · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
                · exact hkept
                rotate_left
                · exact hlp12
                rw [← hdi, ← hsi, leq_noform hrun1 hrun2 (hf'.trans h1)]
                simp only [fn_fuel_lit, hrax1, hrax2]

theorem bleq_at {k : Nat} (hk : XInfixAt code k) : XInfixAt b_leq k := by
  unfold code at hk
  iterate 26 (replace hk := XInfixAt.append_left hk)
  exact hk

/-- **`lvl_leq` meets `leqC`** (the code), given `lvl_simplify`'s and `lvl_leq_split`'s contracts. -/
theorem leq_meets_code {k : Nat} (hk : XInfixAt code k) {V : Tables2}
    (hsimp : (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hform : FormC.LvlFormC)
    (hsplit : (splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) :
    (leqC V).Meets 0 (Kraken.Labels.label! "lvl_leq") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (wcuts V x R ra t).runs_label (fun | .entry => w_entry (bleq_at hk) hsimp hform hsplit x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl⟩ hmem

/-! ## The forms over the pinned text -/

end ConLecheX86.F2.Prove.Lvl.Leq
